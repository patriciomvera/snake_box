import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2576200 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 136902151184567) (lf 1062978719843958954) (lf 131953610063926)) (node (lf 5838659603) (lf 827469) (lf 138554908754132) (lf 131956831289446)) (node (lf 811043) (lf 12470512453668770955282) (lf 3178821) (lf 811043)) (node (lf 132504104607919) (lf 63229100089443) (lf 10201096216) (lf 132504104607919))) (node (node (lf 110511187435657) (lf 103916399648939) (lf 16980517101) (lf 13087801408)) (node (lf 88520954929289) (lf 963880284776317062) (lf 68727262249020) (lf 88520954929289)) (node (lf 126456052375686) (lf 134154714497172) (lf 3342675) (lf 126456052375686)) (node (lf 102816619585683) (lf 57181517660198) (lf 10469531676) (lf 102816619585683))) (node (node (lf 97317584773257) (lf 11658900734477227950108) (lf 132506789224625) (lf 15436636262)) (node (lf 102814874558611) (lf 7181393995) (lf 3350935) (lf 102814874558611)) (node (lf 15771984011) (lf 991319) (lf 3342701) (lf 15771984011)) (node (lf 31339772796951) (lf 66527500754985) (lf 14362001443) (lf 31339772796951))) (node (node (lf 14161207443) (lf 4362567728) (lf 134156727763122) (lf 136353804124246)) (node (lf 846764701413228692) (lf 1062963875027697804) (lf 3195179) (lf 846764701413228692)) (node (lf 131403519221931) (lf 999919527894007962) (lf 1597584) (lf 131403519221931)) (node (lf 1515577) (lf 59930565173291) (lf 1425509) (lf 1515577)))) (node (node (node (lf 1204363) (lf 136352328261814) (lf 62129722712141) (lf 105565599039546)) (node (lf 100615582834835) (lf 1679561) (lf 8121131065) (lf 131957099724906)) (node (lf 1315106070263562274) (lf 133605361361107) (lf 3342661) (lf 1315106070263562274)) (node (lf 132504104607889) (lf 133606435250403) (lf 10201374744) (lf 132504104607889))) (node (node (lf 11476770955) (lf 103366643761306) (lf 16175194343) (lf 126456722931776)) (node (lf 828750302635278484) (lf 7047028807) (lf 16980476092) (lf 828750302635278484)) (node (lf 3825606697) (lf 47834326425623) (lf 3293533) (lf 3825606697)) (node (lf 102266796662930) (lf 128108608413863) (lf 10469810204) (lf 102266796662930))) (node (node (lf 936845490254913676) (lf 139101174472891) (lf 1085498367650955440) (lf 16107724912)) (node (lf 120409073885339) (lf 129206375243915) (lf 3244315) (lf 120409073885339)) (node (lf 129205167022219) (lf 991305) (lf 3309941) (lf 129205167022219)) (node (lf 30790016974870) (lf 108807751456828358694338600) (lf 15704342563) (lf 30790016974870))) (node (node (lf 7748434236364146507923) (lf 106115489988768) (lf 66528306159669) (lf 128657491050586)) (node (lf 221207) (lf 132505178546321) (lf 3178801) (lf 221207)) (node (lf 1071953480082866342) (lf 999919527894007962) (lf 15436218470) (lf 1071953480082866342)) (node (lf 35737953558553) (lf 59380809154602) (lf 16241770610) (lf 35737953558553)))) (node (node (node (lf 10134560903) (lf 33539064487979) (lf 13429788193594314358860) (lf 12483076154)) (node (lf 118209782161559) (lf 1630279) (lf 16712106216) (lf 133057014022256)) (node (lf 1324114368224616482) (lf 133605361344659) (lf 3342663) (lf 1324114368224616482)) (node (lf 63225878454323) (lf 827491) (lf 133051108442136) (lf 63225878454323))) (node (node (lf 13624500363) (lf 35738222026781) (lf 16040911023) (lf 136352327729216)) (node (lf 1269787) (lf 13490512009) (lf 3162371) (lf 1269787)) (node (lf 1400875) (lf 118211661586583) (lf 3309923) (lf 1400875)) (node (lf 3825639475) (lf 1071984270166999206) (lf 133051376877596) (lf 3825639475))) (node (node (lf 3422773267) (lf 12953559197) (lf 63779392733234) (lf 16644595832)) (node (lf 981870491076804746) (lf 1053962173196812426) (lf 3260709) (lf 981870491076804746)) (node (lf 1400973) (lf 1794139) (lf 3219847) (lf 1400973)) (node (lf 101717107957911) (lf 136904835915977) (lf 16912449571) (lf 101717107957911))) (node (node (lf 116558434312338) (lf 680003) (lf 13724936101522781798452) (lf 138553095848026)) (node (lf 106113677893777) (lf 131955422724240) (lf 3162419) (lf 106113677893777)) (node (lf 1450033) (lf 8389353501) (lf 16644178040) (lf 1450033)) (node (lf 35737953542169) (lf 130307900334283) (lf 105565330604086) (lf 35737953542169)))) (node (node (node (lf 13355901063) (lf 32989308665898) (lf 139104127639757) (lf 133053390143546)) (node (lf 1253401) (lf 12027736550504451858498) (lf 2072701) (lf 138554706460786)) (node (lf 127005875298439) (lf 8929206032956583854226) (lf 3342667) (lf 127005875298439)) (node (lf 63225878437907) (lf 1892455) (lf 11678220316) (lf 63225878437907))) (node (node (lf 10537246859) (lf 68723570860061) (lf 62129655578672) (lf 14630469699)) (node (lf 3959644179) (lf 1044949476249747592) (lf 3260675) (lf 3959644179)) (node (lf 11745452171) (lf 118211594469526) (lf 3342697) (lf 11745452171)) (node (lf 7852204085) (lf 66528037642343) (lf 12214255651) (lf 7852204085))) (node (node (lf 12013707411) (lf 1581121) (lf 134706483716275) (lf 126458199326806)) (node (lf 1286173) (lf 893005) (lf 3211559) (lf 1286173)) (node (lf 1941681) (lf 50033282596890) (lf 1425552) (lf 1941681)) (node (lf 101167352135846) (lf 136355080093896) (lf 1425475) (lf 101167352135846))) (node (node (lf 3691192343) (lf 1728707) (lf 139104664576213) (lf 16241279077)) (node (lf 105563922038928) (lf 63227757748243) (lf 3211577) (lf 105563922038928)) (node (lf 12953460911) (lf 1567320846086275100) (lf 11678187544) (lf 12953460911)) (node (lf 66524816023577) (lf 129207851638955) (lf 119858981978166) (lf 66524816023577))))) (node (node (node (node (lf 1138823) (lf 136901614297241) (lf 1071985919098699946) (lf 133053121708086)) (node (lf 47832446984211) (lf 1459221259950293058) (lf 138555110105300) (lf 133056342933606)) (node (lf 434211) (lf 120410953392339) (lf 3195205) (lf 434211)) (node (lf 132503030849681) (lf 106993846205060452603936802) (lf 13087473688) (lf 132503030849681))) (node (node (lf 109960827576454) (lf 103916399648923) (lf 16175177933) (lf 117660629778496)) (node (lf 101715631349911) (lf 1035937878814244998) (lf 16980541676) (lf 101715631349911)) (node (lf 3288670247) (lf 1761367) (lf 3178841) (lf 3288670247)) (node (lf 133603213631667) (lf 57181517430822) (lf 13087506460) (lf 133603213631667))) (node (node (lf 792721505079361672) (lf 11658900736126696718364) (lf 1085498367919587536) (lf 15704342595)) (node (lf 120407060603027) (lf 12175328519691929477186) (lf 3178773) (lf 120407060603027)) (node (lf 102816082649227) (lf 712729) (lf 3285391) (lf 102816082649227)) (node (lf 31339772698647) (lf 66528037642313) (lf 14630469667) (lf 31339772698647))) (node (node (lf 12013756563) (lf 4362534960) (lf 133605831098546) (lf 138552827412566)) (node (lf 846764701413228684) (lf 614471) (lf 3244331) (lf 846764701413228684)) (node (lf 131403384971431) (lf 122060489244826) (lf 14362476630) (lf 131403384971431)) (node (lf 35737953558581) (lf 58830516477995) (lf 15436464230) (lf 35737953558581)))) (node (node (node (lf 1597579) (lf 136351858475160) (lf 68726792478797) (lf 13087752250)) (node (lf 118207768879251) (lf 1745097) (lf 8121032761) (lf 133056611369066)) (node (lf 1368103) (lf 133605361377491) (lf 3162439) (lf 1368103)) (node (lf 1466419) (lf 128658297348290) (lf 126454038577176) (lf 1466419))) (node (node (lf 13624254603) (lf 102816283967642) (lf 16175194287) (lf 128655746220096)) (node (lf 828746454143238280) (lf 860233) (lf 139104597409980) (lf 828746454143238280)) (node (lf 3288670217) (lf 47834259308566) (lf 3342685) (lf 3288670217)) (node (lf 133053390700723) (lf 127008828350631) (lf 126454307012636) (lf 133053390700723))) (node (node (lf 1204243) (lf 12685107357) (lf 1990771) (lf 16241279043)) (node (lf 120409073868947) (lf 129207314768011) (lf 3178789) (lf 120409073868947)) (node (lf 1053944579064422538) (lf 598041) (lf 3342709) (lf 1053944579064422538)) (node (lf 30790016876566) (lf 108807751488355205353373736) (lf 16107044899) (lf 30790016876566))) (node (node (lf 1243022086335799314) (lf 106115221553312) (lf 68727329415221) (lf 131956025983066)) (node (lf 213014) (lf 131955422757064) (lf 3211569) (lf 213014)) (node (lf 130853696299178) (lf 745549) (lf 15704653930) (lf 130853696299178)) (node (lf 66524816023607) (lf 58830449360938) (lf 16644423800) (lf 66524816023607)))) (node (node (node (lf 11208302727) (lf 33539064487963) (lf 139104396091627) (lf 126456320278586)) (node (lf 118209782145171) (lf 5839069255) (lf 16712106168) (lf 136355548954736)) (node (lf 100617059360903) (lf 8929206034056162730178) (lf 3162443) (lf 100617059360903)) (node (lf 32439284424723) (lf 860261) (lf 136349643374616) (lf 32439284424723))) (node (node (lf 909820593553113227) (lf 68723839311931) (lf 1974385) (lf 138551351017536)) (node (lf 1946378259) (lf 15638077641) (lf 3187075) (lf 1946378259)) (node (lf 163831125205026) (lf 122609976533143) (lf 3342691) (lf 163831125205026)) (node (lf 4094074931) (lf 1044962122311188646) (lf 136349911810076) (lf 4094074931))) (node (node (lf 5570256915) (lf 16980123837) (lf 63779392602162) (lf 16913031292)) (node (lf 981886983818403986) (lf 1679437) (lf 3309861) (lf 981886983818403986)) (node (lf 1941675) (lf 6107586635) (lf 10201727000) (lf 1941675)) (node (lf 101717107859607) (lf 136905372803273) (lf 12215238710) (lf 101717107859607))) (node (node (lf 116558702747794) (lf 811075) (lf 13724936103172250566708) (lf 15435874405)) (node (lf 106113677861009) (lf 1728595) (lf 3277107) (lf 106113677861009)) (node (lf 62126769446953) (lf 1024077) (lf 16912613500) (lf 62126769446953)) (node (lf 66524816023605) (lf 130307900334251) (lf 12214362166) (lf 66524816023605)))) (node (node (node (lf 13356032135) (lf 32989308665882) (lf 16980484331) (lf 136351925076026)) (node (lf 3825410071) (lf 127008023060679) (lf 8389566573) (lf 138555109113976)) (node (lf 100067236438150) (lf 16443416787) (lf 3162451) (lf 100067236438150)) (node (lf 92484965266054652776169490) (lf 57731273482311) (lf 100066027552796) (lf 92484965266054652776169490))) (node (node (lf 10537279629) (lf 35738221977629) (lf 7584186416) (lf 14631329882)) (node (lf 6107127827) (lf 1663051) (lf 3285391) (lf 6107127827)) (node (lf 15772016811) (lf 122060220711062) (lf 3178861) (lf 15772016811)) (node (lf 7852236853) (lf 62129454243913) (lf 12482723875) (lf 7852236853))) (node (node (lf 14161191059) (lf 35738222010417) (lf 134706483585203) (lf 128657222615126)) (node (lf 86322065875085) (lf 14027432139) (lf 3309863) (lf 86322065875085)) (node (lf 1548429) (lf 122610245066955) (lf 12214992950) (lf 1548429)) (node (lf 101167352135830) (lf 136355549880520) (lf 1597614) (lf 101167352135830))) (node (node (lf 5838675991) (lf 1859779) (lf 139104933028053) (lf 16643981413)) (node (lf 319523) (lf 63228026183699) (lf 3178813) (lf 319523)) (node (lf 11879702673) (lf 14967070935) (lf 100065759117336) (lf 11879702673)) (node (lf 94298575369917379513745432) (lf 1071986469458690250) (lf 12214640694) (lf 94298575369917379513745432))))) (node (node (node (node (lf 1204359) (lf 136902151184537) (lf 1941613) (lf 136351656640566)) (node (lf 5838921751) (lf 1646787) (lf 2039929) (lf 136354877866086)) (node (lf 827433) (lf 133605092925651) (lf 3227973) (lf 827433)) (node (lf 12953460881) (lf 106994141352965631956762658) (lf 117657945423896) (lf 12953460881))) (node (node (lf 109961364447366) (lf 103366643826858) (lf 16980484301) (lf 119859653066816)) (node (lf 101715094462601) (lf 1646665) (lf 139104597409980) (lf 101715094462601)) (node (lf 3825541159) (lf 5839151175) (lf 3211609) (lf 3825541159)) (node (lf 133602945163411) (lf 56631426072614) (lf 117658213859356) (lf 133602945163411))) (node (node (lf 936836693155217544) (lf 12953559227) (lf 1085498367919587504) (lf 15705071722)) (node (lf 102814874558603) (lf 129207314784459) (lf 3162391) (lf 102814874558603)) (node (lf 129205167055019) (lf 8120885321) (lf 3178869) (lf 129205167055019)) (node (lf 30239992635415) (lf 66528037642281) (lf 827427) (lf 30239992635415))) (node (node (lf 14161240211) (lf 106115490054320) (lf 2007157) (lf 14630559834)) (node (lf 846763051944411276) (lf 606278) (lf 3309867) (lf 846763051944411276)) (node (lf 96768768688294) (lf 122060489179290) (lf 14630912090) (lf 96768768688294)) (node (lf 66524279136309) (lf 59380809351242) (lf 15704899690) (lf 66524279136309)))) (node (node (node (lf 1597587) (lf 136352328261784) (lf 68727060930637) (lf 117660227125306)) (node (lf 100615582834823) (lf 1745101) (lf 66528238960696) (lf 136355146301546)) (node (lf 56628540153895) (lf 120410953375891) (lf 3211591) (lf 56628540153895)) (node (lf 32439284441139) (lf 133056343859394) (lf 128653061865496) (lf 32439284441139))) (node (node (lf 11476885643) (lf 1548349) (lf 16040943847) (lf 131954281152576)) (node (lf 828750302635278472) (lf 14027399367) (lf 1958111) (lf 828750302635278472)) (node (lf 7046832169) (lf 122609976631495) (lf 3318163) (lf 7046832169)) (node (lf 133053122240658) (lf 131407143297191) (lf 128653330300956) (lf 133053122240658))) (node (node (lf 3422740499) (lf 16980091067) (lf 64329148555315) (lf 16241942642)) (node (lf 120409073868939) (lf 981896882577490058) (lf 3195173) (lf 120409073868939)) (node (lf 1450155) (lf 991257) (lf 3252619) (lf 1450155)) (node (lf 30239925518358) (lf 136905372803303) (lf 16241279011) (lf 30239925518358))) (node (node (lf 86321931657363) (lf 581699) (lf 68727597867061) (lf 133055537627226)) (node (lf 88521223381137) (lf 114912656949392) (lf 3244337) (lf 88521223381137)) (node (lf 130853696299174) (lf 1024091) (lf 16107307120) (lf 130853696299174)) (node (lf 66524279136297) (lf 131407546245347) (lf 16912859260) (lf 66524279136297)))) (node (node (node (lf 13355786375) (lf 33539064422427) (lf 132507057873101) (lf 128655343566906)) (node (lf 118209782145159) (lf 6912811079) (lf 136905574121656) (lf 138554572243056)) (node (lf 127005875364007) (lf 8043744303020015894674) (lf 3195211) (lf 127005875364007)) (node (lf 63225878470707) (lf 893029) (lf 138548666662936) (lf 63225878470707))) (node (node (lf 86321394720907) (lf 33539064504349) (lf 62129722695729) (lf 14362001475)) (node (lf 3959660571) (lf 14027399305) (lf 3195139) (lf 3959660571)) (node (lf 163834346430498) (lf 122060220809414) (lf 3211625) (lf 163834346430498)) (node (lf 7852171315) (lf 1071983720075411622) (lf 138548935098396) (lf 7852171315))) (node (node (lf 5570453523) (lf 139101174472861) (lf 63228495937586) (lf 119861129461846)) (node (lf 981886983818403978) (lf 630859) (lf 3326245) (lf 981886983818403978)) (node (lf 1548465) (lf 6107586587) (lf 10470162460) (lf 1548465)) (node (lf 100617327796375) (lf 136355549880550) (lf 12483674170) (lf 100617327796375))) (node (node (lf 1237015) (lf 1630403) (lf 139104933028083) (lf 15704342629)) (node (lf 105563922071704) (lf 63228026216531) (lf 3309875) (lf 105563922071704)) (node (lf 167130062790696) (lf 630813) (lf 85772107743256) (lf 167130062790696)) (node (lf 35737953443865) (lf 130307900137643) (lf 13087719478) (lf 35737953443865)))) (node (node (node (lf 891803995751907463) (lf 32989308600346) (lf 15906726093) (lf 138550948364346)) (node (lf 252215324504653832) (lf 118210990497927) (lf 8389566525) (lf 252215324504653832)) (node (lf 126456052433063) (lf 14295916693) (lf 3277139) (lf 126456052433063)) (node (lf 92487031301390908245950482) (lf 57731273482279) (lf 102265050841116) (lf 92487031301390908245950482))) (node (node (lf 112710479126669) (lf 68723839311925) (lf 7584153648) (lf 1597541)) (node (lf 6107389979) (lf 6107537483) (lf 3293443) (lf 6107389979)) (node (lf 12550758539) (lf 999917328870719638) (lf 3244397) (lf 12550758539)) (node (lf 1499191) (lf 62129454243881) (lf 12885426211) (lf 1499191))) (node (node (lf 10403111059) (lf 35738154893360) (lf 134156727894226) (lf 131955757547606)) (node (lf 6936696433977169445004) (lf 15906480331) (lf 3326247) (lf 6936696433977169445004)) (node (lf 1941693) (lf 122610245001371) (lf 12483428410) (lf 1941693)) (node (lf 101167352037526) (lf 1925227) (lf 14362722390) (lf 101167352037526))) (node (node (lf 47832447000599) (lf 630857) (lf 138555110105330) (lf 16912449637)) (node (lf 352291) (lf 12470404365078690807826) (lf 3277117) (lf 352291)) (node (lf 16174686383) (lf 14967062742) (lf 102264782405656) (lf 16174686383)) (node (lf 94300641405253634983526424) (lf 1071986469458690218) (lf 126456051843126) (lf 94300641405253634983526424))))) (node (node (node (node (lf 1597575) (lf 105565532897432) (lf 68727060930667) (lf 138550679928886)) (node (lf 10256777044238889312274) (lf 1745091) (lf 8121131113) (lf 138553901154406)) (node (lf 827445) (lf 118211795902611) (lf 3293509) (lf 827445)) (node (lf 16174686353) (lf 106994141370980030466244642) (lf 119856968712216) (lf 16174686353))) (node (node (lf 10403029131) (lf 103366643826842) (lf 16175194347) (lf 12885729344)) (node (lf 720660063086346376) (lf 598087) (lf 16980541628) (lf 720660063086346376)) (node (lf 7046766631) (lf 5839052823) (lf 3244381) (lf 7046766631)) (node (lf 133603213598867) (lf 128108608643271) (lf 119857237147676) (lf 133603213598867))) (node (node (lf 936845489248239752) (lf 106115557187741) (lf 1085498367919390896) (lf 16107044931)) (node (lf 120407060603019) (lf 120410282221707) (lf 3211543) (lf 120407060603019)) (node (lf 129204361715851) (lf 8120885273) (lf 3277173) (lf 129204361715851)) (node (lf 30790016974886) (lf 108807456308923179341512744) (lf 15435874339) (lf 30790016974886))) (node (node (lf 14161436819) (lf 106115490054304) (lf 68727597867123) (lf 126458467762266)) (node (lf 846764701413179532) (lf 132505178579089) (lf 3326251) (lf 846764701413179532)) (node (lf 1071953480082866342) (lf 120410617757850) (lf 1179749) (lf 1071953480082866342)) (node (lf 35737953558569) (lf 59380809351210) (lf 16107552880) (lf 35737953558569)))) (node (node (node (lf 106662426919046) (lf 1531963) (lf 13429788191944845590604) (lf 119859250413626)) (node (lf 118207768879239) (lf 116561924391106) (lf 136905641238713) (lf 138554169589866)) (node (lf 1324087979945549858) (lf 133605092909203) (lf 3293511) (lf 1324087979945549858)) (node (lf 63225610018867) (lf 133056612294850) (lf 131951596797976) (lf 63225610018867))) (node (node (lf 13624369291) (lf 35738222026805) (lf 16040943791) (lf 133053792796736)) (node (lf 828750302635262088) (lf 15638012103) (lf 1949918) (lf 828750302635262088)) (node (lf 7046897705) (lf 122609976631447) (lf 3162467) (lf 7046897705)) (node (lf 133053390676114) (lf 1071984270166999238) (lf 131951865233436) (lf 133053390676114))) (node (node (lf 5570224147) (lf 139100906021021) (lf 63779392733266) (lf 16643981379)) (node (lf 837755303000948874) (lf 1053954476615417994) (lf 3227941) (lf 837755303000948874)) (node (lf 1548459) (lf 1549304248285069336) (lf 3187075) (lf 1548459)) (node (lf 101717107957927) (lf 132506789404873) (lf 16643981347) (lf 101717107957927))) (node (node (lf 117108525703317) (lf 614467) (lf 13724918087124272316468) (lf 136354072559706)) (node (lf 106113677893785) (lf 131955422757008) (lf 3309873) (lf 106113677893785)) (node (lf 130853629149350) (lf 745501) (lf 16241524850) (lf 130853629149350)) (node (lf 66524279136281) (lf 131407546245323) (lf 102266795671606) (lf 66524279136281)))) (node (node (node (lf 11208417415) (lf 32439015923739) (lf 16175177963) (lf 131953878499386)) (node (lf 819738705199775878) (lf 6912925767) (lf 16712007864) (lf 136355683172466)) (node (lf 127005338427527) (lf 8929188018558074372242) (lf 3244363) (lf 127005338427527)) (node (lf 63225610002451) (lf 958565) (lf 10469269532) (lf 63225610002451))) (node (node (lf 9731940491) (lf 68723570860085) (lf 7584186472) (lf 14362894422)) (node (lf 6107144219) (lf 15638012041) (lf 3227907) (lf 6107144219)) (node (lf 12550791339) (lf 122060220809366) (lf 3309929) (lf 12550791339)) (node (lf 4094107701) (lf 1908841) (lf 1425443) (lf 4094107701))) (node (node (lf 10403094675) (lf 16980091037) (lf 134706483716307) (lf 14362124374)) (node (lf 981886983751221386) (lf 7315497035) (lf 3162407) (lf 981886983751221386)) (node (lf 1450125) (lf 6107521051) (lf 1179683) (lf 1450125)) (node (lf 828762948696850582) (lf 131957033582792) (lf 12886327360) (lf 828762948696850582))) (node (node (lf 1677910035) (lf 1663171) (lf 136905641320661) (lf 16107044965)) (node (lf 105563922071696) (lf 50033618214931) (lf 3326259) (lf 105563922071696)) (node (lf 167133284016168) (lf 1024029) (lf 10200834072) (lf 167133284016168)) (node (lf 66524816023593) (lf 131407411962059) (lf 117659958689846) (lf 66524816023593)))) (node (node (node (lf 84122371432583) (lf 32438948806682) (lf 139104396091597) (lf 12885450816)) (node (lf 101715094462613) (lf 127008023044231) (lf 8389500989) (lf 101715094462613)) (node (lf 126455515504774) (lf 16443416725) (lf 3293523) (lf 126455515504774)) (node (lf 92487031319405306755432466) (lf 57181517660230) (lf 105563585773596) (lf 92487031319405306755432466))) (node (node (lf 13758603405) (lf 68723839311901) (lf 132507057660081) (lf 15435874371)) (node (lf 10404369013426366930962) (lf 7181279307) (lf 3326211) (lf 10404369013426366930962)) (node (lf 15772115115) (lf 712777) (lf 3309933) (lf 15772115115)) (node (lf 31339772796967) (lf 66527500755017) (lf 1597475) (lf 31339772796967))) (node (node (lf 12013723795) (lf 4362567736) (lf 134156727894194) (lf 133055269191766)) (node (lf 720662262378037388) (lf 13758980237) (lf 3162411) (lf 720662262378037388)) (node (lf 1941645) (lf 122060489244874) (lf 12886081600) (lf 1941645)) (node (lf 100617260679318) (lf 59930565173323) (lf 14631157850) (lf 100617260679318))) (node (node (lf 3691175955) (lf 827465) (lf 136355885498580) (lf 128658296356966)) (node (lf 417827) (lf 12470512451469747699730) (lf 3350935) (lf 417827)) (node (lf 106114751783057) (lf 1859683) (lf 105563317338136) (lf 106114751783057)) (node (lf 106115288719513) (lf 1071986469458493610) (lf 128655075131446) (lf 106115288719513))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10da34ec30b0669 0xe7a34fc395081e 0xe82350c26d04e6 0x162a351c0fb0202) (w 0x1a9e1dc86a5869a 0x1aa6349834d0b1d 0x186c355c0bd01d5 0x1a9434246ad8cde)) (q (w 0x1abe05882268d4b 0x184a358c389075d 0x134a359c667017a 0xa0c08485070a5a) (w 0x1ade0f081da8d6b 0x14f235cc2e1051d 0xa0c20785050a9a 0x14f60a2816e881f))) (q (q (w 0x1aee046811303b9 0x1af6335836f0b5d 0x169a35fc2310b5d 0x76a360c25f0462) (w 0x1d40ed46c38112 0x1b1e047833a8d8b 0x1b2630683410c35 0x1b2e131848b0879)) (q (w 0x13c2366c1a7001d 0x4240ce84cb0a9e 0x1b3e0f581c689e3 0x1282368c23304b9) (w 0xcea236c46d046e 0x5f40b546d3855a 0x1aba36bc13b0dab 0x54c25246af845a)))) (q (q (q (w 0x11d423046d9829e 0x18cc123861c8db7 0x95412786088dbb 0x18dc00746dd8dba) (w 0x30c063800e8dbf 0x1b8e305860f0dc3 0x314372c63b001d 0x1b8e37180c90182)) (q (w 0x3a373c653001d 0x182c00746e98c42 0x99c0aa826a8dd7 0x12a40ac82688ddb) (w 0x4540b346ef84a6 0x35400480d28de3 0x9dc13c835e81a7 0x1bce2fa800e81ab))) (q (q (w 0x9a237ac13902d5 0x198237bc25302f2 0x1be631185f703d6 0x181237dc11503bd) (w 0x133237ec5f70682 0x1bfe08484f90aa2 0x13ca380c20303b5 0x12ee268819f0976)) (q (w 0x1352381c5010505 0x5ba260c1090982 0x11d424944d58286 0x1c1e12482268e0b) (w 0x1c2613a82790679 0x117a385c18104c9 0xe241fe470d88ea 0x1c4608a816c8e1f))))) (q (q (q (q (w 0x1c4e32e83cd0cb1 0x16d238ac11502dd 0x98238bc2330462 0x8c42d54719847e) (w 0x9ec1da471b8c26 0xee41d1471d84ea 0x19ec37f81fc8e3f 0x135625684d48dff)) (q (w 0x3a390c5db001d 0x50c0b547238e12 0x1c9e18383368e4b 0x111c22282b307b1) (w 0x184c05a85aa8e53 0x2240d081da8e57 0x17741a085ea8e5b 0x53c0ae83fe8e5f))) (q (q (w 0x1cce0b8816c8e63 0x5aa014c0290085 0x153c2584735826e 0x42400084cb0e6f) (w 0x1a340f5862a8e73 0x75e0c581d68e77 0x12c625984b10001 0x164a259c46708a5)) (q (w 0x175a39ec1e903d6 0x100a39fc5d303d6 0xbb23a0c02d005e 0x1d0e22284470566) (w 0x128a3a2c1eb04c5 0x8b4253474788ca 0x10143a3474988ca 0x32c1b14747889e)))) (q (q (q (w 0x1d360ac816a8e97 0x53c3a7c15502d5 0x128a3a9c4a90ea3 0x65410d475588fe) (w 0x1d6620284a88eaf 0x140428dc54f0a35 0x1d761db839e8eb7 0x129a3afc54f0a25)) (q (w 0x7bc31847618492 0x1d9618583688ec7 0x167a3b3c4070875 0xb40b547698472) (w 0xf661ec84428ed7 0x12423b6c18b03bd 0xe04315476f8902 0x1d1c1f247718c52))) (q (q (w 0xedc23284908e8f 0x1dd61db84968ee7 0x3a3bbc3d70921 0x1cdc28047798b06) (w 0xe2a39bc2830002 0x1ce23bdc431085e 0x1df60c681938326 0x1dfe01c825101b9)) (q (w 0x8aa3c0c1a303bd 0x91411447838346 0x1e1e11684a88f0b 0xd8a3c4c30b066d) (w 0x129c2f6478b8612 0x12ee25d81088f1b 0x3a387c42d0e1d 0x3aa3c7c093012a)))))) (q (q (q (q (q (w 0x68c231479180f6 0xeae1d5838c8f27 0xb3a15ec2bd0e6d 0x1e561b1835f005e) (w 0x97a3cbc15d0945 0x116c23f4799847e 0xfac10b84548f37 0x1e7e20383e48f3b)) (q (w 0x99a3d0c3cd0891 0x4e400747a381de 0x108c14747a5822e 0x1ea605a80ea8f4f) (w 0x9dc14783030599 0x106620c83fa8f57 0x10da3d6c1a308bd 0x106c24147af8776))) (q (q (w 0x118c08d81cf092e 0xabc18a83b108ba 0x12b41fe82a10516 0x105c1ed47b18712) (w 0x1eca3dac4770f67 0x1ed422f81cf0926 0x10dc2f347b3851e 0xedc08d87b3079e)) (q (w 0x12b42ed83af076a 0x17b23d9c4050712 0x1ee623c87b786da 0xcb414d845d051e) (w 0xb242ef87b30f62 0x176c20183fd0596 0xb260048389095a 0xb2423181490351)))) (q (q (q (w 0xce23d8c0090712 0xd342bc47b380ea 0x12b439882668f77 0xfcc01b803284cf) (w 0x62c0e4403388c6 0x1564133873f0066 0x1eec19c80a10ba6 0x176c3d882a30f66)) (q (w 0xdbc2cc403386fa 0xce41a385dc8143 0x99e2bc8009012e 0x3aa050c06f0141) (w 0x3b41a3c599016e 0xbaa050c0a1015e 0xd40218045087e 0x2840518347051a))) (q (q (w 0x29401940458ab2 0x1ec415182670672 0xce43d980450bb6 0x1ec415185df04ce) (w 0x1dda019c37d0bb6 0x28623b8045882e 0x2842f583670065 0x1ecc07540338f62)) (q (w 0x294050872e814b 0x176c15180330162 0x5243c140338f62 0x175405e80a48293) (w 0xa8c1bd85df0292 0xb22019c0330bb6 0x2c405241418282 0x5042ed82a30066))))) (q (q (q (q (w 0x2961a8837c8067 0x99e05283670bbd 0xcc39781410141 0x8b407285988067) (w 0xc7c2f684a106e2 0x177c22e846508f2 0xb2c015802f07e2 0x8aa015c4050066)) (q (w 0x2c4366846307e6 0x1ecc35580eb0baa 0xac1bd82a30bbe 0xddc2cc40338bb6) (w 0x176c05285df0dc2 0x18c23084790bda 0xac007803304ce 0x54c20141418bb6))) (q (q (w 0x502164c4ad04cf 0x1cba0a0c2c90712 0xfc422e84770066 0x1ed41d740338282) (w 0xb34019837b0542 0xac0a083f108ba 0xae256828d0bb6 0xdbc2f6824f0b31)) (q (w 0xdb43c6803386da 0xbac02385588283 0x5420b815902be 0xa342ed878f0672) (w 0x6a2164c02b0006 0xb243dc84610282 0xac002837b0bbe 0xb2628482828283)))) (q (q (q (w 0x1cba175c0a90af1 0x1cba050c0a10282 0x6c1d8414186f6 0xe2422e87b5075e) (w 0xae256802b0142 0x12ba050c0910af1 0x177c3dc845d07da 0xd1e015835f0056)) (q (w 0xd1c01583ef095d 0x1f40f781c88057 0xcd400c833680fb 0x7bc151833483df) (w 0x6c00c81dc868f 0xfc620e828e87db 0x15e2015c5db0056 0xc6c3bb43f38406))) (q (q (w 0xac2ed841d051e 0x10fe2028436883b 0x179c20e85eb0772 0x109c257441d8bc6) (w 0xfc618483f08a13 0xe7a370c08501d5 0x3a41ac478d8772 0xd141958081057a)) (q (w 0x176414b80450bd6 0xc6c17985e10b6e 0xc142ee83090bbe 0x176c20e8415051e) (w 0x76a022c5e30056 0x10b4257441d80c2 0x129a3d8c0450f1f 0x1ece23a87978f2e))))))) (q (q (q (q (q (q (w 0xa0a1f9c3f30ba5 0x1ecc3db45058a0a 0x1ed41f885de8f6b 0xa821f8c02b0bb6) (w 0x1ed61d783b10036 0x1cba3ddc3db075d 0x1eec01587b1065a 0x1141c4842d07e2)) (q (w 0x1161e684908057 0x772015c4170055 0x11d425143f18402 0x1ef61b685ed0f63) (w 0xb141af47bf8056 0x176c14787bf0bbe 0xdec3de85de8f83 0x125a3dec02b0f82))) (q (q (w 0xdfc1cf47c387ae 0x1f043de80a48f8b 0xb9428982c2814b 0x140614185010a9e) (w 0xf742f085d9067e 0xb4c05285e3052e 0x1ef42ee85db051e 0x144e2838282814b)) (q (w 0xd1a3dec48308b9 0x2943e0c72f0bb6 0x10dc1a4840e8f8f 0x179c1dc85e10bb2) (w 0xdb41ee85e305a6 0x1f262f5837b0bbe 0x14b42988387073d 0xa5c1a282830a0e)))) (q (q (q (w 0x112c2f085b70bb2 0x17ac1dc82d307ba 0x1f242ee85e30bce 0x176c14780a50f8e) (w 0xd161738558814b 0xa3c01587bf07b2 0xe1e05284270bb6 0xa5c1a2875d0885)) (q (w 0xdfc257837b0bba 0xf6621382c507f6 0x177a283c75b0505 0xa3c052838707b2) (w 0x2962f1802b0bb6 0x6262eb81890ab1 0x177c25783f706bd 0x29423b845d0f7e))) (q (q (w 0xf6604281c8870f 0x177414b875d0921 0xe1c3df85df06f6 0x178c23b845d06fe) (w 0xfde3e08387814a 0x282190c06f0641 0x2862eb873f03f2 0x1cfe1b684a30bd9)) (q (w 0x1cfa1c3c3870e5d 0xe1c1bd85df0f72 0x29601580a507ee 0x11121c3c247044d) (w 0xa5c17243f7876e 0x1ee602f800e8eb7 0x176c1668141095d 0x117414684770062))))) (q (q (q (q (w 0xac1c483fb0e1e 0x1eda0a0c0a5085a 0x177c387814f0952 0x176c0a0828f058a) (w 0x10b4015838907f6 0x42c1d040a5814a 0x76c00b81d88283 0xe3613d838c8f7f)) (q (w 0xeaa3e0c05900e5 0x9e418a43ab84ea 0xa8613a82a0862b 0xb3218cc2790631) (w 0x9e418942cd84ee 0xc5e13c83168627 0xb3a151c2750545 0x9dc16842cf84ee))) (q (q (w 0x1d961bd876485a3 0xf1a09ac0fd0269 0xe5c23843c78726 0xa66136829888e3) (w 0xf22161c26f0585 0xe4c1e543c98726 0x11ce1cb84728797 0x67a237c39708dd)) (q (w 0x3fc0ce419f81fe 0x66e07f819a833b 0x1042087c0fb021d 0x9c41804411872a) (w 0xbf613882fc8603 0x4ca17fc27105fd 0x3ec088413381fa 0xe1608083848223)))) (q (q (q (w 0x1c9a1c1c1010705 0x10ac36b47278116 0x13c607f84f08daf 0xaf237fc5cf0dfd) (w 0x12f400042bd84de 0x12fe25f8000897b 0x225ac4b50001 0x12e400044b7896e)) (q (w 0x12e626581088003 0x422265c4cd0211 0x134408444cd899e 0x4262698108899f) (w 0x14ba141c5030505 0x153c28544d18a9e 0x13162a784c489a7 0x137a26bc54f09ad))) (q (q (w 0x154427044df8a9e 0x140e2a8851489c3 0x132a25ac5510969 0x154414144cb8aa2) (w 0x12de2a684b68507 0x1412266c54d0999 0x150c00045058a9a 0x133e2a184ce8003)) (q (w 0x147a285c52d0a1d 0x14b4294450f8a5a 0x12f629684bc8a2b 0x1372289c52d0a25) (w 0x13fc27344dd89fe 0x13de27f84f689cf 0xe1225fc4ff097d 0x9cc1c1438584e6)))))) (q (q (q (q (q (w 0xe161c883848707 0xe2a1c1c3910705 0xc6c3cd44ff84f6 0x14a613d800e8a3f) (w 0x3a296c5bf001d 0x1904007452f8c7a 0x1536326800e8a87 0x3a2a7c649001d)) (q (w 0x194400745518b46 0x1e6e322800e8b47 0xcaa2b0c561001d 0x1d6a3e3c35901d2) (w 0x96c24647c98582 0x97a3e5c4390942 0x19c22f47cd8462 0xf0435a47cf862a))) (q (q (w 0x53c11347d1877e 0x13d23eac22b0fa7 0xc6c23147d7897a 0x10a425747d988be) (w 0x17943cf85e68fb7 0x1f7e23b80448fbb 0x9a2149c2930e6d 0x4640ee47e184a2)) (q (w 0x1f8e25f85208233 0x1ada3f2c4250951 0x92425446b78316 0x1fa606485d48fcf) (w 0x1e0a3f5c2f306c5 0xbaa3e9c1a30fa6 0x175c0f080a103f2 0xbae03a833a8143)))) (q (q (q (w 0x113a362c18b0d89 0x144c29b47ed88ca 0x1fc604082bc8fdf 0xf1e2658535078d) (w 0xcdc0f7805d0e41 0xd7c1b1802f0fe7 0x1ad23fbc3030feb 0x101c21b47f9881a)) (q (w 0x11ec20d84a28ff7 0x1ffe23d87968ffb 0x128a1f9c6e107e5 0xaec1af480188f6) (w 0x201617983369007 0x982403c1d3066d 0x6540e448098466 0x203610084969017))) (q (q (w 0xcf2407c1ff0f45 0x143414c433d8522 0x204e12b84a89023 0xf9240ac36f0b32) (w 0x55422348178822 0x141e28382fe9033 0xb92019c0330951 0x11a4084481b8532)) (q (w 0x113a40ec5b70bc2 0xb041c1881d06a6 0x144c28685311036 0xee41e283c30506) (w 0xdac2ec85e1086e 0x207612f85d68787 0xc7c11682550142 0x17ac39f87550952))))) (q (q (q (q (w 0xa62050c36f0b32 0xb041f282e50702 0xf0c2f384130bca 0x17ac22580a1080a) (w 0x17841b582830a1a 0xd041a4872f0bb2 0x95425440a18bd6 0xf0e1cd84368533)) (q (w 0xb041f2881b05ca 0xd24202802b0bca 0xc14190402b8682 0x1e741ac432188f2) (w 0xa0c40882e48e7f 0x4a424648118692 0x156240fc3c5087a 0xd342cc857901da))) (q (q (w 0x2842f6455986de 0x2862f5855906da 0xc622acc1230211 0x208619d833500c2) (w 0xa6c21483cf075d 0x209614d83ae9047 0x209e22382b30889 0x1ac2414c29f0d8d)) (q (w 0xa6c16085e5085a 0xedc1dc85e31022 0x14341a0802b086e 0x17642f083490506) (w 0x3aa015c40506d6 0xd621aac355009e 0x12fc1aac3550176 0x104c2f286b18582)))) (q (q (q (w 0x17b42db802b0bce 0x17841a482c906da 0xfea015c36b0bb2 0x5c4130482b8712) (w 0x16640158812905b 0x1cbc1b685ed06de 0xae2f580a10bd2 0x28623c830508b9)) (q (w 0xb92417c0910675 0x109c3ca483185aa 0x61c1764833895a 0xc02176c443088a) (w 0x20425f44438fc6 0xa3c18480a48fc7 0x3c413440a58bb6 0x11b62368132906b))) (q (q (w 0x149e282852706f1 0x1144227805505f9 0xd8c16587f2906f 0xfea3f9c37b06be) (w 0x1d5241cc415058a 0x20ee1bd84130fee 0xd9418680c70e41 0xb9241ec37b06be)) (q (w 0xa6c363483f8586 0xb14165828f0e42 0x20f2420c37b0bb6 0x178c40882bb1052) (w 0xdec19185d90bc2 0x1c82414c34d0af2 0xdec3f986c7061a 0x23c41e48438596)))))))) (q (q (q (q (q (q (q (w 0x20fc148833b1086 0xdec41483810bca 0x17642f085050a2e 0x177c1a685790692) (w 0x20dc1bb859906e6 0xdcc23387030a36 0xd2419185d90bc2 0x107c411828e9053)) (q (w 0x176c41d8755071e 0x204428b82c29077 0x20f2421c3490a0a 0x20c42cc82910d8e) (w 0xc34420884306ea 0x17642f083dd0fe6 0x1fdc1a685790646 0x1fce2ef837b0bc6))) (q (q (w 0x87a420c07501d5 0x12fc0cc845507c6 0xa7c39080cd0baa 0xc3405888410676) (w 0xaec1af836505e6 0x17642f082c91022 0xd241bd83230b6e 0x64409948118bc6)) (q (w 0x142c22984e10212 0xbcc24383c50a1a 0x1e5421b881b07d2 0x204416982d905aa) (w 0x20ec2f387f30bca 0x17842ed85e30fee 0xd241bd83230b6e 0x112c2f588290bda)))) (q (q (q (w 0x138601585df0e5e 0x10dc207c2d9081d 0xff2286c3b90a17 0x104c25487f3829e) (w 0x14342f38811884e 0x17ac2ec85e107ba 0x20ee1cc838d0bda 0x210e1cf82910675)) (q (w 0x113c05884871082 0x1e5415d82f306ca 0x1d54202841f07ca 0xdec2f585db0fee) (w 0x21162f283810896 0x211e16c82d507c9 0x10f2422c8450bbd 0xe8442285e70ab2))) (q (q (w 0x146c41b8469090e 0xe0442385130e06 0x17b4270883b0bca 0x17642f0844b1052) (w 0xac39783230b6e 0x1fd2270c5eb0692 0x17a22acc37b0616 0x177c397855909c2)) (q (w 0x130429c402b8056 0x1cbe16280a489c3 0xcd4148880305c9 0x99c41547f586f6) (w 0x20a621688038712 0x20ae1da82af0761 0x8aa41dc2490451 0xdd439b4845835a))))) (q (q (q (q (w 0x212e06282289093 0xc5a034c06d00d1 0x178a426c36500ca 0xa4414b83b7075e) (w 0x211c418843706fe 0x21462068436909f 0x214e145829b1041 0xd92402c0751009)) (q (w 0xb3c1b248558576 0xc5c004806510af 0x68c0ec48598f2a 0x217609683c890b7) (w 0x4d2133c26707f5 0x140242fc4cd09c6 0x1d6c19f829705aa 0x21860cc845285ab))) (q (q (w 0xdcc3f7c7ef0791 0x10dc21d812d0556 0x2196100826490c7 0x1d1a433c01b0235) (w 0xd8c1b282f30576 0xec443383ae8e8f 0x21a60d781de90cf 0xcaa435c1e104c5)) (q (w 0xa3a436c2f90102 0xf7416a486f87a6 0x114c0cb84b090e3 0x25424d85d30e06) (w 0xcec179830d0e42 0x21ce1488295066a 0x20fc192c325089d 0x1c0c268875f0706)))) (q (q (q (w 0x218c206833f0936 0x126e1e88824881b 0xa2c146841705d9 0x209621683cd0ede) (w 0x1784412840d0bcd 0x17b41ee84850bb2 0xdec2ee802b0732 0x10362f485df0f1e)) (q (w 0x20962ec85e110e1 0xaec165887305c9 0x21ce2db85d90bc2 0x127c2cc821d0fd1) (w 0x9aa3f4c0b106ee 0x4c43f44875840a 0x101443983650802 0x1dbc1db843710a2))) (q (q (w 0x14242f385e90bda 0x20942ee802b0fee 0x10342f1838d0bbe 0x1d6c15d82668803) (w 0x1004256837b0bba 0x177c20685e3071a 0xa2c1e9876e8803 0x1fa605a821c881b)) (q (w 0xc92412c84d06bd 0x12441d7846506fe 0xb94147829107a2 0x10b42ed82bb058a) (w 0x12a2192c37b0bba 0xc94398c41b0e62 0x1ff421685e90f1e 0x1fb424843258056)))))) (q (q (q (q (q (w 0xbcc28583b70736 0xb941488295066a 0xf742ec85e10576 0xaac34f87ae8a17) (w 0x145c3af85050a76 0xcec1488831107e 0xd9405880eb00ea 0x178443885dd0a16)) (q (w 0x179c24c83dd0bb2 0x141601585df1022 0x1cc2285c205092d 0xdec2ee875b0576) (w 0xe342ef8505095a 0x177c2f483250bc6 0x98c0c443258802 0x6260f0882702e2))) (q (q (w 0x219c181837b100d 0x1dbc3da84970762 0x100621483cd081a 0x12142ec85e110c5) (w 0x8cc12f45058732 0x1a7e09687ee8a2f 0x176c20085050bcd 0xd8a282c02b0bda)) (q (w 0x1c8418687318186 0x1d7e1bd883d058e 0x10042f384070a09 0xe3c01585ed0bb6) (w 0x1752200c5e50bb6 0x12840ae82250422 0x62c202815307ce 0x1194419845105da)))) (q (q (q (w 0x1dbc248828d0636 0x17b42f285e90bb6 0x14425842ed881a 0x1154169870301d6) (w 0xcec179828f00ea 0x17741bd83350fee 0xe7c1488297052a 0x176c20682ed076e)) (q (w 0xac2db85d90bc2 0x17a420085e30702 0x64422842ed8bca 0x139c260813308d6) (w 0xef416485b70bc2 0xafc3d783e7086e 0x17842f387dd080e 0xbb42f283810bb2))) (q (q (w 0x17a42f684010bc6 0x1ed2176c3250bbe 0x1f6c210837b0312 0x176c21483cd092e) (w 0x2c43c883f28313 0xbcc3ad82bb06ce 0x125c2488465089e 0xfce14b839f076e)) (q (w 0xa442278773073d 0x1d419b833b05e6 0xdec3a380b101d6 0xe0401583f30bba) (w 0xac0c483f38bc6 0x175419387a88313 0x209415d824d05ca 0x128c254852708f6))))) (q (q (q (q (w 0xedc21b84050812 0x177c24c85d90bc2 0x97a200c5dd067e 0x175c42c84250f0e) (w 0x12440f0820508f6 0x17942ed8401092e 0xd0c2bc802b0bbe 0x1f8c3d444018bba)) (q (w 0x149c164824d0baa 0x178420284090952 0x103624c85b70bb2 0x10dc21d884f0d3d) (w 0xcfc20084ad081a 0x12142ec85e10bba 0x6242f3802b0732 0x177c2ed838f05da))) (q (q (w 0x100619285e50bd2 0x9342cc87e90ba9 0x8b422783e104ae 0x101425184a908ca) (w 0x46a206c3b7086e 0xcec1d9801703a6 0x65c15588488767 0x1d7c2e984370b32)) (q (w 0xb9414781df07be 0xa7c14d83ad0662 0x114c0c583b30522 0x12442578465089e) (w 0x1fd4179840d092e 0x1784200837b0fee 0x6242f385b70bb2 0x17942ed838f05da)))) (q (q (q (w 0xac2f485df064a 0xc942f285e907e6 0x75a0c4c5df05da 0xb1420c41d783c2) (w 0xc9612684a885db 0x89411480630359 0xeb615d88248663 0x21b441f84bf0a31)) (q (w 0xe0422743b3852e 0x10061db83ae87e7 0x77a206c7b70311 0xbcc19c44198342) (w 0x1d7e05880ea8a0b 0x16643eec41b1025 0x1f8e0c4840d06de 0x20523f4c14d088d))) (q (q (w 0xf342f38437080a 0x6241db840d0056 0x1cfc17d84be8fdf 0xdac01982c90baa) (w 0x10142db85d90bc2 0xe041cf829507ca 0xb042f487ef0bc6 0x10340c487e30bca)) (q (w 0xaa434f473f876e 0x179c172843b086e 0x17642f084050842 0xdac40a8399090a) (w 0x174c100881c8d3f 0x7842288211032a 0x1754248849708ca 0xf941f584050066))))))) (q (q (q (q (q (q (w 0x17a434f85e30702 0x6243f185e50582 0xce39f802b081a 0x20a20c4c2570fc9) (w 0x118a206c3d10e5e 0x1e407545d58622 0x46604681188d3f 0x1cbe10183430af1)) (q (w 0x29414b87c51071 0xf341e984270bc6 0x20c25f40a5876e 0xb242bc82030ba6) (w 0xa3c19f834305a6 0x117417983090656 0x17642f085db0926 0x1edc2ef802b0b6e))) (q (q (w 0x178a39fc2970066 0x1fec2f2840d05aa 0x17742f685d90bc2 0x1edc2ef802b0ab2) (w 0xb8216ac3b70066 0xfc17282bb068a 0x108c2f683770b32 0xa5c39f8477051e)) (q (w 0xf342f180a50716 0x1edc2ef85590bba 0xb542f383d30066 0x1302052c5db0056) (w 0x20c0cf42d5847a 0x130409181c70396 0x98c12f8233047a 0x15e427b82050bae)))) (q (q (q (w 0x174c19f83430592 0x16dc2ec85e10e5e 0x29424b81e10896 0x17b41b985590bba) (w 0xcc3db802b0bbe 0x29601d80428107 0xac01987b30105 0xce3e7845c8057)) (q (w 0x13aa041c24504c9 0x1dda1a2c1770996 0xa3a1c5c28b08f6 0x6d4239440d8636) (w 0x3720dac44f08aa 0xa3a23dc0ed0076 0x200414744eb8ffe 0x12560f0849489ef))) (q (q (w 0x5cc260455988ca 0xf0408683a08af3 0x166612984a68783 0x11ba2dbc1b109e1) (w 0xcda2e9c5130a92 0x11722ecc30f0126 0x178618285db88ee 0x8aa2f1c0850d55)) (q (w 0x13cc0cd45e5834e 0x1cbe18887308bdb 0x107e146841f0ea9 0x89a398c1f30981) (w 0x94c254473f8d9a 0x1f160ac84a48f6f 0x1f3e00b8061001d 0x1f8e2cd83770c0d))))) (q (q (q (q (w 0xdbc303824f0b35 0x50c11447e586da 0x1fd60fc86048fdf 0x5aa3fbc1450455) (w 0x1ffe10e87fd8262 0x97a400c0b9097d 0x12f2403c1f3047a 0x7c412f48138176)) (q (w 0x8c41304815845e 0x20960648228903b 0x5aa1fac3f502d5 0x112c1d548338306) (w 0x5b40a6816e8757 0x21260c1816c907b 0x100c1fe82dd0599 0x6160c287e0909b))) (q (q (w 0x39a427c1a7044d 0x12a202bc0e300ae 0x219e0aa886382b2 0x21c611480630449) (w 0x56e06f815b01c1 0xda2439c10b02dd 0xf5c3b7487780ba 0x21ee0a9816a90f3)) (q (w 0x118a43ec17d0e51 0xc3419b487f8352 0x220e0b881649103 0x21fa442c30b08c5) (w 0x50c42248878616 0x222e215816a9113 0x772446c2cf06c1 0x46c1da488f822a)))) (q (q (q (w 0x224e14d828e9123 0x1ce244ac195038d 0xcea44bc2730722 0x119c2464899855e) (w 0x227600c83b49137 0x227e0c682370431 0x12823b6c10b0ed9 0xe0433648a1880e)) (q (w 0x22961c084509147 0xfbe1f7835b095d 0x6a420d824d0949 0x11d422f845d00ce) (w 0xff416e8402914f 0x22a6217802a85bb 0x17e4455c36d0c0d 0x199c1b68686915b))) (q (q (w 0x22c645484ae915f 0x22ce30b80b50b5d 0x105e213841707f9 0x22d6114802f0599) (w 0xc241fe815d0806 0x6a409f82dd051e 0x117413c845f00ce 0x11741f780328613)) (q (w 0xcc18588b48067 0xff40ae83090516 0x6a409f82dd0806 0x22a422f845d00ce) (w 0xc2611982188067 0xfbe09984bd09c9 0x22d62b7817f0c5d 0x5ac0b284310241)))))) (q (q (q (q (q (w 0x22e62568794916f 0x5ba45dc4ad0ea1 0x10ac36a48bd8226 0x44c04681de917f) (w 0x117c3ec84829183 0x231621581669187 0x822463c7510451 0x20ac15048c9839e)) (q (w 0x18a414b86228543 0x233612683309197 0x21f2467c1530951 0x2346210887d8856) (w 0x4ec469c41b07f9 0x4dc46348d5885e 0x11f6254847c918f 0x235e1b6836f0b69))) (q (q (w 0x15d246cc77b08bd 0x161a46dc5b3069a 0x167246ec66f069a 0xb0417248df86de) (w 0x238e187833691c3 0x2132472c11303bd 0xddc338484d885e 0x1a2a473c8d70b4e)) (q (w 0xe042fe48e988ce 0x21360a2884c91d7 0x100a29ec42f0a79 0x5c29e48ed828a) (w 0x23c608b816c91df 0x1cd2479c01702d9 0x89247ac159085e 0x4ec20b48f78e9e)))) (q (q (q (w 0x120414587c2882f 0x31c1b247c38926 0xa2417848f98596 0x5640b342ef85de) (w 0x10e2178c4ad02a6 0x92413248fb8772 0xf34214844491fb 0xd8c01780ce91ff)) (q (w 0xba4147490186be 0x208400282a285d3 0xdec1b149038632 0x20ac0e78496920b) (w 0x7a4131490787a2 0x242e1c083a49213 0x24361a083430b25 0x6ba487c34d0b09))) (q (q (w 0x244e22d891180ce 0xacc1eb84411115 0x5f443d84448883 0x243448786609117) (w 0x245e160868e922b 0x1c52391c7230dbd 0x10c425747158862 0xcd415783469233)) (q (w 0x24761a1858c9237 0x99248fc3430b21 0x992490c17904a6 0x17c0d749238ea2) (w 0x592492c1dd03b2 0x10bc25749278262 0x24ae09d816a9253 0x2452496c14702d5))))) (q (q (q (q (w 0x50c3dc492f892e 0x10ea498c2270452 0x9ec1c749338eb2 0x1dee13d877a871f) (w 0x1a723e7c2790f9d 0x109c41c469d86f6 0x243e1a0890e9073 0x225a472c09511c9)) (q (w 0x12b419b48978202 0x24b6217892c926b 0x141a3cac0d50f29 0xe5c2e9450784e2) (w 0xfbe07e83ee8ba7 0x1fe245cc42f1171 0xe4c3e847f9872a 0x216606a88588fa3))) (q (q (w 0xfec1fe80310599 0x22260048888859b 0x59249bc11310d1 0xe041d04939829e) (w 0x24f610582649277 0xe8a49fc42b095d 0x42c0b64941852e 0x251614b86869287)) (q (w 0x118a4a3c2a30675 0x20ac1ed494980ca 0x13e40fd43db8762 0x1d4413441fb8996) (w 0x1a1c1dc869a9297 0x138627083c8929b 0x253e34183b90d2d 0x254633f83b90d19)))) (q (q (q (w 0xd62150c2a10769 0xb041f549538582 0x255e09b88be92ab 0x89a4acc2b70049) (w 0x2440ed495b80ba 0x257e21084a892bb 0x8924b0c2f5089d 0x73c112496382a6)) (q (w 0x91409b896582ca 0x5e4041496782f2 0x1a5423386908107 0x13f626784fc92d3) (w 0x11724b5c3b90919 0xc2c0f7496d8616 0x25c605984be92df 0x25b24b9c0c906c9))) (q (q (w 0x10ac419497588ca 0x25de12582289067 0x8aa4bcc1a30449 0x5c0ed497b80ba) (w 0xb224bec1a310b6 0x4dc0b7497f8af2 0x260e089816c9303 0x12024c2c2b3092d)) (q (w 0x10bc20149878346 0x262e0ac83fc9313 0x76a1b4c2bb06d1 0xc6c0f7498d8126) (w 0xc43b244818902 0x4dc4384031805a 0x263e05a85a68ecb 0xa3a4c8c3810ccd))))))))) (q (q (q (q (q (q (q (q (w 0x2f44c7499385ce 0x26561248224931f 0x16124cbc2490949 0x16724ccc08500f2) (w 0x1ec2fb499b816e 0xfa203dc9990af6 0xd8a4ccc4050576 0x72a4cec37b0616)) (q (w 0x4fc469499f810a 0x76148801c827f 0x862469c15502cd 0x6e408449a1826a) (w 0x3a4d1c397024a 0x86a4d2c08b011e 0x73c0b349a7816a 0x9e414387bc9353))) (q (q (w 0xd2428649ab84f6 0x26be1a48512935b 0x11c44d8c5790a95 0x97c24689b38376) (w 0x10dc20489ae936b 0xdcc0dc85d2935f 0x26de20384a104be 0x15e44dcc3730591)) (q (w 0x1ebc4db823d1377 0x26c423749b7880e 0xb2c20149bd8372 0x27061b98512937f) (w 0xf6a4e1c44b1249 0x79426049c5822a 0x50c47b49c783da 0x272606086de91ef)))) (q (q (q (w 0x272e1dc810f0741 0x27360d2841d08c5 0x16924e7c3490ff1 0x274e12389d186ee) (w 0xd244eac4c11371 0x1be412f49d7900e 0x18d40c9830893b3 0x64e0f185c10cae)) (q (w 0x64a4edc40707cd 0x17dc119825f03ce 0x64e30681310c46 0x145a4eec7d10741) (w 0x26824efc6230df2 0xdfc27183a1037e 0x128420283fd099a 0xedc0f181e70466))) (q (q (w 0x784249849708ca 0x170432b86590a2e 0x12824f0c65b085e 0xe24202803308ca) (w 0x17dc4ef89e10e1e 0x1c3e32d86230466 0x1b444efc17102d5 0x278628b86228da3)) (q (w 0x195c26684e31341 0x79c0f182330b82 0x197c0ca862313c2 0xd12271c70f0bee) (w 0x195c31a8809136e 0x79c0f186590b82 0x188c2fb851703d6 0x5f447f470f8896))))) (q (q (q (q (w 0x11423284a1080a 0x1fec3b984a091ff 0x1dce47f865d080e 0x1dca368c4310da1) (w 0x1c3c36886f90466 0xbf2271c4e30c46 0x2f422a84cf0a3a 0x1b46119821b0172)) (q (w 0x86c36880b9112d 0x65411985c10cae 0x197c4f081e703c6 0x188c2fb819309c6) (w 0x70407541938c1a 0x119445044e38436 0x118c3ec83148da3 0x1c3e09889de862b))) (q (q (w 0x236432e86d10cb5 0x1b4631b842b085e 0x12ba3b9c0ef0fc1 0x5fc2b146d18da2) (w 0x158c07887e091b3 0x2d42d288ff91b2 0x1ffa4dbc1930c1a 0x1b4425689b711b2)) (q (w 0x2752368c60d0326 0x101c3fd87af077a 0x169447f8192936f 0x1b46368860d0472) (w 0x5923b9c1790ee5 0x27560e688ff8216 0x8643b9813100f6 0x65410d80b50b4a)))) (q (q (q (w 0x183446c85f70cbe 0x278e0f081c893c3 0x1dcc03d88d904ca 0x278411682390b4a) (w 0x18342fb865f032a 0x12c2368c1930da2 0x5fc41a48d98172 0x3c44f1826a906b)) (q (w 0x1ec2b185f702fe 0x62c1bb85a50ee6 0x198a0c9c1930da2 0x5ec2b146d184ae) (w 0x198c12b886293c3 0x64c36849e38326 0x64c4af86628da3 0x10c44b5865893cb))) (q (q (w 0x11d4330815302d6 0x129c32e84a908ca 0x11d437c81930cc6 0x27940c98663094e) (w 0x198a368c9e30da2 0x1ffa433c19310ce 0x169411889e3816a 0x1c344ec49e58c46)) (q (w 0x169411889e50ef6 0x1b440c986630c46 0x188a368c8670c1a 0x12e24f2c17104c2) (w 0x218c33144d789ae 0x129a4f2c9e5045a 0x225c22849e784ae 0x86c0f381e30172)))))) (q (q (q (q (q (w 0x197c0ca862304be 0x198c4f384650bee 0x87a44bc60d0326 0x19624f4c0bd0ffa) (w 0x27ae1c084af0862 0x27a432a83f506bd 0xfd64f5865b085e 0xbcc1fa84ad10f5)) (q (w 0x1194254845108a6 0x17dc32f8195094e 0x18340c98663045a 0x1b440c989e5112e) (w 0x197c0ca89a687eb 0x169431182310bee 0xfd630686d107ea 0x279a368c9d90c45))) (q (q (w 0x198c44b86d108ea 0x269c2d246d18326 0x18341fa818b0da2 0x225e0af80e48da3) (w 0x244c43f806300b2 0x6ac25384a908b2 0x1b4411682310b4a 0x64c331860d07ea)) (q (w 0x5743d843f58c46 0x1ec623a84a68da3 0x24f24ecc17104c5 0x64c33182550ee6) (w 0x1ffc306493d87ea 0x8b430680b50856 0x278e11689e293cb 0x634238c4710919)))) (q (q (q (w 0x138c10d8549032a 0x196432d83b9135e 0x19744f18431085e 0x17dc32b863513ca) (w 0x24f42d280b50cc2 0x8b4306819310ce 0x24f60798562831b 0xfd413282690416)) (q (w 0x198a0c6c867031a 0x219e1fa819304a6 0x81432f807b1015 0x219c13287b103c2) (w 0x63430681790bee 0x6361fa81930cc6 0x17720c9c713092d 0xaa41e5418d831a))) (q (q (w 0x12e21e5c3a1074a 0x1fc25843f591b2 0x219e23984508e27 0x6a2453c389114d) (w 0x200407549e380ce 0x183428b866293cb 0x195c31a89d693cf 0x279c33081f70b82)) (q (w 0x1dd421b49d78cc6 0x101c12f81e113d3 0x10ac217865d0cb6 0x18343318233095e) (w 0x11dc3d349ed93ae 0x111c22483d30926 0x11dc24947a78c6e 0x26142b182e7051e))))) (q (q (q (q (w 0x78425686370f4e 0x275c4f6880902e2 0x1e9e4f3860d0cc6 0x26161418525069d) (w 0x5c44f7c4ad1255 0x183433189ed1012 0x196c20389e893db 0x7843d3865d13da)) (q (w 0x1e9e4eb866313ce 0xffe0a6815907fd 0x111c224842310dd 0xba617382e88847) (w 0x1e9c2ee44498846 0x86402885b68f4f 0x8cc41645b7843a 0xb92416c60d0cc6))) (q (q (w 0x146416482c3052a 0x76c0c589a08587 0xb0c27389e500ea 0x64c3ff80bd06e6) (w 0xf74416825f03c2 0x8cc2e086570c6a 0x17744eb860d0cc6 0x14da437c433031a)) (q (w 0xe841e582a91382 0x64c4a183811216 0x97c40481e10252 0x18d4437865b105a) (w 0x183433182330cae 0x1e9c32f89d7090a 0x198a0c9c4330bba 0x1962416c60d1012)))) (q (q (q (w 0x6444d0486f8e22 0xdcc16184e70af2 0x195c31a87ff017a 0x177432f82330b82) (w 0x5c4437817107ba 0x1e9c3068663105a 0x64c32e818d0bba 0xb0c3b3865a8587)) (q (w 0x139e0c9865d0cc6 0x19643ffc38113b5 0x5b40b581150262 0xb0c32d84e702e2) (w 0x6342ee81930cba 0x188c3d3865f0cc6 0x26dc23584a08327 0x197432c865b080e))) (q (q (w 0x18d42158431085e 0x197c11985c10cae 0x198c30681930bba 0x86a0c9c6230f4e) (w 0x1c4446842c38d8a 0x64c32e818d02fa 0x1114247879689cf 0x13da222c17d0842)) (q (w 0x1c1432a838d1072 0x12a412b85a506de 0x104c0be8711104e 0x1b16222818d0c6e) (w 0x19723d3c22d04c1 0x10841fb482782fa 0x24941c0810b0742 0x1c4432c87050cbe))))))) (q (q (q (q (q (q (w 0x1b14413865b031a 0x64c273865d088a 0x11160f089d887ef 0x1962273c9b504c5) (w 0x126432b8635135a 0x59a362c66107ba 0x111436281150276 0x22436f4167831a)) (q (w 0x209e388818c8d8b 0x5cc11784d71395 0x139c131825f0702 0x170432b86590772) (w 0x1834330818d037a 0x20b42228826905b 0x188c0f081670cb6 0x17741fb81930932))) (q (q (w 0x195c31a89ac82cf 0x111632c866107ba 0x209e38881710d95 0x19840c685dd088a) (w 0x1ff42db44458932 0x132c26c89cb0702 0x6f42e0865704b6 0x7cc0fb818d0bba)) (q (w 0x20b44f086cb0c1a 0x19842ee84990cb2 0x98411687c48997 0x27141c7845902e2) (w 0x454219871103b2 0x111432d84cb031a 0xfdc0c9862302ce 0x8b449941678bba)))) (q (q (q (w 0x1116495817104c2 0x11d438686d91351 0x8443ac83e68997 0x15e4116854b10ce) (w 0xe04131825f102a 0x170432b84cb0cbe 0x80c2c284850932 0x18340f0818d13b2)) (q (w 0x132e32d865909fe 0x16de08a89e102d9 0xe82265c18d0996 0x634492810b0eea) (w 0x197c1c087fd8cb2 0x132c2db86590e0a 0xfdc0b384450cb6 0x64c311818d0bba))) (q (q (w 0xfde08583a282cf 0x257a16bc2d70821 0xdbc2d24445845a 0x10bc2ee44cb8caa) (w 0x7cc4d781088b6f 0x196441683b903ee 0x177421584310cba 0x19842e086570c6a)) (q (w 0x20b62db865b0932 0x1ff632f89eb0ff9 0x98c41cc1e10f62 0x7843fe47a78f4e) (w 0x196c256825f0da2 0x16dc416822d0862 0x1b460c981670c46 0xb223fec83904bd))))) (q (q (q (q (w 0x12a42bc84050f5e 0x27ac3fe822f108e 0x170432b86350cbe 0x1b443d886590c1a) (w 0x10ac218865d0f4e 0x20b42db865b095a 0x1774311819302ce 0x64e3a880e682cf)) (q (w 0x67a2dbc03b01cd 0xdb4337419f8fae 0x4dc11446d18d36 0x1f5e0a1884a8f4f) (w 0x1a423fec36d0ac9 0x544072482d82fa 0x212e1bb859a9073 0x16ca437c17b0e69))) (q (q (w 0x167a499c69b06ee 0x2fa4d0c63306ee 0x5aa05fc4b70992 0x5b401544b782f6) (w 0x67a264c1710216 0x17e20cfc0ff00a2 0x13f412049a986da 0x12e227ec1b30483)) (q (w 0x231c01549ad83c6 0x61e0c38448935f 0xaa15bc2b70045 0xb6c023444982f2) (w 0x1cf43fa857a936b 0x1cf43b1857e8feb 0x15b4209856a8e7b 0x258e12689628ec7)))) (q (q (q (w 0x239a4dbc24d12bd 0x1ff42b949c581da 0x272e18f87c08ffb 0x275e2d7823f0d29) (w 0x27662d780b70cd5 0x14ea4f2c37b11cd 0xa8c19c49e78962 0x27ae332852693d3)) (q (w 0xc924f6c3750591 0x13044f649f192c6 0x257e12b895e93e7 0x27d613d8275075d) (w 0x8a24fbc13d12ed 0x272209ec24d027a 0xec07149c9818a 0xc00280d093f3))) (q (q (w 0x27f60a6804293f7 0x17ba4ffc2d51371 0xf406f4a01817a 0x27e612b89f8807b) (w 0x37a361c0630d85 0x20044dc4a0380de 0x27de06289f6940b 0x1bfa503c4c7010d)) (q (w 0x6e42504a098362 0x261e4c384929417 0xe924b1c9630951 0x1d7424b4a0d852e) (w 0x170c31c86b48ebb 0x191c35a4a0f8cca 0x19a2508c5cb0cee 0x1fca509c68f06da)))))) (q (q (q (q (q (w 0x278c22f47f3895a 0x56402149e388ba 0x285e0ae83fc942b 0x10061488401086d) (w 0xd9a09fc4ad027d 0xbcc1b34a198576 0x28761b6861c9437 0x198a50fc3770b55)) (q (w 0x25ac30d49d193a2 0x2a2510c6130c2e 0x3bc1344a23865e 0x1efc044800e944b) (w 0xa5c34047bf83b6 0x28a61a6861a944f 0x28ae2ca834d0d35 0x2372514ca290af9))) (q (q (w 0x2742516c91506f6 0x16ba517c8e706f6 0x28aa518c69506ee 0xd0c3314a3386da) (w 0x3c41354a358b2a 0x28e61a1858a946f 0x28ee241828d0f29 0x28f61af82c70f29)) (q (w 0x28fe30e80bd0ce1 0x612520c4ff1185 0x237c307418581e2 0x290e0ac87e691bf) (w 0x23ea522c0b70c1d 0x15cc2b5856d080e 0x1a244b488a4948f 0x101c4744a498d22)))) (q (q (q (w 0x292e23388a091d3 0x1a0434386830cfe 0x1ea435585a6949b 0x29461c08746949f) (w 0x294e2b983770aa9 0x29562c783430cb9 0x183252bc91d0cb5 0x1692306c57d0686)) (q (w 0x9252cc5750686 0x960218049056a 0x268a021c37b12dd 0x12b44c142b581f6) (w 0x256e02f895a92df 0x5b2388c4310e21 0xe4c2704983895a 0x103e1ca840e89c3))) (q (q (w 0x1df231cc63913d5 0x2924340477d81fe 0xa3442b49a38d26 0xcda18bc363062e) (w 0x117242bc1db1222 0x91c412491184f2 0x27ae0a68268904b 0xf6a524c1a1001d)) (q (w 0x17b252dc1150862 0x5e43f045ed8002 0x297e21783fc94bb 0x16aa530c77b1185) (w 0x1a1c1bb856901e2 0x29961a0866294c7 0x245407780f314a5 0x299e0bc871094a7))))) (q (q (q (q (w 0x15c2534c17904d5 0x6142b64a6b830a 0x24540ff8a6894db 0x762529c02b14a6) (w 0x9d419a41418282 0x29be041802a94d3 0x259e53789670055 0x754033833d0745)) (q (w 0xcf649281af0216 0x18543d482510b59 0xcf40ed80750ff6 0x42c4ee4a6f8772) (w 0xe040c5819103b2 0x268c30b84a10816 0x172c32389690d12 0x8b45268a6f0d22))) (q (q (w 0xe0419e81408817 0x1a543478687129a 0xeec35a41418d32 0x42c1d0833d877a) (w 0x12842358847124a 0x1a1434684070702 0x173c327867b0d26 0x8b40a0840b0d2e)) (q (w 0x1124529896704ca 0x119c1a685908283 0x7fc1dc8a2b091a 0x1a94354814103c2) (w 0x1ad20a0c14103fe 0x8e4250884708d6 0x102c53585b28817 0x193c2e783bd0776)))) (q (q (q (w 0x1fec1c084070cf6 0x1a4c342861b0d1a 0x259c0a086970d36 0xeee07887fc8283) (w 0x1284232896d11ce 0x5c41358265045a 0x102e529840711f6 0xb0e3d480b50585)) (q (w 0xb0c2da80ef1455 0x5e41358265045a 0x3c42b542c38c3a 0x5e413583770b5a) (w 0x13fc01582c30816 0x199a161c14112ce 0x11944b6840b86da 0x1124132822d0942))) (q (q (w 0xb0c343867f080e 0xb0e0a084ff14a6 0xdc425089750ccd 0xddc34a46b58472) (w 0x28c4078856c924b 0xb0e161844904d6 0x16324bac3b90ff5 0xb0c0ff8975069a)) (q (w 0xb0e16181ff1456 0x1ad42d58a630fc1 0x1a1c309867f080e 0x259c27f8a530586) (w 0x28ea161c4490282 0x19aa35ac96d0616 0x1f8634a86b506e2 0xb0c3f08a6d0b5d)))))))) (q (q (q (q (q (q (q (w 0xb0e0a084ff14a6 0x294c1b686b50cdd 0x13fc0a082c30d36 0x5e413241419162) (w 0x1fe421b42c384a2 0x1f86185835e8d6b 0x5043fcc9190055 0x259e49f802a8283)) (q (w 0x54c4b241418282 0x92452188fd0952 0x50247ec1410056 0x24524b6c02b1242) (w 0x19724b6c96d03fe 0x24824eec6930682 0xdbc3374a3b83fe 0x293607885709487))) (q (q (w 0xcdc0c582f308a9 0xe0404881ff12ba 0x186430986150afa 0xe0403a884294a7) (w 0x236c2c8858d0f52 0xa44085871e91b7 0x7fc19d81dd14c7 0x3c42a94a6b8122)) (q (w 0xd341dc8a6b11b6 0x29b651d86a491b7 0x24a41a68a5311b6 0x23f40a0802b12da) (w 0x1d1e058874691b7 0xa4422a876d0749 0xe9619b833b05e6 0x1aac075874711b9)))) (q (q (q (w 0xe041d280750122 0x1a1434b868d0c36 0x25b449488fd11b6 0x5d23a3c1410056) (w 0x144c23284ef103e 0x10f420284090946 0x1a842c68589086e 0x9641a6834914d6)) (q (w 0x13be1dc81411252 0x221419b81d11241 0x29342d9476d8616 0x1db4277866f06de) (w 0x24a427f874714da 0x13be0a0802b12da 0x1bda3a3ca3b0d51 0x504015874709de))) (q (q (w 0x1d1e085893a89df 0x50427788d10055 0x6844c641418ff2 0x1db6148878c89df) (w 0xe923fcc27914d1 0xee444d48d18702 0x1a9451586a90b22 0x68c53048db869a)) (q (w 0x68c0a48a4091fb 0x1aa43fd858c8293 0x236c245834d1456 0x31447348db9162) (w 0xaa0a4c149019a 0x236e46d84af11fa 0xb2440488070af1 0x15dc2c0857f10a2))))) (q (q (q (q (w 0x28ac35486a70b12 0x236c1a683491452 0x47c20c48db8282 0x24439144198112) (w 0x18cc4ba862a92db 0x25fc47d49758c52 0x21442e6864b0d06 0xe5c243846711d2)) (q (w 0x101c3e548e98692 0x196432d83b90f97 0x253c3e5868a91f7 0x7844dd82628f97) (w 0x9cc1c8818b12ba 0x1f2c22784530202 0x23ec048833705e6 0xd241a0880711d2))) (q (q (w 0x1a3c04888d084e7 0x9cc343869914ca 0x1f2e0a0892912ea 0xcdc34482f307e5) (w 0x1a444ee89290122 0xac3e5868112d2 0x26ac00743f391b6 0x12bc47e84190292)) (q (w 0x75a0a4c8db07e6 0x119c229848d0216 0x18cc31783b90e3e 0x24a413941d78c52) (w 0x77c033886884e7 0x1c7c139868683bf 0xcec14882f303ae 0x24419b81df0216)))) (q (q (q (w 0x236c0a0834102ce 0x1a220ebc02b0292 0x1a04348890b1252 0xa440ef810b03ae) (w 0x59c04883370676 0x236c0a0802b0682 0xdb431241d78292 0x21aa1f9c63304e7)) (q (w 0x42c16481dd0af2 0xe7c38f88510722 0x201c1dc86a10d46 0xcec14883490816) (w 0x5041a081670122 0x1a3c47086708817 0xac49483f30816 0xcdc185833b0522))) (q (q (w 0x75c1a081670122 0x102e0a088db0292 0x19aa20cc3df073d 0x102c3e5c69506da) (w 0x59c04883370616 0x236c0a481d70682 0x93411441498282 0x102e09b822a83af)) (q (w 0x21ae0a1824d12f1 0x23462d5836f0ccd 0x89a46dc36f0481 0x24436242279492) (w 0x23a612682268d8b 0x23ee30986ab0ccd 0x143247ec0ed13f1 0xee41ac843707be)))))) (q (q (q (q (q (w 0xcdc0b349758692 0x174032897f8682 0x17436287789377 0x28ee0a181d693f3) (w 0xbcc19d89750ed9 0x1d41a0897f02ce 0x189c30f86ab017a 0x298c434476d8c12)) (q (w 0x2444ce8a418676 0xd041a681670afe 0x1264314876d0c4a 0x1aac46e4a4d8012) (w 0x294e03a80911452 0x139a238c9b108e1 0x21a40ee844b03c2 0x1c7c3c6810b0722))) (q (q (w 0x86a273c3b90d46 0x1b2c0268579045e 0xdac38182c90962 0x184c33388fb017a) (w 0x139c2e3863f0ce6 0x59c529833b0522 0x240a083410692 0x16441c0879c91f7)) (q (w 0xb2c179830b0b1a 0x3ac1b283630576 0x26c603a80911452 0x139e19d829109cd) (w 0xd3400484991362 0x294e0a0834102ce 0xcec148885505c9 0x59c52986a50122)))) (q (q (q (w 0x293424c88fb0682 0x26fa42aca3b0282 0x5224dfc42f028e 0x189242ac02b10aa) (w 0x19a251dc59f06de 0x25d429e87811146 0x1c7c3c6810b0722 0xcdc19d82f30522)) (q (w 0x1a841a088410996 0x31406688d10772 0x2902265c0b10932 0xd044bf81670616) (w 0x1db4075862500ea 0x139a38fc0090c52 0x139e1a081671082 0x1c6c4f6873104bd))) (q (q (w 0x1b2c06381730b56 0x19cc31f85c711f6 0x24058871f09ce 0x126426583490282) (w 0x132e42a802b0292 0x1ba4205c1a10815 0x18fe31b88e889cf 0x97c0f084ef001d)) (q (w 0x18fc3fc8227045a 0x139e0a084e70682 0x25fc19d8a6303bd 0x1de20efc0930bb2) (w 0xd340b381df12da 0x3b406e41df8682 0x8b423d856881bb 0x7841b7825f0b56))))) (q (q (q (q (w 0x19c186898d0cce 0x59c048897f00b6 0x18a42a183410d4a 0x5240a084e703be) (w 0x1c8a0efc4cb0056 0x11ee1a0834d13f2 0x3ac38184c5010d 0xcdc32a865706d6)) (q (w 0x1a841a0834d0692 0x30446881bd0772 0x17402580b10196 0x77c265847b00ca) (w 0x77c4dd847a898b 0x77e0a084cb098a 0x11ee31589530c49 0x19ac1a689b113b9))) (q (q (w 0x131630b80750d56 0x12fc265c33f0591 0xe7a277c08109cf 0x8bc09a87d107c6) (w 0x134148821b043e 0x139425f833b06b2 0x25fc28982c905e6 0xdac31fc34913ba)) (q (w 0x172c33586ab017a 0x4f430b86770c8e 0x1a22352c1410c5a 0x1a441d28381137e) (w 0x1a944ee899d071a 0xe96340813d098a 0x153c00688e90291 0xaf41ac44c583be)))) (q (q (q (w 0xbcc186866b017a 0x1aa44ee86c512fe 0x172c0a083410692 0x185c2a7804b0cee) (w 0xac0a483a5098a 0x33435e414983be 0xe960a481df018a 0x3ac1b580750c7d)) (q (w 0x191c2e581410c5a 0x2c433586170cee 0x7dc0268738898b 0x8c412f821b03e6) (w 0x3ac26280c70b5e 0x50431683a50c2e 0x1a0433b86470b96 0xe960a480b103be))) (q (q (w 0x131606080cb0d79 0x191c2e584ef0cb9 0x19ac1b580eb0cee 0x17403280b1066e) (w 0x77c0a483a50a9e 0x7cc0fb87388c7f 0x30c2d7823104be 0x12c26286170c7e)) (q (w 0x50431683a50a9e 0x77c33b86470b96 0x77e2f581498292 0x52409e89771265) (w 0x168a1d2c1df0286 0x77c0a483a50816 0x10f41b5833c83bf 0x193c2e78261045e))))))) (q (q (q (q (q (q (w 0x1a140a086310cf6 0x19bc0ef861b0d26 0x1fc43ad433d8292 0xac402343a5867e) (w 0x59c19d82a30da6 0xd43568075074a 0x16cc19e81710ae2 0x19ec2e7866f06de)) (q (w 0x52434281df0282 0xcec03a87a8867b 0x1d6c17281670522 0x186c2d983650576) (w 0x102e505825e874b 0x202411984070af2 0x20c429382c90a02 0x2812262c33f052e))) (q (q (w 0x24407585930696 0x19ec32785cf00ea 0x18fc4ce88568c7f 0x18c4119825f03c2) (w 0x1a5a31fc61b0282 0xb2c185868d14a2 0x18fc34d836506c6 0xe9406c84c502ce)) (q (w 0x193c2e7833d06a2 0x1a140a086310cf6 0x5240ef861b0d26 0xe960278506867b) (w 0x19bc19f82bd0eb5 0x12c283c67b0b9e 0x1a14330833d0b46 0x6942ea463f8292)))) (q (q (q (w 0x86c0d885788bab 0x207405a89ed04be 0xd4419f84c50462 0x193c2e786610c7e) (w 0x1a140a086310cf6 0x5240ef861b0d26 0x77e15282bc8363 0x208414882a305ca)) (q (w 0xcdc18683070cde 0x12c0d880930bb2 0x19ec2e7833d0b46 0x290c2d941b18292) (w 0x52406280cd060f 0x20439b433d8362 0x173c337836b0d5a 0x131619f867b0c9e))) (q (q (w 0x86c12f81731411 0x16cc3c88231103a 0x2c433084c5018e 0xbcc1ac44c58c36) (w 0xb043568075066e 0x1314058868d0cde 0x1a4c0a08631067a 0x13160a481b1037a)) (q (w 0x17ac21783ff02d5 0x6c4016802f098a 0x1d435b44c58292 0x1766075825f0436) (w 0x18c430d85b30462 0x1314063863f8282 0x6c40588149067a 0x3040658306867b))))) (q (q (q (q (w 0x6c40a4833d0b46 0x19841b584e6860f 0x12c33d864f0b9e 0x19402e83370cde) (w 0x5240d8833d0b46 0x1314061863e898b 0x52419e85a3060e 0x251a0a4c1b10162)) (q (w 0x11520d8c3190516 0x29a183c0ff0202 0x6c419b40a781ee 0xcf64b381488363) (w 0x1072113c7ef044d 0xac4055441d80ce 0x1b941b686e6898b 0x15441bb86e68c7f))) (q (q (w 0x191e1bb85ac8aa3 0xd92352c0631291 0xe044aa42c7858e 0x12401089928d6f) (w 0x20cc01a80291406 0x1cda010c1830016 0x50c115402985f2 0x1b4e0bc86f48093)) (q (w 0x1b9e0d2830f08c5 0xa8a374c0931101 0x9d43dd46f5855e 0x174446471b850a) (w 0x1fe4449471f8012 0x3443f469d8d3a 0x12ca391c27b04f2 0x104c16647318fd6)))) (q (q (q (w 0x1cf639e85f08edb 0x27a23bcc2e3073d 0x6a23e8c00500be 0xb8c3c647ef861e) (w 0x2076101895c8fe3 0x1e7a3f7c7ef08bd 0xa7436348558582 0x1c3e387821c8d8f)) (q (w 0x1a7a35fc6bf0c59 0x1f5c39f4857816e 0x2206060800e8e7f 0x10c414f81170769) (w 0x1f5c440873e853f 0x1f5e0a1800e8e7f 0x98a2efc9290bbd 0x12b4437488193be))) (q (q (w 0x224e0bc8734911b 0x228e0778a5d0055 0x12b4468c16b0055 0x23ee0ea816e91d3) (w 0x24424a3c1db0c05 0x5a4015491184f6 0x25263a8886482d3 0x259e07586ab1335)) (q (w 0xb224b6c03501bd 0xb6421d49758696 0x264e3ba8438931b 0x125c24983d30819) (w 0x103644c83d687a7 0x1ba244cc077097d 0x5540b246e986f6 0x25de06489769337)))))) (q (q (q (q (q (w 0x1e8239bc0530e6d 0xb5420547a18852 0x2062205c9b90982 0x4bc27048198842) (w 0x127c25486989363 0x12a24ddc22d080a 0x5aa4efc41b02aa 0x21bc2af4935926a)) (q (w 0x25ee0d0897a93d3 0x12b426a81cf11ed 0x32c030836293f3 0x76c0898a489407) (w 0x119c3194a0583ba 0x282e08a83b49413 0xaa520c0cb06f9 0x29460a78a4d917e))) (q (q (w 0xd62529c0b50dc1 0xe043464a5d85ea 0x279e4f3841094c3 0x1d42531c1950c2d) (w 0x10a44fa4a698856 0x1fd439e4a6b879a 0x1fd60ca81cc8e7b 0x1242536c7f90c6d)) (q (w 0xc4a022c0451236 0x27d43da43139206 0x2c00685609207 0x246e17a832a8ac3) (w 0x259e52789670c1d 0xb32527c25f1475 0x129a166c3fb05b6 0xab41d742db849a)))) (q (q (q (w 0x4ec25b43fb8f6a 0x1ed62568906896f 0x285a483c1370055 0xcaa50bc4ad0276) (w 0x203a537c35905c6 0x203e0b3818d04a2 0x198a06dc0db1429 0x7c06d4a1586da)) (q (w 0x203c4e4824b0b6e 0x19542548a1481b7 0x36c407824b0192 0x16de437802a81b7) (w 0x1b406f480f895a 0x63412587a69393 0x36e2ee80ed01b6 0x5aa50ac207092d))) (q (q (w 0x12b40c6813713c2 0x29c603381ac93c3 0x72c0d9804d0975 0x98c0b9825f038e) (w 0x170432b81e10977 0x634311820f0bee 0x514217888094e7 0x170432b84ba94eb)) (q (w 0xedc3fd44bb841e 0x1c1424b866314ef 0x1be4257842f0cb6 0x197c4f08a730976) (w 0x188c0c685dd0bee 0x10bc3a783308977 0x1d3e0c685dd028a 0x1194250825b1325))))) (q (q (q (q (w 0x1d3c32d84070926 0x198c31186f903c2 0xc9225dc4bb0896 0x26141558437080a) (w 0x18d432b818d06ea 0x17dc0f484bb03d6 0x158a192c5a50c46 0x7a42c2832501b6)) (q (w 0x71a192c6230bee 0x98c0b982410366 0x170432b80d904be 0x1c4a25dc499041e) (w 0x12e40e586350b82 0x97c131823b02e6 0x12ec2d285c10cae 0x6342fb8623064a))) (q (q (w 0x72c06d807a8977 0x198c3cc85a50ac6 0x17dc31183250976 0x12ee3b9807a864b) (w 0xddc33181371329 0x72c0c584bb0b4a 0x17742fb818d038e 0x78404144bb864a)) (q (w 0xc940c685dd0976 0x198c49e86f6864b 0x1ec3b985a506ee 0x12ee05885dd01d6) (w 0x1e9a37bc07b0391 0x12ee0c685dd0976 0x12ec12489d30cc5 0x9344e844bb831a)))) (w 0x7a42c2856301b6 0x17dc0c6822d04be 0x3a7c4bb0c46 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220456510832658),(14,747680010643497031),(16,596739995343826685928989139083),(18,6493974573458757091462),(20,284756435391235138336974192674),(21,174),(24,1094495120404078731),(25,1099011915513610422),(30,7563885732483294199953),(33,133605361377415),(34,75264635367608206803747010),(36,842270998598467723),(43,846764701413171340),(52,63475173277808086433841299),(61,117659959230487),(62,544983387359035417),(65,106115422945455),(80,1139544311555875029),(82,792721505884709000),(83,58034195414786414059061384),(95,27203266172774358056132626),(105,119859250954395),(106,14899962051),(109,7896026205001801146454),(110,56825306493165181198278796),(132,1819509228529057826),(135,161631833489447),(136,161635054714919),(140,1040432681274515591),(153,19998916651),(154,19999309867),(158,139100771532939),(159,1139539913509429435),(160,136354341593271),(164,9150666050929243381894),(173,87971467575444),(179,117660630597718),(180,130853696258214),(194,12953297041),(195,9187564047073665368209),(196,16980222109),(198,117660227911766),(201,8781438396992003932300),(205,11289668611578937106450),(206,11289920813158069854226),(207,4206154918270511505435),(216,599232500440088165882096926854),(218,13724936103172116332626),(235,139100771664026),(239,7416041527626789306386),(247,122060220809351),(253,247607352773361936419373989912),(275,58639839069354977142194310),(288,307039355139028688265290203164),(307,130857656139978),(313,119859653353536),(321,1769969634238857282),(329,30226355566147163602042898),(332,139104060186781),(335,1040455773166362759),(336,8781690634858845749382),(337,126457260597382),(346,222109201014823),(347,128102769434758),(350,3689758683544519196690),(353,106115221545117),(355,999919527558070411),(356,1837523628649414722),(358,8781713157805590659281),(359,128656552321162),(360,128657491845258),(362,123617277192009961460531234),(363,1639378441600868427),(365,16980541627),(366,1071985919098724522),(372,1085484072456175761),(373,122060220710935),(374,9335124487216131956941),(375,16107839632),(376,130307094601894),(382,1522266157846519826),(383,1522279351986053138),(384,1522279352254488594),(387,7718191139),(388,562985691509047338),(393,73148498588877949735952584),(394,8966135553199758000274),(395,599233709365912283561411625098),(396,1089990970819895442),(400,9335146994218279608473),(402,963870383399419942),(408,1089974476467519658),(414,1117019166324744326),(418,4132521061064267595810),(419,8486502191235264479426),(426,6107512851),(436,999919527893614667),(449,194620672491619),(450,194621209362531),(451,869297544366366874),(453,1139547611030405333),(454,16242229475),(455,16242262243),(466,34458075595186876176728087),(469,124807925784691),(470,8929224051203585507403),(473,284758249370291901884415885346),(477,1135026965818122397),(480,544992186337779753),(481,508966138433790023),(483,277330306866276256178634031138),(484,13282196222757367775272),(485,108807751488354105707266086),(489,9187564032229721522360),(492,47832514355250),(493,9150666055327894225062),(502,109413756493959),(503,36287776382994),(504,1121502422369616022),(505,138553096405056),(506,30225580726324427030282267),(507,91816201084998),(509,71939646596776410226499778),(511,130857655943345),(512,8781690634852067278919),(517,309517654508147773915825242146),(518,8855486620552499224726),(519,558506284291784770),(520,1639378441600868428),(523,132506923581615),(524,4021872150410328367174),(526,116010826260627),(527,1139547061408899277),(529,75264524673627467636293808),(543,15905726568),(544,1049465171041706154),(545,4206263018406403129362),(546,16980516925),(548,1581233),(566,10994822484412015747115),(567,1675405039932162100),(568,168800160878696225431341351199923669180450),(569,1675407239156768820),(573,8634058116773456642074),(574,1117027414004564156),(576,9298262528114126676103),(586,136905574121529),(589,9187550532427432255689),(600,213859441066002),(601,563016481592983602),(602,216058464321554),(603,130857655722129),(604,1747451634491129890),(605,117660697673814),(606,222655534088210),(607,224854557343762),(608,1842027226665910306),(610,7416487435122425118868),(612,15972311079),(613,1837523629387644994),(614,1787984031137464354),(615,1805998429646946338),(616,3187043),(617,3187015),(618,1004405532986228875),(619,1328616869145673762),(622,3350823),(623,3186987),(624,36271648864101102147403810),(625,270248417060904986),(627,3689740669695362875410),(629,1139547608614240450),(631,3689740669695362875415),(632,34458075451054643992657938),(635,9335174027360312295618),(638,307039355139028687715534389276),(639,15705358563),(640,32040223973968167777648706),(641,3219787),(642,118210788769875),(643,9150566911256314961938),(644,16175161566),(645,136904768495769),(646,307045703918259249557937913922),(647,3318099),(649,1824012829767303234),(650,3318109),(651,68723839295544),(653,3187027),(655,136355885244595),(659,37480390162233999063793692),(660,124804368777350),(662,80273610948643),(663,80273610948709),(670,129205167055014),(673,1035908187906162790),(678,1089951383434608754),(679,1080944184179867760),(680,1134992877803356294),(684,136904767873081),(688,13087408262),(700,123616834470152191827386402),(716,16980541633),(721,1116972981198831736),(731,15973441681),(745,36272091640004267070734388),(746,1094498968963309715),(748,824194469963718682),(749,1121529913046376658),(751,129207516217434),(752,1121529913046393045),(753,50033618018359),(754,1094477525197996179),(758,19949416089176902293798930),(774,117660227665978),(796,8043338911974282559516),(799,1135026962663817350),(803,128653330456682),(846,73450766937270304405881036),(847,3691200537),(848,6980165699),(849,6980165667),(850,133605830647955),(851,1035911485300023401),(852,136355549216880),(853,6107389974),(854,1117012566838542358),(855,102816283074587),(856,1842031077574066210),(857,1035947773545725979),(858,309519165812996244791097622562),(859,517972787932651562),(860,71334445713610160748380300),(861,828762948495417479),(862,131956026343536),(863,8855301932278463569979),(864,8043483027161620111416),(865,828762947153240211),(866,6752197464743073595478),(867,999917328266371207),(868,136353804664890),(869,66528037314608),(870,8965991420966902775942),(871,544971292731129894),(872,138555109884024),(873,130854837149835),(874,132507124490410),(875,16175161519),(876,16980541611),(877,1139547611231568050),(878,851266649557827642),(879,963850593868234838),(880,5838921754),(881,707150362641645626),(882,981864992377716826),(883,1094498968694874259),(884,120410953146515),(885,837749804301860922),(886,12953518240),(887,16980123808),(888,8781690611216795689130),(889,819735405792378934),(890,128108541304966),(891,7896026202246511779890),(892,9150548936445525671993),(893,1040432131183337622),(894,136353804632118),(895,74957828291419568188227608),(896,1121496924475826326),(897,1747451636102004802),(898,139104933011640),(899,1139516821147631770),(900,122060220686486),(901,1085473625686343855),(902,1139547611231699122),(903,8781438342009845063706),(904,127005875372207),(905,1751936542622105623),(906,127005875364010),(907,1134992872366907451),(908,68723839205405),(909,9150666055327894225091),(910,130857387450534),(911,70730351788228314567729299),(912,95667310641286),(913,133603750527158),(914,1071959527463968907),(915,999917329071677587),(916,9150670558927857172656),(917,1035930179346415643),(918,842274297670213779),(919,1094496769939841171),(920,67103463356139274192707634),(921,130853629116465),(922,130854434504879),(923,30226207992195123681443867),(924,3689646080907303731218),(925,9150639008432972570679),(926,1116998272919207993),(927,73449401725068867697614982),(928,1071985919098314891),(929,8892402629995381784720),(930,66524816007216),(931,752164366870970471),(932,16979501117),(933,999919527893885075),(934,130857789939882),(935,117660429238358),(936,15973458095),(937,139104194756783),(938,1139547061408858324),(939,517946946456313882),(940,16980082797),(941,6912925770),(942,1121497469198024774),(943,1269782),(944,139104597057723),(945,1139541007517220970),(946,103366643802259),(947,68727060914224),(948,7084252354570109820987),(949,1071953480082743435),(950,76473450493254742402875596),(951,1135044011537268948),(952,8634112159971199967296),(953,106114617417881),(954,16711614569),(955,1121530463741853896),(956,57181517660235),(957,16040878255),(958,3689646084756601200680),(959,7121163874714264961163),(960,1094477526070509718),(961,1094477526070542490),(962,106115422830746),(963,16980475965),(964,1094496769940316310),(965,1094496769940299930),(966,544997684231815238),(967,15772475614),(968,5838684185),(969,1094498968359362743),(970,1053964373293940940),(971,2072820),(972,68723839270941),(973,1053922586415644778),(974,34760565358550211042435099),(975,563012083009732682),(976,1121528813870252208),(977,869298094524833945),(978,8523269556600267137170),(980,3959660566),(981,7933050323380293140618),(982,1099011914909311159),(983,62129655570505),(984,139104933011644),(985,16980582643),(986,75264155684708844760916147),(987,16980476097),(988,873796744135131270),(989,74962256325246109491986630),(990,9298276039463033012434),(991,7158165463548002771082),(992,116560246309013),(993,9298280542513844240568),(994,139104597016753),(995,409875400350056518),(996,58830785044567),(997,138554573013104),(998,35738087784477),(999,116009685147786),(1000,8486470663288422555795),(1001,133603213631642),(1002,12550815898),(1003,7158178969948368552070),(1004,133605831123122),(1005,16175128798),(1006,16980467869),(1007,1121529914053157077),(1008,1094496769940316362),(1009,138550680191030),(1010,851283146124779574),(1011,139104060186811),(1012,1085498367919390891),(1013,122060488786003),(1014,134697892724818),(1015,73753441132043929946374326),(1016,544997684231815243),(1017,1062978719844131005),(1018,517946396431925270),(1019,1058448728716075162),(1020,14899929283),(1021,68727060914280),(1022,16913219728),(1023,4612203994514123972650),(1024,1842008535437951003),(1025,1094505567107211466),(1026,122060219768855),(1027,68727597441077),(1028,68723839295536),(1029,517946396499173398),(1030,136904768495799),(1031,14966808721),(1032,139104396075234),(1033,1824007881293578267),(1034,35738087759897),(1035,110016824881923523581935690),(1036,1139543212849496253),(1037,1468229559387766856),(1038,1121514516997619865),(1039,66528239034409),(1040,8929224050653896802502),(1041,1085494518957662409),(1042,986394433816969373),(1043,71939609487087436905193537),(1044,133606435250378),(1045,1071983720075436198),(1046,1089968428347703408),(1047,999917328065290393),(1048,630854),(1049,132502896590993),(1050,869298093920854161),(1051,12470521474612927873110),(1052,846770748727181460),(1053,1139516821147566234),(1054,15973343398),(1055,1486246157188956230),(1056,1237018),(1057,8191322725117277823074),(1058,8929066404872709161106),(1059,7181451341),(1060,1085498363825406097),(1061,100066028134454),(1062,8670987648018593210506),(1063,1094478076094660755),(1064,68727060889677),(1065,8929264585249767743689),(1066,563012083009732699),(1067,50031470288921),(1068,73148646162831089302405324),(1069,1094477526137757862),(1070,13282196222757367775281),(1071,3911160132179350323234),(1072,522480784196984851),(1073,16980082865),(1074,1121502422705299632),(1075,112434676557185976996626482),(1076,8929061901822569136274),(1077,9335146978823103701131),(1078,63227757641747),(1079,130854434496657),(1080,103366643761299),(1081,130853629149223),(1082,1121502421899804825),(1083,8191340772507713200275),(1084,76171514204273412018962632),(1085,130857789948079),(1086,1117025214578606255),(1087,8966135548799832473746),(1088,1071952929990647864),(1089,96218677297201),(1090,1094498968963571890),(1091,73450582456316567458594962),(1092,8929066404873044705419),(1093,132507124957359),(1094,122608097288337),(1095,1040432681274695830),(1096,71939609680754869359984774),(1097,130854837248175),(1098,517946396499173414),(1099,1067456476317171860),(1100,1842008533760155671),(1101,563016481593163832),(1102,8781690634855624401031),(1103,562982392705753130),(1104,563013732679901244),(1105,12953297049),(1106,522480785875066930),(1107,9335174031210683621558),(1108,1958123),(1109,138550679658550),(1110,138553096323126),(1111,138553901924454),(1112,1925342),(1113,1080966175620202523),(1114,1089968428347703360),(1115,819751900950118534),(1116,8818530071013972525231),(1117,14966825135),(1118,1071957328373563527),(1119,16174669994),(1120,824256600088977543),(1121,1135043461848514738),(1122,1085464278964977830),(1123,130854434496666),(1124,1116998273120755879),(1125,1035945574924869696),(1126,1139543759182545066),(1127,16980082859),(1128,15973351594),(1129,1071960626908446886),(1130,139103993348271),(1131,16912711771),(1132,1751936542890541083),(1133,307039356245846846786085650466),(1134,136354072821850),(1135,119859250954298),(1136,7181393990),(1137,1094496769671348371),(1138,968374537145409671),(1139,16913219740),(1140,14966718634),(1141,8486321992267675230262),(1142,8781708649256550097071),(1143,1058448728514551943),(1144,1071983716719779975),(1145,1071953480082710663),(1146,130307900006575),(1147,1071959527598186635),(1148,1058467972920877195),(1149,8781474436235591499927),(1150,1139497027723534481),(1151,96768768688167),(1152,8191340772506639499410),(1153,8781695141208057888968),(1154,120410953367706),(1155,1532075),(1156,35737819283481),(1157,517972787932479526),(1158,16644243543),(1159,14362542201),(1160,16376553667),(1161,134704335896755),(1162,16644751512),(1163,1135035757280059467),(1164,15503966383),(1165,517963990765715478),(1166,128653061865559),(1167,133051108442199),(1168,139101174431919),(1169,1071962826535731375),(1170,138554572144669),(1171,96768768655403),(1172,15772401839),(1173,130857655730351),(1174,129204428857483),(1175,127557711626392),(1176,58639839069350577686372486),(1177,138555109376120),(1178,7933045804385623687318),(1179,73146875099735434166681735),(1180,103915661418662),(1181,517972787999858726),(1183,16175055023),(1184,57181517570086),(1185,130853696299047),(1186,1135033558256771143),(1187,8929052891873461289014),(1188,9187550511533825327279),(1189,1071962825998852256),(1190,9298276032309361516649),(1191,9150675058121249792105),(1192,9150639029324163661929),(1193,58829979664410),(1194,58830449500202),(1195,16174768303),(1196,128103306305670),(1197,103366643605651),(1198,968375087236792473),(1199,16980517021),(1200,522480785270988887),(1201,139100838912178),(1202,56826413437437686773571754),(1203,119859250954262),(1204,9298249016208954138736),(1205,544999334170386488),(1206,5903665253400882323595),(1207,1004403334030155911),(1208,1842008533760188443),(1209,999919527357014173),(1210,1837523628649365529),(1211,120409073991837),(1212,1094478076094898346),(1213,842273747041968275),(1214,1094477526137757831),(1215,8191300230214388465785),(1216,130854434496678),(1217,122607359090854),(1218,36271464324604971379605528),(1219,76171514069136283052466355),(1220,1058470170803429546),(1221,1071985919098495146),(1222,7583932464),(1223,119857236893723),(1224,8486484121854260568154),(1226,1139516821147631786),(1227,1139544861982597307),(1228,130305751867434),(1229,103915594268838),(1230,133605361377434),(1231,47832514355238),(1232,138551351279680),(1233,623996742129952889802278699058),(1234,968380582781444234),(1235,32989308665885),(1236,119858982264886),(1237,138555110088899),(1238,117269494144199087408611362),(1239,15973441690),(1240,36271648864101102483046434),(1241,2515308503280555185127076351320098),(1242,7564079397712027549832),(1243,16980517051),(1244,1837537374155374658),(1245,133048558264381),(1246,2434178864865948503431287077740578),(1247,1058470171944280203),(1248,1824026575273263170),(1249,837770698042949747),(1250,1135026963670573201),(1251,15089981642828732096546),(1252,5903665253401217884300),(1253,134702188167317),(1254,1094498966614499475),(1255,309521583996843500562431672354),(1256,138552827674710),(1258,6494042137342731763734),(1259,9298239962829606625341),(1260,1080983767806246939),(1261,563012083009732650),(1262,136355549724784),(1263,16980467889),(1265,1099011914909302966),(1266,138553432137884),(1267,37480832969660160610156562),(1268,1071962276981235776),(1269,106115489947808),(1270,1837523628380930077),(1271,129207582982319),(1272,16980074674),(1273,30225802118778508936495133),(1274,130857454854339),(1275,12550643851),(1276,8228090131721886228619),(1277,119857237680263),(1278,770203506942509192),(1279,309515235623463854381952466978),(1280,837769592356388891),(1281,999919526350086291),(1282,58639802162356030840946826),(1283,14462634693044667080722),(1284,9298023770806375309376),(1285,8781690634857772146863),(1286,56631426211878),(1287,8043185781890101968936),(1288,8854941600325124390952),(1289,138554170359914),(1290,1121523863450468504),(1291,1058470172212830383),(1292,120410617364555),(1293,120410080493651),(1294,138550948094010),(1295,126454307201126),(1296,74962256289192566078259256),(1297,67405547493827958780666004),(1298,869298093987963033),(1299,1080990361923018823),(1300,136351925338170),(1301,138555109343356),(1302,136354408366170),(1303,138553431654486),(1304,138554572505200),(1305,138555109343323),(1306,138552827641980),(1307,869295894964707473),(1308,126454038577239),(1309,119859653607488),(1310,1053964373293940875),(1311,1135026965348057115),(1312,1004420377198420115),(1313,136354072559645),(1314,981886977240703003),(1315,76171182126798504354177072),(1316,7158178974346951868550),(1317,4612231017211802509372),(1318,1974442),(1319,981890282352508984),(1320,1974461),(1321,47832715681821),(1322,131955757875312),(1323,128657222991978),(1324,117658214400028),(1325,9150666051479267631279),(1326,517963990765748250),(1327,1062978719843737770),(1328,9150638968851158327395),(1329,8855274888140710928435),(1330,138552827412601),(1331,127006546518191),(1332,16174784687),(1333,136905372786883),(1334,14899765334),(1335,409875400349663254),(1336,133055068422323),(1338,1058448728513847352),(1339,128101494169707)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576200,get4 s2576200 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576200 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6342ee81370661 0x8ec4f947a78f62 0x1d1412f81730692 0x170432b86610df2) (w 0x12ec31185f70c6a 0x1bda37cc74f0f4e 0x97c0b982410366 0x36c2c281e91212)) (q (w 0x170432b86f90b4a 0x188c0c6820f0bee 0x16962b184990976 0x24240b9834b0815) (w 0x101c2b180db0b0a 0x195c2d2866313a2 0x188c2fb86350b82 0x14f432d40db8976))) (q (q (w 0x1774192810b01b6 0x4b41e340db831a 0x6342158734864b 0x19740be80db0cba) (w 0x6fc1e540db81b6 0x36e06d85dc831b 0x254a0dfc2c107d1 0x17e42ff83c785ea)) (q (w 0x102e36086248797 0x6b225dc78d0c51 0x5ba2b1c30d0616 0x10c40a445a58242) (w 0x24d432e45c1895a 0x119417982f50f8a 0x1a241c0845108aa 0x33401789890cd6)))) (q (q (q (w 0x153c0c58691071a 0x1a04438822512f2 0x44c3248227022a 0x1e622eec24d026e) (w 0x1a5411181db03c2 0x16bc122862d0bba 0x1f0c4d145f78496 0x97c0f081db0316)) (q (w 0x1e0c1c68a5f045a 0x5740a7862d0bee 0x17de2ee8115048a 0x17dc0898649044d) (w 0x19ac1b885ae8c6b 0x18c2a780cd018a 0x177408986350d2a 0x304062854e86e3))) (q (q (w 0x5e438c862c8183 0x4dc2d7896502e2 0x3141b881da818b 0x3042fb85dd0d2a) (w 0x774062c1130c6a 0x18b4441825c86e3 0x974100814084bb 0x234c256822d03c2)) (q (w 0x5e44c1814084bb 0xfc606283f1018a 0x17760b288631345 0xfc4316888304c5) (w 0x3141b8813703c2 0x4dc12e8224818b 0x74e06281d303a2 0x31403a875f0455))))) (q (q (q (q (w 0x3ac1b189d884bb 0x11544d182f3049e 0x1a041c080c500ea 0x10c4348842f0d12) (w 0x68c111818b095a 0x9740ea816f04ba 0x1d7c1144371818a 0x10c421785dc87e3)) (q (w 0x25e40c581d511f6 0xdc60628371044a 0x4543e784ff0f25 0x17760a1814510b6) (w 0x1d721b8c13706e1 0x118a2fbc2970702 0x1a440d1885b0f9e 0x10c43bd86810bee))) (q (q (w 0x18d61b881d3018a 0x25f42ee897b0a9d 0xa822eec1d3018a 0x17dc3408115113a) (w 0xc8c1b881d3018a 0x18d42ee8691071e 0x2542a741d38d12 0x74c32e43718126)) (q (w 0x153a0e9c0c506e2 0x10bc0a2897b117a 0x266a0e9c1d3018a 0x17760e983718286) (w 0x1d42ee814307e1 0x9721f8c1d3018a 0x3140ea81d30286 0x7ac30440c587e2)))) (q (q (q (w 0x102c30741d38c36 0x19ac05e861684bb 0x102e210872887e3 0xcaa2eec195043d) (w 0x11bc25043018602 0x8bc084446f8466 0x1fc3be84bd0436 0x8bc25c463581d6)) (q (w 0x1b0607487130436 0x3ac0e488d91359 0x79c360c77d0d82 0x84412f46f784c6) (w 0x1be60918129038e 0x1b123a7c0790d55 0x110402346c5811a 0xa2c4c3444192b2))) (q (q (w 0x23123aec49707ae 0x10bc476479982fa 0x1f160d087208f4f 0x1f3e0ea84ad107a) (w 0x10c42a185f714d9 0x1f1429e879b095e 0x68c2a681d503a2 0x17de3e781a1001e)) (q (w 0x22f23e2c4310e41 0x12b42fb896f029a 0x1d7c18b47cf8056 0x25403a81a10346) (w 0x754015853d0f9e 0x1fec50941a18bee 0x59411084a9146a 0x10dc21e840502e2)))))) (q (q (q (q (q (w 0x10ac062892f076e 0x754015853d095e 0x17dc04a808d03a2 0x246a0d0c1a10f9e) (w 0x3142f3453d852e 0xac0a18798818b 0x19a22fbc1d50342 0xdc40d047cf914a)) (q (w 0x218c3ae437183aa 0x75438a816506e2 0x17dc0d0814303a2 0xdc618d831883a3) (w 0x124a0e8c1d10055 0xdc012437186e2 0x50c45f40258006 0x4543e145f78056))) (q (q (w 0xac0d184d513f2 0x51452f45f78bee 0x216e12289628ebb 0x12b43db817910f5) (w 0x5e425689228f6f 0x9940ff8a3290f7 0x5e43db84ad0ea2 0x12b44a447b78056)) (q (w 0x7fc516489d82f2 0x7fe44e87b710f6 0x1f7c0c347b78056 0x10c441e44298852) (w 0x236407547df822a 0x2276100892090f7 0x77245ec3a907ad 0x643c048c583a2)))) (q (q (q (w 0x9e43c940198036 0x18ba3c0c00f0a52 0x22963158629114a 0x45e21881171055) (w 0x1f820ecc8c503b1 0x11d422e47e186f6 0x234e21888f0918b 0x1702476c8f50eb9)) (q (w 0x1fe41a345c18856 0x1c7e030871e868f 0x217a1fdc9f507f5 0x19c3e8485f81fa) (w 0xf4e13c83d28fa3 0x10a2192c3930649 0x9c439b442994d6 0xa613880288e6f))) (q (q (w 0x279a010c0ed0041 0x121419e427181fa 0x109e213876c867b 0x8234ec37b0d39) (w 0x3340244021818e 0x2be07b80ae8093 0x27aa3b6c0ed13f9 0x1edc0a048f181de)) (q (w 0x1ca60a987288283 0x252a47ac92b0055 0x263c52248fb82f2 0xabe15788bc9213) (w 0x2276015889d0281 0xac0bc893910c9 0x8044e648658282 0x80416185510282))))) (q (q (q (q (w 0x2194089889d0282 0xac0ff891909fe 0xac0ff89190f86 0x24a40a08201113a) (w 0x29620ffc02b03fe 0x154651a82c386ee 0x5043fd83b71019 0x22742b9856d0ad6)) (q (w 0x1ede3db802b1252 0x58c01b84411019 0x3cc0ff80030da6 0x504100817f04d6) (w 0x4e40b240378f6e 0x1edc0ff817f006e 0x299c01540378056 0x29a43854037806e))) (q (q (w 0xdc0a082010056 0x5061b6860e806f 0xb343f441638c3a 0x17e20ffc2dd082a) (w 0x2372100c58700f2 0x6c4c0426b86da 0x1352166c08f0672 0xac166800f0242)) (q (w 0x28aa166c7d1095a 0x21fc166826b84d6 0xdec18285e1050e 0xa2c3ec87d10142) (w 0xb765198a2c859b 0xce4151801b1079 0xb3416e802b0122 0xc142f0828b095a)))) (q (q (q (w 0x5f41ed42cd8142 0x1784256811502da 0x8a16ec2cd0056 0x232405580a9138a) (w 0xb7443f805f107a 0xa2c256802b053e 0x117418f85e10fb2 0xb34050837b060a)) (q (w 0xdec2f0826a85bb 0xb7616e826b8142 0x35c069802701cd 0x34e07988fa804f) (w 0x9ac015877311cd 0x39e050837b05ba 0x1b74135c1eb04bd 0xdbc2da873f045a))) (q (q (w 0x83c1b6869b0c0e 0x1b3c4f442dd8346 0x13540b5810b02f2 0x17e40a1818b095a) (w 0xa7c36682dd0cde 0xb341bd85e1050e 0x2843ec80e70346 0x27dc47340a18056)) (q (w 0x39e1bd89ab0d9a 0x4dc126874d0951 0x116c14d8338850f 0x1632166c797051e) (w 0x1cfa16ec58711c2 0xdbc2d98415849e 0xb74015834d0cde 0xb3414487bb0522))))))) (q (q (q (q (q (q (w 0x68c04b837b095a 0x28409f89b7034e 0x9d419c40e781ce 0x25c073813f84f2) (w 0x124a073c1a70346 0x224c103833908b6 0x68c04b84ad1122 0x231447342dd834e)) (q (w 0x1b344fb82dd065a 0xdec04b80e7027e 0x29a073c1a70346 0x272c43780a78046) (w 0x142c366833313ee 0x126c01589f5075e 0x8c057413f895a 0x12b44fb886f1396))) (q (q (w 0x123c31f802b0106 0xdec22e88c5027e 0x39c256849b034e 0x21bc3e080a68107) (w 0xcbc366889313ee 0x12b424d808304f2 0x20e073802b0142 0x232451182870f79)) (q (w 0x21bc44987c101ee 0x28425689f709aa 0x26dc3dd40a78056 0x1b3414282751356) (w 0x20c07384ad014e 0x20c14f802a8107 0x12b42db87fc8107 0x20e04189f106f6)))) (q (q (q (w 0x5ac053c17b0ff9 0x3c0018891015f 0x76c386829f0f4a 0xebc197845f091e) (w 0x9e4187832d076a 0xac256837b08c6 0x4fe37d802a81cf 0x283a0edc0bd12a5)) (q (w 0x207c21b81e50812 0x19bc2fc866b091a 0x103c21b41e583b6 0x7960f286430d12) (w 0x123440d89c70a21 0x185430d85ef0582 0x79430785bb0c22 0xedc1cc82a5079e))) (q (q (w 0x288c39e8a4e83cb 0x94c174820901ee 0x1cc254822d1032 0xa3c3dd8189084a) (w 0xebc24c832303ca 0x9e4179832d095a 0x1ce197813f06f6 0x1cc20d87f30951)) (q (w 0xc3c23280e71186 0x20c050846308be 0xed408a802a80e7 0x1cc196830f0352) (w 0xb32073c4ad0106 0x10941ed81d50e36 0xaa07bc4ad0842 0x12a40a781550de2))))) (q (q (q (q (w 0x3de256847501ee 0xed4247833303b9 0x125a09fc4ad0762 0x7540e783390752) (w 0x120a09fc45d027e 0x1cc050813f01ee 0x5a207bc0e708ba 0x1094254814f02aa)) (q (w 0x12b4391882b051e 0x4fe04180f70142 0x46c16684250ea5 0x1c8c05084ad027e) (w 0x3dc43f805f000a 0x4fe039808301ce 0x239c01f875101c9 0x46e08d837b095a))) (q (q (w 0xac0b4c4ad1079 0x126c147811b039f 0x1a9402c813f0f7a 0x3dc391887f000a) (w 0x12b4041807301ce 0x1d3c2c740738142 0x20e300866b0c2e 0x27bc256814d1315)) (q (w 0x69c23140e78056 0xae435c40f7861e 0x3e406b815a8237 0x118a01cc03b0072) (w 0x2ba09fc1d5065e 0x24440078139095a 0xac08986e706f6 0x1bd419c40af839e)))) (q (q (q (w 0x80c40e849708b6 0xac08980af0906 0x73c09f80730142 0x39409c80d6815f) (w 0x5ec06bc75102d6 0xe40c980f90072 0xdec256802b006e 0x284057807113ca)) (q (w 0x44c01540398dce 0x3e64fb800f015f 0x3444fd88f7023d 0x1e4c3e9827901f2) (w 0x1b9c0e780390346 0xe6039837b095a 0x124c0f0826307e5 0x3e61bd833908b6))) (q (q (w 0xa3c07c83d50571 0x56411282ef05c2 0x21bc4ab817102ae 0x1d444498735026e) (w 0xbbc08d40f9895a 0x47e0ab815902f6 0x46c177876d11cd 0x47c0b5815302a2)) (q (w 0x55e256888a827f 0x239a09fc13f1429 0x46c177813f030a 0x47c0b5815302a2) (w 0x46e1bd84ad02ae 0x544023c0470ff9 0xf5c15984ad02d6 0x3e44f184830236)))))) (q (q (q (q (q (w 0xdec00182d1002e 0x48400380130036 0x1cc0738039023a 0xdec3fe411f8142) (w 0x47408f817b027f 0x239a08fc0730072 0x544002807101ae 0x3e408f817d117e)) (q (w 0x4c00d800305a2 0x4740908007002e 0xe4039837b01ce 0x261206bc4ad0142) (w 0xe8c1d082a70722 0x2641db88af0d42 0x47c1e982d301ae 0x120c242811b091e))) (q (q (w 0xb4407c89e310fe 0x1c00b80130036 0x4740908003000a 0x1cc05083230216) (w 0x73c01c837b01ce 0xe648b8670802f 0x12b40aa814f11a1 0x2860a988e880e7)) (q (w 0x1ce03984a902b2 0x1a9c2464017802e 0x19bc3a7859281af 0x288404180d70c0a) (w 0x35e0e985ee8107 0x180431681eb0d25 0x3e60ff842681cf 0x1cd208dc2870055)))) (q (q (q (w 0xb6c1bd84ad014e 0x476015801708b2 0x4741bd89f111cd 0x64e4ab802a823f) (w 0x47c12589070449 0x224c015411d823a 0x94441a87fc823f 0x69e015837b13ca)) (q (w 0x82c14d80a30671 0x11e427f8265051e 0x106c212815908ae 0x1bbc25484a70f62) (w 0x9ec01b81a704a6 0x78c2bc40a3802e 0x38c3b58528834f 0x239c076803b00ae))) (q (q (w 0x29c27f87fd11a6 0x73e0f5851680af 0x12b402b41d38cde 0xdec00b802b00e6) (w 0x15e01584ad0ea2 0x5640aa84a90ff9 0xac02b89ef02f6 0x7a412f405786f6)) (q (w 0x161a0eac23300e7 0x7544d441e586da 0x7560a0827303ca 0x75433889550d1d) (w 0xdfc256816b0262 0x27bc08e80570146 0x5c1bd813f02f6 0x102c041413f8056))))) (q (q (q (q (w 0x12a4251815508ca 0xdec25684ff0836 0x1d3c30240838f66 0x7561a6861b0cde) (w 0x2f431a86f907d5 0x15f42c982c10e8a 0x161c2bd85770b02 0x7542c685890afe)) (q (w 0x1cf41bf80830712 0x15c09f80170f66 0x15e1bd811d0146 0x5a2041c36d0b29) (w 0x13fa051c02b022a 0x15c01580a313de 0xdec01580a7002e 0x4760bd892c814f))) (q (q (w 0x13fc053841b0ea5 0x12b402b802b0146 0x8fc30e4017802e 0x38202bc7170b3a) (w 0x65434c4027804e 0x29e10e821f0466 0x36a070c0850bf9 0x118a09fc167006e)) (q (w 0xd8c3dc805d0a52 0xc2c0f782cb066e 0xfda0b3c0170fc2 0x217c10c41d5876e) (w 0xd04021813e83cb 0x82600f80a483ff 0x18ac2ff87450d19 0xa5c1c0878c847f)))) (q (q (q (w 0x2dc05e859c84a7 0x982139c98f0c1e 0x1892142c2310e1e 0x37a143c58703d2) (w 0x18e0d7806300b2 0x199a06fca010bf1 0x19bc334865504a6 0x186c05a828484a7)) (q (w 0xdc31884ad0b66 0x4fc1bd8a42850b 0x2d414286050dc2 0xa162f585b30c36) (w 0x238a159c33f13d9 0xa9c16442b9802e 0x4bc09283a08597 0x5c1828336859b))) (q (q (w 0x18541c0861285a3 0xb7647585fe85b7 0x36c170c6e10df9 0xbbe0d482290162) (w 0x199433c89610cad 0x24da182c3970722 0x1943e9430f800a 0xc560d18793062a)) (q (w 0xcb608981370f31 0x7cc0fb848b0d69 0xcce046830e865f 0x167c01b89c70b35) (w 0x16a41a489b9065e 0xbf21d4c5a10b2e 0x166c25981c9009e 0x167c26080370366)))))))) (q (q (q (q (q (q (q (w 0x20dc1c188a105aa 0x146c246896b078a 0x26e44e087030a62 0xdcc1d483410692) (w 0x16842cb85a911ae 0xea62d984670932 0x87a1d7c017095d 0x1fbc46243b18262)) (q (w 0xdbc2d643cf88ea 0xc2c00b890087a7 0xf6e2188a0a87ab 0x17221fbc153117d) (w 0x102e07e810112aa 0x1134213c54b08dd 0x227c1f383090af2 0x110611988a1080e))) (q (q (w 0x145a213c579084d 0xf8c172444d83c6 0x115402984bc87c7 0x173c16482a907c6) (w 0x1382154c67b0c9e 0xaa413e88470702 0x186c20384270af2 0x19ec0b985cf0212)) (q (w 0x109c0ca87570ff6 0x19ec2e787670882 0x186c34684070466 0x15c213ec61b089a) (w 0x24ca154c16502f6 0x15c400f84a90eda 0x53c0a98151041a 0x44c04a81dd0552)))) (q (q (q (w 0x17041d7414f806e 0x11b4266414f829e 0x137c1c283e701fa 0x5d427484ed09a2) (w 0x1fec09683930772 0xf9a0bac4070ece 0xfd2106c0fd0202 0x3241c342a9902a)) (q (w 0xebe1b58974870f 0x11c21f1c9290bd1 0xfd633c85cd04b6 0x3ac213c2130391) (w 0x10ac424444180f2 0x8ac0e88148889b 0x98222bc431108a 0x5c445a843b1376))) (q (q (w 0x15bc41987250d22 0x115a22ec5e90286 0x50c3af845d0856 0x1d42f480030012) (w 0x2340d089148287 0x1ee402f81ad012a 0x193407580b10456 0xdb4336405f80ea)) (q (w 0x2360a1854d1406 0x16c405b874b0cd9 0x23434c8931049e 0x153402e806101d6) (w 0x50c03a85e90c9a 0x18bc3c3826080c3 0xaec1f484050fce 0x1d407580b106ca))))) (q (q (q (q (w 0x50c02f81310d16 0x17a403088f302e2 0xe1414a88e0811b 0x12c429883eb0e06) (w 0x2ec1b5881306ae 0x19e432585cd0cda 0x60431740b78d16 0x101c24f869104c2)) (q (w 0xd9434c82bb07d2 0x3ac05880b7011a 0x17a403088f302e2 0x17c098868b00ea) (w 0xb7c4da40618286 0x2dc1b2808d859e 0x15bc07580b10022 0x280c05b41a180ea))) (q (q (w 0x58407581a10a9a 0x17a402f813100c2 0x1fda02fc14300ea 0x23bc2a687b900ba) (w 0x17a4326814300be 0x30c063854c80bf 0x2de119821c80c3 0x8e42d888350add)) (q (w 0x2dc317821d045a 0x7044a340b78bd2 0x50e0f0818b00ea 0x2dc34c84450439) (w 0x686220859082c3 0x87c131814301d5 0x5e40b881438c5e 0x253c21e41c18bd2)))) (q (q (q (w 0x78410281a08473 0x6860e0822d04ca 0x18bc37b81730d81 0x19e432585cd0342) (w 0x1c020d0c1610d22 0x5cc27842659082 0x19e4075814300ee 0xdc31781610d22)) (q (w 0x180c13285910c06 0x8740c581b30342 0xfd411c4143843e 0x1a5c4a7821d0366) (w 0x5840a1821f0d22 0x10fa0a1c62f016e 0x20453741a18556 0x4540a1426585ee))) (q (q (w 0x1b84301816d006e 0x186425681c10bd2 0x12a40d082c88287 0x134116836b097e) (w 0x3ac10f821d0cda 0x1a440a1865f06f6 0x186405b81610d32 0x4dc33c864b0b9a)) (q (w 0x15ba05bc5e90262 0x17a4474814382f6 0x58607480b7816e 0xa5c171838507d5) (w 0x200429985210602 0x23d4474868b0262 0x2e432585cd02c2 0x2f4336837b0cbe)))))) (q (q (q (q (q (w 0x17a425687350c32 0x2de2f48143016e 0x50e47086b10595 0x50a0b0c0b707c5) (w 0xdac33c864b0b9a 0x25d20a1c1610d16 0x10643d741619132 0x3ac0b089850556)) (q (w 0x20c415d83650162 0x192c2e6829105ca 0x50c33680b70cf2 0x211a0d0c683090a) (w 0x70620488310786 0x1734153887b0e05 0x186403a86790c96 0xd92165c0b700be))) (q (q (w 0xb2c17282bb0ebe 0x197c0d0833b00ea 0x12bc21886830382 0x1a2c2f481430cda) (w 0xeb43ad41a1816e 0x1a0c1c581a10646 0x2dc2f484af0862 0x6860a1866d0866)) (q (w 0x1862165c3df0ef1 0xcec03a805f10f6 0x1c0c16582e50522 0x1a0c4a781c1086e) (w 0xd2433c864b0b9a 0x2dc34b83410cbe 0x68434585e91232 0x6e412f405f816e)))) (q (q (q (w 0x6862bc82d51142 0x8b4030883902d5 0x197c45084811172 0x1194146831b063e) (w 0x142c248876f123e 0x50c33685e90c9a 0x18bc1db83770b62 0x192c15589b90342)) (q (w 0x1a643b387fb025a 0x19e405b868b00be 0x5d434b40618b9a 0x4b44dc81a100c2) (w 0x1a643fd87670556 0x192c2e6868b00be 0x17e05b83e30cf2 0x17a421580b7095d))) (q (q (w 0x225a02fc05f0d22 0x6c19e4061863e 0x24419d888f03ba 0x1d14131860303c2) (w 0x197c02f81710bd2 0x2dc1a685910682 0x1a4448c82388287 0x1a5c0a1862f0302)) (q (w 0x17c0b880b70bd2 0x17c0bc85e8816f 0xedc21e882c8287 0x7840b885e9092e) (w 0x2dc0a1862f04c6 0xcf202fc05f02e2 0x5b405bc113022a 0x3ac213825e8287))))) (q (q (q (q (w 0xdc3ef85d682eb 0x6e615d879c8303 0x24320e0c38110a9 0x14422a4239942a) (w 0xb561b587028597 0xbba16fc88500bd 0x4dc3b282250f62 0x1e9a171c249006e)) (q (w 0x2332177c27b04ee 0xac01b82e3026e 0xbde231805e85c7 0x86a10cc77d0431) (w 0x17a11ac2350322 0x1ec402f431b8db6 0xe164f1805e863f 0x16921d6c10b124d))) (q (q (w 0xd8a1e1c0030f06 0x12c416a43df8ac6 0x19ec32788e1052a 0xb041aa86850b9e) (w 0xf7c217866f0d1a 0x1f243374295895a 0xbcc19543df8d1a 0xf7c3c5824d0f7a)) (q (w 0xa543308085052e 0x1e0c302822b0d0a 0x10bc3bd84ad0452 0x6c19d42958786) (w 0x21433080171106 0x9840b889d500ea 0x8ac0c58605045a 0x91431887830452)))) (q (q (q (w 0x8ac14a86cd0452 0x44c4cd401b8ca2 0x8a4002801b035a 0xa5443885a2852b) (w 0xdbc12585b28787 0x70436a869287bf 0xf7e1ef83c287c7 0x198414b88731215)) (q (w 0x19bc1b184ad06f6 0x17c342868d07be 0xa542d180670036 0xa540ae875c852b) (w 0x5761e1801b071a 0xf8c0e0842b0d25 0xa54476868c852b 0xe3409e866f0d36))) (q (q (w 0x57400d868500be 0xf0e50c879e852b 0xf0c34988330ae1 0x1154179813d0d36) (w 0xa544df868d0702 0x17c342818b02ba 0xfaa00dc01b071a 0x8aa0aec2c107de)) (q (w 0x179402f401b8036 0xae615c805e852b 0x18cc3158a4b0c59 0x18b435f82608787) (w 0x25c415943df8c2e 0xf8c27780ea87c7 0x188c313861f0b7a 0xfd600b859f06ea))))))) (q (q (q (q (q (q (w 0x21d220cc4ad1125 0xea42d7442782fe 0x10fe4a886888753 0x110609f831501b5) (w 0x12fc28c8831107d 0x99605d8264888b 0x23a222bc4bb0c59 0x79222ec1710262)) (q (w 0x796094819503c6 0x6ba185c30b00bd 0x118402f41af8896 0xe261c4805e88bf) (w 0x17a230c44b08fd 0x112c1c744638d9a 0x116622c805e871f 0xc620d6c44b0359))) (q (q (w 0x11d402f43198896 0xc46188805e88db 0x17a22dc45b00bd 0x112c0d541a38346) (w 0x11be23b805e8357 0xe320d2c1a500bd 0x112c3b7438d8896 0x11d6225875488e3)) (q (w 0x17a23bc44b1041 0x1f6402f43218642 0x11fe225885288f3 0x107a240c44b10b1) (w 0x1cbc02f441f8896 0x123e443805e8917 0x17a248c44b10d1 0x20a402f40338066)))) (q (q (q (w 0x128e2258878893f 0x11f225dc44b1111 0x112c3e1447d8896 0x1346427805e899b) (w 0x17a276c70d00bd 0x112c4b440438086 0x13c63d6805e89df 0x17a288c97900bd)) (q (w 0x21fc02f45199356 0xc6018805e8a63 0x17a2a6c99d00bd 0x229c02f45638e0a) (w 0xcc622583308adf 0x17a2c0c44b1345 0x112c0d845918baa 0x167e435805e8363))) (q (q (w 0x17a2d0c6a500bd 0x1a7402f45a58fc2 0x16de391805e8b63 0xc5a2e0c78300bd) (w 0x112c18943178896 0x1736462805e8627 0xdc2214c42900bd 0x112c45243718896)) (q (w 0x175e3c0805e8bab 0x21122f0c7d300bd 0x6402f45e58896 0x17a622588cc8033) (w 0x17a2edc5db00bd 0x105402f46038f66 0x59e0b3805e882b 0x29a30cc80300bd))))) (q (q (q (q (w 0x5c02f40a78896 0x7fe0ff805e802f 0x17a031c44b00c5 0xf3c02f40f781ee) (w 0xf561ea805e879f 0xc120a7c14f00bd 0x112c18743058896 0xcce2258332861f)) (q (w 0x17a30fc78900bd 0x112c53842d185a2 0xc5618a805e8897 0x17a1fac3f500bd) (w 0x1afc30b405f8882 0x13443eb82288883 0x18be185836289a3 0xf9a31ac38107cd))) (q (q (w 0x17fa31fc1bf1322 0xbcc0ed41bf837e 0x192e1dc893a8c87 0x181a326ca750055) (w 0x23b2327c5ef0a2e 0x2c43ab46578712 0x19861bd83348cbf 0x19b630d8a530b65)) (q (w 0x151c29c818d10cd 0x78c0f384cf0982 0x133e12f8608831b 0x153229cc111038d) (w 0x187a247c48f0b42 0xbc02186f300ba 0xc2c00b85a506c6 0xcfc4188500805f)))) (q (q (q (w 0x36c1a885f30bf6 0x156a280c3dd005e 0xc9c06d42e785ce 0x1bca280c501005e) (w 0xaf22a3c0c3018e 0x51c1c745a1867e 0x169638e800f0542 0x18c22f9c01f0159)) (q (w 0xf4423846798786 0x1da431946838516 0x254187468b80ae 0x25b234bc1490d23) (w 0x299434d469981da 0x1a861a086308d3b 0x15e34580570c11 0x8a2345c1eb02e9))) (q (q (w 0x1dfa352c24711e2 0xdc001809701de 0x1a9c04f87a28d4f 0x94401b8003012e) (w 0xdc0bc88b6813f 0x27c016802b0006 0xfc0af8742813f 0x1234233869c807f)) (q (w 0xcac029844282bf 0x982029c0eb052e 0x110e450825f137a 0x20220e1c1c304c5) (w 0x1a9e119851703ca 0x9b6137826d05c9 0xd8a137c231134d 0x98a358c2c50f56)))))) (q (q (q (q (q (w 0x10b444846b58e66 0x15c12f83f48d73 0x1b3613688988d7f 0x1b3407580bb097d) (w 0x16f4313857f075e 0x5ec47446d384da 0xba617484468dab 0x1442223c01706f9)) (q (w 0xa44282424b8496 0xa3a36dc39f08aa 0x5cc46d46dd8606 0x1a4c0e786168dcf) (w 0x1bc634a862d0c02 0x1a52379c0170f1d 0xa9c1cf4705863e 0x27fc34a43bf877e))) (q (q (w 0x10f40f385cb0cee 0x78424b83b70ab6 0x1c2e136826304c2 0xaec38588cb05c9) (w 0x277c0bd83ff02fa 0xffe256892b02e2 0x17c4314808500a5 0xa3a386c26d0b7a)) (q (w 0x4c052470f85a6 0x5a4395812101da 0x2c42b488c702f6 0x12b404280eb00a6) (w 0x9b400b802b01b6 0x40450685c68027 0x4dc44040a581f6 0x1d0a090c4ad0c9e)))) (q (q (q (w 0x61c21182f105ce 0xe8c300810b02fa 0x125c23783b70ff6 0xa5c09081e10926) (w 0x17d42fe85ff0c0e 0x36c25680a50026 0xffc38680170056 0x5c06d833f0056)) (q (w 0x225c35f40138c06 0x285c0f0805907fa 0x125c231800f0276 0xa3c17b83d1022e) (w 0xb141ad835d08de 0x186401989bf04ee 0xce256856f0712 0x139a08bc3410ae1))) (q (q (w 0x1ea404085570ace 0x15541ba855d04da 0x109a090c37b027e 0x2d42ec42e781e6) (w 0x117410e42f18462 0xf4611880b504c2 0x12ea211c71305a9 0x109e256884d0e82)) (q (w 0x9b416a82a711c1 0x109c33f871308bb 0x5c0158667071a 0x17f407080db06f6) (w 0x109e13686730b8e 0x179a149c26d0525 0xdb434a44e79232 0x3bc22482688aab))))) (q (q (q (q (w 0x5fc316456f848e 0x32c066854e8c33 0x18b4220825e8e1b 0x1dec25b856c8e2f) (w 0x1c6e2c884ff0056 0xf7c0c881290e71 0x19dc2e5821b0e2e 0xf7e13684410c2e)) (q (w 0x2c402580370e36 0xcda38bc0c30196 0x2c4370865d06f6 0x1c5c300806500ba) (w 0x1802273c4e70e2f 0x3ac1e880850302 0x1c5c273837b0cba 0x32c06186170b5e))) (q (q (w 0x1c5e1b184e78162 0xfac344471b8622 0xdfc1b382bb07f2 0x139c17b82950262) (w 0x34002800908c6 0xa4c17242958622 0x1a541b983670576 0x19dc2e5804b0636)) (q (w 0x1c6c1bd865d09ce 0x1264241431b8622 0xf9414682d304e2 0x2415d82cf07d6) (w 0xc6c1b3826d0096 0x117c1bf84e70d12 0x111218dc31105ee 0xc6c1ee8389144e)))) (q (q (q (w 0xd442e5804b05ee 0x1c6c1bd865d0622 0x14c340431b84da 0x172c0e6810b0542) (w 0x1164136865d010a 0x1c6c1bd84ad06a2 0x69430080050316 0x78424942a18636)) (q (w 0x2140c582a10392 0x197418d81a50c02 0x16ba150c71b06f6 0x39c3d4802b0ee6) (w 0x21403e81c90b1e 0x1a4c1bd865d0c02 0xc6c0c581a50542 0x1f614a86170e36))) (q (q (w 0x18a14ac2030925 0x86a031c03b01da 0xdc30b84411166 0x164076815a8543) (w 0x62c150856d09ce 0x56c0d5807c82b7 0x139c033890482b7 0x73425e82b48357)) (q (w 0xa86136808507b2 0xf7a18dc4e70fa9 0x1d942f343df9166 0xac36a856c8883) (w 0xc6c033822106c6 0x2952033c4e70882 0x56e03381ab02b6 0x20c20d5c3810d11))))))))) (q (q (q (q (q (q (q (q (w 0x136c2658111052e 0x88613684bd097e 0x11060e6831b824a 0x19dc2e5804b0392) (w 0x1f40338617032a 0x522222c65d010a 0x2242f386fb0e02 0x1452a84450c02)) (q (w 0xc3438b444582b6 0x80c4ee4445888a 0x56c004800d0f7e 0x56e222837b14aa) (w 0x65404284411015 0xdec32e815b0c02 0x19dc2e5804b088a 0x1f603e80670c2e))) (q (q (w 0x56e11682330e09 0x205a220c80b0c2d 0x54c3a644458582 0x9b4211445f8952) (w 0x613680008847 0x12fa25ec26d0979 0x9b428644bf84da 0x1436136852689cf)) (q (w 0x1c0a289c26d0a25 0x9b4164452784da 0xa0e13682828593 0x12d2258c26d0961) (w 0x9b42e944b584da 0xece13683b28ba7 0xfba32ec26d1001 0x9b44b843ef84da)))) (q (q (q (w 0x1bee13689c08dab 0x1c4a381c26d1371 0x9b446c470584da 0x103e136840e8e27) (w 0x67a38bc26d13d9 0x9b405f419f84da 0x1c6e1368974817f 0x1ce2138c26d04e1)) (q (w 0x9b4360471d84da 0x1bde13686f68d83 0x132a391c26d1309 0x9b415944cb84da) (w 0xcbe136832e8567 0xaa21d7c26d075d 0x9b44e742a984da 0x17b613685ec8e4b))) (q (q (w 0x27fa0aec26d02b9 0x9b410c472f84da 0xb5613682d48433 0xf8a0b0c26d02c1) (w 0x9b402943e384da 0x1a54126831e80a7 0x1c342a6426d86da 0x1ccc35286bc8e67)) (q (w 0x91c268802a8d4b 0x1a942c788570b5e 0x1ccc33586010c92 0x30435e44d1806e) (w 0x10c060c73309a2 0x304002800301a2 0x34613686a88183 0x304064866b0ade))))) (q (q (q (q (w 0x13462b786bc8183 0x153426880d10cd5 0x5ec45b40c18182 0xc42e0856d0056) (w 0x1f4021870d0a9e 0x1a5420a85e681a3 0x19ac324836d0d7a 0x9b4335441581a2)) (q (w 0x2384344426d81a2 0x6413680e70c9a 0x5c19d8291082a 0x304068866b0c5a) (w 0x3ac357825e802f 0x18b407381c90316 0x180400b80750182 0x242200bc0c504da))) (q (q (w 0xdec30f401981b2 0x27e004809e8183 0x25fa068c42f096d 0x10cc523426d806e) (w 0x18243ab85f0882b 0x270c1db8746896f 0xcfc28644d1892e 0xd441e8856f9062)) (q (w 0x4fc01b86330cfa 0x17064a2820f06f6 0x1cb400785f70091 0x179e01582030d76) (w 0x28c1bd85c10cc5 0x170632985e70c3a 0x18cc0ba81e70d81 0x18742e8867d05ce)))) (q (q (q (w 0x28d43318607010a 0x179e015837b0ae6 0xac256886f0ae5 0x170451a45e78bce) (w 0xdec34e837b0bce 0x3de07b848e8b83 0x12fc2f3c8310995 0xf2428985368bef)) (q (w 0x10f421d812f0812 0xa5c43680be825f 0xa0c26c453d8a7a 0x1c1425c410f821e) (w 0x19dc30b822f09b3 0xe040c646498b96 0x1a243a2880904c6 0x1772326c5cb0cee))) (q (q (w 0x194e0f181e710be 0x19342ee86f90d81 0x19362e586770d02 0x198e1f887570c2d) (w 0x12e42e5870501d5 0xfc42e5867703ce 0x1a9630b8663045e 0xc7c2e587050881)) (q (w 0x19dc2e584b9045a 0x185c31682330d2a 0x11060c18618863f 0x1b9230cc5b7001d) (w 0x4fc384837b017a 0x17740e68075010a 0x42c37581950262 0x10c40078275076a)))))) (q (q (q (q (q (w 0x1ae40a543b58a52 0x9d429481bd076a 0x10b413343b5801e 0xed42fa83db0296) (w 0x3c13b82750a52 0xf6c24f814a876b 0x9d429483b50c32 0xaa0a5c00f04ee)) (q (w 0x14a4007827507b6 0x9d409b8890876b 0x52c00785290f8a 0x16843e3414b876a) (w 0xed614b82f504ca 0x131c1da83af010d 0x87c0cc84b5097e 0x1bac05e86ab0bba))) (q (q (w 0x4c435b8645028a 0x1c84007852f0a5a 0x21e372814b0a86 0x12fc3fc84cb0dbd) (w 0xbbc3cd82c106aa 0x1c841b5852f0a5a 0x1b7a0a5c6e5001e 0x13cc0ce85e30e12)) (q (w 0x1d402681b30002 0x2f4355821f043a 0x14b4098814b0dd6 0x21c223800f0dca) (w 0x52e09b8720810f 0x160c38083410ca1 0x1e442fa80750316 0x4c437080eb043e)))) (q (q (q (w 0xd9a0cec6eb001e 0x9dc13c819d0162 0x52e0a5800f010e 0x52c36f837b01a9) (w 0x1802043c00f010e 0xaac4d8414b94c6 0x6761308263036e 0xd9e1c7849b09d5)) (q (w 0x108a1dac2551449 0xdb42e8867d0692 0xc96192848c87b7 0xeba24fc1d91385) (w 0x2ec25f44c7897e 0x17ec1d786cd01d6 0x155c26344eb8b72 0x5fc51b44f38ace))) (q (q (w 0x3ac36980bb09e6 0xac275807903d2 0x20d20f4c1e10132 0xa1c015856504a2) (w 0x7a604c81e90bf2 0xac2b2817f0e69 0x8042fc8967050e 0x2ec26342518132)) (q (w 0x215c07585a90b2e 0x7a412884eb00f2 0x5fc36941e9895a 0x65c0b686b509e6) (w 0x1e40e581c90216 0x94604c84eb0056 0x5b435a817f0c49 0x72c01585650216))))) (q (q (q (q (w 0x7a412882010bf2 0x2720f4c099095a 0xaa4261812b00d6 0x6440a80b90e26) (w 0x8b408982270c1e 0x18ec131825f0d6a 0xdc31285c30cca 0x199438e40198162)) (q (w 0x640fa81f10b86 0xdc31284ad01d6 0xdec22381e90056 0x169c4fb860e80d7) (w 0x12c05980b9001e 0x3ac31d811300d6 0xdec22381e90056 0x7840fc866f093e))) (q (q (w 0x12b4075802b0032 0x111c0f480370c4a 0x233c338401986f6 0x5c4116837311d2) (w 0x58404d826304be 0x19942e186250032 0xdec22381e9006e 0x3ac05d84b08033)) (q (w 0xdb4433406b8d9a 0x1ac07f81010206 0xebc28985270a92 0x1ae1a5834d06d6) (w 0x5da04ec6ab0bd9 0x26c258826309d2 0x114422782fb013a 0x41408385c5086e)))) (q (q (q (w 0xe5c1c98391072a 0x6436981bd00d6 0xdec22381e9006e 0x6241b340198132) (w 0xdec22384ad0fba 0x26e0ce843c80d7 0x127a03bc0770979 0x80c1bd8447022a)) (q (w 0x160c035409d8056 0x15d2035c09d0032 0xdec2c3806b06de 0x161c041809d0032) (w 0x1ae00c837b013a 0x11141aa84b10a75 0x3e42c682c10702 0x16542c385770b1e))) (q (q (w 0xa940c4828e8107 0xdbc2ba87230716 0xdb42ca80830866 0x16242c1858b06d6) (w 0xe3424284ad0b0e 0xce420e8370813b 0x80c35d84970dea 0x1ac04e802b0122)) (q (w 0x641bd84470646 0x9cc1d882da80d7 0x3b4446816b125a 0x2a405580230082) (w 0xc64007828b063a 0x9e4179841d08aa 0x6ba011c6bb095a 0x1643e0800f13ee))))))) (q (q (q (q (q (q (w 0x9d4151828b098a 0x1aec0c580230672 0xac1bd844712ba 0x98c2af40238122) (w 0x23a4020c17102f6 0x1b640234059806e 0x118402c814d02a2 0xa8c14582ad0562)) (q (w 0x2602023c1e10056 0x12b4023830f0226 0x1dc422a40478056 0x62c47681371102) (w 0xdc25688e5061e 0x111c1c680910056 0x2f4304405986f6 0x3743fe409d8c4a))) (q (q (w 0x3c032805b11ce 0x54409c847d094a 0x9e447488bb02a6 0xdc01584470082) (w 0x11c19c82f300b2 0xdec223802303c2 0x8e051809100d6 0xdac256836d0105)) (q (w 0x1062c5838d0b0e 0x15e423481f312d5 0x162c16480410d96 0xd241b585770b12) (w 0x15d2020c5930b0e 0xdb41b7859512be 0x164c02088270b1e 0x1ac2c380370afe)))) (q (q (q (w 0x64256837b088e 0x1632011c02b0046 0x3ac382845d0fba 0xdbc2ba85770b12) (w 0x11e25882d48083 0x2ec1ab82e5054e 0xdb42ca804100b3 0x15ec2c385890aee)) (q (w 0x42c0f581ca8083 0x5ec1da816d0c4a 0xdcc1ba86710b4e 0x12b42918527069e) (w 0x3b44d285f280b7 0x169c25d87d703c2 0x2cc30785e50392 0x12c4389804b032e))) (q (q (w 0xac074856500b6 0x111c00c80230082 0xdec31d80b10646 0x13240e6405b80b2) (w 0x183a035c1950dee 0xb9c312806b118e 0xd2433780e90aca 0x12b4058805900b6)) (q (w 0x6401180410056 0x19c2020c37b088e 0x8b424e8465094e 0x183c0ca875708a6) (w 0xc8c2b282fd101e 0x3ac03f837b088e 0x265c2af405b8a42 0x17743fe87630aba))))) (q (q (q (q (w 0x114c098844108ca 0x5b40b7843d0386 0xe8c08584c9038a 0xb941a981b50706) (w 0x11741a482a70556 0x152c02d836d05aa 0x1fc25f84b10a66 0xac256804101d6)) (q (w 0x6fa020c37b088e 0x12a40988145080a 0x281a02dc7e50662 0x1d242294083896a) (w 0x20c02682fb0436 0x181c075805b0bde 0x1042fc836d00b2 0x111c00c80230056))) (q (q (w 0x173a00cc32306f6 0x78424484650926 0x4042dc81c708a2 0xdec22380ff01f6) (w 0xf9436b86748083 0x113c21b83531422 0x414083827f0cca 0xe4c1c883950502)) (q (w 0xac0208019072e 0x661bd84470046 0x149a011c0830d55 0x48c1a240418e0a) (w 0x9ac3a286cf045e 0x2a61d485b480b7 0xc2c060808b1201 0x5415b40ab8032)))) (q (q (q (w 0x5600c80ad0676 0xaa056c019066d 0x1bc34c40b39066 0x376032831880df) (w 0xaa07cc019105d 0x1304164410382ca 0xa3c032803c820b 0x22c0368727066e)) (q (w 0xabc248403d8032 0x24407c8203092e 0x2460f0849680cb 0x81437680f30ad5) (w 0x22c04f879a81e7 0x41e00c833703de 0x177425e84e50269 0x44e3d480b500fe))) (q (q (w 0xbcc25986ef0d1d 0x44c2d680ef020e 0x17fc2e48615032a 0x44e079868d006e) (w 0x114c34784650ec1 0x2652095c2f30966 0xe1c509824711e2 0x1a34083812b0316)) (q (w 0x1232095c11301e6 0x216c347413983da 0x16b4089818b06ee 0xbcc22941458256) (w 0x1b644d28465066e 0x644ca8707005a 0x6b44ad8336805b 0xb43b080190a3e)))))) (q (q (q (q (q (w 0x1a3a016c0370492 0x514016814d86ee 0x1914089812b0b5a 0xd24273402d81e6) (w 0x4ae21186aa8227 0x28f4083808b019d 0x19a418580c10c5e 0x19d42e483490256)) (q (w 0x1a3400c80370bfe 0x33e30a802d01e6 0x3342d6883b0299 0x22c3cd8031013e) (w 0x30401680cf011e 0x104075402d805a 0xd24018c36b00b2 0x19a4045c6750b92))) (q (q (w 0x3cc346802d011f 0x196a016c0370bfe 0xdc2ff802d0dc2 0x33e1b984ca813f) (w 0x3ce1bb88a30b59 0x228c2d680b5013d 0x3cc34782e30c2a 0x44046402d805a)) (q (w 0xa4419d80970006 0xd8c15d830d05ca 0x15ac058817f06ca 0xdc2ff807901d6) (w 0x46016858d14ae 0xb4008837b14ad 0x95441a856a8023 0xdb4347836f0b5a)))) (q (q (q (w 0x4601580110cd2 0x119423384a70d1d 0x22541ce8382805b 0x1c5c1b58241106e) (w 0x130428785130a66 0x2014229408d8212 0x1cbc046818f0392 0x1724016848d025a)) (q (w 0x4431583490cea 0x8b41a0865b0032 0x44315823f04be 0x10da016c485037a) (w 0x113c1c0843b10ba 0x14dc48e84a9080a 0x15d428987dd04ae 0x161c17a836f06d6))) (q (q (w 0x161419f8589121e 0x119400c891508da 0x12b44ef88f4811b 0x12a40b880a0813f) (w 0x15d42868257131a 0x20425f40a18b12 0x3cc1f180ea81e7 0x2341a880a10e2e)) (q (w 0x28d419f85770b12 0x12a2046c0190b0a 0x23452a842114a2 0x28d43cb8019146a) (w 0x641be408d8032 0x41e32e87028143 0xdc2bf82330bb2 0xc6a0a2c5770b12))))) (q (q (q (q (w 0x1b8440581cd0172 0x5142bd807b032a 0x642c285770b12 0x5364838976828b) (w 0x51430683770aea 0x161419f808d0142 0x2c44d741458032 0x3cc28d830082a3)) (q (w 0xdcc38185270526 0x15fc11985d90172 0xcfc2bb8589006e 0x2841a8808d0b0a) (w 0x54e2be8019028a 0x54c03d810701d5 0xcfc2bb85890afa 0x1ee00c808d0b0a))) (q (q (w 0x643ea80c90585 0x514050808d0346 0x195c1ff410780f6 0x29543fd802b14ae) (w 0x160c2568553030e 0x51448a808d067e 0x642c2810700f6 0x8e424983b708de)) (q (w 0x5140838585040e 0x12b408f8019122a 0xcb4015407b80f6 0x41e066813c811b) (w 0x4fc256811b1469 0x46e00c807b0686 0x46c24c814d145d 0x641a1813f0142)))) (q (q (q (w 0x544075407b80f6 0x14c333411b895a 0x1ed4147411f8b86 0x1ad408581ca827b) (w 0xbdc09e8032828b 0x9dc162835b0bb6 0xce256838904ce 0x3a039c72f00e5)) (q (w 0x78426a81190e5a 0x4544c1817104c6 0x36c09f86370c46 0x169209ec07b0032) (w 0x1c5408c888f0112 0x6425686b503c2 0xac0c0811500f6 0x1ac46386c8822b))) (q (q (w 0xd0433d85cf0c62 0x1b840588085095a 0x6409e81150dfa 0x214429341198056) (w 0x16e42f786010e26 0x5c4385413d8bf6 0x12b404f80d111ea 0x12f426d414d8dae)) (q (w 0x33c2e041118222 0x189c304809f0cba 0x36c075814d0b7a 0xfec3d0409f8032) (w 0x6425683cd02fa 0xf4447e859a829b 0x2c403d85ef0ab6 0x184438e415181d6)))))))) (q (q (q (q (q (q (w 0x79c07f8195032e 0x5444cf81cd03c6 0x6406d81690216 0x52c3fd861482a3) (w 0x42c09e81cd032a 0x1a0c4818169076e 0x3ac25681510b82 0x6404f838f029a)) (q (w 0x4bc0918220827b 0x65405c880b039a 0x18ac2f886090c5a 0xe6409e85bd0c4e) (w 0x6406d80eb090a 0x231c04f838f029a 0x27e25680eb0162 0x2042fd85b90bed))) (q (q (w 0xcfc04f8327010a 0xac1be801901b6 0x27e08c8019022a 0x79208ac4ad118d) (w 0x44208cc80b04b6 0x65440581cd03da 0x9dc0438402825f 0x2143fa413d801a)) (q (w 0xa5c41883b2829b 0x2941a0868502a3 0x17f4070806a82a7 0x29425686290ce6) (w 0x12b4003813c80d7 0x4f61c6841681c3 0x15a20b2c3f710f9 0x150c17885ab0042)))) (q (q (q (w 0x5a603d86290c26 0x596015809f02c9 0x1b4031803f01c9 0x2436185ab0f7e) (w 0x18a4309816905e2 0x28419984ad0c82 0x2944015817d013e 0x260b2807b0406)) (q (w 0xa5c1d183b702ad 0x270c0858009007f 0x1ec01581650406 0x260c98019027e) (w 0x6406d806b0c25 0xfe4a1803e80c7 0xac0be80db00c6 0x2400c809f095a))) (q (q (w 0x3ac05881148013 0x260c9800880d7 0x28bc0f081071409 0x46c4bb888100ea) (w 0x4fc31b8623026e 0xa2036c019095a 0x19ec14b832b1062 0xa619f83410b9e)) (q (w 0xedc12b8759086d 0x80c24b85ab099a 0x1a04309868507a2 0x179a083c07b0c52) (w 0x19ec193811581e6 0xa61a080290b9e 0x270c1db810b1281 0x41c0148203092e))))) (q (q (q (q (w 0x27c004807b0682 0xac00c837d00da 0x46c07982b28013 0x41e33985c70b56) (w 0x76424b832703a9 0xac014820300d6 0x4dc4bb810700f6 0xac1be806d0012)) (q (w 0x149a004c09f0032 0xe041cf84b10726 0xa5c0a8883110da 0x41e19f806d814a) (w 0x27c03180a106a2 0x18e00c800901b6 0xcfc036842700d5 0x2841a880630056))) (q (q (w 0x27c00c800901b6 0x18e042806a8013 0x19c430385e30c39 0x27e00580e080d7) (w 0xcc2070c77300f5 0x2401b8245026e 0xd0433686fc8237 0x36c03d812105ce)) (q (w 0x6400480e1006e 0xf2a004c0a10236 0x2401540e18dc2 0x46e1e681568013) (w 0x180a09bc4ad0289 0x8cc22141458012 0x46e08d802a82af 0xa120b2c18305d1)))) (q (q (q (w 0x5ae00c813f0682 0x1b020b6c0090851 0xddc07f819f0b52 0x21437084c9039a) (w 0x6409f8009095a 0x212c0f181e704c2 0x51402b85c10d7e 0xac0bd816b0e22)) (q (w 0x28400483f50242 0x45e08b813e82d7 0xff41ae80610905 0x1f7c1c28a1711aa) (w 0x12b41c482670276 0x186050802b0012 0xac256825708bd 0x3c06189c88277))) (q (q (w 0x3b401d802111a6 0x242db816b022e 0xac0be80a10032 0xd0413e402180f6) (w 0x8437e86f10d42 0x4fc051813b0b82 0x5ac03080a10032 0x174c450856a8043)) (q (w 0x4a412d81e31422 0xac3858085026e 0x17040048373090a 0x156c19f855f0142) (w 0xcc00c813f0236 0x2405181450056 0x38a030c0210142 0x55c300411b8ea2)))))) (q (q (q (q (q (w 0x17ec2dc85ef0bfe 0x2c408d41378be2 0x5b409b84ad0dc2 0x4fc03080ed0076) (w 0xac01984850032 0x28c0a285c100f6 0x284010816b0012 0xac06881208043)) (q (w 0xee3ee80338142 0x1a2030c019022d 0xc440d280890186 0x5ec08e8209001e) (w 0xac019806101da 0xec28c80a100f6 0x21428040338012 0x173c02986848077))) (q (q (w 0xd4400480698682 0xec0508019027e 0x8400c813f0012 0x14a019c0a10066) (w 0xd4400485690aae 0x8400c813f0142 0x3c0d287be8113 0x1ec35d8009023a)) (q (w 0x28e03d82030056 0x26fa04fc27b013d 0x694007829508b2 0x28404f80090e02) (w 0x1ec01582030d76 0x30c03a80888187 0x22604f80330146 0xd44009c01300f5)))) (q (q (q (w 0x28404480210066 0xd0434240338012 0x2260108019027e 0x4fc2568183007d) (w 0xbc42b7403f8032 0x19ec318868d02ae 0xd44364834113ba 0xfc09f8297014a)) (q (w 0x18400480190112 0xac01080330142 0x1a404286fc807f 0x4fc1a8800900c3) (w 0xfc01080190142 0x55c2b185c0807f 0x184c33f81690d02 0x164424286730c52))) (q (q (w 0x24010803309fe 0xfc10186bb0142 0xe8a019c07b0056 0x1d40ee810b0eea) (w 0x294019829700a6 0x80c00c813f06a2 0x84050800900f6 0x240094033807e)) (q (w 0x84050803306a2 0x11b41c24013807e 0xce00485d68043 0x23040198a410bc1) (w 0x2400c81a30092 0x26050807b0056 0xaa019c4d70a71 0x6400480db00c6))))) (q (q (q (q (w 0x203c00980090ab6 0x3cc26540098026 0x12b406981208027 0x24050807b0056) (w 0x24451807a8033 0x106401540198032 0x1762004c0090032 0xdbc2fc401981d2)) (q (w 0x243ed403f8b36 0x1a61a4804080c7 0xdac308861b0bde 0x226382845c80f7) (w 0x27e33d86050d1a 0x242ff8643066d 0xe4422286748143 0x65402d40a38a76))) (q (q (w 0xdb41ed86068187 0x24a2068c0eb0da2 0xd5425840d38012 0x17fc29382c1022f) (w 0x1c14051411b8bf6 0x27c1a4811b0256 0x28e075840b06d6 0xac08ec009127d)) (q (w 0x4de1b68a3e8243 0x4ee04286f3027d 0x1e3a0a2c0090a11 0x1f7c01541698012) (w 0x296c069838e82d7 0x5f6031816d8056 0x7241b6818f0dcd 0x185c3a2807b04be)))) (q (q (q (w 0x16ec30d85ef01ae 0x5cc26c41878c22 0x86c37b86ab045e 0x173c3028693032a) (w 0x4aa0c4c0bd0cf6 0xc74013412b8692 0xcdc23f803d0632 0x4aa013c00901da)) (q (w 0x62430085cb0cee 0x218415e403d80c6 0x103c21b8393090e 0xbcc47082e5060e) (w 0x4fc19d83370522 0x1aac1a0834900ea 0x18c0c48499007a 0x61c05e80d10012))) (w 0x1ec06302fa 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,26910933010),(4,223),(8,15705055338),(9,450407796593410071),(10,70427861921254147169108112),(11,1080982120619196528),(12,824194469963718679),(13,74961887160650264221007992),(14,747680010643497031),(16,9335174021861546049650),(17,27506235501955558878150674),(18,792721505549164683),(19,314457132859030721544423052536921722069107),(20,136347160207447),(21,174),(22,8633621225280014581815),(23,986406528108871734),(24,450409995348402210),(25,252569993225991004634422247458),(27,1581239),(28,1135035763588563019),(29,8670956103025092648983),(30,614088082995276570712924184641),(31,119858982518838),(32,3689691127899700346903),(33,120410952753266),(34,75264635367608206803747010),(35,450409995348230162),(36,986391134678147211),(41,4206321569051258929174),(43,1135012671697158205),(44,54981688573979),(45,299615343119652817299453657122),(47,1017933376915390550),(48,74961887282251298692087895),(49,1974503),(50,616566683046233976491627135091),(51,1080984319642722416),(52,4464562467585581662231),(53,9298140900135176994903),(54,8486020244494430691400),(55,7859020125214430339211),(57,309515235623459345283357622297),(59,222653386530839),(61,74960263824607592638070807),(62,131956093378672),(65,3173083193751229358098),(67,94018043199622),(68,3948053641768051425303),(69,1053908840372461623),(70,132503702003847),(71,1053962167693164599),(72,16712007737),(77,4427727540527640739874),(78,981890284365807643),(79,74962034712054613888221207),(80,70730093367145103488409654),(81,614088988361169422919515201562),(82,15435751459),(83,76166569679625006266794010),(84,9298276037809067155484),(85,8080642280469719883890),(86,14430126230),(87,12282290311),(89,16174629009),(91,999899734335611001),(95,3320675160739683721234),(96,120410952876146),(97,299616250256897015326125252642),(98,131953946189936),(103,224308761493591),(105,1925295),(106,14899962051),(107,9150449853955188408377),(109,14362787926),(110,981901281160552563),(111,981886985562406939),(112,8634058111278113284122),(115,9150666030035837517881),(121,224855966629911),(123,8338914727844826472562),(124,118210789040281),(129,11812552870),(130,3689691127899499069474),(131,1035891143126761559),(132,1819509228529057826),(135,3689691127899633287207),(136,459389154841870354),(137,4575337527964401983588),(138,450407796190756887),(139,213861119115298),(140,284758249259498832056902098966),(141,70728875472167989361950754),(142,1974447),(143,8486484121303363805206),(144,241),(149,4464562475832187478050),(151,299616249887777480767975899154),(153,19998916651),(154,19999309867),(155,1135026965347786779),(156,544999333566013481),(157,8671010148419644088343),(158,1085496718249025651),(159,14362820694),(160,119859250700346),(161,8781650078820149354617),(162,1974507),(164,9150666050929243381894),(165,8855274924974552252467),(166,517961789863288870),(167,9150553435096881234034),(168,4243228575144587485218),(169,9150620951703265689687),(171,2535598340524442599377112110948386),(173,75264487221637981244203067),(174,481939042305785874),(175,76171477184619046373228600),(176,450401746460811287),(177,138553096355898),(178,72846562344926566835150993),(179,1058466323385303154),(180,1925351),(181,1892535),(182,1117024664486862963),(186,292766415130648598),(190,136354945491059),(192,15503646784),(194,12953297041),(196,614090801749880832114035269691),(198,168799994745476685738199031607517134643234),(205,11289668611578937106450),(207,513442246847520795),(208,8295815047059457006203898740146210),(209,102816619585650),(211,1012669107979486758199131250722),(213,8855491060922825105507),(215,102266595065971),(216,569519521498012310903213572211),(218,13724936103172116332626),(220,61357228578518425515024411),(224,4612203994514123972699),(231,563016478237351991),(232,1121499123834839191),(233,74961444159522582003408951),(235,139100771664026),(237,58829979664443),(239,7416041527626789306386),(247,122060220809351),(253,247607352773361936419373989912),(255,986390582036209778),(262,7248633891),(268,3689619063158836903976),(272,3689740649902341636114),(282,517946396297633818),(288,307039355139028688265290203164),(293,842273747042017394),(297,614088990132480248437309055066),(302,8043645209530870743096),(306,6107619347),(309,66524816048183),(310,8191300226915652255865),(311,35738087735325),(312,4575296993366718636050),(313,119859250954267),(321,216060746367048),(332,139104060186781),(335,1040455773166362759),(336,4316929956655541796882),(337,126457260597382),(345,224307083665437),(346,222109201014823),(348,118207567519858),(355,999919527558070411),(356,224307083575368),(357,517967838720516115),(358,56631425966121),(359,128656552321162),(360,118211795402866),(363,1639378441600868427),(365,8634112156672665083962),(366,8634112154473641828406),(367,1017933926738837618),(368,1117010367546581018),(369,139102583791803),(371,1121502421832638609),(373,122060220710935),(374,9335124487216131956941),(375,129205704024239),(382,1522266157846519826),(383,1522279351986053138),(384,102158438020456770957393938),(386,119861129666661),(387,7718191139),(388,562985691509047338),(389,120410953375858),(391,6863013050369096867955),(392,120410684416114),(393,69521425964111185747443827),(394,8338910223695779127410),(395,579423041849184339849221587059),(396,981901281160478835),(399,41377089622535577213576270787648061480),(400,9335020892325443477618),(402,2454458797984652738812010629046306),(407,37783396483969344095068194),(408,846779546498056307),(414,1035949972367917177),(418,4132521061064267595810),(419,1035949974516023496),(426,6107512851),(436,999919527893614667),(451,986394433817034909),(452,129208120270962),(453,1139547611030405333),(454,15436898419),(455,15705333875),(466,34458075595186876176728087),(469,124807925784691),(470,96768767647783),(471,224307083698201),(477,1135026965818122397),(479,66527366496329),(480,544992186337779753),(481,623994323982949520452337795132),(483,517972787127312410),(484,13282196222757367775272),(487,76473745587105728426328178),(489,128653330301019),(490,8080642280469719826546),(492,47832514355250),(493,1134973632658202647),(495,72542633564357355266506770),(502,109413756493959),(503,3892666386),(504,1080983769819512859),(505,138553096405056),(512,8781690634852067278919),(517,15704219683),(518,8855486620552499224726),(519,68177036656712),(520,1639378441600868428),(522,76170960360533008455622704),(526,116010826260627),(527,1139547061341495411),(543,9150666053128802877545),(545,2535598340524442599377112110956578),(546,110016824881923523582058572),(548,1581233),(549,116010692010099),(550,132502896558225),(555,72544035543909312361971776),(557,134704335839346),(558,213312437256283),(561,7158178972145177116786),(568,1135044010866016371),(569,1675407239156768820),(570,1139547061006008435),(571,8191336271657536372851),(572,124259109585010),(573,8634058116773456642074),(576,70730351788230514128289907),(581,999919524336787570),(583,8338914727845095194738),(586,136905574121529),(589,9187550532427432255689),(593,76171514195260713998024819),(600,26105626642),(603,58035302350015978734583834),(604,1747451634491129890),(606,27179368466),(607,27447803922),(608,1842027226665910306),(613,224307083665484),(614,9298280541413661147251),(615,864793387063525432),(616,75262495288569030547169383),(617,3187015),(620,3689596541311402655767),(622,3350823),(623,3186987),(624,36271648864101102147403810),(625,270248417060904986),(629,100061665476633),(630,1139547610090455154),(631,9298239943588489093232),(632,1099002566443196530),(635,9335174027360312295618),(638,307039355139028687715534389276),(639,15705358563),(641,3219787),(642,118210788769875),(643,9150566911256314961938),(645,136904768495769),(646,4575242939725829963804),(648,846779546565165170),(650,3318109),(651,68723839295544),(659,213311967297608),(660,124804368777350),(664,8338874179505261527154),(668,10847144913293225115688),(670,284757342085487236225473667094),(673,1035908187906162790),(675,8080493645739030790198),(678,120410952908914),(679,1080944184179867760),(680,138552827674776),(682,138554572144731),(684,136904767873081),(688,13087408262),(695,4575242939726568144924),(700,123616834470152191827386402),(704,623996742056138889702935494706),(712,1017933924591100018),(716,16980541633),(719,9334894775044410531954),(720,3689758690141790289938),(721,1116972981198831736),(728,8523382168583935721586),(731,107214867447922),(742,1139547610090717298),(746,70730646814484620961644594),(748,824194469963718682),(750,517946396431958042),(751,129207516217434),(754,6899902032168378056819),(756,1139513522277138547),(769,16980582514),(783,999919528229126258),(791,999919528229159026),(794,517973337956999210),(796,8043338911974282559516),(799,8486484121854327742506),(803,128653330456682),(804,594267438039958052233718071319),(805,4464630041924447559718),(806,4868357730332264343133020194529306),(807,9297996782740225589302),(809,284758249259498832057036365850),(814,224854087581723),(815,698121168188039223),(816,120410953367750),(817,72543592795026647973068855),(828,623996742056138868812214173756),(837,544971292999606294),(840,7932937721842857205875),(843,5030631862445897198256961233477747),(846,138555109851260),(847,3691200537),(848,136352327458880),(849,6980165667),(850,594277112176858300195715620919),(851,37783175091530655351660599),(853,6107389974),(854,1117012566838542358),(856,581898921927759630940306096266),(857,1035947773545725979),(859,517972787932651562),(864,3689641581156973740066),(866,824242854582894678),(867,999917328266371207),(868,136353804664890),(869,66528037314608),(870,224852409786391),(871,544971292731129894),(872,138555109884024),(874,224852409819163),(877,64985297345479569671209010),(878,8080642294216836841666),(880,5838921754),(881,707150362641645626),(883,20605326094566921986590684316128649250),(884,120410953146515),(885,837749804301860922),(889,129208120172658),(891,3689641581156973805602),(892,2398342472200115019817),(893,222659494051912),(894,136353804632118),(895,74957828291419568188227608),(897,224308761493576),(898,213858702868503),(903,116561655906381),(905,213858971303963),(907,224307083542557),(908,68723839205405),(909,224307083575321),(910,450388552724004882),(911,8634076146023561093267),(913,4427668984937130295320),(914,37783396483989684187627554),(916,9150670558927454077099),(917,1035930179346415643),(919,37782621536066815012438050),(920,67103463356139274192707634),(923,3689722655297256046619),(925,9150639008432972570679),(926,1116998272919207993),(928,1071985919098314891),(930,66524816007216),(935,50031738937369),(939,517946946456313882),(940,16980082797),(941,6912925770),(952,8634112159971199967296),(953,106114617417881),(955,1121530463741853896),(957,16040878255),(962,106115422830746),(966,544997684231815238),(967,15772475614),(970,1053964373293940940),(971,2072820),(975,563012083009732682),(980,3959660566),(983,62129655570505),(996,58830785044567),(997,138554573013104),(998,35738087784477),(999,70730203750352729691340850),(1009,138550680191030),(1010,851283146124779574),(1013,122060488786003),(1014,134697892724818),(1016,544997684231815243),(1020,14899929283),(1021,68727060914280),(1023,4612203994514123972650),(1027,68727597441077),(1028,68723839295536),(1029,517946396499173398),(1032,139104396075234),(1034,35738087759897),(1037,1468229559387766856),(1038,1121514516997619865),(1041,1085494518957662409),(1042,986394433816969373),(1048,630854),(1049,132502896590993),(1050,869298093920854161),(1053,1139516821147566234),(1055,1486246157188956230),(1057,8191322725117277823074),(1059,7181451341),(1061,100066028134454),(1062,8670987648018593210506),(1064,68727060889677),(1066,563012083009732699),(1071,477436539572674600),(1073,16980082865),(1075,112434676557185976996626482),(1078,63227757641747),(1082,1121502421899804825),(1083,8191340772507713200275),(1098,517946396499173414),(1101,563016481593163832),(1104,563013732679901244),(1108,1958123),(1109,138550679658550),(1110,138553096323126),(1111,138553901924454),(1112,1925342),(1113,1080966175620202523),(1120,824256600088977543),(1125,1035945574924869696),(1129,127005405601927),(1130,139103993348271),(1134,136354072821850),(1135,119859250954298),(1136,7181393990),(1138,968374537145409671),(1139,16913219740),(1142,129207784399023),(1148,1058467972920877195),(1151,96768768688167),(1155,1532075),(1161,134704335896755),(1162,16644751512),(1164,15503966383),(1168,139101174431919),(1170,138554572144669),(1171,96768768655403),(1177,138555109376120),(1181,517972787999858726),(1183,16175055023),(1190,9298276032309361516649),(1193,58829979664410),(1199,16980517021),(1203,119859250954262),(1205,544999334170386488),(1209,999919527357014173),(1211,120409073991837),(1226,1139516821147631786),(1228,130305751867434),(1232,138551351279680),(1236,119858982264886),(1241,2515308503280555185127076351320098),(1247,1058470171944280203),(1251,15089981642828732096546),(1259,9298239962829606625341),(1261,563012083009732650),(1282,58639802162356030840946826),(1284,9298023770806375309376),(1288,8854941600325124390952),(1289,138554170359914),(1293,120410080493651),(1294,138550948094010),(1295,126454307201126),(1296,74962256289192566078259256),(1300,136351925338170),(1301,138555109343356),(1304,138554572505200),(1308,126454038577239),(1309,119859653607488),(1310,1053964373293940875),(1311,1135026965348057115),(1316,7158178974346951868550),(1317,4612231017211802509372),(1318,1974442),(1326,517963990765748250),(1328,9150638968851158327395),(1334,14899765334),(1339,128101494169707)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576200 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x159403a822d004d 0x72412f825d027e 0x6540f5834111ba 0x18ec307866f0bf2) (w 0x17c2013c17d007a 0x189c2de816b0256 0xf631886090c4a 0x4ac3004027804e)) (q (w 0x172c30b816b01a3 0x18c349866b0cee 0xac004891882fb 0x7240d986e6830f) (w 0x184403d874504be 0xdb42f7861b0b76 0x4ec04f418f81ae 0x22a04fc5cf0c0a))) (q (q (w 0x102c179811b03b6 0xd0409f86f3066e 0x1d41b5809f0692 0x5ac0c780090d56) (w 0x20c2013c02702fa 0x8c419d86390522 0xd2409f80750466 0x183c1a0817504be)) (q (w 0x17e4045c00903d6 0xf40b580270cde 0x7c4260871a804f 0x64437f803d86e6) (w 0x20243a28606813f 0xd2411e83248237 0x119c06b85bb04be 0xd9209dc61b0c3a)))) (q (q (q (w 0x5f600488f90d62 0x12ba0c7c0d30055 0xcbc30341938012 0x33a0cec1eb0b72) (w 0x6b607581a58cba 0x6fe37b81730d81 0x4ba0e1c0850d15 0xc1c2d9859b0172)) (q (w 0x1d417987a901d6 0x4be004833b0cc2 0x31c1b182c70db9 0x65413741cb8012) (w 0x75630d86050b66 0x35420f86dd0f29 0x9ac3f141d98012 0x76202bc1d500ae))) (q (q (w 0x4fa0ecc38f1046 0x7a60ec81e58682 0x5ac01381d500ae 0x78c1a241f182d2) (w 0x1bdc28b812903eb 0x173c30d86050d36 0x7e60b584330cf6 0x4ee2f7813b0e89)) (q (w 0x181c2e8867d0185 0x16e40fb83448187 0x73c28b88070bf6 0x4ec061c11b0186) (w 0x9c1cc81d903f2 0x4ee0b4816b0866 0x257c0fc80c30d91 0x10cc0b581f10276))))) (q (q (q (q (w 0x1a4a09dc16d0187 0x186c302816d837e 0x15e20ecc67b0b9e 0xb3a0f8c7170476) (w 0xb4c0718365006a 0x167428680ed0dc6 0x8b4397829f03e2 0x1b24015855d02e6)) (q (w 0xd24514874504d6 0x18442dd86170bde 0x38e004838f06a2 0x225411781230065) (w 0x39c0a5874504d6 0xce2e586770c02 0xc0c147842508e9 0xa6c17282bb06be))) (q (q (w 0x1fe41cc812f0522 0x100441840ed8012 0xe5421b412f85b2 0x36428641f18726) (w 0x7c41a8849901da 0x36428b850c81db 0x7c40768057033a 0x4fc0158431025e)) (q (w 0x9c1a883490682 0xe640b48033071e 0x30c09d81d901c6 0xb22019c169004e) (w 0x14e202bc3730692 0x271c2468895024e 0x654233805709ba 0x18cc0f480268187)))) (q (q (q (w 0x18c40c085f10186 0x5a42de86270c12 0x1c143d440e38732 0xaa076c50d0a4e) (w 0x18b4076812f0862 0x6042f880c301c6 0x9c1a883990692 0x182431385bd071e)) (q (w 0xce0b480330c62 0x30e07f83090ba1 0x38e00489190bd5 0x2d411884e30f99) (w 0x78c26080ce824f 0x33e042817503ce 0x122c097ca3d001d 0x28a405580090616))) (q (q (w 0x9c36485b703fe 0x5ac071803302d2 0x5d403a80c08157 0x1bf209dc02f03d6) (w 0x2ac09d813f0386 0x5ac0718033004e 0x38e00480d48157 0x3aa09dc0ab0301)) (q (w 0x1fc25f416b8cba 0x211c076419d82d6 0x123c1bf819d00ae 0x182431385bd06a2) (w 0x7941a485f10c56 0x5a431880270066 0x4fa013c0ab0276 0xf4c33440338c5e)))))) (q (q (q (q (q (w 0x3b60ed825c8157 0xac187841d0361 0xbcc05580ed03c2 0x237c4b38075066e) (w 0x1a4419e40ab8012 0x169c2d4812a81db 0x7542ee812701fa 0x4ee0de827311be)) (q (w 0x9ac1e084fd0391 0x35c30982db00f6 0x183c30885bb0c36 0x4ec06c8027037a) (w 0x5a605e80a28277 0x170c332805b0cdd 0x4ec0ca81bd02d2 0x8ec26087168387))) (q (q (w 0x1774493802a83ab 0x2c41b241d9817a 0xbcc0dc41e98012 0x7e647f802a8373) (w 0xd24207420182e2 0xee430b861b086e 0x9c30d86170c26 0x81e1ee81210932)) (q (w 0xac03a830f0291 0x82600486ad0c0a 0x1802076c00901d9 0x3b42fe85fb0226) (w 0x1264104802b03ca 0x19ba113c0270242 0x7c425c41898312 0x1772118c3f10e26)))) (q (q (q (w 0x3ec0918231124e 0x1b3c0b8822f0216 0xac0c4874504d6 0x48411381bd032a) (w 0x1c4c33284b8844f 0xf741134231817a 0x2434b4207840e 0x8e40df86048473)) (q (w 0x19ec0a8802b027e 0x1a4c30d86850b9e 0x8ee1a883dd02a3 0x126430b86110225) (w 0x484103823b07ba 0x4fa11ec0270c26 0x3b4015415382a6 0x18040a5805a847f))) (q (q (w 0x172c33b8153047e 0x3b40a9405b804e 0x171c0df85fc8297 0x7c408941538ce6) (w 0xac0a581530227 0xd441ee849900b6 0x8f409082070476 0x8fc0f2405b804e)) (q (w 0x9c0de8209040f 0x62430d42098242 0x126409d85ee8313 0x70c300413b80b6) (w 0x70e02d81210932 0xb24087870502d5 0x3ec0b988470a4e 0x54c32586cb0702))))) (q (q (q (q (w 0x4ec11381c303e2 0x48410481890692 0xa409f413b804e 0x81c342802b0472) (w 0x1432014c121004e 0x211c13583c103aa 0x184c16d85ef0692 0x18442dd861b0c2a)) (q (w 0xde40ce852a8313 0x18141c08127108e 0x70e2e786850d1a 0x5d412f83c10c91) (w 0x1a2407386010702 0x43a0eac0270d02 0xd2421e884702e6 0x17fc2fd82dd0c96))) (q (q (w 0xe0436d410f8772 0x72409f8075005a 0x43c0ca81eb0682 0x70c0ea81530772) (w 0x16c24c80290312 0x4ec1a880270242 0xb60b889268053 0x15ca02dc13d0055)) (q (w 0xac00480b7089a 0x16e013805a821f 0x123209dc7130971 0xee42338349065e) (w 0x186c30b861d0c26 0x44c34a413d8b76 0x54e1ee86870d36 0xaa0a8c36d02a1)))) (q (q (q (w 0x70e01381898472 0xdb433286a70bf1 0x5441a0813f0386 0x52c01541c3804e) (w 0x54c0e1835102a2 0xf7402d8027027a 0xd24197414b8052 0x97c07381eb0b72)) (q (w 0x54c0a8814b0466 0xf740148027027a 0x1bec27a40e780b6 0x9ac1e0872e827b) (w 0x114402a813d0336 0x119c2278807077e 0x186c30e861305b6 0xbf202ac6110b76))) (q (q (w 0x1fc26081d90a42 0xf6422a822f0216 0x22541e081710392 0x46c0ca81eb04d6) (w 0x1a3c1c0810f0c0e 0x1a1c34d867d0ba2 0x9c01480e700aa 0x19ec04f84508217)) (q (w 0x11ac37f409f8b9e 0x173c33d809f007a 0x8cc12f8129037a 0x7d4302409f9012) (w 0x202412f8129013e 0x173c342868d0702 0x42c11984330cf6 0x9c01480e700aa))))))) (q (q (q (q (q (q (w 0x242158142813f 0x43e40481710056 0x17ec2dc83bf0209 0x7cc0fb82dd0bfa) (w 0x8cc12f837303d6 0x154085809f021e 0x27e013802901ce 0x3e634e80f91455)) (q (w 0x11540af80750a09 0x181c0ca81eb0392 0x25343c6829101f2 0x1a6c34786950702) (w 0x1ebc38140f98d0e 0x1a4c0d08407020b 0x19ec2e786850d1a 0x1a242e487248217))) (q (q (w 0x28441c083be821f 0xdcc0878a4b0d02 0x42c23388070942 0x8cc40485170252) (w 0x9c02a809f01f2 0xfaa014c0e70052 0x219c10883e705ae 0x8bc26085410a96)) (q (w 0x4b4091893a80ab 0xe0412f826300aa 0x27e204843680ab 0x85407584d903f5) (w 0x39e0db82cd0c6a 0x2405883650139 0x3ac03b810881f3 0xb3431a80e7042a)))) (q (q (q (w 0x9b42f84077836e 0x13c25e81090782 0x115403a846905e6 0x85410880eb0baa) (w 0x182431385bd0c6a 0x2431587710c52 0x39e319822d0eb2 0x3ac19e8075061d)) (q (w 0xac15d80f9096e 0x24315877107ca 0x2f405a83788213 0x664138410b8c12) (w 0x1454085821d0436 0x42442384110a7e 0x10cc318860901ce 0x51431580270ee2))) (q (q (w 0x44c31640e78052 0x9c07386290c62 0x3e2084c02907ba 0x2c404e83630372) (w 0x17c207cc0090c12 0xd24020802b01da 0x27c31385bd1196 0x115c31483b90c56)) (q (w 0x18ac07c80eb0c5a 0x18c407381090ee2 0x1cc2020c0270052 0x2c423384a10426) (w 0x12fc02b40e78012 0x271c0c485f080af 0x21441a4813f0592 0xee431385bd0682))))) (q (q (q (q (w 0x9c314862d12d6 0xa4318804108ce 0x1ca4419405b80b6 0xac2af842b0306) (w 0x1da076c0270052 0x18b433c896b080e 0x16c3b8862b01da 0x18a430486270b7a)) (q (w 0x1042338499004e 0x162014c0290c62 0x10630785bb0c22 0x84c118810d0d9d) (w 0x2f42e1826b045e 0xb44363870e80b7 0x237409f86c50a4e 0xc38983410692))) (q (q (w 0x19942e1863b067a 0x19bc333805b01be 0x9c0208009017a 0xaec3ad40418052) (w 0x1a140f4862f027e 0x77202dc0090162 0x79203bc009016e 0x2c402d80ed8a9a)) (q (w 0x10601380290082 0xcf202dc0e900a5 0x2382084c009012a 0x44c05b801f003a) (w 0x184c30d833d1452 0x1d4015855d0012 0x183c090861701d6 0x133c4d98a20803b)))) (q (q (q (w 0x742f780d70e8a 0x10401481210c2e 0x9c30d85bb0c22 0x7e0a7802a803b) (w 0x4fc07580810a0d 0x59200fc685003e 0x15c4051842b0826 0x164c19086510bd6)) (q (w 0x21409f866f0e9e 0x181409385b30866 0x5b434d801f01d6 0x19ec2e7801f0c0a) (w 0x740208029004e 0x17e44a985fe803f 0x98c016821e8147 0x2dc47281e10316))) (q (q (w 0x1d4004833d00ee 0x7c013802b01d6 0x7c0f28041003a 0x19dc068866a805b) (w 0x4ac33340778b96 0x44c0f885c70bfa 0x76c045407780ee 0xae429882f30146)) (q (w 0xf7427f80eb00ea 0x22c170813e8117 0xa4013802d00ee 0x10400e801f0242) (w 0x7e25f8520803b 0x3040f2402d85fe 0x3ac03a861e80ef 0xafc3ad408b8012)))))) (q (q (q (q (q (w 0x1a1434684bf0996 0x4ba05bc67b0b9e 0x240a440d18012 0x63c05b81ff0217) (w 0x484045813f0102 0x1d403b408b81d6 0x9c04540b781d6 0x74045c0410052)) (q (w 0x214060813e821b 0x7403b80750c0a 0x43407580750052 0x199402b401d8082) (w 0x10605e80b90b86 0x35c370819f07b1 0x4da03bc0290bde 0xd6206bc60f0932))) (q (q (w 0x35c1608355005a 0x742dd860f0c2a 0xb61918029031e 0x176405e80410cdd) (w 0x10600e81410466 0x35e06f80bd03a5 0x3fc02680230bf1 0x35c075821b09c6)) (q (w 0x8cc28b873d0132 0x10400e8323005a 0x186c4038076805b 0x35c37089a880ef) (w 0x104016813f00ee 0xd4402d402d803a 0xb4058854d027e 0x9c30985bb0052)))) (q (q (q (w 0x16ec30880568083 0x1d4060813f0102 0xa400e804101d6 0x1532020c61b005a) (w 0xe5425040578162 0x22c016405b872e 0x72402880be80ef 0xbc02b84e280a3)) (q (w 0x14a02bc23304be 0x1a14302808b810a 0x15c09f83510b9e 0x9c00e80770082) (w 0x1bf2013c029005a 0x10402b8027039e 0xa400e802d00ee 0xd240278046803b))) (q (q (w 0x1aac31385bd08f6 0x182404e86310c4a 0x3b2013c01d031e 0x9c31880b70162) (w 0xb2200ec01d0052 0x5cc1314027813e 0x17e40df866a8053 0x20fa016c5c30cca)) (q (w 0xa0c15382ab0ff6 0x79c01440418a06 0x174433e81be8053 0xdb434a836d008f) (w 0x15e3018a1d1156 0x15e02b802d0c1d 0x111429d84df0265 0x185416083eb06d6))))) (q (q (q (q (w 0x180c50e407785b6 0x27600485de8133 0x1172049c0930571 0x185416080b7822e) (w 0x11da05fc6110b76 0x35e15282a30716 0x12fc0ed8675075d 0xcdc02582f30046)) (q (w 0x1aac03a840b0362 0x2fc0de80090646 0x61c0c7802b0d22 0x1aac1b5801281bf) (w 0xc14183818f017e 0x37e06f813f05ea 0x199433880d70a19 0xedc2ac40d78012))) (q (q (w 0x8cc3fd88a10a2e 0x2ac06c80d681db 0x4fa055c01d0d22 0x3b405580d7820e) (w 0x63c3348381108e 0x183c333866b0056 0x48400e818701be 0x174400986aa8157)) (q (w 0x37e1b5836d0cfa 0x1aac1aa81610045 0xe433e85d106d6 0x6f4301836d0646) (w 0x180c06f40238132 0x63c04c8023027e 0x149a011c0ab003a 0xa8a06fc7130f5e)))) (q (q (q (w 0x1c8c10182a507da 0x1d40b0833b0b0e 0x101c1b980df01d6 0x121419186030ce2) (w 0x170c332866b0c1e 0x7404e86690cce 0x12fc38b40df8012 0x2042b78107867e)) (q (w 0x4fc08f829702ae 0x19ac04e866901be 0x183c33385c30cca 0x121409080ab0046) (w 0xeb2011c187003a 0x1bdc05381c702e2 0x174401581950ca6 0x2f41b686070cfa))) (q (q (w 0x17e43538670813b 0x20440b1809d0cca 0xc4a053c38d07ba 0xcdc391838b054a) (w 0x3ac09f807500f2 0x1641b586e102c6 0x18442dd860f0bde 0xc7a055c009090a)) (q (w 0x1bdc2ee822f0df2 0x19dc30086a50cc6 0x77a06fc01d0b96 0xc4c17283070096) (w 0xcdc14882f30632 0x37c0f8838b0676 0xf7404e80bd014e 0x243558075003a)))))))) (q (q (q (q (q (q (q (w 0x20418385a08097 0x4fc18282f514ba 0xb435580bd0096 0x61c00e80a70156) (w 0x264307404b8046 0xdb4301806a813b 0x51402b406b827e 0x12e011801d0096)) (q (w 0x10cc307814100ed 0x4d41c8845c80af 0x8bc2a584e510ce 0x1fc0ce8705097a) (w 0x102c0ca85dd0eae 0x1d409f836d0142 0x121405e86ab01c2 0x11203bc057003a))) (q (q (w 0x11600482f30c76 0x11409f82f90541 0xe043e7845508ca 0x170c2fc8669032a) (w 0x7402b80770cce 0x15e0f881be808b 0x2f4050840b0c9a 0x38409f86ab00ea)) (q (w 0x114055802d017a 0x12c0118187003a 0x19f42e88088805b 0x1aac1b6868f0c0e) (w 0x1ac04c84ff079e 0x79c0f18230808b 0x19c4119851709c6 0x183c2fc85c30c06)))) (q (q (q (w 0x74025802d008a 0x1a52011c023030e 0xb62e58677034a 0x116144828b0b61) (w 0x12e0048303068d 0x1a1c11980190359 0x12fa00cc0a50ce6 0x1b3407587370596)) (q (w 0x185416d88470e36 0x1bac2be89bf0696 0xe34374869100ca 0xac06b85bb0c22) (w 0x1ae1a8801d0c26 0x31c01a825701c9 0x1384013403581ea 0x20541a5867f0af2))) (q (q (w 0x1942a1858b137e 0x26c0b9802b0d22 0x121433985c70d02 0x92013c6e9071a) (w 0xe042b5817b006a 0x1e5c1798465089e 0x3c00480d3147a 0x6bc40e838b00e2)) (q (w 0x48403580270dd2 0x743488023030e 0x5dc38984e8804b 0x202428b85d90252) (w 0xd62e586950466 0xd2c40485790e05 0x17242c6868f102a 0x5840b5871a80e3))))) (q (q (q (q (w 0x3b442385d10b2a 0x7c403280710702 0x26fc0074035806a 0xe343488025006a) (w 0x48403580270dd2 0xac00e8023030e 0x120414483d6804b 0x64069838b092e)) (q (w 0x9e0048a390406 0x19dc1ef80d90add 0x15ba01ac29710da 0xa5c01a81f10566) (w 0xdcc02d84ca806b 0x21b425f80350466 0x9c0154035852e 0x9409f80a5006a))) (q (q (w 0xd4400e812100d6 0x29b2012c1870046 0x2430585bf006a 0xd4401286410242) (w 0x342012c1870046 0x9e18581670086 0x19601180250126 0x1ae14b811500a5)) (q (w 0x1c605286110c26 0x14c074815b0bb1 0x1de00e80a50d02 0x7c4301806b0031) (w 0x4fc052807100ee 0x4740c3835100ca 0x35400e8023004a 0x6601580090046)))) (q (q (q (w 0x152012c05101d5 0x14f2028c381031a 0x214370886d020e 0x16ec30985ef052e) (w 0xe4443340558c22 0x4940f1854b0442 0x5341ec816b0172 0x1960ca80850dc2)) (q (w 0x6b2035c0090ff1 0x214032823300b6 0x132c43684be80cb 0x17ec303829706e6) (w 0x15405280650bfa 0x106c27b4077827e 0x243c7838e8133 0x53407d80648143))) (q (q (w 0x29e1c688d480cb 0xd1c3bb82f30fd9 0x1b340b540ab8012 0x2ac15282c90e46) (w 0x29c2ff82dd108e 0x17ec2f785b90056 0x1a7a053c323090a 0xb2428687230daa)) (q (w 0xb6c42380ab054a 0x16ec01588d50c2a 0x12641a884850c22 0x61c1c680a70646) (w 0x7401180190242 0x46414e82ea818f 0x19dc03e86f70a9e 0x242068c0570012)))))) (q (q (q (q (q (w 0x171c44a83a1076e 0x262048c0fb0202 0x10bc4df82ed01a2 0x241ee801d01aa) (w 0x19dc02886888133 0xac04c80570d02 0x741c68499090a 0x48405380c70122)) (q (w 0x740c380190046 0x17f42dc803480a3 0x14409f805500ca 0xd4400e8485030e) (w 0xd609080190046 0x51c1fc8877010d 0x7bc19a83ab02de 0x146004838f066e))) (q (q (w 0xc3419b805d06c5 0x15600489bf001e 0x1c7c04b806f059d 0xa3c181833706c2) (w 0x29dc238406f8012 0x1f8c2a3806f051a 0x126c14f80550bfe 0x156c01584310142)) (q (w 0x48401186070c02 0x7400c806b006a 0x234c186852880df 0x23e41c7842d00a2) (w 0x26c015859d02e2 0x16ec30e861706ee 0x241c78399090a 0xe9c24a817480a3)))) (q (q (q (w 0x2419b833500ea 0x114422a846505e6 0x146028837f032a 0x18543fd82ab0791) (w 0xa7c020853500aa 0x185c1b980290056 0xd4424286110c3a 0xd4028806b0732)) (q (w 0x1bc00e80230242 0x5f4119865e80ab 0x11a035c5af0d2a 0x126c03581f10d4e) (w 0x1ae09383dd085a 0x1d5c0f381e30275 0x19dc34a82330a2e 0x276c2e840878b96))) (q (q (w 0x24607e81010b92 0x1ac043805780ae 0xd4037805100aa 0x14600e80230242) (w 0x6b4009c3730025 0x17ec2f785b90c0e 0x940d384ca80ab 0x185c1bb83730136)) (q (w 0x21430885bb0c3a 0x4fc02a806500d7 0x74242839900a2 0x48400c802306a2) (w 0x2c40be4051806a 0xd3c0c882a50436 0x149401e85ff03fa 0x4a4076859b09f2))))) (q (q (q (q (w 0xddc40483730082 0x181c32786010466 0x12142fd85ef0b72 0x1c8a01ec32306a2) (w 0x12c251404180e6 0xdcc0148041054a 0x18442dd861d0c2e 0x12e01e8323090a)) (q (w 0x7c402380ed0d4d 0x1dc01e804b010e 0x1214090803500a2 0xd600c8023003a) (w 0xd8c371805d07a9 0xc2c1a880c10086 0x10c294403d8012 0x11403e85af0396))) (q (q (w 0xe24301812700ae 0xbc2478063007a 0xd400c80230b6e 0x180c02a403d803a) (w 0x3f40614045827e 0x1ac01681f1037e 0x114301808501d6 0xe6401e813f00c6)) (q (w 0x640118351090a 0x6a201ec01d006a 0x1162e684ed0622 0x17ec02280130c0d) (w 0x13fc017813f0b72 0xbc09f80530076 0x4e1a885fd0b72 0x73409280fb0221)))) (q (q (q (w 0xbe0ca880b0172 0xee2478055027d 0x1161a080450c09 0x2414c899906c9) (w 0x11541798360808f 0x1ffc3cf82170576 0x2405885fd05ba 0x13fc30080110076)) (q (w 0xee01b8607030e 0xee42bd88750c09 0xdcc0b0817f01e2 0x442ad884b0ff6) (w 0x16e42fd85fd0056 0x3ac0c380370c02 0xee01b86070076 0x12e12a88350ab5))) (q (q (w 0x14601b80b50b36 0xca40dd878d08e5 0x15610d845508a2 0x12e41de809f0995) (w 0x12fc2a280550322 0x3ac24c80810962 0x6ec1de871c80ab 0x115422886db009e)) (q (w 0x210a02bc0750436 0x1340c8871d077a 0xb7402a813f00ae 0x16e42fd81870bfa) (w 0x240758075006e 0x123c022813e80ab 0x13fc01d805100aa 0x18040c3802b0022))))))) (q (q (q (q (q (q (w 0xdc456803b806e 0xec015803f0096 0x5424b403b806e 0x1a1400ac20505ce) (w 0x162c20380ef01ce 0x4fc0c386870e56 0x11617e8454807f 0x1974290803f0702)) (q (w 0x2f403a808500f2 0xfe04881950172 0xbc1c082b508a1 0xfc40581cd097a) (w 0xbe0ca80b90122 0x1144150801f05f9 0x1a042e5838108aa 0x2f40c38195005e))) (q (q (w 0x5e443a401f8172 0x1cac2c5868501de 0x244029402f830e 0xbc0168085017a) (w 0x123c09f83410686 0x4427f8037003e 0x7e0c3803b0056 0x1ebc32e86650e05)) (q (w 0xfc451f85c3080e 0x4405e801f0d66 0x1034285401f830e 0x4e2016c0090d0a) (w 0x12e40168467078a 0x19cc343858b046e 0x1141c08681027e 0x3f425880010a3a)))) (q (q (q (w 0x123c3ab81950bba 0xbe09f803706a2 0x1ebc33284bf0e05 0x5201fc40706da) (w 0x1a434d401580ea 0xdbc2da80ef002a 0x19c433e859506d6 0x1fc0088091007e)) (q (w 0x22bc3e580eb00f2 0x1d403f8079005e 0x7c37080eb027e 0xec015801109fe) (w 0x1dcc1054015830e 0x15a200fc45309da 0x61c3958255106a 0xe043f58454805f))) (q (q (w 0x27a025c009032a 0xc041bc88470736 0x2d432e85210a56 0x165a028c0bd0172) (w 0x142029c0fd008e 0x12c247813f010a 0x2d40298499006e 0x7c490404b8162)) (q (w 0xbcc25384651226 0x11c1b18255042e 0xdc017804b1166 0x24058818709fe) (w 0x95441a8564803f 0x7e05e801f04e6 0xf1444a81230871 0x16ac11a84b903da))))) (q (q (q (q (w 0x1a042c5802d0ee6 0x1141c8838107c2 0x3f425880010a3a 0xd4424781950bba) (w 0x16aa016c13f006e 0x199c2c5836f0ee6 0x90c1b78044805f 0x40dd84fb0a3a)) (q (w 0xe0407e84510e0a 0x1b843ab81950bba 0x18e2022c0eb00fe 0xee404f84bf0e2e) (w 0x170c332866f0692 0x5a4335404783b6 0xf3c29882f3008e 0xb401780450572))) (q (q (w 0x4fc03a807f00f2 0x126400f86e101d6 0xdc12c803b002a 0xac008818709fe) (w 0x2449f802b01a6 0x7e0b08082802b 0xfba00ac0150055 0xaec22a83eb032e)) (q (w 0x183c1b1836505e6 0xdc16d85ef017e 0x240c380150c2a 0x27403d402d8162) (w 0xca017c60f0b76 0x184402c860f00e2 0xb400480b10b76 0x186a016c015030e)))) (q (q (q (w 0x1c1417385270692 0x16ec308855d108e 0x3ac03c857d0c2a 0xb6c01b85ef005a) (w 0xba019c015030e 0x1b8409f8033091e 0x13fc2f7802d01d6 0xac00a8187006e)) (q (w 0x206a00ac0091162 0x4fa016c45d09a6 0xda41f5402f891e 0xce004845505e6) (w 0xd7a01dc00906c9 0x241b140478012 0x146004833c8097 0xc5a029c00912e5))) (q (q (w 0x2418940558012 0x15e0bf802a8013 0xaa02ec77b0055 0x23040154063909a) (w 0x1a6472802a80cb 0xaa035ca050055 0x23b401540498092 0x6e00d802a80df)) (q (w 0xaa038c2ef0055 0xe44228402b8b3e 0xd43044073872e 0x22c3434077802a) (w 0x5400e407b814a 0x1dc407c804480fb 0x63c00a86290c56 0x1dc00a80350932)))))) (q (q (q (q (q (w 0x101c0ce8104808b 0x18a4319862d0c56 0x5401a40818b7a 0x65403980450102) (w 0x1160c7801500ee 0x1a2434681130cfd 0x115415d8a1a80ef 0x18b431587710f3e)) (q (w 0x6ac34040818c66 0x115417d815c8107 0x18940e0862a810f 0x22e31486330c5a) (w 0x82022c1870089 0x64a010c045037a 0x8603e802100ba 0x110c39782ab0ff5))) (q (q (w 0x18442dd807d090a 0x185402280150c12 0x54304818f0052 0x176010861d0c2e) (w 0xb2204bc0150079 0x1fec1b9819d0556 0x18b431385bd00ba 0x63c01086330c56)) (q (w 0x1ec06d4099802a 0x540118351091e 0x2640108045037a 0x86203dc18f09fe) (w 0x16c048815710be 0x145c0f381e30466 0xfc4067802e8123 0x16c27180910b96)))) (q (q (q (w 0x6f403d82330a2e 0x1f4242805d008a 0x63c01084ff0132 0x1752010c099012e) (w 0x82017c6311412 0x541f940218242 0x5401a85f0808b 0xf400940358042)) (q (w 0x542f8801d0046 0x80c26840138042 0x3e407581610afe 0x18a400e86270b7a) (w 0x1dc442380150302 0xd400a862b0302 0x5401a8019031e 0x4fc079816a8043))) (q (q (w 0x164415580270e06 0x16f430480450ff6 0x18ac31686210c4e 0x63c00c863309fe) (w 0x180c0108013002a 0x5400e80190302 0x4e09080210026 0x241c0094015841e)) (q (w 0x7600985e90033 0x14a010c5e90025 0x1a1c20383e90576 0x62c2c080330702) (w 0x8e00980c9070e 0xd634287ff0d35 0x1a3c21f873b1135 0xfaa01ec5ff0d1a))))) (q (q (q (q (w 0x1a1a022c3810fe2 0x2494022805b86ee 0xd601a8692808b 0x4401180a9008a) (w 0x71401940238262 0x7ac1c0864b004a 0xd4430386330d0e 0xa43974025802a)) (q (w 0x292c2fe86290ce6 0x961a480250ffe 0x9404184ef089d 0x32402582f3060e) (w 0xf401a80450152 0x8e09880230026 0x10f2012c8250025 0x16c1dc864b0402))) (q (q (w 0x2a44998033924a 0x740118011004a 0x9ac303405b831e 0xcc202eca4b0786) (w 0xf4011805d045a 0xddc054407b8026 0x1ec00d869b0192 0x275a03dc0130046)) (q (w 0x1a4c13585e50192 0x1ec30080670c5a 0x63c00e802300b6 0x1ffc50f40238026) (w 0x6d4382854480b7 0x11c05882f301d6 0xe041f582bb0076 0xee30385d10d0e)))) (q (q (q (w 0x112c025404780b6 0x4a02dc0130456 0x334009406788c6 0x1f6065801280f7) (w 0x4a048c0c90025 0x91c00940978446 0x26e11280128133 0x4a04ec2290025)) (q (w 0x8ac009409f849e 0x29600a81328143 0x4a053c1a30025 0x1e1400940b5849a) (w 0x2f63f280128173 0xfba05fc83b0025 0x18c00940c1802a 0x30e278801280c7))) (q (q (w 0x4a063c5110025 0x265400940c9848a 0x33600a82408197 0x4a029c0530025) (w 0x25dc009406b80d6 0x3160628012819f 0x4a024c0490025 0x1bc00940d183a2)) (q (w 0x34e18a801280df 0x4a046c08d0025 0x6c00940d585c6 0x1c603880128037) (w 0x4a015c02b0025 0x92c00940d79492 0x37e0eb801281b3 0x572009c0170025))))))))) (q (q (q (q (q (q (w 0x540434017802a 0xfa415d8052802b 0xee023803b080e 0x13402782dd08a9) (w 0x191c347404780fe 0x134060803a809b 0x11c0488021090a 0x28c402d80b101d6)) (q (w 0x64010805b0122 0x182010c18f0046 0x9a011c0db06a2 0x8a013c4ff01ee) (w 0x840c780270c06 0x1ec02180668047 0x63c27f82df0a9a 0x32435040278042))) (q (q (w 0x6c04e822d04d6 0xec05886e08077 0x73201dc0db0dfa 0x1f8c021c08503f2) (w 0x960c580250892 0x181c2ff84430be1 0x10c2dc85fb0c02 0x8b40c5802502aa)) (q (w 0x96242809d0142 0x2c404886e10fc5 0x9c01d80db004a 0x840c780190046) (w 0x8e03289148043 0x2d405483770d39 0x26c05080690122 0x97c3b840258216)))) (q (q (q (w 0xbcc0ee845503c2 0x154025822d0212 0x9e01b801b013a 0xba01dc8630205) (w 0x40c01d817104c6 0x25438c869c8087 0x7740b880a9005e 0x10c0f081030076)) (q (w 0x62c0138091012e 0xc00280af004a 0x42a001c0370216 0xc05382df0046) (w 0x63c01084ff0032 0x19405a85508007 0x12403e800f00d2 0x64067809b0142))) (q (q (w 0x78426640058042 0x37c116808104be 0x8e0c58037013a 0x56413184a91341) (w 0x2bc0f0810302e2 0x1ec04b80d700d6 0x33c0c780370046 0xc00280d10032)) (q (w 0x2bc08140038042 0x31c024800f02aa 0x6400180a70b22 0x484010818f09fe) (w 0x1653086848007 0x1802007c0510b45 0x22ba010c05d04d6 0x1adc3434023882a))))) (q (q (q (q (w 0x18fc16c84070a1a 0xd42c080730692 0x181c01480cc804b 0x940d980ff080e) (w 0x22c02280210f96 0xf431f8395006a 0x9ac05e85f88043 0x96116809f1476)) (q (w 0x189c31285bd0061 0x6a013c3490be2 0x27400180bf004a 0x6405c40298032) (w 0xbc13583f2805f 0x6c0148003115a 0x6e00c809d045a 0x180400986e100bd))) (q (q (w 0x123423284aa8053 0x1d140f58405086a 0x22a43a08062805f 0x15c011856c8063) (w 0x2641dd826902e2 0x7436880330152 0xe3401880190022 0x302008c0030036)) (q (w 0x7401080eb008e 0xc1c680310022 0x2b2008c01b0162 0x1d400c80cb08b6) (w 0x166400d80b101d6 0x149a00ec01101aa 0x8341f48705057e 0x1fc0608349005e)))) (q (q (q (w 0xd041b583a48043 0x3ac01085f90146 0x94013834903e2 0x13fc014849900ee) (w 0x19bc04480ea8043 0x7c401085cf0c0a 0x126427f80770052 0x2c40c78011003a)) (q (w 0x19c200ec0030036 0xee4351803f07b6 0x1a6a010c0eb00fe 0x1fc01085cf007e) (w 0x23c346402181d6 0x7445688af0042 0x440c784ff0052 0x4600d80b10006))) (q (q (w 0xa9416486d50a19 0x19a41c088470156 0x6e2e186650cce 0x760f8840b00b1) (w 0x8604180170d11 0x126400d80bb003a 0xbf40da401b831e 0x41c085450a3a)) (q (w 0x170c33386690e0a 0x22000c0470bf2 0x1c8c1c580ad054a 0x3ac03a8323090a) (w 0x13aa004c1f106d6 0x24010402380f2 0x3ac02380010046 0x126424283230036)))))) (q (q (q (q (q (w 0x1b43334001831e 0xbd418380588013 0xc14070833f0012 0x180c0c7800101b6) (w 0x372000c0030022 0x5a00dc0ad0716 0x861c0801786aa 0x8e343868f0072)) (q (w 0x961c6806f0ce2 0x1ebc29384df0149 0x19a41b987ff080e 0x9e332866b0cce) (w 0xe34037802506da 0x1040c283f2804b 0x15942d387af077a 0xddc1b984070ff6))) (q (q (w 0x170c33386690ce2 0xa60f88323090a 0x17443478039016d 0xa4017c36d03e2) (w 0xbc2aa40138026 0x4c06d8085023e 0x4012818f115a 0x609080110006)) (q (w 0x424034818b0db5 0x199c12983810772 0x4608580c50cde 0xb2009c2c10041) (w 0xd2400982c10682 0x5a009c0c503e2 0x4400980050582 0x4624c8077000b)))) (q (q (q (w 0x1600880051425 0x2932008c08d00a1 0x19bc34686b70262 0xc00280110d0a) (w 0x120a002c18f0002 0x1a4049800f0056 0x29c06980c308f2 0xc0c784ff000a)) (q (w 0x1d400d40058002 0x6406f80b101d6 0x132c13284be801f 0x1724334865b06d6) (w 0xcfc004401183e2 0x62c00a40098caa 0x641c080b50136 0xf1a009c18f0022))) (q (q (w 0x240098659003a 0x63c00780c50022 0x3e01386708013 0x3c1c088550045) (w 0x31400488af1426 0x4002818f0006 0x36447340098242 0x63c27f84ed0032)) (q (w 0x1400480a70006 0x1c000c1870002 0x1600580008007 0x2003c00d0001) (w 0x18f400040098b7e 0x3607180008017 0xd5422e8705003d 0x1f241b5801d01d6))))) (q (q (w 0x153c006863b0582 0x1c432281870c82 0x14000800b0012 0x1582002c0070006) (w 0x400c80050166 0x6 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h7 h15 h31 h39 h44 h46 h48 h55 h59 h61 h79 h86 h95 h103 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u8 := (R u39 (R u15 (R u7 Z309 7) 15) 39)
  have u5 := (R u39 (R u15 (R u7 Z315 7) 15) 39)
  have u3 := (R u39 (R u15 (R u7 Z318 7) 15) 39)
  have u23 := (R u39 (R u15 (R u7 Z320 7) 15) 39)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u42 := (R u46 (R u44 (R u34 Z2128 34) 44) 46)
  have u108 := (R u44 Z2223 44)
  have u110 := (R u46 Z2329 46)
  have u47 := (R u48 (R u46 (R u44 Z2436 44) 46) 48)
  have u40 := (R u48 (R u46 (R u44 Z2446 44) 46) 48)
  have u64 := (R u48 (R u46 (R u44 Z2447 44) 46) 48)
  have u16 := (R u48 (R u46 (R u44 Z2448 44) 46) 48)
  have u63 := Z3230
  have u127 := Z3231
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u2 := Z3893
  have u66 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2576200 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1427,(R Z2751 u125 125),Z4046⟩,⟨(R u15 Z525 15),(R u34 Z1724 34),(R (R Z3016 u90 90) u114 114),Z4154⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2089 u42 42),Z3632,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1217,Z2499,Z3926,Z1217⟩⟩,⟨⟨Z185,Z1478,(R u86 Z2794 86),Z4066⟩,⟨Z596,(R Z1794 u103 103),(R (R (R Z3199 u61 61) u64 64) u190 190),Z596⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z2166 u108 108) u110 110),Z3706,(R (R Z967 u81 81) u84 84)⟩,⟨Z1273,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3947,Z1273⟩⟩,⟨⟨Z396,(R Z1525 u22 22),Z2904,Z4092⟩,⟨Z650,(R u39 Z1866 39),Z3328,Z650⟩,⟨(R u86 Z1059 86),(R u48 (R u44 Z2229 44) 48),Z3817,(R u86 Z1059 86)⟩,⟨Z1344,Z2656,Z3995,Z1344⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),(R (R Z2961 u123 123) u125 125),Z4122⟩,⟨(R Z720 u110 110),(R Z1955 u110 110),Z3519,(R Z720 u110 110)⟩,⟨Z1159,(R Z2324 u110 110),(R Z3905 u8 8),Z1159⟩,⟨Z1394,Z2707,(R Z4026 u23 23),Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1442 u84 84) u90 90),Z2756,Z4050⟩,⟨Z541,(R u98 Z1735 98),(R u44 Z3087 44),Z4158⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),Z2096,Z3641,(R (R u18 (R Z900 u2 2) 18) u22 22)⟩,⟨Z1228,Z2525,Z3932,Z1228⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1497 u95 95) u125 125),(R u127 Z2837 127),Z4073⟩,⟨(R Z614 u108 108),(R u34 Z1802 34),(R (R (R Z3227 u110 110) u125 125) u128 128),(R Z614 u108 108)⟩,⟨(R u18 Z981 18),Z2185,Z3747,(R u18 Z981 18)⟩,⟨(R (R Z1282 u81 81) u90 90),Z2630,Z3953,(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨(R Z403 u71 71),Z1530,(R Z2910 u128 128),Z4096⟩,⟨Z654,Z1888,Z3445,Z654⟩,⟨Z1069,(R u48 (R u44 Z2240 44) 48),Z3848,Z1069⟩,⟨(R (R (R Z1364 u31 31) u59 59) u155 155),Z2671,Z4007,(R (R (R Z1364 u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z455,(R (R Z1656 u95 95) u128 128),Z2969,Z4128⟩,⟨(R u15 (R u7 Z735 7) 15),Z2056,Z3545,(R u15 (R u7 Z735 7) 15)⟩,⟨(R Z1178 u71 71),(R Z2328 u125 125),(R Z3912 u8 8),(R Z1178 u71 71)⟩,⟨Z1400,(R (R (R Z2724 u55 55) u61 61) u181 181),(R Z4031 u23 23),Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1452,(R Z2779 u22 22),Z4057⟩,⟨Z548,Z1746,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4162⟩,⟨(R (R Z940 u3 3) u23 23),Z2109,Z3651,(R (R Z940 u3 3) u23 23)⟩,⟨Z1242,(R u34 (R u18 Z2551 18) 34),Z3937,Z1242⟩⟩,⟨⟨(R u65 Z239 65),Z1503,(R u127 Z2850 127),Z4077⟩,⟨Z618,(R u98 Z1829 98),Z3317,Z618⟩,⟨Z1023,Z2211,Z3773,Z1023⟩,⟨(R u18 Z1290 18),(R Z2642 u123 123),Z3958,(R u18 Z1290 18)⟩⟩,⟨⟨(R u1 Z423 1),(R u86 Z1540 86),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4100⟩,⟨(R Z666 u79 79),(R Z1904 u103 103),Z3493,(R Z666 u79 79)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2276,Z3868,(R u86 (R u82 Z1108 82) 86)⟩,⟨Z1370,Z2681,Z4015,Z1370⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R u34 (R u1 Z1668 1) 34),(R Z2990 u42 42),Z4132⟩,⟨Z817,(R (R Z2062 u103 103) u112 112),Z3553,Z817⟩,⟨Z1182,(R u46 Z2339 46),(R Z3916 u8 8),Z1182⟩,⟨Z1406,Z2732,Z4035,Z1406⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2787,Z4062⟩,⟨Z565,(R Z1770 u3 3),Z3177,Z4166⟩,⟨Z963,Z2115,Z3670,Z963⟩,⟨Z1254,Z2594,(R Z3943 u23 23),Z1254⟩⟩,⟨⟨(R u86 Z281 86),Z1510,(R (R (R Z2881 u55 55) u64 64) u184 184),Z4083⟩,⟨(R u15 Z630 15),(R Z1850 u108 108),Z3323,(R u15 Z630 15)⟩,⟨(R u86 Z1052 86),(R (R Z2220 u108 108) u123 123),Z3800,(R u86 Z1052 86)⟩,⟨(R u18 Z1303 18),Z2652,Z3983,(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z440 65),Z1606,Z2947,Z4118⟩,⟨Z671,(R u46 (R u34 Z1922 34) 46),Z3500,Z671⟩,⟨(R u86 (R u82 Z1115 82) 86),(R (R (R Z2302 u47 47) u61 61) u173 173),(R (R Z3900 u8 8) u23 23),(R u86 (R u82 Z1115 82) 86)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2697 u84 84) u114 114),(R Z4020 u23 23),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u15 Z518 15),(R u98 (R u65 Z1694 65) 98),Z2997,Z4147⟩,⟨(R (R Z828 u79 79) u112 112),Z2080,Z3582,(R (R Z828 u79 79) u112 112)⟩,⟨(R u86 Z1210 86),(R u46 (R Z2354 u42 42) 46),(R Z3922 u23 23),(R u86 Z1210 86)⟩,⟨Z1413,Z2745,Z4040,Z1413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1430,(R Z2752 u125 125),Z4047⟩,⟨Z528,(R (R u34 (R Z1729 u2 2) 34) u42 42),(R (R Z3017 u90 90) u114 114),Z4155⟩,⟨(R u18 Z887 18),Z2091,Z3633,(R u18 Z887 18)⟩,⟨Z1218,Z2511,Z3927,Z1218⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1479,(R u86 Z2795 86),Z4068⟩,⟨Z597,(R Z1795 u103 103),(R (R (R Z3224 u110 110) u125 125) u128 128),Z597⟩,⟨(R u18 Z971 18),Z2170,Z3725,(R u18 Z971 18)⟩,⟨Z1274,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3948,Z1274⟩⟩,⟨⟨(R Z400 u71 71),(R Z1526 u22 22),(R Z2906 u128 128),Z4093⟩,⟨Z651,(R Z1877 u5 5),Z3412,Z651⟩,⟨Z1063,(R u48 (R u44 Z2230 44) 48),Z3823,Z1063⟩,⟨Z1349,Z2664,Z3997,Z1349⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),(R (R Z2964 u123 123) u125 125),Z4123⟩,⟨(R Z721 u110 110),(R u39 (R u7 Z1971 7) 39),Z3521,(R Z721 u110 110)⟩,⟨Z1168,(R (R Z2325 u110 110) u125 125),(R Z3907 u8 8),Z1168⟩,⟨Z1395,Z2719,(R Z4028 u23 23),Z1395⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1444 u84 84) u90 90),Z2761,Z4052⟩,⟨Z542,(R u98 Z1736 98),(R u44 Z3091 44),Z4159⟩,⟨Z917,Z2102,Z3642,Z917⟩,⟨Z1235,(R (R Z2537 u81 81) u114 114),Z3934,Z1235⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1499 u95 95) u125 125),(R u127 Z2841 127),Z4074⟩,⟨(R Z615 u108 108),(R u44 (R u34 Z1813 34) 44),(R (R Z3228 u110 110) u125 125),(R Z615 u108 108)⟩,⟨(R u18 Z982 18),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3749,(R u18 Z982 18)⟩,⟨(R (R Z1283 u81 81) u90 90),Z2636,Z3955,(R (R Z1283 u81 81) u90 90)⟩⟩,⟨⟨Z406,(R u86 Z1534 86),Z2912,Z4097⟩,⟨Z663,Z1898,Z3488,Z663⟩,⟨(R Z1075 u81 81),(R u48 (R u44 Z2241 44) 48),Z3849,(R Z1075 u81 81)⟩,⟨(R (R (R Z1366 u31 31) u59 59) u155 155),Z2673,Z4009,(R (R (R Z1366 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R (R Z484 u2 2) u42 42),(R (R Z1657 u95 95) u128 128),Z2972,Z4129⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R (R Z2058 u103 103) u112 112),Z3546,(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1179 u71 71) u95 95),(R u48 (R u46 Z2331 46) 48),(R Z3913 u8 8),(R (R Z1179 u71 71) u95 95)⟩,⟨Z1401,(R (R (R Z2726 u55 55) u61 61) u181 181),(R Z4032 u23 23),Z1401⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1453,Z2781,Z4059⟩,⟨Z554,(R u39 Z1751 39),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4163⟩,⟨Z960,Z2111,Z3661,Z960⟩,⟨Z1247,(R u34 (R u18 Z2557 18) 34),Z3938,Z1247⟩⟩,⟨⟨(R Z244 u71 71),Z1504,Z2859,Z4078⟩,⟨(R u15 Z619 15),(R u98 Z1837 98),Z3318,(R u15 Z619 15)⟩,⟨(R (R (R Z1044 u5 5) u22 22) u23 23),Z2214,Z3774,(R (R (R Z1044 u5 5) u22 22) u23 23)⟩,⟨(R u18 Z1293 18),(R Z2644 u123 123),Z3959,(R u18 Z1293 18)⟩⟩,⟨⟨(R u1 Z424 1),(R u86 Z1541 86),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4102⟩,⟨(R Z667 u79 79),Z1905,Z3495,(R Z667 u79 79)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R u46 Z2281 46),(R Z3895 u8 8),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z1375,Z2690,(R Z4017 u23 23),Z1375⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R u34 (R u1 Z1669 1) 34),(R Z2991 u42 42),Z4141⟩,⟨Z820,Z2064,Z3559,Z820⟩,⟨Z1200,(R u48 (R u46 Z2343 46) 48),(R Z3917 u8 8),Z1200⟩,⟨Z1407,Z2733,Z4036,Z1407⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z1470 u31 31) u61 61) u157 157),(R u86 Z2788 86),Z4063⟩,⟨(R u44 Z575 44),Z1780,(R u46 Z3194 46),Z4167⟩,⟨(R (R Z964 u81 81) u84 84),(R u98 Z2151 98),Z3697,(R (R Z964 u81 81) u84 84)⟩,⟨Z1256,Z2597,Z3944,Z1256⟩⟩,⟨⟨(R u86 Z287 86),Z1512,(R (R (R (R Z2883 u40 40) u55 55) u64 64) u184 184),Z4084⟩,⟨(R u15 Z631 15),Z1852,Z3324,(R u15 Z631 15)⟩,⟨(R u86 Z1053 86),(R (R Z2221 u108 108) u123 123),Z3810,(R u86 Z1053 86)⟩,⟨(R u18 Z1306 18),Z2653,Z3985,(R u18 Z1306 18)⟩⟩,⟨⟨(R u65 Z441 65),Z1617,Z2948,Z4119⟩,⟨Z702,(R u98 Z1932 98),Z3505,Z702⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2313,(R Z3901 u8 8),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2699 u84 84) u114 114),(R Z4021 u23 23),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u15 Z519 15),(R u98 (R u65 Z1695 65) 98),Z3003,Z4149⟩,⟨(R u18 (R u1 Z833 1) 18),Z2083,Z3598,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u86 Z1211 86),(R u127 Z2420 127),Z3923,(R u86 Z1211 86)⟩,⟨Z1415,(R Z2747 u125 125),Z4042,Z1415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1439,Z2753,Z4048⟩,⟨(R u15 Z531 15),(R u98 Z1730 98),Z3071,Z4156⟩,⟨(R u18 Z893 18),Z2093,Z3635,(R u18 Z893 18)⟩,⟨(R u86 Z1222 86),Z2512,Z3929,(R u86 Z1222 86)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1495 u95 95) u125 125),(R u86 Z2799 86),Z4069⟩,⟨Z599,Z1799,(R (R Z3225 u125 125) u128 128),Z599⟩,⟨(R u18 Z972 18),(R u44 Z2172 44),Z3726,(R u18 Z972 18)⟩,⟨Z1277,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3950,Z1277⟩⟩,⟨⟨(R Z401 u71 71),(R u86 Z1528 86),(R Z2907 u128 128),Z4094⟩,⟨Z652,Z1886,Z3422,Z652⟩,⟨Z1064,(R u44 Z2231 44),Z3842,Z1064⟩,⟨Z1355,Z2665,Z4001,Z1355⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z1654 u95 95) u128 128),Z2965,Z4125⟩,⟨(R Z722 u110 110),(R (R (R (R (R u39 Z1979 39) u40 40) u47 47) u55 55) u167 167),Z3524,(R Z722 u110 110)⟩,⟨(R (R Z1176 u71 71) u95 95),(R (R Z2326 u110 110) u125 125),(R Z3908 u8 8),(R (R Z1176 u71 71) u95 95)⟩,⟨Z1398,(R (R (R Z2721 u55 55) u61 61) u181 181),(R Z4029 u23 23),Z1398⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1446 u84 84) u90 90),Z2767,Z4054⟩,⟨Z546,(R u98 Z1739 98),(R (R (R Z3093 u59 59) u64 64) u188 188),Z4160⟩,⟨Z926,Z2103,Z3644,Z926⟩,⟨Z1236,(R (R Z2538 u81 81) u114 114),Z3935,Z1236⟩⟩,⟨⟨(R u65 Z237 65),Z1500,(R u127 Z2843 127),Z4075⟩,⟨(R Z616 u108 108),(R u98 Z1826 98),(R u127 Z3260 127),(R Z616 u108 108)⟩,⟨(R u18 Z983 18),Z2207,Z3756,(R u18 Z983 18)⟩,⟨(R (R Z1285 u81 81) u90 90),Z2639,Z3956,(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨(R u1 Z420 1),(R u86 Z1535 86),Z2921,Z4098⟩,⟨Z664,(R Z1900 u103 103),Z3489,Z664⟩,⟨(R u86 (R u82 Z1103 82) 86),(R u48 (R u44 Z2242 44) 48),Z3854,(R u86 (R u82 Z1103 82) 86)⟩,⟨(R (R (R Z1367 u31 31) u59 59) u155 155),Z2678,Z4011,(R (R (R Z1367 u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z486,(R u34 (R u1 Z1663 1) 34),Z2978,Z4130⟩,⟨Z814,(R (R Z2059 u103 103) u112 112),Z3547,Z814⟩,⟨(R (R Z1180 u71 71) u95 95),(R u48 (R u46 Z2332 46) 48),(R Z3914 u8 8),(R (R Z1180 u71 71) u95 95)⟩,⟨Z1403,Z2727,(R Z4033 u23 23),Z1403⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1455,Z2782,Z4060⟩,⟨Z558,(R u39 Z1752 39),(R (R Z3121 u108 108) u123 123),Z4164⟩,⟨Z961,Z2112,Z3663,Z961⟩,⟨Z1248,(R u34 (R u18 Z2560 18) 34),Z3939,Z1248⟩⟩,⟨⟨Z275,Z1506,Z2872,Z4081⟩,⟨(R u15 Z621 15),(R u98 Z1838 98),Z3319,(R u15 Z621 15)⟩,⟨(R (R (R Z1046 u5 5) u22 22) u23 23),(R (R Z2217 u108 108) u123 123),Z3794,(R (R (R Z1046 u5 5) u22 22) u23 23)⟩,⟨(R u18 Z1297 18),(R Z2646 u123 123),Z3960,(R u18 Z1297 18)⟩⟩,⟨⟨(R u1 Z426 1),Z1542,(R (R (R Z2938 u59 59) u61 61) u185 185),Z4114⟩,⟨(R Z668 u79 79),(R u46 (R u34 Z1910 34) 46),Z3496,(R Z668 u79 79)⟩,⟨(R u86 (R u82 Z1113 82) 86),(R u46 Z2283 46),(R Z3896 u8 8),(R u86 (R u82 Z1113 82) 86)⟩,⟨Z1381,(R (R Z2695 u84 84) u114 114),(R Z4018 u23 23),Z1381⟩⟩,⟨⟨Z512,(R u98 (R u65 Z1689 65) 98),Z2992,Z4143⟩,⟨(R (R Z826 u79 79) u112 112),Z2076,Z3560,(R (R Z826 u79 79) u112 112)⟩,⟨(R (R (R Z1203 u8 8) u22 22) u23 23),(R u48 (R u46 Z2344 46) 48),Z3918,(R (R (R Z1203 u8 8) u22 22) u23 23)⟩,⟨Z1411,Z2736,Z4037,Z1411⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),(R (R (R Z1471 u31 31) u61 61) u157 157),(R u86 Z2789 86),Z4064⟩,⟨(R (R Z586 u16 16) u140 140),Z1781,(R u46 Z3196 46),(R (R Z586 u16 16) u140 140)⟩,⟨(R (R Z965 u81 81) u84 84),(R u98 Z2152 98),Z3703,(R (R Z965 u81 81) u84 84)⟩,⟨Z1259,Z2598,Z3945,Z1259⟩⟩,⟨⟨Z288,Z1513,(R (R (R (R Z2884 u40 40) u55 55) u64 64) u184 184),Z4089⟩,⟨(R u15 Z634 15),(R u39 Z1854 39),Z3325,(R u15 Z634 15)⟩,⟨(R u86 Z1057 86),(R Z2222 u123 123),Z3813,(R u86 Z1057 86)⟩,⟨Z1341,Z2654,Z3987,Z1341⟩⟩,⟨⟨(R u65 Z443 65),(R (R (R Z1628 u31 31) u64 64) u160 160),(R (R Z2959 u123 123) u125 125),Z4120⟩,⟨Z718,(R u98 Z1937 98),Z3506,Z718⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2317,(R Z3902 u8 8),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2700,(R Z4023 u23 23),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z522,(R u34 Z1719 34),(R (R Z3013 u90 90) u114 114),Z4151⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2086 u42 42),Z3602,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u86 Z1212 86),(R (R (R Z2430 u79 79) u103 103) u112 112),Z3924,(R u86 Z1212 86)⟩,⟨Z1418,(R Z2748 u125 125),Z4044,Z1418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z1441 u84 84) u90 90),Z2755,Z4049⟩,⟨(R Z536 u3 3),(R u98 Z1732 98),(R u44 Z3085 44),Z4157⟩,⟨(R u18 Z898 18),Z2094,Z3639,(R u18 Z898 18)⟩,⟨(R u86 Z1224 86),Z2513,Z3930,(R u86 Z1224 86)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1496 u95 95) u125 125),(R u127 Z2834 127),Z4071⟩,⟨(R Z613 u108 108),(R u44 (R u34 Z1801 34) 44),(R (R (R Z3226 u110 110) u125 125) u128 128),(R Z613 u108 108)⟩,⟨(R u18 Z974 18),(R u44 Z2179 44),Z3745,(R u18 Z974 18)⟩,⟨Z1280,Z2623,Z3951,Z1280⟩⟩,⟨⟨(R Z402 u71 71),Z1529,(R Z2909 u128 128),Z4095⟩,⟨Z653,Z1887,Z3424,Z653⟩,⟨Z1065,(R u44 Z2233 44),Z3847,Z1065⟩,⟨(R (R (R Z1363 u31 31) u59 59) u155 155),Z2670,Z4005,(R (R (R Z1363 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z1655 u95 95) u128 128),Z2966,Z4127⟩,⟨(R Z723 u110 110),Z2053,Z3525,(R Z723 u110 110)⟩,⟨(R Z1177 u95 95),(R (R Z2327 u110 110) u125 125),(R Z3910 u8 8),(R Z1177 u95 95)⟩,⟨Z1399,(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z4030 u23 23),Z1399⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1447,(R Z2778 u22 22),Z4055⟩,⟨Z547,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3112,Z4161⟩,⟨(R (R Z938 u3 3) u23 23),Z2106,Z3649,(R (R Z938 u3 3) u23 23)⟩,⟨Z1239,(R (R Z2539 u81 81) u114 114),Z3936,Z1239⟩⟩,⟨⟨(R u65 Z238 65),Z1501,(R u127 Z2847 127),Z4076⟩,⟨(R Z617 u108 108),(R u98 Z1828 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z617 u108 108)⟩,⟨(R u18 Z985 18),Z2209,Z3765,(R u18 Z985 18)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z2641 u123 123),Z3957,(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨(R u1 Z421 1),Z1536,(R (R (R Z2933 u59 59) u61 61) u185 185),Z4099⟩,⟨(R Z665 u79 79),(R Z1901 u103 103),Z3491,(R Z665 u79 79)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R u44 (R Z2247 u42 42) 44),Z3866,(R u86 (R u82 Z1107 82) 86)⟩,⟨Z1369,Z2679,Z4013,Z1369⟩⟩,⟨⟨Z498,(R u34 (R u1 Z1666 1) 34),(R Z2989 u42 42),Z4131⟩,⟨Z815,(R (R Z2061 u103 103) u112 112),Z3550,Z815⟩,⟨(R (R Z1181 u71 71) u95 95),(R u48 (R u46 Z2333 46) 48),(R Z3915 u8 8),(R (R Z1181 u71 71) u95 95)⟩,⟨Z1404,Z2729,Z4034,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1464,(R u86 Z2783 86),Z4061⟩,⟨(R Z559 u79 79),(R u39 Z1763 39),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4165⟩,⟨Z962,Z2114,Z3665,Z962⟩,⟨Z1251,(R u34 (R u18 Z2561 18) 34),Z3941,Z1251⟩⟩,⟨⟨(R u86 Z276 86),Z1507,(R (R (R (R Z2880 u40 40) u55 55) u64 64) u184 184),Z4082⟩,⟨(R u15 Z622 15),(R u98 Z1841 98),Z3321,(R u15 Z622 15)⟩,⟨(R u86 Z1051 86),(R (R Z2219 u108 108) u123 123),Z3799,(R u86 Z1051 86)⟩,⟨(R u18 Z1299 18),Z2647,(R Z3981 u23 23),(R u18 Z1299 18)⟩⟩,⟨⟨(R u65 Z437 65),(R u86 Z1546 86),Z2946,Z4116⟩,⟨(R Z670 u79 79),(R u34 Z1911 34),Z3498,(R Z670 u79 79)⟩,⟨(R u86 (R u82 Z1114 82) 86),(R u46 Z2285 46),(R Z3898 u8 8),(R u86 (R u82 Z1114 82) 86)⟩,⟨(R Z1388 u95 95),(R (R Z2696 u84 84) u114 114),(R Z4019 u23 23),(R Z1388 u95 95)⟩⟩,⟨⟨(R u15 Z513 15),(R u98 (R u65 Z1692 65) 98),Z2994,Z4145⟩,⟨(R (R Z827 u79 79) u112 112),Z2077,Z3561,(R (R Z827 u79 79) u112 112)⟩,⟨(R (R (R Z1205 u8 8) u22 22) u23 23),(R u48 (R u46 Z2345 46) 48),Z3920,(R (R (R Z1205 u8 8) u22 22) u23 23)⟩,⟨Z1412,Z2738,Z4039,Z1412⟩⟩⟩,⟨⟨⟨Z172,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2793,Z4065⟩,⟨Z594,Z1792,(R u46 Z3197 46),Z594⟩,⟨(R (R Z966 u81 81) u84 84),(R u98 Z2163 98),Z3704,(R (R Z966 u81 81) u84 84)⟩,⟨Z1260,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3946,Z1260⟩⟩,⟨⟨(R u86 Z293 86),Z1516,Z2901,Z4091⟩,⟨(R Z643 u5 5),(R u39 Z1855 39),Z3327,(R Z643 u5 5)⟩,⟨(R u86 Z1058 86),(R u48 (R u44 Z2228 44) 48),Z3816,(R u86 Z1058 86)⟩,⟨Z1343,Z2655,Z3990,Z1343⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),(R (R Z2960 u123 123) u125 125),Z4121⟩,⟨(R Z719 u110 110),(R u98 Z1938 98),Z3517,(R Z719 u110 110)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R Z2323 u110 110) u125 125),(R Z3903 u8 8),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2706,(R Z4024 u23 23),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u15 Z524 15),(R u34 Z1721 34),(R (R Z3015 u90 90) u114 114),Z4153⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2088 u42 42),Z3613,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1216,Z2488,Z3925,Z1216⟩,⟨Z1426,(R Z2750 u125 125),Z4045,Z1426⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
