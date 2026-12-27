import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s1965475 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 136355548954736) (lf 286727) (lf 286727)) (lf 58827026554891) (lf 1679437) (lf 9298276040562678857908)) (node (lf 918828891648401546) (lf 132504104607917) (lf 14564253847) (lf 3342691)) (node (lf 12282159239) (lf 31339772813337) (lf 1941733) (lf 133051376877596)) (node (lf 811043) (lf 532536) (lf 110016824868412175078228012) (lf 126456320278586))) (node (node (lf 4764852231) (lf 8633913990596238000266) (lf 5436399631) (lf 136904768684216)) (node (lf 95667176464522) (lf 63225878437907) (lf 16711884953) (lf 10939924496)) (node (lf 7969822190145161576596) (lf 136902151184567) (lf 127558852591782) (lf 1876003)) (node (lf 1417385) (lf 827469) (lf 1974385) (lf 138551351017536))) (node (node (lf 92919001325703) (lf 26941189316623) (lf 131955422757064) (lf 3293443)) (node (lf 3422773267) (lf 1482805) (lf 68725718605853) (lf 85772107743256)) (node (lf 85232590957988797898440714) (lf 1531963) (lf 136905372803273) (lf 102266258800686)) (node (lf 100616656707719) (lf 15503794375) (lf 64329148555347) (lf 16912449603))) (node (node (lf 13624254603) (lf 62126769446959) (lf 6241853525) (lf 3178821)) (node (lf 954862087250813074) (lf 31339772698647) (lf 720976) (lf 136349643374616)) (node (lf 213014) (lf 16980074669) (lf 130307900334251) (lf 13087719478)) (node (lf 11879653543) (lf 15638077641) (lf 68727329415253) (lf 16241279077)))) (node (node (node (node (lf 1204359) (lf 138555109113976) (lf 1204359) (lf 1204359)) (lf 90068884532266470469812234) (lf 7315628109) (lf 66528305946681)) (node (lf 3154255887) (lf 132503030800529) (lf 118761350283414) (lf 3244397)) (node (lf 396347555212083208) (lf 66524279136297) (lf 57731273252903) (lf 11678277678)) (node (lf 1859747) (lf 12953460897) (lf 132507057873069) (lf 136351925076026))) (node (node (lf 11208302727) (lf 7315234859) (lf 4966629390) (lf 8389558364)) (node (lf 79724190736521) (lf 102816619602099) (lf 51133398278171) (lf 105562780467216)) (node (lf 1269787) (lf 106115288703129) (lf 62129454243913) (lf 15436374118)) (node (lf 1876141) (lf 1745091) (lf 62129655578672) (lf 1597541))) (node (node (lf 110512261177481) (lf 25841342136334) (lf 1728595) (lf 3211543)) (node (lf 14161191059) (lf 12416622771) (lf 8389369885) (lf 100065759117336)) (node (lf 102265051635858) (lf 3959767066) (lf 9150666052579048063144) (lf 11677679662)) (node (lf 127005875364007) (lf 1646665) (lf 134706483716307) (lf 15435874394))) (node (node (lf 11476885643) (lf 62126769446929) (lf 16443416787) (lf 3293509)) (node (lf 1677910035) (lf 30790016876566) (lf 106994141352965631956762658) (lf 95667980976156)) (node (lf 88521223381137) (lf 12953428125) (lf 129758144315562) (lf 126456051843126)) (node (lf 12416589993) (lf 15638012041) (lf 112434676557187076642734132) (lf 16912449637)))) (node (node (node (lf 1335435) (lf 129205167038635) (lf 14832771277) (lf 66528238829624)) (node (lf 122891) (lf 8855234388183685070992) (lf 8120901705) (lf 3309941)) (node (lf 119307817394327) (lf 35737953443865) (lf 56631426072614) (lf 12483584058)) (node (lf 827433) (lf 614467) (lf 139104396091597) (lf 12885639232))) (node (node (lf 13355835527) (lf 11611234445) (lf 925777) (lf 16980549853)) (node (lf 7674638247921714299016) (lf 133602810945683) (lf 50583642456090) (lf 9664503824)) (node (lf 50031738724379) (lf 136902151184553) (lf 66528037642281) (lf 16107462768)) (node (lf 30239724216359) (lf 1745101) (lf 132507057856689) (lf 15704342595))) (node (node (lf 1138699) (lf 96768768688294) (lf 16309199059) (lf 3309861)) (node (lf 12013756563) (lf 1515701) (lf 138553297895628) (lf 13087473688)) (node (lf 10805813403) (lf 102816283967642) (lf 1925227) (lf 128654538260526)) (node (lf 8486322024707362447522) (lf 5973352521) (lf 134156727894226) (lf 16643981402))) (node (node (lf 86321394720907) (lf 132503030849709) (lf 14564368533) (lf 3162443)) (node (lf 3691175943) (lf 101717107859607) (lf 8929260084949279064226) (lf 10469531676)) (node (lf 88521156264080) (lf 16979959965) (lf 68727060930667) (lf 136351656640566)) (node (lf 15637881001) (lf 7181279307) (lf 139104664576213) (lf 133056342933606)))) (node (node (node (lf 873787397950750854) (lf 129204361715851) (lf 15906480269) (lf 136905641107641)) (node (lf 385039) (lf 63225610018867) (lf 16711885013) (lf 3219847)) (node (lf 119307280490633) (lf 101717107974297) (lf 127008828350631) (lf 1597603)) (node (lf 10773348927599370633250) (lf 1663171) (lf 9298240007368016167084) (lf 128655746220096))) (node (node (lf 7305658333200028598407) (lf 1417357) (lf 7583965257) (lf 3187075)) (node (lf 1204243) (lf 133603213598867) (lf 6241869909) (lf 131951059927056)) (node (lf 6107127819) (lf 9150449853405433594024) (lf 132506789404873) (lf 16644333688)) (node (lf 56628003266567) (lf 1630279) (lf 132506990543024) (lf 16241279043))) (node (node (lf 2885902347) (lf 1450033) (lf 1744981) (lf 3178801)) (node (lf 86321931657363) (lf 2007221) (lf 6241853521) (lf 126454038577176)) (node (lf 14832378013) (lf 16980123835) (lf 59380809351210) (lf 138550143057966)) (node (lf 3288670247) (lf 14564270279) (lf 2007157) (lf 15704342629))) (node (node (lf 95118293082253) (lf 106114751783057) (lf 1777875) (lf 3211609)) (node (lf 100615582834823) (lf 101167352037526) (lf 893029) (lf 15369207836)) (node (lf 1335331) (lf 1135012671697289372) (lf 68726792478765) (lf 13087752250)) (node (lf 32438747504683) (lf 99740291233316286277107722) (lf 139104933028021) (lf 133056611369066))))) (node (node (node (node (node (lf 286739) (lf 138554572243056) (lf 286739) (lf 286739)) (lf 58827831861259) (lf 5436448843) (lf 2039929)) (node (lf 918828892453707914) (lf 132503030833297) (lf 1728711) (lf 3211625)) (node (lf 819738705199775878) (lf 66524279136309) (lf 2007269) (lf 136349911810076)) (node (lf 1368227) (lf 532528) (lf 110016824881924623227781164) (lf 128655343566906))) (node (node (lf 2617434119) (lf 8633913991695749628042) (lf 5369315398) (lf 2072701)) (node (lf 95667176464518) (lf 92484965266054652776169490) (lf 136903762026649) (lf 95667175669776)) (node (lf 7969822186296669536392) (lf 101717107875993) (lf 127008761233574) (lf 1335397)) (node (lf 1482921) (lf 11953940565911115726914) (lf 62129722695729) (lf 737347))) (node (node (lf 110512261111943) (lf 26391433527334) (lf 114912656949392) (lf 3326211)) (node (lf 5570256915) (lf 3825639475) (lf 8389369941) (lf 10200834072)) (node (lf 102814874558611) (lf 32439015923739) (lf 136905372803241) (lf 105564793733166)) (node (lf 127005875314855) (lf 13490512007) (lf 63779392733266) (lf 16913031292))) (node (node (lf 10403045515) (lf 62125695688721) (lf 7852466261) (lf 3195205)) (node (lf 954862087519248530) (lf 252231819058266134) (lf 1859683) (lf 138548666662936)) (node (lf 213006) (lf 16980074653) (lf 129207851638955) (lf 12214550582)) (node (lf 12416524455) (lf 14027399305) (lf 68727597867093) (lf 16242221170)))) (node (node (node (lf 1335431) (lf 102816082665643) (lf 14027432139) (lf 66527500640313)) (node (lf 139279) (lf 132504104607889) (lf 1777753) (lf 3309933)) (node (lf 101715094462613) (lf 66524279136281) (lf 57181517660230) (lf 12214255651)) (node (lf 335907) (lf 106115288670369) (lf 139104127639757) (lf 138550948364346))) (node (node (lf 13355786375) (lf 7315267629) (lf 1712209) (lf 8389492828)) (node (lf 88520417992841) (lf 100617462112403) (lf 51133398212635) (lf 9664225296)) (node (lf 1946378259) (lf 136902151184565) (lf 66527500755017) (lf 15704342563)) (node (lf 1876149) (lf 1679561) (lf 62129655382064) (lf 1876163))) (node (node (lf 756688309946753158) (lf 97318524510375) (lf 63228026200147) (lf 3244315)) (node (lf 10403111059) (lf 1482931) (lf 105181121517887267174711324) (lf 102264782405656)) (node (lf 102265051635850) (lf 32438948806682) (lf 8855486620552901755048) (lf 11677769774)) (node (lf 127005338427527) (lf 5436416071) (lf 134706483716275) (lf 15704342618))) (node (node (lf 13624369291) (lf 91882494582086001678942224) (lf 14295916693) (lf 3342661)) (node (lf 1677910023) (lf 30239925518358) (lf 106994141370980030466244642) (lf 100066027552796)) (node (lf 106113677893785) (lf 16980123821) (lf 1062978719843958954) (lf 128655075131446)) (node (lf 11879653513) (lf 8560262142083443769480) (lf 139104933028083) (lf 16913309820)))) (node (node (node (lf 1597579) (lf 129204227498123) (lf 15906513101) (lf 66527433523256)) (node (lf 3154239495) (lf 8855301943827363070096) (lf 5973286937) (lf 3342709)) (node (lf 101715094462601) (lf 66524816023593) (lf 128108608643271) (lf 12885426211)) (node (lf 434221) (lf 680003) (lf 139104396091565) (lf 12885729344))) (node (node (lf 11208417415) (lf 15906218155) (lf 663569) (lf 16980484317)) (node (lf 7674638256168252850316) (lf 102816619585683) (lf 50583642390554) (lf 15369109520)) (node (lf 3959644179) (lf 136902151184537) (lf 108807456308923179341512744) (lf 16241279011)) (node (lf 56628003282983) (lf 1876173) (lf 132506789224625) (lf 15705071722))) (node (node (lf 1812062219) (lf 96768768688270) (lf 14295916691) (lf 3326245)) (node (lf 14161240211) (lf 12416622741) (lf 121510263619740) (lf 10201284632)) (node (lf 14832345243) (lf 12953542837) (lf 59930565173291) (lf 131953073193006)) (node (lf 8486285992611741450374) (lf 7047159881) (lf 134156727894194) (lf 16912449626))) (node (node (lf 95117487743115) (lf 106114751783081) (lf 16443482325) (lf 3162451)) (node (lf 10256632912558071889926) (lf 100617327796375) (lf 8929278099347788546210) (lf 13087506460)) (node (lf 105563922071704) (lf 864793395117523100) (lf 62129722712141) (lf 138550679928886)) (node (lf 15637749897) (lf 7181393995) (lf 139104664576181) (lf 136354877866086)))) (node (node (node (lf 4764803079) (lf 129205167022219) (lf 8707854109071898132620) (lf 136905574121688)) (node (lf 96216999387275) (lf 32439284424723) (lf 14564368537) (lf 83572547584016)) (node (lf 119309428007049) (lf 136901614297269) (lf 127558852821190) (lf 737315)) (node (lf 1384611) (lf 1728707) (lf 8855504637150434525356) (lf 131954281152576))) (node (node (lf 1122313) (lf 1941677) (lf 7583965201) (lf 3195139)) (node (lf 1812127763) (lf 6863008549520194945170) (lf 6241869901) (lf 133050571571216)) (node (lf 6107389979) (lf 9150449853405433594008) (lf 132506789404841) (lf 16912449571)) (node (lf 100617059377319) (lf 6912811079) (lf 132506722107568) (lf 16241942642))) (node (node (lf 5033385995) (lf 35737416622125) (lf 5973385299) (lf 3277107)) (node (lf 99516339658901) (lf 16443154581) (lf 6174736464) (lf 128653061865496)) (node (lf 14832345237) (lf 12550840477) (lf 59380809154602) (lf 102266795671606)) (node (lf 3825606697) (lf 15638012103) (lf 68727597867123) (lf 15705350250))) (node (node (lf 112710479126669) (lf 132504104607919) (lf 14564352151) (lf 3244381)) (node (lf 10268893319) (lf 100617260679318) (lf 958565) (lf 126454307012636)) (node (lf 319523) (lf 1135009372759752860) (lf 68727060930637) (lf 12482986042)) (node (lf 58827026571307) (lf 129206375243915) (lf 136905641074869) (lf 136355146301546))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136355683172466) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 90067113590792198824411146) (lf 6241755211) (lf 66528306077785)) (node (lf 1171471) (lf 106114751733905) (lf 1728663) (lf 3309929)) (node (lf 1253401) (lf 35737953558553) (lf 1892455) (lf 138548935098396)) (node (lf 1400995) (lf 4362534960) (lf 139104396091627) (lf 131953878499386))) (node (node (lf 4764917767) (lf 1417261) (lf 5369315342) (lf 68727262249052)) (node (lf 95667109314694) (lf 92487031301390908245950482) (lf 1117012018828214424) (lf 100065222246416)) (node (lf 7969822190145161576584) (lf 136901614297257) (lf 1908841) (lf 1876131)) (node (lf 1876137) (lf 1646787) (lf 62129722499121) (lf 1597530))) (node (node (lf 92919001391241) (lf 26391433527310) (lf 131955422757008) (lf 3350935)) (node (lf 10134659219) (lf 7852171315) (lf 8389369933) (lf 10939990040)) (node (lf 102814874558603) (lf 3959832618) (lf 132506789159081) (lf 11677491246)) (node (lf 127004935774343) (lf 15503777927) (lf 63779392733234) (lf 827482))) (node (node (lf 11476787339) (lf 62126769446957) (lf 14564368595) (lf 3227973)) (node (lf 954862087519273109) (lf 30790016974886) (lf 63229100089443) (lf 10469269532)) (node (lf 180238) (lf 12953493661) (lf 129758144512202) (lf 12214640694)) (node (lf 11342766217) (lf 15638143177) (lf 112434528969722038816768052) (lf 16643981413)))) (node (node (node (lf 1597575) (lf 96218878664843) (lf 14832738507) (lf 66528238960728)) (node (lf 3154255887) (lf 7084346957107568115856) (lf 8120901717) (lf 3285391)) (node (lf 88520954929289) (lf 35737953542169) (lf 57181517660198) (lf 12215148598)) (node (lf 368675) (lf 106115221553312) (lf 139104127639725) (lf 12885450816))) (node (node (lf 10134610055) (lf 11879686315) (lf 663629) (lf 139104664527069)) (node (lf 97317584773257) (lf 133602945179827) (lf 50033349713947) (lf 13087408144)) (node (lf 3959660571) (lf 136901614280857) (lf 66527500754985) (lf 15704809578)) (node (lf 1026919682631073954) (lf 1745097) (lf 62129386946608) (lf 15435874371))) (node (node (lf 900812294115631238) (lf 97318524477583) (lf 63228026183699) (lf 3178789)) (node (lf 12013723795) (lf 12148170901) (lf 139103053717661) (lf 105563317338136)) (node (lf 102264984453258) (lf 12550824107) (lf 9150634525732254580904) (lf 15369355310)) (node (lf 127005875298439) (lf 5973286983) (lf 134706483585203) (lf 16107044954))) (node (node (lf 13624500363) (lf 106114751783085) (lf 14832836821) (lf 3211591)) (node (lf 3691192343) (lf 101717107957927) (lf 133606435250403) (lf 102265050841116)) (node (lf 106113677893777) (lf 16980123805) (lf 129207784521898) (lf 131953610063926)) (node (lf 15637815465) (lf 1663051) (lf 136905641320661) (lf 128658296356966)))) (node (node (node (lf 1335443) (lf 102816082649227) (lf 15906611405) (lf 136905641238745)) (node (lf 122887) (lf 1466419) (lf 8120901657) (lf 3252619)) (node (lf 101715631349909) (lf 66524816023577) (lf 128108608643239) (lf 12886237248)) (node (lf 827437) (lf 811075) (lf 132507057627309) (lf 15369502784))) (node (node (lf 13355901063) (lf 1450157) (lf 7583965201) (lf 139104597410012)) (node (lf 7674638256168252850312) (lf 133603213631667) (lf 50033282596890) (lf 126453501706256)) (node (lf 6107127827) (lf 136901614182553) (lf 108807751456828358694338600) (lf 16241680498)) (node (lf 30239724199943) (lf 1876181) (lf 132506990739664) (lf 16107044931))) (node (node (lf 2885804043) (lf 96768768655502) (lf 16309182611) (lf 3162411)) (node (lf 14161436819) (lf 16443187381) (lf 138553297895580) (lf 10201374744)) (node (lf 10805813397) (lf 12953542829) (lf 59930564976683) (lf 133052584837166)) (node (lf 8486322021408760414342) (lf 5973286921) (lf 134156727763122) (lf 15435874405))) (node (node (lf 95118293049483) (lf 97318524493969) (lf 16443416725) (lf 3277139)) (node (lf 100615582834835) (lf 101167352135846) (lf 827491) (lf 10469720092)) (node (lf 105563922071696) (lf 1135012671697354924) (lf 62129722712109) (lf 105565599039546)) (node (lf 8560118009301034123400) (lf 6107521035) (lf 134706483601589) (lf 138553901154406)))) (node (node (node (lf 1543626759) (lf 6862972516324592599178) (lf 5436432455) (lf 136905574121656)) (node (lf 96216999387271) (lf 63225878470707) (lf 16711885001) (lf 85771570872336)) (node (lf 6789122479188201341064) (lf 106115288719529) (lf 127558852821158) (lf 1335386)) (node (lf 1417379) (lf 1859779) (lf 9298226494919463764140) (lf 133053792796736))) (node (node (lf 9740205152083657170950) (lf 15906218125) (lf 132505178579089) (lf 3227907)) (node (lf 3422740499) (lf 8929043885775664726162) (lf 8389369947) (lf 136349106503696)) (node (lf 50031738707987) (lf 9150449853405433495704) (lf 136904835915977) (lf 16912769148)) (node (lf 96218610196615) (lf 6912794631) (lf 1085497268139327664) (lf 16643981379))) (node (node (lf 10403029131) (lf 35737416622121) (lf 6241820755) (lf 3309875)) (node (lf 117108525703317) (lf 1499191) (lf 753752) (lf 131951596797976)) (node (lf 8117288054694580748428) (lf 16980074677) (lf 58830449360938) (lf 105565330604086)) (node (lf 7046832169) (lf 13490512009) (lf 66528306159701) (lf 16107044965))) (node (node (lf 112711552966797) (lf 132503030849681) (lf 1777863) (lf 3318163)) (node (lf 12282175639) (lf 1515577) (lf 1876195) (lf 128653330300956)) (node (lf 352291) (lf 1135012671294636188) (lf 68727060930605) (lf 12483076154)) (node (lf 58827831877675) (lf 112163810721930) (lf 9150688575524852891828) (lf 138554169589866))))) (node (node (node (node (node (lf 1138823) (lf 138554706460786) (lf 1138823) (lf 1138823)) (lf 90068884478223274941366282) (lf 7315529805) (lf 66528306077753)) (node (lf 1140973575) (lf 132504104607913) (lf 1630359) (lf 3178861)) (node (lf 48932092846103) (lf 66524816023607) (lf 57731273482311) (lf 11677319203)) (node (lf 1466531) (lf 12953526449) (lf 132507057873101) (lf 133053390143546))) (node (node (lf 9597689991) (lf 3288703019) (lf 5369282574) (lf 8389558380)) (node (lf 360314359609671688) (lf 92487031319405306755432466) (lf 51133398278219) (lf 102264245534736)) (node (lf 7969822190145161560200) (lf 136901614297241) (lf 66528037642343) (lf 15435874339)) (node (lf 1482925) (lf 1679555) (lf 62129655578704) (lf 1876035))) (node (node (lf 110511187435657) (lf 26391433494542) (lf 131955422724240) (lf 3326217)) (node (lf 12013707411) (lf 7852204085) (lf 6241755165) (lf 95667712540696)) (node (lf 85772310036618) (lf 3959832602) (lf 136904835670185) (lf 13087653934)) (node (lf 100617059360903) (lf 1035937878814244998) (lf 63228495937586) (lf 1876058))) (node (node (lf 13624270987) (lf 62126769446953) (lf 14832804051) (lf 3260741)) (node (lf 1237015) (lf 30790016974870) (lf 106993846205060452603936802) (lf 10940022812)) (node (lf 1745010702) (lf 16980123829) (lf 129758144512170) (lf 15369420854)) (node (lf 15637749927) (lf 14564270217) (lf 112434676543674628493180980) (lf 16644874360)))) (node (node (node (lf 1204363) (lf 129204361732267) (lf 15906480331) (lf 66528238960696)) (node (lf 3154239499) (lf 8855301943827497320616) (lf 5973385241) (lf 3277173)) (node (lf 101715631349911) (lf 66524816023605) (lf 57181517430822) (lf 12482723875)) (node (lf 434211) (lf 581699) (lf 130307900154029) (lf 13087801408))) (node (node (lf 11208351879) (lf 1417387) (lf 663625) (lf 16980549869)) (node (lf 6493974569610265067656) (lf 133603213615283) (lf 50583642456138) (lf 9664413712)) (node (lf 6107144219) (lf 106115288604825) (lf 66528037642313) (lf 16107044899)) (node (lf 1368103) (lf 1876169) (lf 132507057856721) (lf 15436636262))) (node (node (lf 900812294652502150) (lf 792729753094504590) (lf 12470512450370236071954) (lf 3195173)) (node (lf 14161207443) (lf 16443154611) (lf 139103053652125) (lf 10201096216)) (node (lf 1286173) (lf 12550824091) (lf 9150666052578913616040) (lf 126455514972206)) (node (lf 6715398561535624495238) (lf 7047028807) (lf 133605898215603) (lf 16241279066))) (node (node (lf 7453250302387237781643) (lf 97318524526737) (lf 16443449557) (lf 3342663)) (node (lf 3691175955) (lf 101717107957911) (lf 8634112179769926238370) (lf 105563585773596)) (node (lf 106113677861009) (lf 16980025501) (lf 1941613) (lf 133053121708086)) (node (lf 12416524425) (lf 6107537483) (lf 136905641320629) (lf 131956831289446)))) (node (node (node (lf 1597587) (lf 129205167055019) (lf 14832738445) (lf 136905641238713)) (node (lf 3154239495) (lf 32439284441139) (lf 12691900403601361141784) (lf 3187075)) (node (lf 101715094446217) (lf 106115288719541) (lf 128108608413863) (lf 1597475)) (node (lf 827445) (lf 1630403) (lf 139104127393965) (lf 126456722931776))) (node (node (lf 13356032135) (lf 15906250925) (lf 7583965261) (lf 3162371)) (node (lf 7674638256168252833928) (lf 133602945163411) (lf 1810525) (lf 128652524994576)) (node (lf 3959644171) (lf 7084382990303170461848) (lf 136905372803303) (lf 16643981347)) (node (lf 56628540203047) (lf 1026937276964864194) (lf 132506990739632) (lf 16107724912))) (node (node (lf 5033287691) (lf 96218677297294) (lf 1089987672217763986) (lf 3309867)) (node (lf 7748434236364146507923) (lf 1482901) (lf 138553297830044) (lf 15369175064)) (node (lf 10805813389) (lf 12953542813) (lf 59380809351242) (lf 136351119769646)) (node (lf 1384489) (lf 14027399367) (lf 133605831098546) (lf 15436914790))) (node (node (lf 112711552835723) (lf 132503030849705) (lf 9003002018649834406036) (lf 3178841)) (node (lf 10268893331) (lf 101167352135830) (lf 860261) (lf 10469810204)) (node (lf 105563922038928) (lf 1135012671697354908) (lf 68726792478797) (lf 12482797626)) (node (lf 1400875) (lf 7181262859) (lf 139104933028053) (lf 131957099724906)))) (node (node (node (lf 2617368583) (lf 8633859947400709554314) (lf 5436432399) (lf 136905573990584)) (node (lf 79174434898054) (lf 63225610002451) (lf 14564270233) (lf 9663963152)) (node (lf 7969714099905612644488) (lf 106115288719513) (lf 1044962122311188646) (lf 827427)) (node (lf 1482915) (lf 827465) (lf 9298240007367613317292) (lf 136352327729216))) (node (node (lf 84122371432583) (lf 1433647) (lf 132505178546321) (lf 3260675)) (node (lf 5570224147) (lf 8929061900174174208146) (lf 6241869853) (lf 138548129792016)) (node (lf 50031738707979) (lf 9150449853405299277976) (lf 136904835915945) (lf 100067235512366)) (node (lf 127005338443943) (lf 12027736542807803314182) (lf 1990771) (lf 16644595832))) (node (node (lf 11476770955) (lf 35737416622097) (lf 7852433491) (lf 3350935)) (node (lf 117110136316053) (lf 31339772796951) (lf 753744) (lf 133051108442136)) (node (lf 1812127759) (lf 12550774941) (lf 130307900334283) (lf 12214362166)) (node (lf 7046897705) (lf 14564335817) (lf 66528306159669) (lf 16108003440))) (node (node (lf 774704907479523466) (lf 106114751766673) (lf 1777815) (lf 3309923)) (node (lf 12282159251) (lf 35737953558581) (lf 1908965) (lf 131951865233436)) (node (lf 417827) (lf 1581121) (lf 110016382146554406048989228) (lf 15369453626)) (node (lf 58827831894059) (lf 128656485138570) (lf 9298262528114529304756) (lf 133057014022256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d0a405c4f90b01 0x1aa2406c26304d2 0x203640686a304c2 0x142a407c4310845) (w 0xeda408c38f072a 0x125436c481387be 0x1b7240bc527102b 0x58240cc801092a)) (q (w 0x1f443c4881b8276 0x205640a87f2903b 0x146a40fc3df0949 0x127c1db482189da) (w 0x2096293860c9047 0xbec413c1e305ed 0x20ae0f3854e9053 0xeda416c40b1025))) (q (q (w 0x1a54344482f8836 0x16061d185810cca 0xbe2418c21704ad 0x1592419c0f9038e) (w 0x9841c248358b92 0x1f3425f86fe906f 0x20ee07a82f69073 0xbea41ec0e705ed)) (q (w 0x159241fc511035e 0x58a420c399073a 0x7fc12248438276 0x211e30585ac908b) (w 0x212e1c2884989c2 0x21360c382b90031 0x1802427c30705c9 0xf5c1e3485185aa)))) (q (q (q (w 0x215613885b690a7 0x215e2b785710f9a 0x216612980670ad1 0x216e10782710b12) (w 0xaea42ec0ed02c9 0x16142da485f8592 0x218e0e4851c90c3 0x1d0c3ae87970a6e)) (q (w 0x1882432c79f0f36 0x17ac2ea48678942 0x1e841ab878a90d3 0x21b619481ac90d7) (w 0x21ac1b683630ee9 0x21be2a0861a90d7 0x62438c2870719 0x6238ec7a50e3a))) (q (q (w 0x623e1c73d0f86 0x6238ac78f0e2a 0x19aa388c7790e22 0x21ce32983a30c8a) (w 0x208a436c32f10d9 0x72412848238936 0x52c007814890eb 0x52e39280188293)) (q (w 0x18d2392c295068d 0x6243bc5010a06 0x94a43cc7610e1a 0x72417d487b841a) (w 0x21fe250861e90fb 0x21b2440c1e70359 0xd541ac87eb0e7a 0x1c341aa886c9107))))) (q (q (q (q (w 0xe8a386c75b0ece 0x1cf40d6486d8cc2 0x1914329473d8fd6 0x17ac30f46458332) (w 0x140c2f788808ca7 0x22060c1861f0c42 0x13f4442c5030ba5 0x222610b8250910f)) (q (w 0x174a445c2170ad1 0x13b42b3488d8bd6 0x22460e48254911f 0x16e2449c5eb0c35) (w 0x14ec29048958b22 0x7242904897837e 0x226e0e482569133 0x22763cf85270f35))) (q (q (w 0x227e1cb839d0a45 0x228638487470031 0x1742451c2cd01c5 0x94a452c4fd0a06) (w 0x214c2dd48a7842a 0x74e0c181d29153 0x1532455c1e70b75 0x22b62dc85b707c2)) (q (w 0x22be0dd827304a9 0x22c627f85030c39 0x22ce07a82b305ed 0x22d61ef83e50b75) (w 0x22de117823b0ad1 0xcea45cc1ff0691 0x2ba19dc33d0346 0x74202fc05f00ca)))) (q (q (q (w 0xb441bd433d83c6 0x22f62dc87fe9177 0x18da45fc5010b39 0x1432688c18d2e) (w 0x7ec10088c38332 0x17762ee8610918b 0x38a463c4950c21 0x18dc002447188e2)) (q (w 0x8b411046378c72 0xc1418386e08c73 0x7460c181d09193 0x232e0d081a306f5) (w 0x233639f83070e85 0x18aa467c1b70491 0xc2c46348d18ade 0x62427e84f091a7))) (q (q (w 0x1a4035856c89e3 0x23562b7862680d3 0x235e03280670ad9 0x159a46cc3070709) (w 0x176431a48db8b0a 0x237e10b825291bb 0x18d221dc43b0b59 0xc1c3df48e18b0a)) (q (w 0xa742e348e38f1e 0x239e23785fc91cb 0x23a6117823504a5 0xd1a475c1e104a5) (w 0x7fc2ad48ed853a 0x23c613a825491df 0x16d21f3c3e703e9 0x6dc17248f38a72)))))) (q (q (q (q (q (w 0x23de2b785b491eb 0x19ce33086970ce5 0x7d2338c6970ce1 0x1ae247cc3dd07b6) (w 0x98447dc75304be 0x203447d48fd847e 0x23fe2b8862a91f7 0x16aa480c30b0f3d)) (q (w 0x11b41db49038ae2 0x176c30d879e920b 0x7b42a649078bb2 0xcfa484c5b50b72) (w 0x119c1db490b8342 0x188416a85fe921b 0xb2419b490f8c36 0x187c0f8854a9223))) (q (q (w 0x78c0e949138c36 0x245e17d891585ee 0x1b1636886c50031 0x198248cc2d10719) (w 0x19861d180051182 0xa6e14b829b1185 0x230631882d90c01 0xbea0cdc19b0031)) (q (w 0xad41a8491b856a 0x21ce4398198923b 0x18d248fc2590b79 0x13f4277492188de) (w 0x69402483b689df 0x13541d884d68093 0x8440f181ac89ab 0xd4417b82fb05a2)))) (q (q (q (w 0x11cc2e844d7856a 0x151c24e861a9247 0x186c0f8861e8a8f 0x3fc0808018924b) (w 0x24a615a85d6924f 0x12ba495c5db0c21 0xfd4330492d897a 0xf5c290492f87de)) (q (w 0x13b42e8493187c2 0x167620a859c9267 0xd0e2ae83430b8d 0x155a49ac2870b6d) (w 0x14dc2dd49378ae2 0x24ee09d84b29273 0x184c12c85250b75 0x12ca49ec315070a))) (q (q (w 0x167249fc3f3025e 0x25062dd85b5046e 0x6b24a1c3f30ab9 0x72c0df8019041a) (w 0x251e0458162928b 0x184a4a4c12d02c1 0x13a4a5c527092a 0x253605b80b3004e)) (q (w 0x95a4a7c4bd0965 0x2640b148eb91d6 0x254e15a85d292a3 0x10e629484390b4d) (w 0x137a4aac4310b55 0x16242a749578862 0x17d42f681ad12b3 0x6b430f895892b7))))) (q (q (q (q (w 0x174c23282ad05da 0x79c1db895b0ba2 0x256e21885a692b3 0x73c4ac85390ea6) (w 0x146c291852503ce 0x13b43a3874d0e12 0x12f431249598ade 0x17642f8875912bb)) (q (w 0xf042e883b712bf 0x15bc3a489590906 0x1d342b6856707f6 0xaea4acc4ed0e8e) (w 0x17442eb821b0bea 0x3c38484ed12b2 0x122424d86c692c3 0x4224b1c0e701da))) (q (q (w 0x258c36384950616 0xd9c2cf41098e7e 0xe3445b828b035a 0x1bc03981ac92cb) (w 0x175c2ea85610bea 0x259e14a82e680e7 0x1144b288cd00e6 0x1c24042808b0d46)) (q (w 0x59439f83b10e9a 0x42424d8489021a 0x25841e389630076 0x175201dc73f0e8e) (w 0x1224237807392ce 0xc2c007810301da 0x582084c73f0d8e 0x374086c6e9025e)))) (q (q (q (w 0x49c0b4810c92cb 0x11cc039496592ca 0x43c086807102ba 0x1cfc4b282fd0216) (w 0x1224089803a80e7 0x25841e381090936 0x22c0b2403b8e8e 0xec03986a3021b)) (q (w 0x1cfc24d848912c6 0x25841e387490212 0xa2c3a1403b8e8e 0xb242c481ac80e7) (w 0x126430f89251226 0x1c24084c5ed0baa 0xec3ab41138e9a 0x58201dc9610226))) (q (q (w 0xec094873f12c6 0xee4b08747078e 0x4262f689330211 0x214374807100dd) (w 0x251c0b184bf0d46 0x174409d856109ba 0x122426b846f0e82 0x44e3a4874d0e12)) (q (w 0x44a26bc21b1239 0x58407384890916 0x1d2426b87410276 0x44e01d8747078e) (w 0x167c0e1853b0a39 0x84c2fa85f1035a 0x1c2427689590ba2 0x13822fac3b10e9a))))))) (q (q (q (q (q (q (w 0x19ac1d18959885e 0x190c26e865f0976 0x1b1c07580e9000a 0x39c244848b0936) (w 0x11643a587070e8a 0x44c09481610e92 0x17d40288747078e 0x10c43a9403b8076)) (q (w 0x12f43ac858509c2 0x12dc26e411389ba 0x17c431387588beb 0xec2af85d10bb2) (w 0x1d34084403b8ade 0x15841a841098e12 0x1d04094884d0bae 0x1d244b1881b02c2))) (q (q (w 0x25863a3803b078e 0x15b442682330439 0xf1c24449638bae 0xadc2ea846f124e) (w 0x258c27689610e7e 0x1c243a3803b0032 0xec43a3803b07fa 0x25861b186e88077)) (q (w 0x258e25e84bf0eb2 0x7044b2c32305f1 0x25a6089874892cf 0x22c22080b10d45) (w 0x58c2c48237047a 0x1d04156813b035a 0xc44b3891b05f6 0x1224363802b006e)))) (q (q (q (w 0x249c4b4848b092a 0xec43a3874d0e12 0x8f63a4803b000e 0x2c405a81690105) (w 0x1a8c2c481ad0512 0x10ac21884330ea6 0x1c244b182af09be 0x37c09140838e9a)) (q (w 0x175404182bb10be 0x1224015803112be 0x122c24a86c701f6 0x1c243a4823d0226) (w 0x2400383b10ade 0x19ac1d1403b8076 0x37e09086c68107 0xee084803b0ead))) (q (q (w 0x1872084c0fd0d8d 0x86c42641138a86 0xaec007821c847b 0x249e49e87428cd7) (w 0x18824afc2c90c3d 0x17643124969864a 0x25b63ac85d112d7 0x244c4b7c48b09b5)) (q (w 0x149c2d349718e9a 0x10c44b889738eae 0x1d3c3a9896d0b96 0x161c2b78759097a) (w 0x1d1c01d83b70b16 0x25ac2ea496d8e9a 0x1d642b784bd12da 0x1d1c01d83b70b16))))) (q (q (q (q (w 0xcc0e9496b8e9a 0x25c617a82f712db 0x25b24bac13b0695 0x25b617a82f70346) (w 0x19aa4b5c96b0e91 0x147401b81c3047a 0x6b4300853f0a36 0x17442eb856d059e)) (q (w 0x162c2c7896b09da 0x1c2401d83b7081e 0xeda01dc7470e9a 0x25ca335c58708a2) (w 0x12f431285d91226 0xedc218858b0eb2 0x1d3422884790e92 0x1d3c01d856f0e8e))) (q (q (w 0x19f4348496b8ea6 0xb1c1d185e70cd2 0x169c3068613086e 0xbe221cc5270872) (w 0x19ac4b5497383d2 0x25ae01d874d0e8e 0x18824bbc0cf05ed 0x14fc28e897983c6)) (q (w 0x146c292895a92f7 0x70c28e497d8906 0x199633283a292ff 0x25ac276856f12f9) (w 0x174a4b5c03b0ea6 0x20ac291497d8596 0x14dc30d482b8a36 0x1d34335896a9303)))) (q (q (q (w 0x18d201dc03b0e8e 0x10c44b7466b8bd6 0x260e30c82f692d7 0x137a4c2c3b90911) (w 0x11fc4404987897a 0x262e24584dc9313 0x19ac489898d896e 0x10c44c387590bd6)) (q (w 0x1d4c3a6803b0e92 0x26462ec8628931f 0x18844c9c1e70a95 0x17bc15685d4932b) (w 0x19a633483a2932f 0x18024ccc4e30ba1 0x266e2e885d7059e 0x136c41284b711b9))) (q (q (w 0x2676218898691bb 0x12344cfc22b0b01 0x23742d385ad0922 0x1d64293874b0e8a) (w 0x1d3c20087530862 0x1d5c3a4899d0aa2 0x1d1c1db898f0ea6 0x6b246ec03b0e9a)) (q (w 0xb2c45b85b50a86 0x19ac2ea840d0822 0x12f426e498f8bd6 0x23744c787591343) (w 0x1d3401d8747076e 0x22c21249a38e12 0xfb44d3c433134b 0x8b414185690d46)))))) (q (q (q (q (q (w 0x16d42dc8543035a 0x17524d4c74d0e12 0x10ac4d485ef12be 0x1d644d1848b130e) (w 0x1d1c1db88dd131e 0x257e384874d0076 0x1d024c7c2cb0ba9 0x258609d812f12c2)) (q (w 0x22c4c3875902c6 0x2424215843d0d46 0x1d1c1db803b12be 0xe8a46ec8dd0e9a) (w 0x23743a446738ce6 0x257e1c1874291bb 0x26a44d1c42b130d 0xb243a689130076))) (q (q (w 0x17b42ea84990c3e 0xfb449d49a991ba 0x12dc1b088b70e82 0xb240d6803b0cd6) (w 0x126449285d50c3e 0x1d3438488dd0bda 0x26ac4d487589357 0x20943a949a98e92)) (q (w 0x37423b49ab8e9e 0x159403683fc88ef 0xc5408449ad8ace 0x1d62084c743119a) (w 0x12dc25e89af8c6a 0x26ce4ce87529363 0x137a4dac0e70911 0x26de3ac8635096e)))) (q (q (q (w 0x26e63a984311366 0x24242158987136d 0x24224dbc74d1372 0x17c43ac89b31346) (w 0x23744d48749136e 0xd1246ec03b0e9a 0x8bc10e49a3852a 0x159403689a9869a)) (q (w 0x237444784ed0bae 0x16d2384c7090076 0xee421348dd8a6e 0xbdc01982f4936f) (w 0x26ee190861e9373 0x228a278c39d09e1 0x62427748a3818e 0xafe0c382be89df))) (q (q (w 0x17f20e7c183039d 0x140c2ff45fd8a06 0x13ce0c484f28bff 0x115a15ec1870579) (w 0x61410e44578736 0x8860c28220843b 0xff210fc185043d 0x60c0ea43fd8732)) (q (w 0xf1e1cb83c683ab 0x214215dc1870575 0x140c30048518a06 0x88e0c282228c03) (w 0xffa2cdc5010b35 0xe6441643ff8732 0x152627f8548905b 0x153a2a5c4ff0a95))))) (q (q (q (q (w 0x14042cf454f89fe 0x166628085988b3f 0x217a2a6c4ff0a99 0xdfc47d485f830e) (w 0xcf60c1833c91f7 0x18e2473c50311cd 0x11cc4604639830a 0x26a60c389a89183)) (q (w 0x14ca103c17d040d 0x13ec2f3453389ee 0xefe1c783be8bcf 0x8221fcc39107f1) (w 0x13dc29a420982fa 0x17a627d85e88a6b 0xa9a2f2c4fb0bc9 0x5fc15242a782fe))) (q (q (w 0xa8e0bf82a2854b 0x15fa2c1c4f90b05 0xe4c227457f89f2 0x8160be8204889f) (w 0x139a274c18109d1 0x60427544e78302 0x1c3618f870c89d7 0x214a4b3c0f912cd)) (q (w 0x6144a24853872e 0x23160be88c4928b 0x22a2497c391125d 0x190400248a9872e) (w 0x190e32180048c83 0x1231dc63b0009 0x18fc002463d8c7a 0x18fe3268198800b)))) (q (q (q (w 0x662326c64f0331 0x198c1d141998ca2 0xe8e33383a28c9f 0x18ea328c6970ca9) (w 0x1a64326463b8d32 0x193e34c864e8c9b 0x199231ec6950c79 0x1a3400246558d2a)) (q (w 0xe8e34683a2800b 0x19a2320c67d0c81 0x197c32346638cfa 0x190e32f86428c8f) (w 0x620c1c1830031 0x62400c419f833e 0x5e60bc80188313 0x620c2c1850031))) (q (q (w 0x67400c4187830e 0x197e3918018833b 0x62332c7290031 0x1cc400c46678e6a) (w 0x19f637380188cd3 0x62346c7390031 0x1a8400c46958e5a 0x2e00581ac8033)) (q (w 0x6b2008c0110359 0x1c640d64015802a 0x13a61ca84e8835b 0x13aa273c39509cd) (w 0x13d427444eb872a 0x139e27a84e689d3 0x52a275c4f509d5 0xe74277414b8f56)))))))) (q (q (q (q (q (q (q (w 0x13ce27e84f28d2f 0x62234cc5031181 0x1c5c0bc4189873a 0x197e3d4865e82f3) (w 0x19920d6c7ab0359 0x1eec33346658f5e 0x19a63db86688ccf 0x1a3233ec6f30cf9)) (q (w 0x1ecc34a468d8f7e 0x6635680188d2b 0x8dc0d0854d0b75 0x217a350c909117e) (w 0x13bc2e846e785de 0x4400581868de7 0x1c661f984b48e2f 0xfcc25747238276))) (q (q (w 0x1cb620a85b88e53 0x21ca398c3f31275 0x87a39ac52b0a5a 0x1c8a10fc351045e) (w 0x190432e47398892 0x1eae2c889088f53 0x175a3d7c4671245 0x22fa460c5d308d2)) (q (w 0x248e2da85bb046e 0x12ca2cdc23b0b35 0x130431549bd8262 0x27061dc882a937f) (w 0x24fa4e1c5ed1301 0x11244cc49c58982 0x271e27185569333 0xbe24e4c6010ba9)))) (q (q (q (w 0x9641c249cb839a 0x5400588a0939b 0x11242ea49cf8022 0xbdc0e1833e93a3) (w 0xc2c30849d39236 0x22c21a842493ab 0x27661f9875093af 0xe0a4a0c5371281)) (q (w 0x14dc2dd89db84b2 0x277e1e288a093bb 0x24ba4f0c1e105e9 0x12c4259892f889a) (w 0x27961dc842293c7 0x5824f3c56f0c49 0xcc44e749e981da 0x18a24f5c74d0656))) (q (q (w 0x15bc2b249ed8bb6 0x27c618a838093df 0xbf4084831501bd 0xbc0c140df8e86) (w 0x1a16331868493e7 0x1a2a4fac12f02c5 0x14ca2bfc57f0cc6 0x21ca299c64d0d06)) (q (w 0x169a2bdc57d0af6 0xbf41c0464d8ae2 0x1a2e2cd86348d07 0x187a4fbc5890b6d) (w 0x27e631482fd0bb2 0x26be2ec85db135d 0x17f631a82d90bf9 0x17c44d8803b0b35))))) (q (q (q (q (w 0x166e3a3874d076e 0x1d4c218875509b6 0x27f633683be93f7 0x109429780210c9e) (w 0x27fe218860d101e 0x1d4c3a2874b0972 0x1d5c4d585050802 0x10c426d874907e6)) (q (w 0x28063a489fb0ea6 0x159441583fb13bd 0xec38484ed08aa 0x1d344d58a010ea2) (w 0x1d244fd87550eae 0x2cc042842493bf 0x1d0c12c88fb07e6 0x104c1b685ab0ea2))) (q (q (w 0x1ba42b784190b16 0x10c426d84bf1362 0x258425944198ea6 0x2806206856491f7) (w 0x27ec4ef85d90831 0x276c2db49df8e92 0x280e042842893f7 0x258c1b8821d0acd)) (q (w 0x12fc4d886e90b92 0x281e1f684ae940b 0x28262ab82290b05 0x27ec3a14a0b8aba) (w 0x12fc374859106da 0x283e2b789c6941b 0x17c422889b10ba2 0x1d1c5068a11876e)))) (q (q (q (w 0x17c42e84a138e9a 0x16442ab83b709c6 0x112421585b50ade 0x149450984af09b6) (w 0xfcc3a687470c1a 0x273e3a689ce9427 0x1d0c4e7853b13f5 0x26c42f9836d06e2)) (q (w 0x27ee25f86e90b22 0x28463a687471422 0x1d52339c673089d 0xfec2b24a139426) (w 0x28164d88a050b92 0x1724484841111c1 0x281c2b24a1589da 0xedc5028a15140f))) (q (q (w 0xec384844908a2 0x1d343a38a130ea2 0x1bca509c7550eae 0xedc1f984511422) (w 0x26c447085910ea2 0x13743a68747096e 0x1d244ef8a130bb2 0xefa379c7550eb2)) (q (w 0x109440789df8042 0x89c1a44a138862 0x177c4b181990e82 0x170a50ac7070e96) (w 0x12ac2738a15094e 0x19b433f8a1307e6 0x14c4297864f0cc6 0x1d2c2d385ab0a4e)))))) (q (q (q (q (q (w 0x10c425c84bb0e8a 0x18441b680de942b 0x26c42fe89af08ea 0x16fc50a856f135f) (w 0x12fc37484b70eae 0x15404a8660942f 0xee42118429085e 0x170430685250a36)) (q (w 0x1d3c4b084b5089a 0x15bc2ab855b09ca 0xfcc38387450e96 0x1d1c2df855109e6) (w 0x1d5c2df89ae8b83 0x258625f86e9096e 0x17062c285c10ea1 0x12e425d875712c2))) (q (q (w 0x136a4b0ca170ea6 0x258426e49af8862 0x13942ab49618eb2 0x15bc2c2875107e6) (w 0x1d244b086f2942f 0x25861c087428de7 0x17f423a836d01be 0x1ba425b87571362)) (q (w 0x13944ef40df897e 0xfcc2ab84250846 0x28543a985850ea2 0x1d5c2df80df0ade) (w 0x12ec26c864f0cda 0x123424887450e96 0x190c3374a198eae 0x284c22680530042)))) (q (q (q (w 0x12bc259880f084a 0x133c1db4a1b8862 0xfcc47d4a1d899a 0x287e2c288fb8ea2) (w 0x1a8c12c828b12bd 0x137c21584330b72 0x2886224872892bf 0x255c3a98a1f12bd)) (q (w 0x281a50fc7491432 0x288e38484ed0892 0x11444e3c9c70ba1 0x1d441db83f30be2) (w 0x1d1c2b7803b0b22 0x255c3a9895f0e9a 0x1d6450f87550e92 0x203c28385a6944b))) (q (q (w 0xfcc513c5571426 0x12442b7803b0ea2 0x281650287089453 0x662515c7550b36) (w 0x289c2ba8381061e 0x75c515875107e6 0xdb41b889cf0e86 0x1d4c51489b10be6)) (q (w 0x1ba426c87550e0e 0x198c327866d097e 0x12343a2874b0976 0x114423b4a298922) (w 0x164450244778be2 0x4240f98124940b 0x273c1c082fd141a 0x1d0c1b889b10be6))))) (q (q (q (q (w 0x12fc374859106da 0x1ba45148477076e 0x1d5451284b7097e 0x1bcc24a86c7143e) (w 0x1d243ab874d0e8e 0x25ac3a944778eb2 0x1d4c50a87568de7 0x26c423785fc92d7)) (q (w 0x12dc2df896b0ade 0x10e42ec89fe92d7 0x1d643a2874b0832 0xec3a883f30ea6) (w 0x10663aa87570ade 0x1d441a481f7111d 0x1d2c4ff83f30956 0x141425c84bb0e8a))) (q (q (w 0x25960e189648873 0x1d042ec84391355 0x166c20c89631362 0x12ec25c896b0eaa) (w 0x1d643ab87530de6 0x11b449044198916 0x166e14189ce8873 0x17f2379c98b08ed)) (q (w 0x1d5c2df85c10872 0x11944e345c18916 0x1d441db83f30be2 0x1d1c2b7803b0b22) (w 0x1d643aa87490e9a 0xbdc0fe89a29243 0x183429586630332 0xbf4466830f0212)))) (q (q (q (w 0x75c3a787510c22 0x273c4fd8a050e86 0x17cc1db837106da 0x26c421c87410bb2) (w 0x17043aa892112c6 0x12ec25c84bf0dd2 0x122c20c86f3096e 0x1d2c3a6874708ee)) (q (w 0x1d243ab87070e8a 0xd0c25a44198eb2 0x108c33689de8687 0x124426c864f084a) (w 0x14ae2ed862488ef 0x14c42d681db0c1d 0x1bce25e89ec8b83 0x170c30884a708ed))) (q (q (w 0x66427385df061e 0x14bc13286630cfe 0x169c2d585270a62 0x248625c84bb0862) (w 0x25ae3ab86f30831 0x5a43a1880d1095 0x125437486c702d6 0x212e26f84e1097e)) (q (w 0x212c3798a190eb1 0x122c4ab87570862 0x24841b687429347 0xeb42df85fd0ade) (w 0x12dc218884b12d6 0x1d644ab84bf0dd2 0x1d1438387570de6 0x7640cc49218e96))))))) (q (q (q (q (q (q (w 0x209428685ad0bbe 0x284c2ba852709ca 0x24841f98431144e 0x193c331866d1346) (w 0xf244ab84bb0972 0x1d2c218884b12d6 0x7663ab87070e8a 0x1d622bac58512bd)) (q (w 0x1d5c3a9857513da 0x744f145758ea2 0x1ba4097816102c6 0x137c21986a302d2) (w 0x146a490c7070e96 0x282a4b5c3c10a72 0x10644b5874f09ca 0x16fc2a884f30ea6))) (q (q (w 0x25432149a38e8e 0xfcc4f689a29357 0x10b432a86890eae 0x1b1c490857509be) (w 0x1d2c248848d092a 0x15d63ab81d90e8a 0x1372344c52511ed 0xfcc23b45758aea)) (q (w 0x1d2c2c28a170ea2 0x1d6425c84bb0e8a 0x22c4214477897a 0x5a43a086a31243) (w 0x12f43ac80df12c6 0x1b1c24584bf0dd2 0x16fc23b8757092a 0x7643a985750eae)))) (q (q (q (w 0x5b449386c681bf 0x10ac21986a302d2 0x1d3c4b5841909c2 0x1d1c2c28a1709e6) (w 0x11de3ab87590b7e 0x5a420c83ad0bf9 0x1d6427084330d46 0x16e449e8072924f)) (q (w 0x138421584330d46 0x16fc23b89270d8e 0x12fc37484b70eae 0x7643a98575097a) (w 0xf0428d407381be 0x1d4a0ecc4ed01bf 0xeac4d6447792ae 0x4d433a844e8aeb))) (q (q (w 0x137c21684b30746 0x1d143a583f30e52 0x268e276896a924f 0x24b44a780c3089d) (w 0x19fc275850b083a 0x10b41d186630cea 0x1d2c312860509be 0x16143ac856f0e8a)) (q (w 0x1d4401d89a30e9e 0x1d54248848d124e 0xf6c1eb85b4889f 0x11dc227895e89d7) (w 0x16da227c75700e6 0xea302c5b907c2 0x277c21146759346 0x15d45114927884a))))) (q (q (q (q (w 0x13722bac74709da 0x13b42b2444f889e 0xd1409e82a492bf 0xc1c0cc82270692) (w 0x75c1c08383061e 0xdbc3a08743139e 0x1c1c4b1837106da 0x12f43ac84bf0dd2)) (q (w 0xe8c32d866300e6 0x1d143a587570922 0x268e22784b90976 0xfcc3a881d90075) (w 0x14bc327866d124e 0x1d2c2b785a70a4a 0x203a0ecc74f0e8a 0x26b41f683ab1382))) (q (q (w 0x249c4ec84ed0aca 0x1d343a3874f03b2 0x19b43a984310eae 0x7663a2874b0c9e) (w 0x14be30982c70bcd 0x1a3c0ec8527104a 0x212c20c83c90746 0x1d143a587530862)) (q (w 0x12f425c84bb0eae 0x268c0398755089e 0x106622885d083b3 0x25ac50845e788de) (w 0x1d441f9855709c6 0x12f43ac856f0cea 0xf040e185208cdb 0x18441db853b119a)))) (q (q (q (w 0xdbc2ec85f1139e 0x19b44d8837106da 0x12fc374874d0e8e 0x1d5c25e875913f6) (w 0x7644d180730eaa 0x17c420c466d889e 0x14be297860c8833 0x19d63ac836d12c1)) (q (w 0x127c0b480470249 0x1d0c08483150d8e 0x1a8c33a836d05fa 0x14bc28384230866) (w 0xedc1e483a30d1e 0x13bc1f985570832 0x15bc2c285910ea2 0x1d143a5874d0e8e))) (q (q (w 0x1ba425c84bb0eaa 0x1d3c25e8759097e 0xe0c215891e8213 0x1d0c306852509c2) (w 0x4244d8836d0bb2 0x1ba43ab81d90cda 0x113c25e8759097e 0x174a039c9a300e6)) (q (w 0x8d42db41098be6 0xe8e21884e083b3 0x132a227c36f139d 0x1742265c6550cf6) (w 0xa2c1c645078892 0x16b4204899e8a5f 0x19b629386558b4e 0x872039c0730e91)))))) (q (q (q (q (q (w 0x228c0914675845e 0x148c1ed851c8cf7 0x1804428896c8d1f 0x161441a88e08d8f) (w 0x257c20689ac8eaf 0xb2c15e482589da 0xf94430483586a2 0x1824314484b87be)) (q (w 0x1594108859e919b 0x16442fe491f8ada 0x267e15a82f492db 0x49409380c501c5) (w 0x268e0fb8344818b 0x137a4e0c5d90c39 0x27664ee89c78856 0x16e229ac6850a69))) (q (q (w 0xdc0e746858516 0x277e2c8863493bb 0x277628e89dd0a35 0xbec17c82c9057d) (w 0xbf4245861e93c7 0x110a4fdc38109ba 0x16dc2da81e90b36 0x28162a083b693ff)) (q (w 0x282e24e8499076d 0xe3206fc53d01bd 0x10444094a0d8666 0x1504487481388da) (w 0x7a44e74a11875a 0x16dc2fc8621046a 0x284e2c288e10a6e 0xeda50ac2d1139d)))) (q (q (q (w 0x122c1d14a178b16 0x16d421584e09433 0x287e24585850a6e 0x1d0a511c3330c41) (w 0x7a41c289cf0502 0x289617e860504b2 0x187229ac1dd0a69 0x27fa513c5f90636)) (q (w 0x17642fd83b113ce 0x14dc4c0890f0c42 0x27ba514c7590e9a 0x284451449ef87da) (w 0x1d243ac84bd0e9a 0x145c2444a2980e6 0x188430f82f908d2 0x187a515c32701fa))) (q (q (w 0x11242444a2d8636 0x28c616c85fe945f 0x1d243ac8a291365 0xec446889ac9453) (w 0x27e41c24a338e8e 0x16e412c828b0e86 0x1d1c51983b70b0e 0x1d4c21584bd0e9a)) (q (w 0x261c21986a30862 0x1d4c508874900e6 0x28a427889870862 0x1d243ac80730e9a) (w 0x28a64bd89ce9423 0x14dc2da84b7138d 0x284e03985851426 0x2582227c925089d))))) (q (q (q (q (w 0x14fc31082fd13d6 0xdc422785f9139e 0x1d4c4ab84bf0dd2 0x1cc3a48a111426) (w 0x16dc0f486209427 0x2582519c5850a86 0x81c1a44a358662 0x1a1c1fa84ab0ca2)) (q (w 0x169c1dd880b101e 0x99431085250caa 0x1d2c1c0838305fa 0x10c425c84bb0e8a) (w 0x202e02281248cab 0x1d041b686550e85 0x273c519875312c6 0x1ba41b8844f0bf2))) (q (q (w 0x1cc3118551097e 0x284c3a787491422 0x8b42fc89ce889f 0x102c20685b911c2) (w 0x28cc2b289ad0ace 0x113c23b87470b0a 0x1cc5088a1309e2 0x11de218864c889f)) (q (w 0x198232ac7510ea6 0xef41dd80590aee 0x1394285855d0aae 0x253c32a85370e9e) (w 0x1d2c394844b089a 0x1d5403987070e8a 0x1d2425e875107e6 0x27fc3a946558a4a)))) (q (q (q (w 0x17ec312856f0ae2 0x18841d683b10bb2 0x1cc3a6890f0c36 0x19543a484bd0ea2) (w 0x273a32ac44f0eb2 0x12fc374836f06e2 0x26bc1e68a1a8dd3 0x14fc3a9880f0dd2)) (q (w 0x1c1c3a285050a6e 0x1d4432a83f300e6 0x243e3aa8749089e 0xd0c101844d0c85) (w 0x12e44b180830e82 0x1c1c3a2874b0976 0x4ec10242038aba 0x113402c86410cae))) (q (q (w 0x8a410187290966 0x15742ab83bd0776 0x243c3a784e50a16 0xfcc3aa87070e8a) (w 0x14943a4844f0ea2 0x8a62c98a28840b 0x16ac2d383cf0a69 0x8a43a98431101e)) (q (w 0x180c3a2874b0ade 0x10ac4f242298a0a 0x147a1a1c5b50a36 0x203c1dc86e903c6) (w 0x17e411483430ea6 0x12e425d861b0c42 0x1cfc19089608453 0x176417e85c5053a))))))))) (q (q (q (q (q (q (q (q (w 0x258c3a0861b0c42 0x1d54114874f09ca 0x1d441f9874709e6 0x1cc32a8749089e) (w 0x113c47d4205840a 0x81632a82050e92 0x2682114c44b125d 0x1d2410283438916)) (q (w 0x1d4c37489ae889f 0x1d2428fc5370a7e 0x113c3ac82050916 0x2864102453580e6) (w 0x195450f87528cab 0x113c3ac820500e6 0x10c443087528cab 0x11f428d47078856))) (q (q (w 0x14d432a84f30e7f 0x137229ac2050e8e 0x1d1c505858b1362 0x18543a4848b0e9a) (w 0x1cc102844f0eb2 0xeec10184dc8cab 0xfcc272850b077a 0x1d3c29286550ea2)) (q (w 0x1d543a4848b0a6a 0x1c1c2704655840a 0x814245844f0eb2 0x262c102444f8caa) (w 0xef41dd8202840b 0x80a32ac4e507e6 0x10a4288842f003e 0x139410286550846)))) (q (q (q (w 0x1d3c227875107e6 0x7e3aa87490a6a 0x16e2101c9830ba5 0x17bc51642058856) (w 0x16e414186a2889f 0x277229ac42b0866 0x3e44e5465592f6 0xd0e1a1874881f3)) (q (w 0x1c1e2f782af0ba9 0x19aa1a1c3430eb1 0x1d1c505858b0bea 0xd0c039848b0e9a) (w 0x122c28f48fb803e 0x1ba228fc34300e6 0x187417e898b146a 0xd0c03985eb0a3e))) (q (q (w 0x11e42e8451f803e 0x1d1c28f84ef0dd3 0x7c1a180730bd6 0x23da1a1c74911f6) (w 0x12f426d86250856 0x1d4c29b89810bb2 0x12f41a18073135e 0x1d442b785748a3f)) (q (w 0x1d4c21884770b4e 0x7c03985250a6e 0xf3421145a7897a 0x116c0618673085e) (w 0x1ca42bb88fb929e 0x15bc2ba875107e6 0x1d2c30d85d90c4a 0x1cc00f85bf0e8a))))) (q (q (q (q (w 0x169c28f84bd0686 0x141e28387288a3f 0x1d62277c75109de 0x107426f45759366) (w 0xfb42b284e30a16 0x1c2401d8449095e 0x1d1c2ba854109de 0x1d3c25e8073003e)) (q (w 0xee29287590a3e 0x1c2422485c9140d 0xfcc47d8728883b 0xedc200841d0ea2) (w 0x15bc4ab87530a82 0xec2ec85ed0c4a 0x1d143a5874d0e8e 0x12f4039801f0b7e))) (q (q (w 0x1d6201dc7591342 0x289420e44af933a 0x7c03985ef097a 0x116c1e68672883b) (w 0x166a28fc4db0846 0x10cc2de86a303d2 0x253c061851f0856 0x1d441f987290aee)) (q (w 0x15bc2578753083a 0x18842ec85ef0c4a 0x1d143a5803b0c36 0xd0c039801f0b7e) (w 0xee3a48759097a 0x1076335836309a5 0x1d4c29b874709dd 0xd0c2f5861b12ae)))) (q (q (q (w 0x12be039803b003e 0x13be2c285351429 0x137c27784af0e91 0x187c49289570ea6) (w 0x7c1a1803b0bd6 0x8ec50a44af80e6 0x187c25784b70cd6 0xd0c01d85eb124a)) (q (w 0x25c200fc073003e 0x161c1db403b856a 0xd0e119821c80e7 0x12be2a1853703a5) (w 0x170c2e382c50bd1 0x162414185b8858b 0x1884193865489df 0x14d60b8838c8a3f))) (q (q (w 0x19122bac3ad09a5 0x142a133c26504ce 0x1a442f2459b8772 0x103448245a78cc6) (w 0x11442f685d08bcb 0x212c21c83b68cab 0x8ec2dc44398b0a 0x1c2615c83508d47)) (q (w 0x2432158c2b10ba9 0x196c1514747881a 0x196e29b851e8547 0x115a3a5c53d0c35) (w 0xf94415474d88ca 0xec44b6474f8a36 0x14fc19a86208ea3 0x1d6614a82f48ea7)))))) (q (q (q (q (q (w 0x27ac4e785f90c39 0x186a425c281050e 0xb9a47dc6351026 0xcc4310490581da) (w 0x243e11d85b6921b 0x11bc2ff492f8502 0x12c24b1c61d12c3 0x33c0c1496d8262)) (q (w 0xd8c37540cf8066 0x260e25e84bf0ee6 0x1dc24d6c1f70489 0x85c1a849b1862a) (w 0x272e24a89a09367 0x12ca4f2c4ed0ad9 0x12543b849eb87e6 0x281e24a84dc93ff))) (q (q (w 0x284609981370c85 0x18a2509c30f0701 0x18fa163c381058e 0x190250ac25b04ba) (w 0x160a50dc1350272 0xc341c04583880e 0x225621e8894943f 0x289612d825d0331)) (q (w 0x21e2514c2cb06a1 0x28b63b380150022 0x28b2519c27b04a1 0x27412a4a2d8016) (w 0x28de13e8252946b 0x47251cc25f0705 0x9c41294a3b82ea 0x95431c8256947b)))) (q (q (q (w 0x28fe13e82548c73 0x812520c1bf0a39 0x103c1fe42058ade 0x28b2521c56d0ace) (w 0xcbc1c64a2d8ece 0xd945164a45850a 0xfa44a64a4786d2 0x7524a6c0b703e6)) (q (w 0x17bc2e94a4983ce 0x266449b4a4b855e 0x29360df82509333 0x2422527c2350b71) (w 0x8e40404a51882a 0x4c445c408182ba 0x294e06088c49173 0x22b252ac1af048d))) (q (q (w 0x110a52bc1a104e2 0xb2c1be4a598816 0x3340c34a5b846a 0x174416782ba94bb) (w 0x85441a4a5f8bae 0x298e134838294c3 0x95a532c1c905f1 0x16da533c1850306)) (q (w 0x79c0e74a698466 0xf04535c51b0a46 0x15b41a1856494db 0x6e40d988c28687) (w 0x6e613186a68367 0xb92537c8b10fcd 0x8ec2cf4a71853a 0xbc018852294e7))))) (q (q (q (q (w 0xd140d7875894eb 0x14dc28e47598486 0x29e62ed88c694ef 0x1ca53dc2970689) (w 0x145c0e94073916a 0x29fe27285c494fb 0xaea540c5eb12a5 0x1034165856b069a)) (q (w 0x282a2b5c58b0c6a 0x174406a856b0736 0xaea541c5eb0ba6 0x2a0c0d58501083a) (w 0x174406a856b0bce 0x1c5a20ec5eb0ba6 0x217c16484ff06c2 0x107430f89250c36))) (q (q (w 0x174c2e8839b01aa 0x103c2b6441d8bd6 0x2640b2440f8ace 0x2a0e0db82468ad7) (w 0x1092542c9a10f21 0x16242b34a878862 0x2a2e11d85669513 0xb2438b885f0422)) (q (w 0x186c27f89250c3e 0x17441cd80d50dd2 0x29cc2b34a8d8ba6 0x9e43ce4a8f881e) (w 0x2c3334a918d76 0x2a549c7e30022 0x1c5a54ac27304da 0x88254bc27304da)))) (q (q (q (w 0x2c3884a99845e 0x94254dc77f0022 0x4400581850306 0x18c4f94a9d835a) (w 0x2a6a4f9c25304a2 0x5454e4a9b802a 0x2a7e00a8714953b 0x1e5410582150016)) (q (w 0x2c0088a9e9543 0x23044284a9f8f2a 0x104c45f48518ba6 0x1e42209c5b70b76) (w 0x8bc1a848bf87e6 0xb2417683389547 0x13b428e4aa583c6 0x7a40f18250954f))) (q (q (w 0x2aae11d86349553 0x159a556c59314ad 0x2ac61078aaf8b1a 0x2ace0f481e3049d) (w 0x2ad625e84bf0e09 0x110a55bc18305f5 0x12543604ab98762 0x12543694abb8e06)) (q (w 0x12fc3764abd8fa2 0x2b062c285b6957f 0x1092561c3f30845 0x71c17d4ac587e6) (w 0x2b2621984e0958f 0x2ad437a84c90fa5 0x494238811c9597 0x2b3610b8a4288e3))))))) (q (q (q (q (q (q (w 0x2742567c2170ad9 0xf941f349d18bb2 0x2b46198838c87cf 0x2b4e53a81cb04a9) (w 0x95256ac1bd1469 0x297456bc02d0066 0x2b6e17c82f515b3 0x264a56ec20f1511)) (q (w 0x264e30e861f07ca 0x17fc23783ad1329 0xeb455c49959326 0x11141d584469573) (w 0x8cc11b8250888b 0x9540328220888f 0x78c0d08aa915bf 0x149c2d44ae183d2))) (q (q (w 0x2b8e2e584f08b53 0x109c1ea801b0079 0x6e21980a709c2 0x16da01ec2d911c1) (w 0x7a42de40a78a6e 0x2b9623f82f887ab 0x2b9e2fc82d10c39 0x153a574c43f076d)) (q (w 0x7fc2ac4aeb87ca 0x2bbe29f851c95db 0xbda578c1f105f1 0x14e41db4af390a2) (w 0x1ac0a64af58b0e 0xddc0d3837880d7 0xde619082f486ef 0x188257bc4e50a21)))) (q (q (q (w 0xc741c64af98642 0x35415f4afb84e6 0x1ff257ec2cf0b9a 0xb3c17a4aff87e6) (w 0x2c0e57e82f69603 0xafa582c06504a1 0x2c1e17c82f5019a 0x492584c3c70911)) (q (w 0x2162585c04101f6 0x2c1412a48598432 0x18742378072960b 0x952039c6210826) (w 0x104a237c1ed03ce 0x6fc54e4b0d8a86 0x28b2587c4fd0d2e 0x190a588c2870502))) (q (q (w 0x13ca589c083011e 0xe6c06744f3873a 0x1676280859c819f 0x179258ac16f1489) (w 0xe6c3a345e58732 0x1c5e00a87168e8f 0x2b1a556c1a91559 0x140457a4ac78202)) (q (w 0x266e452899a95eb 0x169a339c3930ce5 0x22c44c945a789f6 0x2bc60f38af09327) (w 0x28aa586c1a11619 0x13e42bd4a2b8932 0x6ce0bd81b28af7 0x28a39ac4f70e69))))) (q (q (q (q (w 0xff2050c0a1000e 0x28e2b2856700da 0x295a38bc1ad0e2d 0x3c5304a578352) (w 0x212e13d884a94c3 0x2c5e1ac83530c01 0x174a54dc77f1535 0x1d0258cc8c10c02)) (q (w 0x78c290474192a2 0x2c76272850c9637 0x2c7e01b85171491 0x13fc11d8a9d139d) (w 0x1afa590c5bb0b72 0x10cc34e4b238866 0x2c141198220964b 0x5c38a4b2784a2))) (q (q (w 0x6bc12a4b298026 0x102c1fe4b2b810a 0x2cbe59385b6965b 0x28a598c2cb05ed) (w 0x2cd61d98b338a02 0xc5c4e74b3789fa 0x240e94b39863a 0x14042db4b3b857e)) (q (w 0x27c12a4b3d89fe 0xb417c4b3f960a 0x2d0e0e489929683 0x6725a2c0d30bad) (w 0xab415b8a9f041a 0x2d0c17c4b299652 0x1474347854e9687 0x1594036821c8a9f)))) (q (q (q (w 0x14dc30e4b478ace 0x187416782f69693 0x159c207859e9697 0x2d3e00a8a66969b) (w 0x9cc0d68a950022 0x543464a9584da 0x2d463f3800b0022 0x2a725a9c3e9009d)) (q (w 0xbda5aac35506a6 0x15842db4b5781fa 0x2d6e15a885096b3 0x2d7601d81e1133d) (w 0x1f9c3f185db0fd5 0x1f0c2ed8a9296bf 0x2c00880150d1a 0x27c54a4b6196be))) (q (q (w 0x540c44b6384f2 0x2d9627e800b0022 0x60a5b3c2a90e2d 0x176c3ff4b69802a) (w 0x13043e84b6b9006 0x149c3074b6d8e06 0xe641d3891e96df 0x3ac321491f873a)) (q (w 0x267c01982f696e3 0xf142904b73856a 0xbc5a04b758d2e 0xad415485fe9683) (w 0xd4403188e88bff 0x2de60e3825696ef 0xbda5bdc2351609 0x159a5bec3510196)))))) (q (q (q (q (q (w 0x17125bfcb4d046e 0x15bc48449c19382 0x2e0e07f82f69703 0x2d9a5c2c1c905e9) (w 0x2e1e17b82f90386 0x274625889d10c51 0x258630e89610c41 0xcda5c4c3310a7e)) (q (w 0x78c1788b65125e 0x260428d852105aa 0x14dc23f84870c42 0xb445548b64925f) (w 0xc6c1928b649303 0x2e3619b861e9717 0x1b5c00880150d89 0x1a525c7c6d70016))) (q (q (w 0x1f6c00a80110016 0xc8c0dd82f88fb7 0x5400581849723 0xb440f181ad1727) (w 0x2c625cac2fb05ee 0x6f41284b9796ca 0x4b437a4b99850e 0x2e760b188431737)) (q (w 0xd125cfc53713b9 0x2e8e14e8ba183fe 0x1f6c5d18a33139d 0x6141ac8a9b11b6) (w 0x2d9438b888d1526 0x54008800b0306 0xdac0d6860314de 0xbd45164a3386ce)))) (q (q (q (w 0x5400581831466 0x180c53780110e2e 0x28ce1b3836b035a 0x1f225d2c5eb0c39) (w 0x4ec5cd4ba789ca 0x44e0898a329737 0x150c089862f1269 0x2bb459041139466)) (q (w 0x16c42b783591536 0x14dc33284e50b5e 0x4400a800b0cce 0x2d942808717111a) (w 0xcac2c285930fb6 0x9422d7c1130662 0x6140c189cf1096 0x540d680110016))) (q (q (w 0xcc419585010b26 0x2bb2425c5af0226 0xd6454d493589ca 0x8fc4ee8665126a) (w 0x223433385af1096 0x1c5c00a800b0fb6 0x16142c98b650022 0xc8419585010ade)) (q (w 0x29c22d7c1130662 0xd6454d884b836e 0x61c332888d1526 0x2d941908a2d05fa) (w 0x44c1958331035a 0x22344258a92926b 0xbf41a08a3390be 0xcc45b28321145a))))) (q (q (q (q (w 0x1dfa576c1130656 0x2c3eb8aed06b2 0x44c198832b126a 0xd645198a9a926b) (w 0xbf449a80110fae 0xcc45b28321145a 0x18d249ac1130656 0xed41d9836d09a6)) (q (w 0x16bc49a80150a06 0x2e7c089832b0662 0xcc45b28321047e 0x2a722d7c1130656) (w 0x273c13d8935967a 0x44c198832b0b5e 0x16be0ea8b048227 0x1b2a089c36b0225))) (q (q (w 0x281c36f49cf940e 0x19f425f871c9467 0xbc110825295db 0x4bc3764b21800e) (w 0x6dc07686d89753 0x2eb6562876a9757 0x19925d7c0110031 0x1f5c00880150016)) (q (w 0x7fc0db82429763 0x1f2c3bd87630f92 0x2ece00a8a928487 0x1a9c3c080891505) (w 0x2ede04c8428976b 0x4225dcc1e104ad 0x8445574bbb855e 0x2ef61308382955f)))) (q (q (q (w 0x81a5dfc3050701 0x81e1a2834700b2 0x2f0607b80fb0309 0x186a5e1c099048d) (w 0x1e6a5e2c50309fe 0x1fb2406c8fd101a 0x91c422876b036e 0xa3e0f4828e908b)) (q (w 0x266a47ec00f0575 0x2f1e1ce839b0752 0x242a5e4c2b50ba9 0x724223490b834e) (w 0x4ec0448162888f 0x2f2e21889028113 0x2f3626284c30105 0x2c1a4acc49112b1))) (q (q (w 0xc0c3224bcf8b7e 0x8545bb43098612 0x2f4634783b696ef 0x94a2c0c4090b01) (w 0x26c4534bd38432 0x233646684dc914f 0xe044ac8645179a 0x23341c04bd59426)) (q (w 0x2f5e09d8348919b 0x2bba5ecc1370c6d 0x39c0b24aef837e 0xd1c16f816097b7) (w 0x2f7e21984de97bb 0x29325f0c08504a9 0xcac30f4be395be 0x3c431b4be58bde)))))))) (q (q (q (q (q (q (q (w 0x2fa6096834697cf 0x2fae1f483e30b75 0x29225f6c9c70b75 0x117c2f44bef805e) (w 0x94c0fb83488bd3 0x275e1f689d697e3 0x2fce0f88ac115c1 0x5925fac4bf09bd)) (q (w 0x4dc31b809301e2 0xe0c5ee8a150266 0xbfc1c04bdd8702 0x57c1754bdd97ba) (w 0x2f625fcc24917ef 0x3bc5f34bd98266 0x2fee24884da97cf 0x2e825fec4bd0c51))) (q (q (w 0x17a42e34bff852a 0x13b420e45e98b8a 0x300e12c82469803 0x16e2602c0d50575) (w 0x17c45e84c078b0a 0x2641244bd189da 0x12f409d89d09813 0x125a605c13b0e4a)) (q (w 0x15a2327c64f0cf2 0x281233cc22d046e 0x28162dc85bb0b2a 0x2814574c43d15d1) (w 0x26464c889fa940b 0x299417a8b0515b1 0xb3c4ca49fb8392 0x9dc5f94ad99326)))) (q (q (q (w 0x2b6e5828ada97e7 0x942606c1a306e5 0x304611a8c0f845e 0x17e42a583e50c3d) (w 0x7c44bf4a27944e 0x1594036867492ff 0x19d6156810880db 0x162c5e84c1389da)) (q (w 0x14e421f85ba97a3 0x305e25b8956982b 0x58c0b2802317b1 0xbd2011c0990492) (w 0x16da60cc2cb05a2 0x4ec4a84c1b83e2 0x307e2a283b6983b 0x23ba610c1ff17ad))) (q (q (w 0x6ec58348ef87e6 0x1ce03985b69847 0x1e82612c3070701 0x1ea41534a85950a) (w 0x202425e87d0854f 0x309e01481228f53 0x2b6a614c25f11b1 0x2ada615c00d038e)) (q (w 0x6b400a800b0022 0xd7c5a84ab796ce 0x30be1af8174985b 0x30c61a8822f06f9) (w 0x502619c08502c9 0x1db20a0c63d0c96 0x7a31eca2d0a86 0x2140d7824104aa))))) (q (q (q (q (w 0x304153464b84b2 0xa9e04a80c182fe 0x7a61ac5430b75 0xd7c39e4c378ad6) (w 0x30ee276840e9873 0x1ca61ec58f0ad1 0xbfc31f4c3f8a86 0x8ec11a80a69883)) (q (w 0x311659184de9887 0x30f2623cacb09bd 0x262c30f4c3d8422 0x154e2a985c49893) (w 0x30fa625c4c909bd 0x10c435c4c3f850e 0xb640084c4d8866 0x314629f8520989f))) (q (q (w 0x94a629c433130d 0x91262ac20b04de 0x26c1294c578132 0x23244d886c898b3) (w 0x232448086cc9363 0x240638d81409193 0x316e13a81bb04a9 0x31760dd897304a9)) (q (w 0x2e4e0d680111725 0x317e2fc832d0c3d 0xaf445180cd0245 0xcd449286530bee) (w 0x317c38b8c5f008a 0xcd409142bd978a 0x24945b24c61808a 0x51a631c5eb111a)))) (q (q (q (w 0x42632c0150022 0x2f9c4364c6786c2 0x116c201808f18d3 0xf4425884b313ea) (w 0x12fc0b084df09ba 0x24c5894c6b825e 0x27d4226845b0806 0x13741e884b10966)) (q (w 0x24e09784bf09be 0x2c4e14182890e2d 0x31b635c85850d6d 0x1f643d8872b0125) (w 0x2ada637c7f90dfa 0x2ade17b83230632 0x5d2638c8a50fc5 0xa242db4c7386c6))) (q (q (w 0x1f8c5d94c758a86 0x2d945c985669767 0x31e662684de98ef 0x31ee12f808d0489) (w 0x31f635e83070d49 0xbd24aac26112a9 0x2c0088c7f8306 0xed426988769903)) (q (w 0x39c2b54c838766 0x321e25e8728990b 0x1e84644c9870f21 0x7c09489509917) (w 0x1afc25e86ae991b 0x324604c89f4991f 0x324e4ab87cd0dfe 0x1bba64ac4751145)))))) (q (q (q (q (q (w 0x1e4404c8c9793ea 0x271e4e385b89933 0x5a400f8c930506 0x30bc11d81691596) (w 0x1bbc635875c985f 0x1e4c389878d0f22 0x32764c387cc9937 0x16e264fcc4d1006)) (q (w 0x176426f842b13ce 0x327c2a1828d0e7a 0x2e4c1a849e792ae 0xd6c4f34c9f8e2e) (w 0x328651c8c8e93cf 0x219c250861f13ce 0x314c35449e7803e 0x279c651c7a10f22))) (q (q (w 0x2e4c0a8835093cf 0x279c19683350e2e 0x5d461784a1178a 0x3dc0698b0882a3) (w 0x30c2069c1470012 0x34c16c89e78e2e 0x150c2a08537189e 0x2f14433861f1926)) (q (w 0x31944f340d38942 0x2f14069832d066a 0x5440b48acb0942 0x1af2069c01f185e) (w 0x279e26f8433184a 0x279c3528c530ec5 0x1dcc61486be93cf 0x1d8a4f3c9e71012)))) (q (q (q (w 0x97c25e87d111b2 0x202446c87729853 0x279c647825f1852 0x30943e849e79946) (w 0x1cdc63587029853 0x30a446687bd0fca 0x30bc4668770985f 0x1f4c4fa8704985f)) (q (w 0x2b2c64d8099185e 0x7c06989e702d2 0x24fa4f3cc7301a7 0x24c3ff4c2f897e) (w 0x1ed43e6872f0fba 0x31941a84c4f8dfe 0x24c3ce4c939726 0x1c4c3c686ef0f22))) (q (q (w 0x150c6278bbd0f26 0x318c649833510ce 0x320c62f8361057a 0x1ec215ec1690942) (w 0x313e1c987a30e52 0x318e38189f50fa1 0x27d43754ca38132 0x2646518c250ec6)) (q (w 0xaf464dc01f1936 0x7c06989e702d2 0x37461381d281a7 0xbe40f384a11456) (w 0x376193886701fa 0x12220a8cc7302a1 0x28ac15ec51708ae 0x3254091803f03a6))))) (q (q (q (q (w 0xad430f82f903ce 0x2d5c25080fd10ce 0xc9c459815102d2 0x295417c415181a6) (w 0x309e64282f893cf 0x31ce15a84ed15e5 0x1afa652ca390d79 0x7c1c1825f119a)) (q (w 0x7c652801f1942 0x32860ba815106c6 0x1aa42198c8910d5 0x32261a081751942) (w 0xad4650c68316ad 0x32a646687d2994f 0x1cec3828093100d 0x32a446687c10fd2))) (q (q (w 0x2b2c04c8c63194e 0x318e651801e8127 0x3f415a8361156d 0xbe40f38bec9947) (w 0xd8455b8b670646 0xe0c12c82610f9a 0x2fb437f4ca79906 0xbe40f381e113ea)) (q (w 0x2ef455b8b670646 0x2646418ca706c2 0xf1c235848897db 0x208c21f8123076e) (w 0x2bb40f380130b76 0xc8c4b382f9170e 0x2adc5b382b3008a 0x9843e683610ea2)))) (q (q (q (w 0x2fb425b838304b2 0x259e07e8c831946 0x20c32180250851 0x256405d81390956) (w 0x1bdc372816502c6 0x12fc25d84b90de2 0x26407e8bed12ce 0x2bb600f8c6312cf)) (q (w 0xc8c14488ab05f1 0x2ade5b38ab69157 0x54400f8aed0125 0x34e644816901a6) (w 0x32620a8c9f50f21 0x7c644816901a6 0x59407389e681a7 0x2fb61b8871693cf))) (q (q (w 0x20f614a883d1291 0x2c1a146c1ed0519 0x13dc3064c638386 0x7842db4c8989f6) (w 0x44425786209933 0xc9c17b82f51372 0x301c3028a588223 0x1a9a651c5850ad2)) (q (w 0x30743574ca79472 0x34c00f8ca71472 0x1dec64886ec9953 0x32b604c8b9c9957) (w 0x34c00f8cab9956 0x1e42654cca902d2 0x32be3ba80991086 0x34e069801f1952))))))) (q (q (q (q (q (q (w 0x146a654c5370c41 0x31da658c39d072e 0x32ce2c28c070506 0x12ec26f84030965) (w 0x32de50d8162996b 0x32e60038009028d 0x1fba649c7171925 0x6dc0fa853f0a86)) (q (w 0xd6c6164cbb835e 0x32f61ad8c38985b 0x2ebe0058015175d 0x32fe1ae8361193d) (w 0x16e2660c2cf0e2d 0x532661c60514b2 0x1992662c0070012 0x545b28011173e))) (q (q (w 0xa0c4fb4b9f8016 0x331e2a1862093ef 0x16d241dc0d11075 0x2c1a146c5b9051a) (w 0x3326310865303ce 0x31fa640c7171901 0x150c4334c7f830e 0x1644804ccb866a)) (q (w 0xb7c17084c917f2 0x3c40b183811322 0x2641a0816501de 0x332c65f42df8f46) (w 0xb7c3e981630252 0x12845e287630f9a 0x264216fc01f0132 0x12ac2124901897a)))) (q (q (q (w 0x30e4382499189be 0x49416c81f3197e 0xe0417e88670c3e 0x39c0b189f50252) (w 0x2642508bc502ca 0x98416f8901003e 0xb7e00f80d30706 0xff42448007078d)) (q (w 0x11d415e81d297f3 0x4840f38029056a 0x22cc433861f024a 0x3f419382f905ee) (w 0xaf606984a105be 0x28942b580f1196d 0x1f943de838105fe 0x326a16fc0990e6e))) (q (q (w 0xb7c1c14c3986c6 0xaf43b8801f0fa2 0x10ac4558c2c85bf 0x58c4fa89910e06) (w 0x98440080fd0fa2 0xb7c04c8ca50706 0x202a15ec2bd003e 0x30943b142df8646)) (q (w 0xefa616c2bd1017 0x195c3378209119e 0x4d409c8a1b0c86 0x192407943bf871e) (w 0x192625e88cc81e7 0x180c3248c390ee5 0x286e15e8c2d184a 0x2f543e9836315d9))))) (q (q (q (q (w 0x28e412d825d0d5e 0x1c6c3e286030706 0xaf450d801f0f46 0x1afc4558cbc95db) (w 0x24e07e80931006 0x24c1b189670d39 0x27d40b189910856 0x2ef404c86031472)) (q (w 0xaf400f8a1b0c92 0x2f7400f409395da 0x1e8c38d87c50ef6 0x29f424442bd8ec6) (w 0x49457e81e70052 0x219c5ab861f05f2 0xaf407e8649864e 0x285215ec7d10942))) (q (q (w 0x1d6c09c82ff17ce 0x58c38787770efa 0x15ac1c18381183a 0x24c15e82ff8132) (w 0x19224b3c01f01a6 0x2d5a324c0fd0942 0x1e2250dc319055a 0xaf44b38649183a)) (q (w 0xaf6049801f01a6 0xbfe00f82ff1015 0x10a4213840307f1 0x2f6409b81ff004a) (w 0x28540b186710046 0xe042b58383061e 0x1f1438d87a30132 0xfcc10440238ef6)))) (q (q (q (w 0x194401282490852 0xbe450a8637035e 0xbf41878139026a 0x1c3c1c0856b0e82) (w 0x96c04c877d0eee 0x8c07e8383003e 0x8c60e801f05fe 0x8e04982bd003e)) (q (w 0x68c154831912e1 0x82621e88228127 0x37430f85ff16ad 0x12ba06ec4a1064e) (w 0x82445542bd8052 0x1472104c0fd05be 0x2fea16fc1f103c6 0x8a425842ff885e))) (q (q (w 0x32545ab42298966 0xc9c06e861f0242 0x331a06ec0fd0942 0x12f43fa43f9866a) (w 0x12be02a8640887b 0x4400580150cf9 0xdc41b78a9a8bff 0x19c60ff89428ca3)) (q (w 0x4400580150cd1 0x1c6c3d188728e83 0x1ed4439480b8f8a 0x1f2a439c72f0fba) (w 0x5724b3c7fd097a 0x2cc251cc3750472 0x1b42b34a7d8632 0x174c06a885e80db)))))) (q (q (q (q (q (w 0x30142e94aed8ba2 0x17bc5a44bd58ba2 0x4fe09f86409693 0x188441689a30ad1) (w 0x4fa2fbc8fb0bee 0x21ac377413d827a 0x19e44988a58827f 0x29c45cf81af13ee)) (q (w 0xa742fb82fd066a 0x237405385370a0a 0xd845cf45f78b0a 0x7fc60448fb8a0a) (w 0x307c54f4931836e 0x13943ce8bbb0832 0x15bc2c885930aae 0x1e6c21585b90b76))) (q (q (w 0x2a0c543842504b2 0x1e5404c879107e6 0x268e49887750f1e 0x18dc436845f17f9) (w 0xef410080c3085a 0x24b44a784250796 0x1e441f984290492 0x1e4c4d187a10132)) (q (w 0x1d0c0db878d0e26 0xf2e3cb86970f32 0xfb422fca870f35 0x224a4d1c56d11b6) (w 0x2b0444e49f78942 0x13c4286852513ee 0x22763cb89a309c6 0x24ec21783bd077d)))) (q (q (q (w 0x12f44a784250852 0xfb4468856893ef 0x22743d084bd13ee 0x92412c81f7044e) (w 0x1c4c04c87911506 0x15443ae8797036e 0x8c3ae87430796 0x16e414186a88797)) (q (w 0x1c5a4fbc42b0866 0x300c05a4bbb86c2 0x148c53a8029035e 0x2f9c0b24bdd94d6) (w 0x7ec10085830d0e 0x2f74271855d0aae 0x10ac21983b90d52 0xfcc54384250852))) (q (q (w 0x1e643ae878d0e26 0x1aa20fdc6230e86 0xee4215843317ba 0x34c0fd87908b07) (w 0x8c3a180990796 0x10a42c1842483f7 0x34c45f85838e86 0x8c3a180990796)) (q (w 0xabc29d8a9e97f7 0x7dc1a885b513ee 0x10ac09487750ade 0x24ec2ab855d0f36) (w 0x12f45438425129e 0x1e44271809907e6 0x7ec3d08bfb09e6 0x8c3a187990796))))) (q (q (q (q (w 0x27be4f7895a83f7 0x14943cd8bfb8b06 0x34c250851f0cb6 0x1d0c04c81fb0796) (w 0x17dc3ba451f8046 0x1d743c7879511f6 0xfb411785688bef 0x16342fb879b150e)) (q (w 0x17de3a98c5f153e 0x12843ce890717f9 0x8a409d83be8cb7 0x15a40fb8249036a) (w 0xfb41e6856f0afa 0x2a1c4d7895b084e 0x149429b879b0862 0x17dc3d084bd0cb6))) (q (q (w 0x154438987930942 0x13b43ce87430132 0x1d740fd83cb0a3e 0x6d601187910046) (w 0x1e8431584bd0f21 0x14945fd879b0b0a 0x15bc12481af0a3a 0xfb42b6856503ee)) (q (w 0x23b21dfc7430b06 0x31ac377451f8276 0x1c4c3c9851f10d6 0x1e44311879d0f1a) (w 0x1bcc3c8457d8e86 0x13b43ce857d0f42 0x1d0c04c875d077e 0x8f420743bf8f3e)))) (q (q (w 0x34c0da83be847b 0x6d60fd83cb0046 0x2ada0fdc0990e85 0x1aa43ba89f70412) (w 0x10cc3cd81ff0ade 0x2b14543855d0aae 0x26407e879107e6 0x1d0c3c7879509ca)) (w 0x77f 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,9740097065692600344590),(15,1425454),(17,105564794462273),(29,73450729886136926427529384),(30,1139543212648267957),(36,7822338328240803946633),(47,6494024117452704669832),(52,129207784136843),(53,111612913737874),(54,1062978719843827886),(57,5111783787106126014170596113776812),(64,544755278406032920444406988938),(65,15052993570294320398402),(68,50031738871825),(73,8486344547654174097561),(80,11678122127),(81,129758144512204),(83,1121528814205984944),(96,282270278373146871828672757766),(98,534854176828936409132123234440),(103,116009685147786),(105,105564794527897),(110,76171513956544092673671321),(111,136904701657289),(121,14462490561363849658374),(124,1040432681274515591),(132,1139544311555596466),(134,180241),(136,75264524425910794151272601),(137,139104932995265),(158,122407096840672632358789126),(159,864759302471499804),(160,1825580289944514897476308764278790),(164,12483526811),(165,125903880405126),(168,105557411471374),(188,80273610948643),(193,873790146729820294),(194,873792345753075846),(195,873796743799586950),(196,124804368777350),(204,14905419600110310195234),(205,873791246241448070),(206,873793445264703622),(207,873797843311214726),(214,107214464712872),(217,2089335797133173826439968242941962),(218,105565331505305),(220,6862837375892594237487),(231,819750800968704134),(232,1035927981531660455),(233,1035923583082487942),(234,1035927981128999046),(236,132506990739629),(253,105564793733135),(257,75264598406563314047271062),(258,132502963200081),(259,10994736881930342875180),(260,596756014865432278614922174609),(270,837765199746654346),(271,8633918497494601515146),(272,1053944578930204810),(273,1053944579064422538),(276,284756435575738605669514952710),(286,601709891823448838970495361158),(289,70730646787499305403285551),(307,123616834470152191827386402),(326,72846488431838485972091024),(327,8855301948225745174700),(333,16616688732438838669006218255830958086),(337,14757656497436332810258),(338,11289920813158069854226),(339,282270278373146871828672798730),(344,1099011913835520147),(349,837769598330101906),(350,9187564044322335940745),(351,1089973376486105234),(354,112434676557185976996888658),(355,68725651284021),(367,127008761127081),(383,8120926281),(388,123617129618052973334986786),(413,1116998273120780440),(414,1035929631336022183),(417,8670987639222433071242),(443,138551351525532),(444,1121502422369714342),(465,925784),(479,3894675782549675971032413570392128),(483,126457260597382),(490,8892393620597372297385),(499,8006792252681929171110),(508,1121528812863299737),(510,13691871370),(511,15705137290),(519,129207784546474),(521,9298244509318241452204),(524,139104530219221),(526,9335174031210683580598),(540,76473450479740094625972418),(541,62129386684433),(542,1135033556780425307),(546,16107839632),(547,1067480117562171565),(551,1121529912375042229),(555,133055135768722),(559,1080969468651765774),(567,128104850071694),(568,455616342022563348727372857480),(571,68727060914280),(599,122406174399872410482499590),(613,2515266406971510306941989988876316),(618,16913244316),(619,8966176068551893532811),(627,194620672491619),(628,194621209362531),(629,132506990485703),(631,1085496716772614289),(632,16242229475),(633,16242262243),(643,9003105606931707560027),(655,63228025987127),(661,563016481593196636),(663,1085473625417711761),(665,2271889873848535090615370251567138),(666,7121271971550816567440),(675,136905573867689),(676,1117024664621465768),(677,1080992019110232232),(678,1117020816129196200),(679,9150666051479267508390),(681,4280162598988328353835),(693,385046),(698,121509726724252),(701,2535581007851665260734022372622370),(703,2271899778577775247328590166507564),(704,2515288693821595332952751874785324),(716,1135039063399415980),(717,109408387129442),(718,1135037413930541228),(719,1135039063399170220),(723,297140974714950986839901093940),(724,544997684567400496),(727,69519950035413760782459014),(736,544999334170198057),(750,544998782736703544),(754,1026942225639629000),(755,133605831155925),(756,112434676557185976996626482),(762,1810520),(766,9335169527061367455956),(767,8412526040113757782044),(768,1135043461982617780),(770,132506990485680),(795,14351864145614343323654),(796,8633913992245169733770),(797,14499438098204019736582),(798,75264229273503114548084790),(799,14315123789751604543522),(800,14942159955973048975366),(801,15089733908562725388294),(802,15089887040847405711394),(803,3350793),(804,9187316318855039811737),(805,3288653839),(806,563012083009781840),(807,297135835857880420980431011864),(808,1139512971581694010),(809,1139547611231617208),(810,136905506963669),(815,80273610948709),(816,2028448957264014187361744988487686),(817,14942313105852063088706),(818,1035908187906162790),(819,1089951383434608754),(820,1080944184179867760),(821,1139547611231781084),(822,168800160858396484364908356664655144878146),(824,481939042305794095),(825,34458075586179676921987090),(826,1139544311555612853),(828,129206173704365),(829,534854176828931903333271257224),(830,702641815480746012),(833,1515585),(834,1085497266528592017),(836,132505110683753),(837,9335151511563212128460),(838,1116972981198831736),(839,127008761258150),(842,1053922586415644778),(843,15705358563),(844,16645005533),(848,5111781311226121239412233716990152),(849,132505111232685),(866,684627416971264024),(867,623996742240588306150480822446),(883,837771247530205330),(884,134156727894233),(899,1121529911972421813),(900,1094477525197996179),(902,869296443176206390),(904,837749804301860922),(906,864771402066083904),(907,1026919683100868776),(908,58829979664410),(910,80273610948698),(913,58829979664443),(914,12012970010),(916,58830046847058),(918,1085489020191482032),(920,58830046847035),(922,2454431560583041301546289728946210),(924,116005658124347),(926,1135006073687965820),(927,127558852821209),(928,8855464075063215849584),(931,1026942225236975816),(933,1121530463137759433),(934,133055471313042),(935,74962256293719262833090758),(936,9335169527061703000269),(939,76473524293741835720483018),(940,6789226010295738425386),(980,138555109081181),(981,626472622171585122908373622984),(983,133605831188693),(993,1134987379708313724),(1005,1053941280395296874),(1029,27203930336646697224339496),(1030,8855301942176215605295),(1031,7583907910),(1032,6980165699),(1033,1026942225639678146),(1034,1117019161626460249),(1035,8486186887577791701081),(1036,1117024659184681049),(1037,6107389974),(1038,136351925075990),(1039,1117012018828288152),(1040,1094503917638443206),(1041,1026940025743884441),(1042,8966180598543021744322),(1043,824256599686439062),(1044,100617260703894),(1045,74962256293719262832951494),(1046,1026940026280878283),(1047,4787213233618450788608549353701516),(1048,1058448728514674830),(1049,828762948495417479),(1050,8929066404872709161106),(1051,62126769504303),(1052,131951865233501),(1053,828762947153240211),(1054,828762940709953565),(1055,6752310054181652938822),(1056,15839617219),(1057,6107389966),(1058,70730646769417284110114830),(1059,4464621021529240969264),(1060,544997682687975472),(1061,4243215040154167599151),(1062,8965991420966902775942),(1063,544971292731129894),(1064,9298276039463032791218),(1065,126457864577158),(1066,1085497268139057325),(1067,70124154677265752803598426),(1068,1062978716488294539),(1069,1085496714558021771),(1070,3691192334),(1071,837771247731761298),(1072,1139543212648366288),(1073,1044962122311065775),(1074,559606930624056423382736355374),(1075,136904768422041),(1076,1139547611231568050),(1077,86319984803898),(1078,14315123807345938333762),(1079,1121530463808848073),(1080,1085473625417785504),(1081,594245071879327059109264850984),(1082,1040432131049119914),(1083,16980418780),(1084,819735405792378934),(1085,792729753295634571),(1086,1040432131183337622),(1087,136905573728409),(1088,9187573042176412975271),(1089,869297544836096124),(1090,133606032556210),(1091,16309330098),(1092,1058448728581857446),(1093,1062978718233223343),(1094,1139547611231699122),(1095,1094504467595583658),(1096,1040432131049119886),(1097,1139547611231748312),(1098,1139543210634641553),(1099,1085494517078286505),(1100,1044962120432017583),(1101,1040432130981970062),(1102,42041602302465275627768564538751107086),(1103,15503745190),(1104,783706608773414958),(1105,116560246309013),(1106,16309330130),(1107,842269899086766219),(1108,8892375605098747134086),(1109,72845455301567721759752337),(1110,74962293209726508034556072),(1111,869295345141883022),(1112,16711983288),(1113,842274297670213779),(1114,132505715417264),(1115,15772237997),(1116,481935191867514909),(1117,1135009373095297180),(1118,8929287095548503801968),(1119,105560297529408),(1120,133605831123122),(1121,2028404384168011861222355525255174),(1122,2170465435547780508135207559380998),(1123,66528238567449),(1124,1116998270905163831),(1125,138550948733084),(1126,68727597662273),(1127,463901001343385614),(1128,15905824860),(1129,66528238559257),(1130,15905824884),(1131,129207784038539),(1132,66524816007216),(1133,1139543212648317098),(1134,1121528814205984976),(1135,1058448728581857422),(1136,1139544862318485724),(1137,1116999922856960055),(1138,517967838720778295),(1139,1117027414004408500),(1140,11745468558),(1141,96218677321870),(1142,63225878470682),(1143,486447589735489583),(1144,788222854663643278),(1145,1085497268072218825),(1146,463901551636135983),(1147,132506722107501),(1148,7416487435123968778406),(1150,837769598330101899),(1151,68727060914268),(1152,136897587011649),(1153,563012083009585200),(1154,30790016974873),(1156,74962293209726508034818248),(1157,1116998273120706712),(1158,1121523865061171369),(1159,132506721845421),(1160,7084382990303103352984),(1161,75264635363109006095352008),(1162,69519986937908557633470598),(1163,8486326530506415587462),(1164,106115020226720),(1165,1094477526070509718),(1166,1094477526070542490),(1167,1135039063264878779),(1168,6107389969),(1169,9298244509318241714380),(1170,136905573990569),(1171,1468229558985113672),(1172,1094498968359362743),(1173,563016481593032760),(1174,68725584314442),(1175,1121528813869793431),(1176,481941788937347119),(1177,1099011915513651410),(1178,8892141388229699272872),(1179,563012083009732682),(1180,1121528813870252208),(1181,50583642390587),(1182,8892267458776856535065),(1183,58830046847005),(1184,623997044324487282064988283088),(1185,58830449500202),(1186,571997214079711165617330774162),(1187,213009),(1188,3959660566),(1189,544997684231471129),(1190,70427603630808318149271692),(1191,68725584248858),(1192,385050),(1193,1099011914909311159),(1194,62129655259183),(1195,925788),(1196,991305),(1197,7584186472),(1198,68727262249051),(1199,1094504467595583690),(1200,9298280542513306992820),(1201,76171514204269013099806900),(1202,1040432130579177622),(1203,138554169442397),(1204,1121523865061089449),(1205,132506655146185),(1206,414381199000559645),(1207,14563377232),(1208,8486331036855090659496),(1209,824256049930616982),(1210,50031738896426),(1211,950360688727310483),(1212,1121523865060974759),(1213,1121523315976634537),(1214,134156727894197),(1215,1040455771153162409),(1216,1022418831984132266),(1217,842273192118280246),(1218,118761349890119),(1219,8389353552),(1220,9187573024583421583511),(1221,1777756),(1222,1810649),(1223,134156727763125),(1224,50033147994126),(1225,9187577558973266985127),(1226,5111783787408652626005323712725159),(1227,1121529911972389045),(1228,73753440677124285508771914),(1229,9298276039463033012434),(1230,8389533787),(1231,1094477526137757862),(1232,8389353560),(1233,76473229078259019100454926),(1234,5369315345),(1235,606225),(1236,98417969029258),(1237,15089733908562725429258),(1238,94011465785358),(1239,7584055384),(1240,1116992773347090489),(1241,1058448728716075162),(1242,118761350283287),(1243,13355319310),(1244,101167352135815),(1245,1121530462130938039),(1246,414381198463688733),(1247,68726725238813),(1248,9187523484983694737458),(1249,9187573055923462799573),(1250,68726658129949),(1251,132506990280796),(1252,76171477315273469722001586),(1253,68727597654041),(1254,11878801464),(1255,837753101695549498),(1256,8965919329282165530650),(1257,41210997066852412905024768521708699798),(1258,544999332492271641),(1259,13624025105),(1260,1121528813869301825),(1261,1450049),(1262,8560329705972183711912),(1263,1139544862318362829),(1264,828762948696940713),(1265,8929061901822569136274),(1266,1094503917571096746),(1267,828762939971723278),(1268,3691200537),(1269,58830046847002),(1270,68727597850716),(1271,1058470164830158923),(1272,8120705049),(1273,7158129430352400441490),(1274,6107144206),(1275,8892393598604790079552),(1276,1121515062860415033),(1277,8523269561548874842287),(1278,1765467133854670854),(1279,1116992769119141913),(1280,1062978719844114637),(1281,9597173830),(1282,616566985757421325704538464401),(1283,8120926233),(1284,901257829432717505183217172523),(1285,1121521666105114818),(1286,1121502421899804825),(1287,130307362480202),(1288,15089733922307694616582),(1289,8120705077),(1290,117269494144196338226946082),(1291,76473302905787504613982402),(1292,1777777),(1293,133602945179801),(1294,9335079443521531822237),(1295,4362510361),(1296,116005658132571),(1297,1121523865061171353),(1298,122105197422654854925770786),(1299,626472924366146514227314466984),(1300,102816485294234),(1301,1121523315103948953),(1302,819754099772031030),(1303,118760544583763),(1304,138554908754132),(1305,1089954680828477532),(1306,792729752825897095),(1307,1085463728873414798),(1308,5111711971772808855189187672096916),(1309,475424591429361582716973351048),(1310,1085463729074946190),(1311,1085463728604979342),(1312,1044962122311000233),(1313,129207784259722),(1314,869287647553724561),(1315,869294794916208694),(1316,1049465169229701254),(1317,1121529913046163637),(1318,1040428282691272873),(1319,132506990543021),(1320,614091105752709613889171071176),(1321,17780452848007418070235588965379039238),(1322,91812442529806),(1323,9150670557827942441133),(1324,114912589840528),(1325,1135012671227568284),(1326,873796744135131270),(1327,8966135548799832473746),(1328,8929066404873044705419),(1329,7583834129),(1330,1040432681274695830),(1331,7158124910807975280774),(1332,1085495065357689003),(1333,8523413684433464967302),(1334,8523413686082732408966),(1335,15369437304),(1336,517946396499173414),(1337,138554573168844),(1338,127008760782983),(1339,1121528813870399654),(1340,563016481592770585),(1341,32439284441130),(1342,100617461899414),(1343,522480785875066930),(1344,9335174031210079281335),(1345,463901001410535438),(1346,138551350722624),(1347,7583907854),(1348,1085496717980573866),(1349,129207784284330),(1350,9187577560622870315190),(1351,1135039063265132714),(1352,8929021365024385925136),(1353,8929034874177625145458),(1354,8412584591307564245134),(1355,564559297937638673671957897362),(1356,128655344099466),(1357,837768498281513018),(1358,8412526042313250930856),(1359,864790096045736000),(1360,58035339234529919429312576),(1361,102816283992218),(1362,1116998273120755879),(1363,1094503917638443174),(1364,101716571013289),(1365,139104597278893),(1366,9335169526511208620205),(1367,1139539913509134509),(1368,1139539913509036205),(1369,833262149740863630),(1370,138548934844507),(1371,68915671624570731414888598),(1372,14295900304),(1373,1116978479696125980),(1374,136349643128921),(1375,837755298839748666),(1376,1139543212648366256),(1377,58829979648070),(1378,58829979648014),(1379,100617260753031),(1380,720913),(1381,16912711773),(1382,1058470169796796554),(1383,1058470170803527855),(1384,1121502421899878560),(1385,1040455770549117063),(1386,792729753027223687),(1387,96768768532615),(1388,5111783787408652626005323712716967),(1389,7158165463547868733606),(1390,1085496717980590253),(1391,70729023428980979902275750),(1392,1053944579802652841),(1393,134705611301043),(1394,119309361143974),(1395,139104932921525),(1396,8892357580805304238225),(1397,1117024664621359272),(1398,9003105606937009922230),(1399,1121523315976298665),(1400,128105386942614),(1401,76171477315281164491440278),(1402,72846525446946367144100034),(1403,517972787932479526),(1404,1121523865061171383),(1405,869295345141883040),(1406,134704335896755),(1407,1135035757280059467),(1408,1103483076057931942),(1409,9039854957905986379926),(1410,96768768655499),(1411,8929061902373466046630),(1412,8486475166888049688710),(1413,7969822195093433688199),(1414,9298280541963685331113),(1415,70730536080009972552138919),(1416,8892199938323725557814),(1417,8892357563211104788625),(1418,106114214731921),(1419,1117027411990945979),(1420,9298276039463032750258),(1421,1044962120432033961),(1422,517972787999858726),(1423,128106460790951),(1424,70729023428980979902242951),(1425,138548129792081),(1426,85771571306524),(1427,8744810635517526139046),(1428,4929100957977402469016370397888576),(1429,96768767614991),(1430,14027415690),(1431,72846414752945283790135462),(1432,101167352160406),(1433,129207986045132),(1434,15772459234),(1435,1925349),(1436,7121276478999942758446),(1437,599232499111751435999570624679),(1438,16175112368),(1439,792729752825888902),(1440,101167351849095),(1441,75264635363083714307678358),(1442,1094498966211616915),(1443,8707921672960638042284),(1444,9187573055923462537397),(1445,9187523484988258820246),(1446,9298240006267967209642),(1447,4624869764775942602002249773301894),(1448,1116991675178483832),(1449,1049431082355728518),(1450,8412584595155787833512),(1451,101167352135833),(1452,8892389116999019921579),(1453,76171477315281164759933111),(1454,73450729886136926427553966),(1455,1135043461781430389),(1456,76171477310752275358351477),(1457,68915892971991566296105094),(1458,124806650757288),(1459,8412557571359201657000),(1460,564559297457987292910505246854),(1461,9298249016208954138736),(1462,1116978477884440669),(1463,544999334170386488),(1464,123615100178949695544115210),(1465,1094477526137757831),(1466,1053969871388590215),(1467,842270998598623371),(1468,824254950485901447),(1469,96218878623883),(1470,6899911046516069187731),(1471,9298240006267967250602),(1472,74962293182703809416724589),(1473,101167352135827),(1474,1040432681274720431),(1475,69823878640316744065187990),(1476,76171514204268461733347497),(1477,1121521114201645228),(1478,616567892008974100318041473176),(1479,810742502202212376),(1480,824254950418882710),(1481,1026919682631098536),(1482,68915524028100143802925194),(1483,76171477315255875388407976),(1484,8892199934474763706503),(1485,10469466139),(1486,10469466126),(1487,5050916747323688632475662165540966),(1488,58827831918639),(1489,517972784979566639),(1490,1139547611231748280),(1491,1035891143395270746),(1492,837755298705260571),(1493,8486186851289478258711),(1494,8633895931661399801870),(1495,8412526040113757683728),(1496,1035926881885814886),(1497,1089970077414260850),(1498,69520097465186833368743983),(1499,4966629423),(1500,797233352721899662),(1501,9335079424828491849896),(1502,7583834159),(1503,4362526745),(1504,873792346222944394),(1505,3221610534),(1506,16711983320),(1507,138555110088899),(1508,1099011913835569335),(1509,68727060914224),(1510,15053106169082238533698),(1511,6863017558368784269427),(1512,5132056293794110810345937164583078),(1513,1058442681200525451),(1514,9003105606937009897652),(1515,6107389994),(1516,14351864159359312551942),(1517,1237006),(1518,38386042717902775993800916582669869070),(1519,753681),(1520,96768768655375),(1521,579425760714622238660811366566),(1522,1121529912375124149),(1523,14351864157160289263626),(1524,3959832605),(1525,132504641470601),(1526,9335079420980133953693),(1527,1049465169229701263),(1528,792729751214579738),(1529,9335137971074227364009),(1530,6107562013),(1531,247725469846429711),(1532,69521204567149105630478486),(1534,8389558363),(1535,98413471817775),(1536,9335174031210683621558),(1538,950361788171845811),(1539,1139543212648169648),(1540,3154460710),(1541,133599052128315),(1542,864793394580627612),(1543,96768768712870),(1544,11745468582),(1545,9335147005214604058805),(1546,1085494517279621265),(1547,1810545),(1548,12282405030),(1549,1085497264984948905),(1550,6107389999),(1552,58829979476015),(1553,73146875104243433854066857),(1554,8120705079),(1555,101167352037423),(1556,136345482174519),(1557,828762948562706567),(1559,7181393949),(1560,76169411027718040785748122),(1561,1171478),(1562,1121528812326486185),(1563,1425430),(1565,1094503917571121322),(1566,1058458625931436205),(1567,5111783787105978287095069350920361),(1568,960671696029278924051612762146),(1569,136905372786861),(1570,138548129792092),(1571,16912711760),(1572,136905573728348),(1573,8389263389),(1574,16107307089),(1575,15704227907),(1576,1121523314097201318),(1577,8389353489),(1578,842269349196734606),(1579,3221610538),(1580,792729753094332555),(1581,824254950418817166),(1582,824254950418858126),(1583,1139547609419391129),(1584,75263602025642968384438417),(1585,73148535320217816925634729),(1586,8412526040113757782171),(1587,9335079424828491759755),(1588,2028448957264014187373290934427658),(1589,30226503095054959636660253),(1590,9335119933581074186256),(1591,8929278059757248929839),(1592,15369650290),(1593,623996742166823858299408408726),(1594,1121528814205477009),(1595,8707921674059747000488),(1596,16107307100),(1597,35737282363409),(1598,9150404794861318774800),(1599,7158165463545855164550),(1600,564559297605610791693488291986),(1601,16980418716),(1602,1237039),(1603,68726658130002),(1604,8121000024),(1605,138551350657088),(1606,1425563),(1607,138548129538064),(1608,6107291677),(1609,8412557569709464420508),(1610,134702188167317),(1611,864776896469532686),(1612,1085497268139008167),(1614,131949784858704),(1615,8412557569709464420506),(1616,100617260572737),(1617,9335137998011658223760),(1619,837748699890663471),(1620,1121528813870317752),(1621,12483526703),(1622,10469466159),(1623,105565599039535),(1624,15571148995),(1625,626470506330030850226552897681),(1626,6107537434),(1628,10470252679),(1629,5050775606442694630595751628365863),(1632,1103507265045233832),(1633,1085497266192908432),(1634,12483518599),(1636,626472923480504640305651679401)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1965475,get4 s1965475 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1965475 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a7c1e5c23b13ed 0x10cc3cd86a90412 0x1e441f98425150e 0x7ec3c787951436) (w 0x1e5c3cc83bf0f3a 0x7ee0698023036a 0x22cc0f98aaf1901 0x219c092809301ba)) (q (w 0xc9c25080fd0c92 0x6d43c7879501a6 0x24e278802303f6 0x15bc104c5db12b9) (w 0xefe4d185670f42 0x1c5c10889750ee9 0xbe414a83230632 0x7dc12481af05f6))) (q (q (w 0x3f404c8791077e 0x1e7427880930f3e 0x7ec3a181b50f2a 0x172c30e40938046) (w 0x192432980dc8afb 0x6d406983270942 0x15bc2f186248b07 0xfbc05f85690ce6)) (q (w 0x253c17f84b107da 0x59c44e87a1097a 0x92409d825903ee 0xad40d78775048e) (w 0x16fc3c98b5705f2 0x1d0a0b3c79101fa 0xd422f1c791183a 0x84448b835f1972)))) (q (q (q (w 0x2a7c2f18775056a 0x3f43a181670646 0x160c3cf80991436 0x8c0da87430126) (w 0x7fc4ba409383f6 0x22cc1b880e282cf 0x192462f8121170e 0xc9c51584a101fa)) (q (w 0x160e25f86ee83f7 0x37632481fb01b9 0x24a0fdc2cb153d 0x8c3ca81b501ba) (w 0x39c61b40d381a6 0x178e2c981d881bb 0x59c3ba8361170d 0xa543c887430f2a))) (q (q (w 0x6d407e809316ae 0x164c4fb45f78046 0x2a7c56284310f36 0x1e442fb83230632) (w 0x1d0c3cc81b50132 0x154c12445f78046 0x1e7c3ce85db0c4a 0xad40b387748aa7)) (q (w 0xbe414a81af0aa6 0x154e3c880fd16ae 0x24b41dc848b145d 0x1e7c3ce84291256) (w 0x1dd414a81668c93 0x243a32dcb5b10a2 0x145422f824704b2 0x24ec3ba891b035e))))) (q (q (q (q (w 0xc6454f86490cb6 0x12f42a982fd0646 0x3f404c879107e6 0x1d0c0698093036a) (w 0x8c3cc85f70f42 0x17f42f2856888bf 0x208c24d849f0b16 0x11242ed84890f42)) (q (w 0x138c28c85c70b8a 0x6bc12481f7077e 0x1e545ab82f9052a 0x1e443cf80fd0f1e) (w 0x210c3ba43bf8f3a 0x26b22fbc3610aa7 0x15bc2bf85690b46 0x183c31283ed07de))) (q (q (w 0x176c32482ff091a 0x17dc3d084bd1256 0xc8c18c8a9f044a 0x2643c883bf05fa) (w 0x1e343c9879d01fa 0x1e7c04981b50e86 0x8c22f855101a6 0xfbe15b8186877f)) (q (w 0x2abc2fbc58d00d9 0x17f62768c13153e 0x19264f283ed129d 0x192432dc1f70695) (w 0x2bcc3ba82950276 0x25942fe87a118e6 0xefc27680fd0f22 0x117c0698093036a)))) (q (q (q (w 0x22e42ff40238046 0x2e4a049ca9b0fb6 0x6d60f680d3845a 0x1f6c0b3c29d02cd) (w 0x8b61b38a9b145a 0x1dbc3f889310ff1 0x2a0c3c043bf8f0e 0x313404c8bad108a)) (q (w 0x117e12c8287050a 0x1e0c2fecc2f0dd9 0x19261c6816b183a 0x192422f836b0459) (w 0x7c0118359077e 0x1bce24584e0845b 0xa145118753989a 0x964121489d83da))) (q (q (w 0x2e743bd4243871a 0x90c0b588fb8132 0x8b400f802306b2 0x1dac42587ec845b) (w 0x23142ae42438f06 0x1e24012852d07e6 0xe3c14f82990efa 0xb9453882e90a1a)) (q (w 0x9627281b715ee 0x139401286710eb5 0x1e040b38768804b 0x961df8243004a) (w 0x1d8c0db8a710ef5 0x9601283bf0f92 0x8b417e833306b2 0x2a0a116c01f0046)))))) (q (q (q (q (q (w 0x192412c82438132 0x192629288668533 0xa643e584e50a1a 0xfcc3b14299836e) (w 0x1dac0ff84e50aba 0xa661df82990eb6 0x1da43f68ba30fe1 0x2ff43e546718f02)) (q (w 0x212e3fd87fd0bb6 0x1574256c4ad0b8d 0x23160ff829d0696 0x8a42ae8a530b89) (w 0xfcc1818607097a 0x1c3c3c4878b077a 0x2bdc1e7838f118a 0x139428681df09ee))) (q (q (w 0x2fdc1a541df836e 0x1dec0ff829d0492 0x77e0db884b03be 0xb0c15081b31811) (w 0x15742e2857907ee 0x7fc27285db0ab2 0x1d7c3b587710ee6 0xefc0ef875b0eca)) (q (w 0x6ce3388299004a 0x28c20efcc6f0f95 0xa66511861d0946 0xa860db8b1d03bd) (w 0x1dcc37589c50ec5 0x1f22150c2a10ed6 0x1fb43fa86fb138a 0x27143e742a18542)))) (q (q (q (w 0xa843fc88070e02 0x7c1ab82990a4a 0x15dc61787048533 0x5f410086430106) (w 0x15742ab80c30896 0xef41f987290966 0xd5c55a838f09ca 0x27b2100c1b715ee)) (q (w 0x8043e887d31596 0xd5c0db8af7079e 0x1324314420189ee 0x1dcc37583bf8bb6) (w 0xa8414c82010ee2 0x8b40d9835703be 0x1bea0efc01f0046 0x77c3f987f5077e))) (q (q (w 0x8b40d983570532 0x1c020efc023003e 0x201c3e78357138a 0x8c0d981df0ff2) (w 0x1f6a0d9c22d003e 0x80428641df86aa 0x940ef84e5036e 0xbf4199832f0652)) (q (w 0x8c00f822d0366 0xccc01283410e1a 0x7c01181b305fa 0x10ac47b87ee8403) (w 0x12f45628a870c4a 0x14943e4809907e6 0x1fcc3fa85db0c1e 0xcbc11681df0402))))) (q (q (q (q (w 0xbf419980250652 0x77e011801f0366 0x8061a883551725 0x80409489eb0f9d) (w 0xa541ab87010992 0x1fe440381b705ca 0x77c3b787f10fc6 0xccc1978329004a)) (q (w 0x7c01181b305fa 0x30743c14025845a 0x1bb20efc7cb0367 0x8c1b68c2f02ce) (w 0x80600f81df003e 0xdb4116cc2f0dd5 0x8c00f81df0402 0xa6609685fe8403))) (q (q (w 0x8040ef8ba30ef5 0x4b40b141df803e 0x2641b686eb0403 0x7c01181df0eb6) (w 0x59e0b3801e83bf 0x10cc0b58bdd0d4d 0x109437683b90856 0xfcc04c89c50852)) (q (w 0x8c0b3878b003e 0xfcc25e893a82cf 0x59c3ad87730543 0x94279801f0366) (w 0x2e8c00f416783be 0x8d41428a9a8367 0x77e0b58365071a 0x59c3e581b30ef5)))) (q (q (q (w 0x2c920b3c1670ec6 0x6ce1f98425185e 0x8a1e7c09918de 0x1fea1fbc16706b2) (w 0xd544f687db1712 0x1ff425e87fd06a6 0xee45ee444b8f96 0x1094214842b164a)) (q (w 0x8c1ab8099185e 0xf3a251c3f3003e 0x112c251816b02de 0x13cc012816707ee) (w 0x1f421e7c023003e 0x2b2c64989ed1712 0xd4c1aa87c70fa6 0x1aba225c02306ae))) (q (q (w 0xf3c22544a397be 0x59e012816707ee 0x8c1b68c2f0e01 0x25c12443cf8ff2) (w 0x15e4322813d0362 0xf3c4038a7b129e 0x1574274867f0d02 0x1dbc28283f311de)) (q (w 0x7fc39987b90fc2 0x1f3c00f87f90f0e 0x1fe2012c167004a 0x1f3c1ab8701185e) (w 0x960118167004a 0xdac1b382870125 0xdac0494097871a 0x24e04b832f0652))))))) (q (q (q (q (q (q (w 0x2263c180890d6d 0x22604480990365 0xdb4641809302de 0x1bf404c82008127) (w 0xdb447d40978f06 0x2dbc3fd40938126 0x1e2209ec7ed0fee 0x59e3c0878516de)) (q (w 0x2646178a870dfd 0x6c604b88fb07e6 0x8c00f809306da 0xdac1b38b648127) (w 0x22604488fa8367 0xa1c0d943cf82de 0xcbc0d943f7871a 0x5ac1e743f787ee))) (q (q (w 0xdac1b38b50879f 0x8c1ac80928897 0x15e62f7897c89d3 0x15e45888243173d) (w 0xa041438259003e 0x1a5c5a48b648487 0x283414382810486 0x2a6a121c3331162)) (q (w 0x174a2bccb1917fe 0x1f6a303c2cb05b2 0x1a5c2bcc6070af2 0x1c0c45c87d08ce3) (w 0x2c6233fc7890ff6 0x277430384ff0e2e 0x121423c81208e1b 0xd94044801e8fe3)))) (q (q (q (w 0xa2c338870d16ca 0x7c1c68235050e 0x8c012824309d2 0x2bb428187168113) (w 0x19fa338cb6510a2 0x2bb42ec867f8c1e 0x217a386c2fd003e 0x28842ea848901ee)) (q (w 0x136c47d80970916 0x2b2c17e867f0bb2 0x10ac292870d0a26 0x8ec45685b90b6e) (w 0x19c40d4828106d2 0x90c044832f0652 0x13a4012801f0046 0x22600f8023079e))) (q (q (w 0x2c0088bcb0cd1 0x22743ed873d002a 0x8d412c83331162 0x13a40448a0d06ca) (w 0x17bc43f42438046 0x8d4012824306f6 0x13a40118333141a 0xda45b285788487)) (q (w 0xda41978670879f 0x1dea2bcc365071a 0xee4290845f108a 0x7840f68259084e) (w 0xf3c1428c4d0132 0x1fda1e7c57906ca 0x1fb222fc78503fe 0x155429285090a42))))) (q (q (q (q (w 0xee422f85ab0b5a 0x9140d78425084e 0x6c2123c099048e 0x7c0118243079e) (w 0x90e2748089004a 0x6c21e7c8430f15 0x8c044824302d6 0x110c4914089803e)) (q (w 0x6c61d783b309fe 0xa1c121c3531925 0xd5419988b1141a 0x2e5a22fc02306ae) (w 0xe3419785098e2e 0x6c438b4555967a 0xa1c1458b651632 0xd541a9845f0aaa))) (q (q (w 0xd54649445f8046 0x18aa2aacb3d161a 0x137c2158b231702 0x142429d85451596) (w 0x1a8a338cb3d0826 0x19c456584df0856 0xe240b7816b0aaa 0x94011845f06a6)) (q (w 0x1f7a22fc08909d2 0x132447f45559796 0x1424338c6f90fbe 0xd5419788830fb6) (w 0xd4c506838d06ae 0x219c0f68c928cff 0xccc458835706aa 0x1422351c67f06a6)))) (q (q (q (w 0x15563ed873d0aaa 0x9642aa828518f1 0x19fc1a983571596 0x13a4044845f0d46) (w 0x1222012c023004a 0xd5401245558916 0x311a012c0890046 0x5ac0b78089989a)) (q (w 0x8c274845f004a 0x117e0ff8758804b 0x19fe0d680151901 0x19ee07e867b16ad) (w 0x48a297c16f0a5d 0x3f425082f9057a 0x181422183b11146 0x19fc11d85b90b6e))) (q (q (w 0x2cf40888b0d0596 0xc7c297838d02d6 0x4460498023004a 0x13841d8848b0cf5) (w 0x3e42158443009a 0x8ec45685b90c0a 0x2d5c165837b0342 0x5ac59e80930222)) (q (w 0x9418f852f071a 0x6bc5e140f98046 0x96400f81119832 0x14bc0d8867f057b) (w 0x3e414382810126 0x3e60118025063e 0xd940ef845f0fb5 0xe3412c8235148a)))))) (q (q (q (q (q (w 0xdea0efc31f02de 0x8d412c81df0222 0xc7c00f816f071a 0x24e0498023004a) (w 0x5ac1c68259048d 0x446626831f003e 0x1e120efc1ff0491 0xbe40d781df0372)) (q (w 0x2644f3809917b6 0x9418f8111012e 0x7c07c80930046 0x79c07e82f88127) (w 0xd5420983530cfe 0x25e18f852f0362 0xa1c07cc3530cfd 0xd640d880970502))) (q (q (w 0x8c012831f0a5e 0x19c43ed40978126 0xd4c1aa867f0e7a 0xc7c1ab816f148a) (w 0x25c27483570112 0x9601180250126 0x1b2049c50100d9 0x199204bc58507ee)) (q (w 0x2c00a801113ba 0x1b428085b11506 0xd94523811196ca 0xa1c12c8235003e) (w 0x23ec4fa8b248363 0x2b2c0dcc09909be 0x14bc04c81b1048f 0x9404b838d003e)))) (q (q (q (w 0xdb465641b18046 0x117e4fa877a87ef 0xdb41fb84e98dda 0x8c1fbc01f0132) (w 0x2d342808b928ce3 0x201a351cb6500da 0x15bc315877311da 0x12cc0fb83ed0ad2)) (q (w 0x1bb2386c13b0692 0x1c3c3bb877d18d6 0x175447d870d0eb6 0xb2c16b8acb0fe2) (w 0x1fba386c36505b2 0x15bc2d5876d1506 0xee40fb85210ad2 0x1094213824507da))) (q (q (w 0x7b40f08c4d0132 0x9438686a3148a 0x7c1c68259046a 0x6c633881b10046) (w 0x1bb2338cbd711f5 0x23ec04c867113ea 0x7c1c48ca303ee 0x162466188b68713)) (q (w 0xe24123801e8ce3 0x940d8816b02de 0x2f5454942478046 0x1b4280862f002a) (w 0xe261b3836b0366 0x2afa386c2630875 0x1d6626f88fb173a 0x313400f809902d6))))) (q (q (q (q (w 0x8c0d8816f048e 0x313404c87588363 0x2d941178ca2848f 0x25c036816f0716) (w 0x25e194832f0b0a 0x1cf463b8b6111a9 0xcbc19983690af2 0x26421243338652)) (q (w 0x22dc21583ed0717 0x2cf419988bb09de 0xdea2bcc16f0516 0x2cf419486710666) (w 0x17fc26481b88667 0x6e6194832f0e7a 0x2e743768c4b0f15 0x6e42c485b90856))) (q (q (w 0xccc0b58b3d0132 0x6c404b801f0af2 0x2c4204bc023004a 0x25c12c82810222) (w 0xca4197801f0132 0x25e01180250362 0x2bc20580470881 0x140414c41118166)) (q (w 0x2a6c516806d11da 0xdac1b681b30712 0x9c59680b68373 0x22dc0888067014a) (w 0x5bc0dc86a30472 0x25c194832f004a 0x62088c0230362 0x442b6866913ae)))) (q (q (q (w 0x14045c9800b002a 0x9200ccb65168e 0x6c4194832f0372 0x31341c541b98046) (w 0x1a8c45b83ed0503 0x9408881b9003e 0x6c404b8329065e 0x4452141118046)) (q (w 0x2d945a385011726 0xa0400f41b984fe 0x6e4148867907da 0x6c419780970652) (w 0x25e01281110046 0x4465b28b351925 0x2c9421989f50d5d 0x2cd45c941b189be))) (q (q (w 0x4420dccb651486 0x9fe1ab835306aa 0xa4604b8023004a 0x2c5404c83570361) (w 0x7c14883571596 0x25e04b802306b2 0x6c659e86710cfd 0x8d45b280930e2d)) (q (w 0xbda049c2cb0362 0xc7c297809301ba 0x24e0118025012e 0x6cc03685010cfd) (w 0xaf435141b186ce 0x9404b831f0362 0x6c611a80930046 0x22dc1f6816f0501)))))))) (q (q (q (q (q (q (q (w 0x5bc5ab82cb0032 0xc7c04981b1071a 0x8c0128097003e 0x66011802504fe) (w 0x5ac1bd8ac1048d 0xbe40f081e7071a 0x68c18f802501fa 0x7c00c8b150342)) (q (w 0x19ea049c023012e 0xe644118a59075a 0x2d342b6840f0b76 0x7942788359069a) (w 0x259415a81e103ce 0x68407e8b5705f2 0xc7c1ab8b15034a 0x9404b80190126))) (q (q (w 0x20f45f440198046 0x9637f87850047 0x8e3bd80230de9 0x1c72049c73f12f5) (w 0x25e00a80110016 0x70c29f8ba5160d 0x91e3ef87408363 0x2af213fc3591955)) (q (w 0x25a140cabb1922 0x12543c440978f8e 0x1af424a869a8523 0xa6626e84df0866) (w 0x1e4213fc36d04fd 0x21aa15ec35b0aa6 0x26431187911086 0x544377433384fe)))) (q (q (q (w 0x54613f80990666 0x2eba13fcc4d09c1 0x8cc4af43338d66 0x1254404438993ca) (w 0xa4436544418dc6 0x7e42bf862a8523 0xe441f984fb08c6 0x2ff41a483d10862)) (q (w 0x4ec26f89bd196a 0x6455d84410522 0x13720fccacb047e 0x12f459145539596) (w 0xa622bcc4e109ba 0x15fe2bc8441097a 0x1aba2ffc23f0032 0x11fc4dd46718866))) (q (q (w 0x1a8e16582d905ee 0x92011c3690045 0x137c21585b912ae 0x8d411d8023156a) (w 0x22c4351867f06d2 0x9655e85528047 0x1372351c23f0032 0x7e63518ab503f2)) (q (w 0x210c04b46a386ca 0x7e2359ca9b0132 0x1a8c0fcc6b306d2 0x132450340238046) (w 0x1cf45c786f914de 0xd4c1ab83550cfe 0x8e11f80190046 0x2d445ad8a791765))))) (q (q (q (q (w 0xd5439e8b8f16ca 0xbf418b832103f2 0x8e11f80190046 0x2b420fcc2871869) (w 0x7e2351c28502da 0x1a8c270827f0856 0x1c343e641f98046 0x2be429285430d5e)) (q (w 0x8c35181f90916 0x1ace490878a83f3 0x313426f84bd191e 0x15e42458af90a86) (w 0xd5c01186a303f2 0xe340b6867083f3 0x1384011831d050e 0x8fc00c81f9157a))) (q (q (w 0x19c60b6838c8af3 0x15e413f4285850a 0x2af4011831d050a 0x17fc11f801903f2) (w 0x8c18e828503f2 0x15e64ab87cc83f3 0x69456587a5187e 0x8c0d081f9063a)) (q (w 0x2be40f38c268bff 0x2ad418e84dd0916 0x8e01185ff03f2 0x154a2ffcc910e09) (w 0x8fc00c828103f2 0x2062011c1f90046 0x7e626e84df0862 0x32ba140c31d10e1)))) (q (q (q (w 0x325a2a9c1510046 0x8c3c88099057a 0xd7c37742bd82a2 0x1e6a386c7a10992) (w 0x1c3426f89570796 0x54401182bd153e 0x255c3cd42bd8aa6 0x1e7c4b485430797)) (q (w 0x12f4542848b092a 0x8c36687a10f22 0xaf411f801902a2 0x54653787168047) (w 0xaf61b48365012d 0x15fc6478abd1591 0xf3c3e945538532 0x1e2c09d87d28e1b))) (q (q (w 0x1d0620884d08e7f 0x1d6607f81010311 0x1aea3f6c4310ffd 0x2fa4381483d8866) (w 0xc5c598484b8f12 0x92402c816290a3 0x68c6314059811e 0x21c627f851a811f)) (q (w 0x2da2441c37f0045 0x227600881ad0016 0x1c5a45cc47b0ba1 0x22e432948bb86d6) (w 0x149c30948b98bd6 0x235655f877a918b 0xa1c477c53b0825 0x4bc3bd48f78342)))))) (q (q (q (q (q (w 0x74a487c6ed120f 0x2cec5834917806e 0x15c42d4493192e2 0x16a635f86b70d72) (w 0x1ffc3fb8b6b14fd 0x252440d86f48d73 0x257e2b886249293 0x1f324bac21b18fd)) (q (w 0xf8c027497b91fe 0x2d4a1f1c0af0166 0x8fc406497d83e6 0x19461b18650901b) (w 0x2d2a049c53f0125 0x68c5c449a38636 0x22b659e88ac937b 0x16024ebc22f1729))) (q (q (w 0x140c5e8458189f2 0x27961928cc893bb 0xa6a0d8c3250361 0x6a4502429b82fe) (w 0x2656458899493cf 0x30fa4fbc8b115b1 0x2cf40394a058226 0x27960d189e480e7)) (q (w 0x279a0d8c1a30361 0x69450249e78506 0x28ae2198424940b 0x1fba4bac91f12e9) (w 0x2e4a35cc8010d72 0x2345154a318466 0xe6c2e84a458d4e 0x27b626089ec948f)))) (q (q (q (w 0x1f22529c36916a1 0x222237dc6fb0262 0x7242a74a598376 0x1600282a294f3) (w 0xa8e0e4889f13f5 0x24d253dcbeb0099 0xa0400f827b1232 0x24d6441801e8503)) (q (w 0x2b2a53fc5db14fd 0x83c1294a8586ca 0x2ad60d18c229527 0x2b4618e827313f5) (w 0x256a56cc7af1335 0x27844b84af38a4e 0x2b7e56f825093c3 0xe3257bc31d1539))) (q (q (w 0xacc5c14af984e6 0x2c461058b92960f 0x10ee293843b0b51 0x2c122d4c8590f05) (w 0xadc5c14b1d8376 0x2cc604d8bd2964b 0xf8a59ac1851699 0x5ca1f1c2530462)) (q (w 0x2cee05a80b100e2 0x2c605a81570161 0x55e15a89151235 0x2b0a48ac9f10db9) (w 0x2acc4cf4b478862 0xd840318c650376 0xad410a835106ba 0x2d264d683509567))))) (q (q (q (q (w 0x2d2e06c81690239 0x18425a9c4510ba9 0x160c3c84b69862a 0x2dae0428bda8b07) (w 0x12ba05ec0bd068d 0x89c0b18199003a 0xe041a4830f0626 0x25a113c1610706)) (q (w 0xd8c403431384e2 0x2e060ba811e895f 0xeda5c4c81b0ee9 0x28941c247ab8f56) (w 0x100c31486630c12 0x12f4509892d09be 0x2c72201c491091a 0x6ec1284a1384ee))) (q (q (w 0x295a58ec277144b 0x5a40904b958b12 0x25de06a8976972f 0xf661ec83dd0245) (w 0x1262a2804907d5 0x2d121eec43d0f91 0x13944a140d181a2 0x2d163d784d0887b)) (q (w 0x2c42149c1e90525 0x2c4612a825703d2 0x425a9c5f116a5 0x175a43dca9510f6) (w 0x2e8e15b8b9f88aa 0x1a8649184ff0d41 0x16d233dc3270cf5 0xf1a5d6c4ff0a02)))) (q (q (q (w 0x21c43a74baf87b6 0xe941cb882a8e9f 0x23e4bf808e90e3 0x31ea59ac19d1669) (w 0x62459a4bc383fe 0xfac0f5804a966b 0x24442e9404b8b76 0xeda488c61f124a)) (q (w 0x297a5e5c7df0f6e 0x2f461ce839b002e 0x1d725e9c5850145 0x4c44f548c99192) (w 0x1e4437787990263 0x25ec3e54bdd8eea 0x2fa659385b892f7 0x2643cb8a830eb9))) (q (q (w 0x1e842b889be97d7 0x1e6c37787910f32 0x59404586ae937f 0x4ec2584bf79036) (w 0x1e7c4e586cc97f7 0x2ffe55c87409397 0x1f32601c0ed1035 0x22c42e4c098e62)) (q (w 0x1c9639289d09827 0x13424e8c4fd1665 0x1aba599c3ab075a 0x11244964bc39786) (w 0x12dc09d8724983f 0x27415b81848e4b 0x13b420a8b449847 0xb1c2d34b45904a))))))) (q (q (q (q (q (q (w 0x137c231842d085e 0x24ea231cbfd1342 0x30e64218c2d883e 0x27e41c04c3f930e) (w 0xa24141809693f3 0x1cb6208872c8507 0x1e4446689f90fa1 0x2b62392c4b70e4a)) (q (w 0x270c3a04ad989c6 0x12dc61f47419282 0x29462088a50987f 0x7c5ca81590501) (w 0x1cb2140c4d51106 0x2c22623c40d0cf2 0x2532625c009019a 0xa2c0b685bd141a))) (q (q (w 0x16f620b84150822 0x18ac357856f0d09 0x30fc26f842b0866 0x1c32342c4b70e4a) (w 0x1f4c1a084df185a 0x30b62a189688e4b 0x1a1634284b70e49 0x26ec30f8c4b10bd)) (q (w 0x1c9623384730baa 0x1b9a42fc4550575 0xc9c5ab46e7819a 0x244e5e2891298c7) (w 0x253620884171299 0x319630d85130ba1 0x17442e9832b10bd 0x1f32195c9bb0c3e)))) (q (q (q (w 0x217e3428c3f182e 0x217c61fc9571005 0x1f32342c4b70d0a 0x2634342485f8862) (w 0x2be61978af88d0b 0x5ac1b2836916ca 0x302660487f698d7 0x266a49bc3f3126d)) (q (w 0x1ff434b8a219442 0x31ce55e84dc98df 0x31ee52f80cd0bad 0x12cc26f841f1739) (w 0x325e25b8c818276 0x72453c8c1116c9 0x6450d80fd1722 0x1224073881a9937))) (q (q (w 0x2eb450e83c1194b 0x10c45fd8c090892 0x325c34284df0856 0x13ac6524cab896e) (w 0x2eb42e88a1d0c5a 0x10c45fd8c090892 0x32ac34b84df0856 0x18b664b8685096e)) (q (w 0x13fc45284830a35 0x9f43024ca589fa 0x36407b811e9957 0x89c05e8160995b) (w 0x1f143d182279736 0x1c72657c7d10e36 0x2fa405b8b2100e2 0x9f40b48cad06e2))))) (q (q (q (q (w 0x1f343578019008e 0x10ac2188433157a 0x28741a084df09ba 0x18b43e38791195e) (w 0x1812316c685096e 0x106426946058b0a 0x209641284ed082a 0x1e422bac3ab0ae9)) (q (w 0x1f1438d87d1044e 0x303445642278f46 0x2c862c28b9504fa 0x2fea113cc97044d) (w 0x28be40d80e7145e 0x2fa625b8c3909bd 0x1abc3e6827d0c09 0x137c00c84330862))) (q (q (w 0x27441db8be918e6 0x12dc11384cf099a 0x21a2113c62d0d0a 0x62266c4850dce) (w 0xcdc11a822f04a2 0x2bb428a82d106e6 0x1b9e63284888c5b 0xdcc11a894d18f1)) (q (w 0x5cc373846709a6 0x14dc316844f064e 0x17ac492861b096e 0x1b9e1a08653099a) (w 0xb2438b82350e59 0x244c20c85d309a6 0x194c2ba86e70d2e 0x1b9e2f58925178a)))) (q (q (q (w 0x1a5c2e982c917d9 0x2f143738a1d0a7a 0x17ac30d8653124a 0x2fe229ec685044e) (w 0x31dc45b840d0e8e 0x2094489858505a2 0x24945e286530aea 0x28bc2bc46e78bd6)) (q (w 0x1b9c50e854107b6 0x2f1430d84cd0a7a 0x12dc11385eb0ca6 0x23ea113c6850682) (w 0x2cba266cc810682 0x33424485130a32 0x1ebc5a982cb0576 0x14f613d872d09a6))) (q (q (w 0x12dc29e84cd003d 0x312c2eb44cd8682 0xd04266869714be 0x6414c44cd8aea) (w 0x134c396828b04f6 0x89c25b84cd08ce 0x312c15d44cd8d0a 0x119c5a983670a7b)) (q (w 0x13344128a5109a6 0x1a1464182270682 0x32042bc44cd8aea 0x1a141b684cd096e) (w 0x2b440d944cd844e 0x1cb426987af0d2e 0x1d1e342893504f6 0x79c17c80e71291)))))) (q (q (q (q (q (w 0xa2c0d98ac1063a 0x242426980a31572 0x1d1c4128a510b0a 0x1d1e2ba86851906) (w 0x286c5c888bb05ed 0x7e447dc0fd063e 0x7a4a6cc83096e 0x1d1c1bf894d0046)) (q (w 0xdb43428227099a 0xcaa266c685044e 0x13342f589250366 0x262c3428341044e) (w 0x209452841b3896e 0x26c41c242278aea 0x1b340768b888657 0x10e42678226899b))) (q (q (w 0xe9c1d484d08873 0xe741cd85d10c62 0x30da0d9c1b30d0b 0x24fc377474781da) (w 0x26c41c0494d8f32 0x1e6c47f87989437 0x17644cc4a2f8f42 0x26661f9895f0e52)) (q (w 0x2bb6382893f0ff9 0x1dc4597c12f13d1 0x1fda5c4c6e10e06 0x2644674be9938a) (w 0x23604688ce97db 0x2643cb88cf0eb9 0x1db465d8248919f 0x13441d989408493)))) (q (q (q (w 0x2fe6599846d094a 0x23ba606c3f3134d 0x2f143a048ef8342 0x19cc09a89ea986f) (w 0x1ca42468491085a 0x282a632c9a109be 0x31943c487410e5a 0x12dc4d386a704fa)) (q (w 0x1e2c3be877f0b7e 0x1d060d9878307e6 0x1adc35e86b118c9 0x16fc25b8c6598a6) (w 0x250263bc4b7188a 0x31de5ff8c77175a 0x28d2640c8cd08c5 0x11542ea4a358396))) (q (q (w 0x2934582834d030a 0x233454f4c97837e 0x1a6464b873d16a2 0x32be1af835b096e) (w 0x28d41af859d014e 0x13543a08c7704fa 0x128e25b84a28b3b 0x9f451a89d9195d)) (q (w 0x16743bd87910946 0x128e26a81b3096e 0x30da2cecc651889 0x87a3a0c9411026) (w 0x11244c24941909a 0x26161f987290852 0x100c622c48d0ce5 0x261439587d90ff6))))) (q (q (q (q (w 0x10b40738163026a 0x15ac627848b07a2 0x2642df84dd09be 0x12dc251801f0807) (w 0x261400c89ca930b 0x10b433949858946 0x15ac22d80bf0922 0x202439484dd09be)) (q (w 0x12dc4c287e90ffa 0x128e251801f0b7e 0x7344c2c1011235 0x13442088bf89397) (w 0x2fe661b846d0942 0x23343e844a38946 0x1f1c3e987910e82 0x2942251c4b70946))) (q (q (w 0x1ebc59984d10766 0x1e0a3a0c4a30d2e 0x269c3534c378e52 0xfcc268872d04fa) (w 0x1a5c3d781b30f06 0x27c5334c658946 0x9f400580150022 0xecc396827704e2)) (q (w 0x1ebc6328a4b09a2 0x299e3a084a30d2e 0x12dc3c5877708c5 0x180c0d985bf0eea) (w 0x276c5f544638e82 0x105420885b904b2 0x128c34b87af09a2 0x80a632ca67003e)))) (q (q (q (w 0x4410f420388f6 0x80c616815306be 0xecc63282b51252 0x299c2318a4b09a2) (w 0x1a5c3d784d50e82 0x12dc46644638946 0x1d063e887910fa6 0x16d439685430625)) (q (w 0x502189c4150822 0x15ac0b180ef01e2 0x53c0db809900b2 0x25a02cc71b0f46) (w 0x24a41018c2d06be 0x1d2402c8763056a 0x1d0452584d10626 0x1ebc231877b0f92))) (q (q (w 0x13540d984a30d2e 0x23dc1b485088283 0x175434b89c30596 0x119c23987af08da) (w 0x9ec59e872d09a2 0x138c2bb85568407 0x134422c87af0ce6 0x2914061828b0e5a)) (q (w 0x12dc49689eb05fe 0x80c00f877d0b7e 0x1e0c1f984d50282 0x6cc3c481b30f16) (w 0xc4e26a814106ae 0xfcc26885bd1489 0x1ebc1ab8783003e 0x80c1898bf90d2e))))))))) (q (q (q (q (q (q (q (q (w 0x80e0a084d50366 0x6cc10183570ef5 0x24da0a0c4d50282 0x1e14394844915b2) (w 0x80e25b87830f16 0x622189c69912a5 0x28d464b41438286 0x1a64284859d04ea)) (q (w 0x16fc25b835b06be 0x1e6a101c203194a 0x11663d087991332 0x11644ab84031005) (w 0x121448d4403803e 0x118e5e481c308b3 0x50410184b70805 0x1e12101c1b309aa))) (q (q (w 0x100e3c1878b11fe 0x14fc12b820b16c9 0x72c2448521005a 0x35c0c444a3878a) (w 0x172c5548487042a 0x14fc49286210a42 0x56c1af8b65037e 0x56e38384a302a6)) (q (w 0xd6c251c35f16c9 0x56e0ad85c9124a 0x128c2bbc1bf18a1 0x56c23c847d0e0e) (w 0x148a0adc4b70806 0x327a0e5c3c50396 0xecc0a9835f15de 0x56c3d78a4b09a2)))) (q (q (q (w 0x5040d984b70806 0x1e120adc4d50406 0x16763c1878b126e 0x12c20a1c1450285) (w 0x2d220a2c4b70252 0xd4402f880d0132 0x172c14781ef043e 0x7c29f89250c42)) (q (w 0x262c0d984e30b3a 0xd6c5b2815902a6 0x1354271859d06be 0x80c25b81b30282) (w 0x15c44aa405f82b6 0x1e2c3ba8785003e 0xd7c00841598f06 0x17340a2821e8b3b))) (q (q (w 0x244401984890892 0x5641e289cb0a46 0xcc0a989408067 0xecc00c80930b3a) (w 0x15aa019c1591496 0x1db436e814581da 0x13444c5803282a7 0x80c0ad805f0f5e)) (q (w 0x50426a81b3096e 0xcc4bd87d28067 0x100a019c141096e 0x6cc01984b706ae) (w 0x30da019c14109aa 0x313c640405f896e 0x16fc25b8a2f18de 0xcc34b87af0282))))) (q (q (q (q (w 0x13540d9805f06ae 0x1a5c3d7899b0892 0x12dc4bd40338066 0x50401987d300bf) (w 0x1e0c25b89988067 0x6120acc78b0f0a 0x26743fb415b842a 0x26644fc879a8407)) (q (w 0xcc61f898b0406 0x5641ab84b70282 0xce0a084d50366 0xcc3e9814100bd) (w 0x12dc46687748067 0x17e0d9878b0f12 0x17540a0c2cb0a79 0x119c239846d0502))) (q (q (w 0x1cb42688b33168a 0x17e019805f04f6 0x6cc02f8c170f09 0x1e2400c89ce80bf) (w 0x17e02f84b70366 0x222a0acc85d0d95 0x16ea101c415081a 0x60c524809b17fe)) (q (w 0x9dc1288253037a 0x1db210fcb950e2e 0x255c400879b184a 0xabc15c821f06ae) (w 0x119c2398bc90baa 0x2d1410184d113a2 0xcc26a84b7042e 0x2eac172428180be)))) (q (q (q (w 0x27fc26e440385ce 0x100e4d884030d92 0x1e5c3ae88c911e9 0x11cc2ea82950806) (w 0x6452884d108ce 0x2ccc14084b7003e 0x13541ab8033168a 0x286c1e5440380be)) (q (w 0x100c14084b70032 0x100e26a805f06ae 0x14f61d983b509a1 0x1a6623384731791) (w 0x15a4242821b13ad 0x134420684150a7a 0x2d1434c86c71792 0x100c3a0c2b50066))) (q (q (w 0x17e02f82810a7a 0x1db2140c9570f09 0x255c201c7ef17da 0x1e2c6408774901b) (w 0x249425148f58eee 0x119c23987af0e0e 0x14f410184d11416 0x1c1c4928b8c8947)) (q (w 0x315a3d7c46708e6 0x15a40fb872d04b2 0x1ebc2688415081a 0x15a463a8b929223) (w 0x30f420a8707051a 0x1794505881308f2 0x128c00c801f1222 0x23d429e8b3309aa)))))) (q (q (q (q (q (w 0x16fc0d9803300be 0x11cc489428d896e 0x14f459984d11416 0x7c0fb880c9223) (w 0x105420682030ad2 0x12dc47a828d1222 0x2d1402f81b30b7e 0x282c392428d8066)) (q (w 0x2d14599805f09a2 0x1c96146853d0066 0x9ec353808d003d 0x7dc140872d0b7a) (w 0x1c9420a840d0ad2 0x6cc25b87810eb6 0xcc5a2805f09aa 0x13541468357051a))) (q (q (w 0xff433c89c6811b 0xbbc24483c7000e 0x119c239861f0baa 0x2a6c2c48c4709a2) (w 0x2ccc25b844f185a 0x150c5b2428d8366 0x311c2da89970aca 0x282c4098479082a)) (q (w 0x2ccc02f828d0bca 0x23429e8033168a 0xa360d984b70502 0x311c2b28b8b16b9) (w 0x80c20684150e5a 0x2dcc58389748a7b 0x15942b48c3d1716 0x134420a840d0a7a)))) (q (q (q (w 0x2d1402f828d0d32 0x87a02fc08d0066 0x2414369408d842e 0xabc15c808d0032) (w 0x119c23985d5052a 0x1d8c3e38a5109a2 0xc1c2bc8b451666 0x1dec01984b70f22)) (q (w 0x17c3e887630366 0x6cc3bd84d506ae 0x1643a4408d80be 0x6202cc77b0406) (w 0x134450587af0946 0x13545a287c900b2 0x6cc3bd87c70066 0xd5c046805f0ec6))) (q (q (w 0x17c26a81b30ef6 0x255c29e87cc80b3 0x80c5a284b70e82 0x1dec02c869909a2) (w 0xce02f80330366 0x137c26e842d1889 0x1ca417f89eb0186 0x1e0c3be84b70f12)) (q (w 0x1e0c34b850680b3 0x2494316861a80bf 0x2362f5898d0ca6 0x133c50e8a0b0e95) (w 0x1642f5805f011a 0x1dfc01985bf096e 0x1dea02cc1b30ef6 0x6cc02fc7830bfa))))) (q (q (q (q (w 0xcc02c836d011b 0x12dc113828080b3 0x87e0d980330efe 0x119c5a9846d0281) (w 0x15d4412821f09a6 0x18120a0c0590066 0x2874140821f939a 0x12dc3ba83070282)) (q (w 0x1d6c02c877f0066 0x502146c1b30f12 0x506019828d06da 0x1dd44c686830ca5) (w 0x15d44b78912851b 0x1e1421885eb096e 0x3004146836d0226 0xcc0d980590282))) (q (q (w 0x50649f87fa80b3 0x3bc321428d8e06 0xbfe0418091012a 0x253425b8c250519) (w 0x2c14426428d896e 0x1f44612879088e7 0x1d8a146c28d0947 0x255c3b6422d845a)) (q (w 0xa34116876a89a3 0xa364128032845b 0x2ae41fe827d1661 0x13562c289091116) (w 0xff40308067015d 0x2b042b4817303e6 0x2c4c088834d0032 0xd741b08b5309aa)))) (q (q (q (w 0x89c48484d31572 0xcc64185750b0a 0x94c13a811080c3 0x2f7c04286bd18aa) (w 0x30943e8870313ea 0x80c2698b53055e 0x2be01984b7042e 0x1f3437f8b2f0db9)) (q (w 0x12dc057801912ae 0x16425b806109a2 0xf2a057c22d051a 0x16405784b700c2) (w 0x1641b1822d051a 0xcc02c83590066 0x103420a856480c3 0x1eba057c41909a6))) (q (q (w 0xf545d2411188da 0x1a5c44687170a86 0x2dc63c422791ba 0x14fc5d2828f03de) (w 0x174434b857702e6 0x89c492847908fa 0xd8420884171926 0x444269863306ba)) (q (w 0x44664185eb096e 0x89e49283611925 0x320c08884a118be 0xcc03085eb00b2) (w 0x8b623c88688223 0x15a4649834d124a 0x18cc1ae8361081a 0x89a146c5eb09a6))))))) (q (q (q (q (q (q (w 0xa34233846d0e0e 0x164088841d09fa 0xd6401980610bd6 0x1641b1803300b2) (w 0x24fc3c140598066 0x283c47940618dda 0x2a6a088c43f12d6 0x3f44558019155a)) (q (w 0x44434b89cf0cea 0x1e244d386a7087e 0x1e0c1f982810f06 0x1dfc3bd808d143a) (w 0x16401981b3096e 0x44634b8312811b 0x9c45c282d11925 0xcfc592819c844f))) (q (q (w 0x641ae8c9318ce 0x16d44e5853b044e 0x1a6415a872d0f56 0x20aa113c4150822) (w 0x2acc48d84870eb2 0x18c4231428d8392 0xad44e9428f98ce 0xc4c07f81468627)) (q (w 0xa341ae828f1282 0x15d464189cb1936 0x15d426982270222 0x23434c80331906) (w 0xcc046836300b2 0x446648801e811b 0x1a9c14086ed1642 0xcc25b882517be)))) (q (q (q (w 0x89e0d9877b011a 0x3f45ab85cf0911 0x28c17e83150d96 0x161410f843909d6) (w 0x1e243bf80590066 0x133c50e82810366 0x12dc3bf8775044e 0x87e04680330366)) (q (w 0x1d6448d81c102ad 0x15a41ae821b1926 0x134c20a840d0406 0x1a6464180af104a) (w 0xd8c019805906c2 0x236019808d043e 0x7c47d829109b9 0xcc3bf837f0046))) (q (q (w 0x12dc0d98059011a 0x87e25284888407 0xcc04683590405 0x28742a38650811b) (w 0x12dc3c1893f0dda 0x1dfc019808d0bd6 0x2a6a101c1b30ef6 0x28745058547089e)) (q (w 0x1dfc2f584cf06e2 0x204c3ac86e6844f 0x16413e8c0710b2 0xcc2c280af011a) (w 0x1bb43bd877f0222 0xcc02c808d044e 0x265c1b940af8366 0x244c2f28479116e))))) (q (q (q (q (w 0x20945ef86a7015e 0x1dfc10182270aea 0x17ac02c81b3096e 0xbda057c033011a) (w 0xd845c5865308f6 0x17ac54082b51792 0x1d6442c86968223 0x2d0c56882731172)) (q (w 0xd9c1b5801f1536 0x26ec50584151106 0x1dfc05783210226 0x16404685eb0222) (w 0x1552019c1b30066 0x166173861101ce 0x612019c6850065 0x23617d8ac701fe))) (q (q (w 0x2de2057c2d105ed 0x94c00f402d805a 0x258c2a1890c8223 0x44c0d185430662) (w 0x6ce1ce8a468227 0x19ac2f58591076e 0x2ed43ad420390ee 0x17ac4378202844f)) (q (w 0xa362f689248503 0x752030c0610ef5 0x75459f428f805e 0x9445f782528627) (w 0x58440d8ba886ff 0xf562b08aa88797 0xff624784930105 0x1602206c2d5066d)))) (q (q (q (w 0x27ec00f44118972 0x2ef41c082fd04b2 0x2c0430f44158706 0xaac5c144178636) (w 0x137c20485aa8873 0x12ec26f4437886e 0x16c321444f885a 0x118e26f8425179a)) (q (w 0x293a233c1e91569 0x8dc49c446d8b26 0xca45d9447b91ba 0x2da267c38d065e) (w 0x2eca08cc15d0232 0x85c47543198632 0x20144f886de89a3 0x135604f88e889a7))) (q (q (w 0xd42275c09b18a9 0x2df2283c2b30196 0x40438a453d8566 0x15e619282f68aeb) (w 0x2b922d5c1c90a45 0x16f61928c2d03c2 0x4fa2f2c2d10c3d 0x179209fc13b025e)) (q (w 0x8e405b45f98bf2 0x2c5a745fd846a 0x29a451e400b8022 0xb445c9460584e2) (w 0xcd41968b928c5b 0x18c629b8cb0866b 0x1aa4319c8d90d79 0x194e4d888c88ca3)))))) (q (q (q (q (q (w 0x21143c08a830eb5 0x25241e5877a8ceb 0x1a661c085828d0b 0x102e2b2840b0145) (w 0xc94373c1bb15b5 0x1c9642383848e0f 0x263a3a0ca9504a9 0x83c545474985b2)) (q (w 0x6ec582809e8e97 0x145412847ab915e 0xfc05a45b38b66 0x14ec2dd40b5813a) (w 0x186c20686208f5f 0x20362b88626881b 0x942409c9b70a41 0x1932147c253051e))) (q (q (w 0x77429948258a4e 0x14ce1f9855a83bb 0x2a72422cae90b75 0x1e42423c35f06b6) (w 0x15c33048698702 0x25b449d80bf08b6 0x5840b1801d196a 0x137c26e83d1025a)) (q (w 0x740fe88c280af 0x5840b1834900aa 0x1560f480d2803b 0x91a0fec4ed1485) (w 0x19860dd835d06c2 0x1f7c5b380af048d 0x1a0c17b486f8376 0x21bc1aa879b069e)))) (q (q (q (w 0xa544fb86b8869f 0x159c1c082fd05ee 0x1e6c1a7891d09e2 0x21bc1aa823b045e) (w 0xbe41a7c6610392 0x2aa411a82468cc3 0x2bda35cc2d104a2 0xacc54b8adb06aa)) (q (w 0x1edc3ef834f0552 0x22ae1c0879a90df 0x198633082fd10de 0xbea437ca751135) (w 0x22aa1a7c34f0cc2 0xb44123831d05fa 0x198410586b88cc3 0x582178c34f05e2))) (q (q (w 0xd3c07383510252 0x2a5c1c1879a8cc3 0xaa4179825104b2 0x141c3ef87b70cc2) (w 0x2c1c334434f869e 0x8541a682f11372 0xc5445542f1869e 0xc1c3ba434f8f36)) (q (w 0x4ec3c245078f12 0x164c45646618f9a 0xa741a546b98342 0x22be13b8a4c9157) (w 0xe441ca85570f61 0x24414d83469173 0x230e0b0816301e2 0x3102464c15f068d))))) (q (q (q (q (w 0x23240b082e717b2 0x64c00e429b8536 0x760b080ef1186 0x1c020c9c1db0701) (w 0x7b443048c3825a 0x2ac0904861980e 0x19c59648c98246 0x23ce138871691d7)) (q (w 0x23d61548b1d04a2 0xacc073856b1141 0x13940f689c09143 0x95c12a869501a6) (w 0x227c33288a1159e 0xbcc17782a9052a 0x52c15a86670312 0x2dac15981870732))) (q (q (w 0x22865f487cc8297 0x23d20a5c1010295 0xbcc45880dd042a 0x188247ac2ef0296) (w 0x8d438b81ed1432 0xbbc45888f505e2 0x52c10a824f0552 0x52e0738c3305e6)) (q (w 0x7a127c46908ad 0x148a0a5cc850296 0x9843d042f1890e 0x93c30f44699006) (w 0x86c547424f8e9a 0xc942a189608e9b 0xbe45c389f69163 0xad438b83251162)))) (q (q (q (w 0x2d52458c14b0552 0x24d413d8b1d167a 0x29fc3ed48f5869a 0x54453c8b4d0fae) (w 0x1c5c39e8bb316ca 0x9cc5124151852a 0x24d415482b502a2 0xd641aa834d11ea)) (q (w 0x23d610b856682a3 0x2d445b088c7171d 0x54417e831f063a 0xd641aa82a9056a) (w 0xc8453788b082a3 0xd541ac81510c06 0xd4c0dd867e82a3 0x180c53780f89163))) (q (q (w 0x11fc4b440f98642 0xd5417b80f903ce 0x3e6190815106f2 0xbd41aa88b101b9) (w 0x1be20a8c15105ee 0x254c5d98357077e 0x6941aa81ab09fa 0x1f9c28183590fd6)) (q (w 0x2cf20a8c0f902a2 0x23143ef437984f6 0x2ce443187d706f2 0x1f9c36b8883092a) (w 0x3e427e81a909fe 0x3e60a8831f05fa 0xefe18e838716a9 0xefc1aa88831671)))))))) (q (q (q (q (q (q (w 0x88207cc15101f2 0x2c141288adb1082 0x54613981bb063a 0xe1e54e83870cfd) (w 0xdb41b381511906 0x2b6a1dfc0f906d6 0x6ec18e8ab50366 0x18bc1b3838704e6)) (q (w 0xefc1c3c50106d6 0x210c55e43bf81f2 0x294a36bc4e10522 0x1af23f5c36515f6) (w 0x12f43f5816d17be 0x1fae1df88090fa2 0x1cdc3de87e500ad 0x1e243818809097a))) (q (q (w 0xefc3e887eb01f2 0x2ad45e38ada8fd7 0xc7613981bb063a 0x1f7a420ca07171d) (w 0xc7c33f837912ae 0xc7439e84bd1082 0xc5c1658b5686f3 0x5b402b86c0862f)) (q (w 0x2f7c34d82791232 0x125436786c30daa 0xde418b87eb09ba 0x3e400f83bf0fd6) (w 0xefc3f58379150a 0x1e2a420c0f9003e 0x7c1df88411342 0xc5c148488381f2)))) (q (q (q (w 0x1fac1bc88411106 0xc5e07c801f077e 0x1a9c04f8c0d0b51 0xe340b7823b11d2) (w 0x9b4148831f1066 0x1e2c25e84dd01f2 0x3e400f83bf062e 0x23a40428842863f)) (q (w 0xc5e00f8317063e 0xc7e21585b91899 0x117c47480850401 0x1bb2100c8e9010a) (w 0x23a40428201173a 0xde607c83690403 0x31ca22fc94b0d95 0x3f456589bb062e))) (q (q (w 0xd9c1b282d908fe 0x1eaa2d4c851047e 0xe1c1bd8c2b0d46 0x29bc33f827302a2) (w 0x25a0a8c6030642 0x5441df8317063a 0x16a41bc823f01f2 0x200c45086fe81f3)) (q (w 0xc5e137801e82a3 0x1a9218ec435084d 0x264045801f18aa 0x78c3164321810a) (w 0xe1e31887b686f3 0x2b7a1dfcc4d1205 0xbe22d4ca9d0376 0x2d94442462d8296))))) (q (q (q (q (w 0xad448e822f06f2 0x24a2318c2d103c6 0x1bb60c281890736 0xad417b863105f5) (w 0x18b631682f48c63 0x19b6218866d12ad 0x1eae0e083250c59 0x17423dbc5011461)) (q (w 0x130409847eb8bd6 0x130611d88f48263 0x2812420cbad1211 0x218465948518662) (w 0x19ee250867a9107 0x312a005c1ad0015 0x13dc0ee40d581aa 0x1261d6804883bb))) (q (q (w 0x21421f1c1a107c5 0xc6c51348518342 0x12621f8048910b 0x23fa1f1c26f07c5) (w 0xd745b2443f897a 0x21447848a186c2 0x23c60ba81269163 0x2f8247dc53f1141)) (q (w 0x2c6c5d248ff84b2 0x2db40a048fb91f6 0x50640487030fa2 0x21404c8a93003d) (w 0x1f8c01986349207 0xbd2484c5030a02 0x2cdc008490d94aa 0x2e6c48340118372)))) (q (q (q (w 0x241e39f89468373 0x1eca07cc0f91269 0x25c414a87791742 0xd1c6534911803e) (w 0xa540bb815d0252 0x3e4011801912e2 0xedc3968347803e 0x64070891115d2)) (q (w 0x6a457185ed1512 0x8d42dc8239045e 0x24c415b83770476 0x310c0d08971034e) (w 0x1264416423981f2 0x6a437486970ad2 0x8ec11a85b9045e 0x310c0d081a71262))) (q (q (w 0x8e62a082390c3e 0x2b2c127855509b5 0xd7c01d82b30296 0x684621862d122e) (w 0x8d42dc842b0472 0x310c0d089710476 0xec11d81d88077 0x24c4019866a8077)) (q (w 0x6840d3803b06c2 0x1ba201dc23b1886 0x6a441685690d2e 0x16dc30a822f1886) (w 0x52e11d82350b72 0x2ae42ea809b07dd 0x16e40d9814b08ca 0x8ec11a85b70c2a)))))) (q (q (q (q (q (w 0x8bc51e8251038e 0x27a0a5c2350076 0x8e600b81d995d2 0xfbe24482f30bad) (w 0xe642b4839b0d2e 0x17b4429823918fe 0x2c0a11cc1c70c3e 0x1a5c30f83ef090a)) (q (w 0x52c429823910b6 0x9440e38c430352 0xec2dc822f147a 0x24a20a5c2350476) (w 0xbdc5bb8189019e 0x71c0a582b50a7a 0xec11a822f04a2 0x33e0bb80808077))) (q (q (w 0x52e3e58bc30f21 0x17a11cc0991086 0x2e74030405f973a 0x25321f7cacb00c3) (w 0x1342232c7910b06 0xb2c38b44db91ae 0x235c4478253046e 0x148c0c381bf0432)) (q (w 0x115424185d30396 0x6cc59b893309da 0x136e26d8acc8a7b 0x2b74008853b1481) (w 0x7f447e8b188aab 0x29e410784c11562 0x17b627685550022 0x15a21eac3d50b6d)))) (q (q (q (w 0x216c13885b9165a 0xeda374c589041e 0x2c142c8884d16a6 0x23bc1e083c5164e) (w 0x9dc44b81bf0b6e 0x1d34566472d8a76 0x16e40da85b490a7 0x102e20785870816)) (q (w 0x216e2158099084d 0x20840f083b90f5e 0x7c008853b154e 0xec405185550b12) (w 0xec4051841914e6 0x94c06e84888aab 0x290c00388d7078e 0x10642cf82370466))) (q (q (w 0x15541d880a308a2 0x12222cfc5e7075a 0x208600383c7190a 0x208410e48979486) (w 0x1222410c23f112e 0x61417788978062 0x6ec509825515b6 0x208400f8277163a)) (q (w 0x35422883a9056a 0x179c1d688c10aaa 0x28c2cf85890022 0x3b43b148218762) (w 0x3b43b948d78da6 0x40c24449118dc6 0xd345218007078e 0x208452f84db0032))))) (q (q (q (q (w 0x3542cf85890022 0xec41d680a30aaa 0x155622888c10bce 0x202437188d30ee5) (w 0x1f4446987628b3f 0x1894410c4bd0da6 0x2c4409149178b3e 0x12240158031006e)) (q (w 0xc1c173402b81f6 0x24c6404877310d6 0x1e44175864b11b1 0x2ff43e8876302ca) (w 0x24c61a083571262 0x2b2c3148aed0fa5 0xf1c24480e71262 0x24c614a80190056))) (q (q (w 0x1a822cfc8210b3d 0x1a8626f81f90856 0xed452f89310b3e 0x11d42ec86550762) (w 0x10642aa84510ba2 0x179c1d688c101aa 0x2af45b4879081ab 0x2da43d048218da6)) (q (w 0x208425e86e30882 0x18e2350c6a10f52 0xf1c0188037000e 0x1a8400c80fd0912) (w 0xeb406a80f9056a 0x230432a85e70762 0x155422885d10bb2 0x9c428440378832)))) (q (q (w 0x61c4b28b050a9e 0xed45d180fd0392 0x195446084190752 0x35601b80190396) (w 0x27c46481f10671 0x1c121d8c51d0c72 0x1cec3f4878b00ae 0x233402bc7d30f82)) (q (w 0x2b2c42586a197ba 0x48c090804d02d2 0x3341d881bf154a 0x72c06a8a5f001e) (w 0xa542f383ad0032 0x174423a86551182 0xdc20c855508a2 0x1ab))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1338782651207984607975840436797446),(5,8412526041763293757582),(8,129204697268392),(10,1026919682631073939),(12,1425561),(13,9740097065692600344590),(14,264949393987797704904710307866),(15,1425454),(17,12281446447),(18,1135043456009437274),(21,4624924243205057563734479222243463),(22,824254950485975175),(25,1990877),(27,1094501168456573108),(29,9187573055920308412589),(30,1139543212648267957),(36,596752388456989396940082192529),(37,4888635183947949998675866315522182),(42,1026922431947088043),(43,1135009371148746844),(44,63475910985420550999302194),(47,128655343976462),(48,1053944577855815694),(52,129207784136843),(53,111612913737874),(54,1062978719843827886),(57,623997044324478254521815269548),(64,544755278406032920444406988938),(65,15052993570294320398402),(68,138554572505232),(70,58639654561377445085495434),(71,8929264587446643253417),(73,136904701657257),(75,98967590600794),(80,11678122127),(81,129758144512204),(83,1121528814205984944),(87,100617462104214),(88,7674638254518985408648),(90,62870636662092568835793031),(94,32437338038291),(96,282270278373146871828672757766),(98,534854176828936409132123234440),(103,4462635250373628241199814742769802),(104,133605830647955),(105,1026919682966642856),(106,73450582429282325310636185),(110,1425559),(111,136904701657289),(121,14462490561363849658374),(124,1581239),(132,1139544311555596466),(134,180241),(136,96768432914478),(137,1121529364297031849),(140,36558171682005433899783182154179158156),(152,563008783400787997),(158,74962256307231153843945528),(159,864759304283488283),(160,1135043461243961464),(161,1022419930287661190),(162,3691372569),(164,12483526811),(165,8633940996795402772527),(168,1135039063197450352),(169,1080963976328511535),(171,73450729886136376067539078),(172,837753097467387918),(173,7158178969948368552070),(179,74962256289192566078259256),(188,80273610948643),(193,873790146729820294),(194,873792345753075846),(195,873796743799586950),(196,124804368777350),(201,4362477609),(204,14905419600110310195234),(205,873791246241448070),(206,873793445264703622),(207,873797843311214726),(214,107214464712872),(216,9335174024610325127337),(217,16376553667),(218,1049464069583937707),(220,102265050603547),(229,127008761045127),(231,819750800968704134),(232,1035927981531660455),(233,1035923583082487942),(234,1035927981128999046),(236,596756015529632172601532039302),(238,277330306866150144393750085666),(239,481917598876090382),(252,136355549216860),(253,864789546289922112),(254,1094503917570834570),(256,102266326851740),(257,76473745663681218024734920),(258,132502963200081),(259,10994736881930342875180),(260,563016481593196635),(270,837765199746654346),(271,74961223181460147881050262),(272,1053944578930204810),(273,1053944579064422538),(275,69520097636370898410143791),(276,284756435575738605669514952710),(278,1139547611231625394),(284,1053947875585122351),(286,601709891823448838970495361158),(289,8412584595155519340700),(291,1080962878159519856),(292,338961118025542287530887134731929710313486),(295,1121529362283692178),(307,123616834470152191827386402),(319,16107307096),(320,76473745663681218024767700),(321,1085466478122246234),(322,869295894494945425),(326,1121529912375287977),(327,8486322025807343861928),(328,1116994972370542650),(329,8855301948225745158288),(332,136349643571292),(333,136123914217843328727649065152279419633670),(336,68726658129979),(337,1040432681274704047),(338,11289920813158069854226),(339,282270278373146871828672798730),(344,1099011913835520147),(349,837769598330101906),(350,106114147655770),(351,1089973376486105234),(354,112434676557185976996888658),(355,68725651284021),(367,127008761127081),(376,127008760971415),(383,2028448957264014187373290934427663),(388,123617129618052973334986786),(393,69519950035413760782499974),(395,97318390079534),(396,73146838206245638688153714),(398,62127104729102),(399,129754184417361),(400,842273197486686223),(405,1116992773347090480),(409,810742502202146832),(410,9187505471138766872729),(413,1116998273120780440),(414,1035929631336022183),(417,8670987639222433071242),(419,313096335110131275101253683324730742014092),(423,1080969471806275609),(443,138551351525532),(444,1026922431410167975),(447,8597218666330316988586),(451,136904701403248),(452,1094503917571096749),(453,5369315375),(465,925784),(479,8855085742453987041328),(483,126457260597382),(485,102265051111446),(487,1135009369000992782),(490,596758131887767320998675079337),(492,7416487435122425118868),(494,138553900974173),(497,52896887902249042893193350),(499,8006792252681929171110),(503,1135035761441341454),(507,139101174448302),(508,1121528812863299737),(510,15052993573043099418649),(511,15705137290),(513,8855473083357954695210),(517,8892389114799929794740),(518,75264192533143952200892568),(519,129207784546474),(520,307042076882487435244375392300),(521,9298244509318241452204),(522,1040438178832326721),(523,1121515066753458342),(524,139104530219221),(526,9335174031210683580598),(539,7583932464),(540,101167352160403),(541,623994323982733347670090113072),(542,517972787932651562),(543,68727060914267),(544,1135043455740772441),(546,16107839632),(547,1067480117562171565),(549,1139547058119966840),(551,745549),(555,133055135768722),(556,1094490720478617766),(559,56220658967276348559015992),(561,20771215873191845066701642312620032006),(562,128655746629696),(563,8929061901823307538601),(564,9298239982621621100591),(566,139104395853997),(567,128104850071694),(568,455616342022563348727372857480),(569,601697498894834647785387901062),(571,68727060914280),(573,1121528813870252205),(593,136352327483447),(598,4243192539749491818523),(599,1089973924697964658),(608,1058470169796796589),(613,2515266406971510306941989988876316),(614,7084387477404149874743),(615,73147133322625620112515186),(616,1058448728514699406),(617,1117025758696325185),(618,788225052210446470),(619,8966176068551893532811),(621,1058470169796796585),(627,194620672491619),(628,102265050841102),(629,842269349196734603),(631,1085496716772614289),(632,16242229475),(633,16242262243),(643,9150449853946866901047),(644,76171477315282263801692328),(655,63228025987127),(661,563016481593196636),(663,1085473625417654417),(665,59380809293866),(666,7121271971550816567440),(670,1099011915513651375),(675,136905573867689),(676,1117024664621465768),(677,1080992019110232232),(678,1117020816129196200),(679,9150666051479267508390),(681,138555109343376),(682,1094503917235642548),(693,385046),(698,7084373966059203543104),(699,1121523314097250473),(700,1121496924475957398),(701,2535581007851665260734022372622370),(702,9187573050975391776947),(703,1135043455740936283),(704,307042076882487431396084695084),(705,105563586011200),(716,1135039063399415980),(717,109408387129442),(718,8412557569709195894923),(719,9298276005922961522781),(723,297140974714950986839901093940),(724,579424854020289055635369484460),(725,1040455772025577647),(727,69519950035413760782459014),(729,72846377854976078946623658),(734,1121528810648772777),(736,544999334170198057),(750,544998782736703544),(753,139104396050605),(754,136905573990581),(755,133605831155925),(756,112434676557185976996626482),(758,74962366992199749779972264),(762,1810520),(763,9335110971466762797229),(764,139104932790453),(766,936843840987472008),(767,1134992876326576175),(768,1135043461982617780),(770,1085495065290580110),(771,16309305525),(790,1121499123901980838),(792,1094477526070411414),(793,9150233614644098236432),(795,14351864145614343323654),(796,8633913992245169733770),(797,14499438098204019736582),(798,75264229273503114548084790),(799,14315123789751604543522),(800,14942159955973048975366),(801,15089733908562725388294),(802,15089887040847405711394),(803,3350793),(804,136901546942569),(805,3288653839),(806,563012083009781840),(807,297135835857880420980431011864),(808,9150449830856921317392),(809,1116998272919207993),(810,136905506963669),(813,94012204007450),(815,80273610948709),(816,131953878499355),(817,14942313105852063088706),(818,1035908187906162790),(819,1089951383434608754),(820,1080944184179867760),(821,1139547611231781084),(822,2515318406498379772378628196204610),(824,869295894964707473),(825,34458075586179676921987090),(826,70730646787499302584705038),(828,129206173704365),(829,9187433412444143427720),(830,702641815480746012),(831,8412544060560386654376),(833,1515585),(834,12483526678),(836,132505110683753),(837,9335151511563212128460),(838,1116972981198831736),(839,127008761258150),(842,1053922586415644778),(843,15705358563),(844,105563586011192),(848,76170960576741527583137884),(849,1121502421430018193),(857,1135009369000992785),(860,9335169526511208628397),(866,684627416971264024),(867,623996742240588306150480822446),(875,1116994972370468878),(883,7158165463547868733609),(884,132506923163821),(886,73449143448125039587704966),(889,1777744),(893,1035913683047768091),(899,9187352347652193116329),(900,1094477525197996179),(902,138550948364302),(904,837749804301860922),(906,864771402066083904),(907,1026919683100868776),(908,58829979664410),(910,80273610948698),(913,58829979664443),(914,4464621021529241034800),(916,58830046847058),(918,601711705507443278376089280681),(920,58830046847035),(922,2454431560583041301546289728946210),(924,116005658124347),(926,1135006073687965820),(927,138550948364315),(928,8412584591307429953678),(931,11677392921),(932,16309174453),(933,129207784300717),(934,9298240006267967332491),(935,9150666051479267909830),(936,9335169527061703000269),(937,16107905168),(939,76473524293741835720483018),(940,124806851911818),(980,138555109081181),(981,1121499123834757255),(983,1085494517749383337),(987,130304208887976),(993,1134987379708313724),(1005,1053941280395296874),(1013,1139547611231699154),(1014,133057014022225),(1016,950360687183601812),(1029,27203930336646697224339496),(1030,68727262290027),(1031,7583907910),(1032,6980165699),(1033,1044962118283689998),(1034,1117019161626460249),(1035,8486186887577791701081),(1036,1117024659184681049),(1037,6107389974),(1038,136351925075990),(1039,1117012018828288152),(1041,1026940025743884441),(1042,4612231016111888195664),(1043,824256599686439062),(1044,100617260703894),(1045,74962256293719262832951494),(1046,1026940026280878283),(1047,4787213233618450788608549353701516),(1048,1058448728514674830),(1049,828762948495417479),(1050,8929066404872709161106),(1051,62126769504303),(1052,131951865233501),(1053,828762947153240211),(1054,133050571571281),(1055,6752310054181652938822),(1056,9150670557827942711496),(1057,6107389966),(1058,72846340947968885301575825),(1059,8412557567510642491549),(1060,544997682687975472),(1061,1116994972639232050),(1062,8965991420966902775942),(1063,544971292731129894),(1064,1121528811387101353),(1065,9298240006267967332527),(1066,1085497268139057325),(1067,70124154677265752803598426),(1068,1062978716488294539),(1069,14026326063),(1070,3691192334),(1071,16106864721),(1072,1139543212648169641),(1073,1044962122311065775),(1074,559606930624056423382736355374),(1075,136904768422041),(1076,12885639224),(1077,86319984803898),(1078,14315123807345938333762),(1079,8523413676186657964167),(1080,9150666051479402201283),(1081,594245071879327059109264850984),(1082,1040432131049119914),(1083,16980418780),(1084,819735405792378934),(1085,68915892971990466314748043),(1086,1040432131183337622),(1087,136905573728409),(1088,9187573042176412975271),(1089,76473450479740094021795985),(1090,76473745650164369345388712),(1091,16309330098),(1092,1058448728581857446),(1093,1062978718233223343),(1094,1139547611231699122),(1095,1094504467595583658),(1096,1040432131049119886),(1097,1139547611231748312),(1098,1139543210634641553),(1099,972892978300444807),(1100,1044962120432017583),(1101,1040432130981970062),(1102,1026919682631073959),(1103,15503745190),(1104,139103456157864),(1105,116560246309013),(1106,16309330130),(1107,842269899086766219),(1108,8892375605098747134086),(1109,517946396431958042),(1110,9150670557827942449320),(1111,1085494515534741673),(1112,788222854663643151),(1113,842274297670213779),(1114,132505715417264),(1115,15772237997),(1116,15704358979),(1117,9335079428127026733224),(1118,8929287095548503801968),(1119,105560297529408),(1120,133605831123122),(1121,1089956879381520411),(1122,544997684231733304),(1123,66528238567449),(1124,65288783350142316842197135),(1125,138550948733084),(1126,68727597662273),(1127,8486367065094702358570),(1128,15905824860),(1129,66528238559257),(1130,102265051127866),(1131,100065759412247),(1132,66524816007216),(1133,1139543212648317098),(1134,1121528814205984976),(1135,1058448728581857422),(1136,1139544862318485724),(1137,1116999922856960055),(1138,517967838720778295),(1139,1117027414004408500),(1140,11745468558),(1141,14027415695),(1142,63225878470682),(1143,9298244509318174343337),(1144,534848132199730245746365169800),(1145,72846193157825370428661928),(1146,1062978719843836079),(1147,9298244509318174482601),(1148,7416487435123968778406),(1149,626472924476831505909705826473),(1150,837769598330101899),(1151,96218407903247),(1152,136897587011649),(1153,129204428840975),(1154,30790016974873),(1155,138550948364305),(1156,16980418674),(1157,1116998273120706712),(1158,6789226075716680278030),(1159,102265050841115),(1160,1135007171857055767),(1161,9187577558973267247304),(1162,1080947481573720129),(1163,9298276005922961522796),(1164,106115020226720),(1165,1094477526070509718),(1166,1094477526070542490),(1167,1135039063264878779),(1168,6107389969),(1169,9298244509318241714380),(1170,136905573990569),(1171,1468229558985113672),(1172,1094498968359362743),(1173,563016481593032760),(1174,68725584314442),(1175,1121528813869793431),(1179,563012083009732699),(1180,1121528813870252208),(1182,8892267458776856535065),(1185,58830449500202),(1186,571997214079711165617330774162),(1187,213009),(1189,544997684231471129),(1190,8633941003392607019072),(1191,68725584248858),(1192,385050),(1193,1099011914909311159),(1195,925788),(1196,991305),(1197,7584186472),(1198,68727262249051),(1199,563013732679901276),(1200,9298280542513306992820),(1203,138554169442397),(1204,1121523865061089449),(1205,132506655146185),(1209,824256049930616982),(1211,116010826260627),(1212,1121523865060974759),(1213,1080992561818730586),(1214,128103306305670),(1215,1040455771153162409),(1216,1022418831984132266),(1217,842273192118280246),(1218,1094477526070509703),(1219,8389353552),(1220,9187573024583421583511),(1221,1777756),(1224,50033147994126),(1225,9187577558973266985127),(1226,623997044361407791257462669479),(1229,9298276039463033012434),(1230,8389533787),(1231,1094477526137757862),(1232,8389353560),(1233,1121523862846480534),(1234,5369315345),(1235,606225),(1236,98417969029258),(1237,15089733908562725429258),(1238,94011465785358),(1239,7584055384),(1241,1058448728716075162),(1242,118761350283287),(1246,9298280542513239957673),(1247,9298240005715929563200),(1249,9187573055923462799573),(1250,68726658129949),(1252,76171477315273469722001586),(1258,544999332492271641),(1260,1121528813869301825),(1261,1450049),(1262,626471715551038917278556504230),(1263,1139544862318362829),(1264,8486331036855090684078),(1265,8929061901822569136274),(1266,9335174016363987919017),(1267,9187564032778806075537),(1268,3691200537),(1269,58830046847002),(1270,563016481593057309),(1271,1058470164830158923),(1272,8120705049),(1273,7158129430352400441490),(1274,6107144206),(1278,1765467133854670854),(1280,1062978719844114637),(1281,9597173830),(1283,8120926233),(1284,901257829432717505183217172523),(1285,1121521666105114818),(1286,1121502421899804825),(1288,15089733922307694616582),(1290,117269494144196338226946082),(1291,76473302905787504613982402),(1293,136351656902721),(1295,4362510361),(1296,623996742166783315452032155739),(1297,1121523865061171353),(1300,102816485294234),(1301,4966195214),(1302,819754099772031030),(1305,1089954680828477532),(1306,1040428282691068039),(1307,1085463728873414798),(1308,5111711971772808855189187672096916),(1309,475424591429361582716973351048),(1310,1085463729074946190),(1311,1085463728604979342),(1312,1044962122311000233),(1313,129207784259722),(1318,1040428282691272873),(1323,9150670557827942441133),(1324,8670811988390934077609),(1325,1135012671227568284),(1326,873796744135131270),(1327,8966135548799832473746),(1328,8929066404873044705419),(1329,7583834129),(1330,1040432681274695830),(1333,8523413684433464967302),(1334,8523413686082732408966),(1336,517946396499173414),(1339,1121528813870399654),(1341,8892123369431062618246),(1342,100617461899414),(1345,463901001410535438),(1347,7583907854),(1349,129207784284330),(1350,9187577560622870315190),(1351,1135039063265132714),(1352,8929021365024385925136),(1356,128655344099466),(1357,837768498281513018),(1358,8412526042313250930856),(1359,864790096045736000),(1360,58035339234529919429312576),(1361,102816283992218),(1362,1116998273120755879),(1363,1094503917638443174),(1364,101716571013289),(1365,139104597278893),(1367,1139539913509134509),(1368,1139539913509036205),(1371,68915671624570731414888598),(1372,14295900304),(1373,1116978479696125980),(1374,136349643128921),(1375,837755298839748666),(1376,1139543212648366256),(1377,58829979648070),(1378,58829979648014),(1379,100617260753031),(1380,720913),(1381,16912711773),(1382,1058470169796796554),(1385,1040455770549117063),(1386,792729753027223687),(1387,96768768532615),(1389,7158165463547868733606),(1392,1053944579802652841),(1394,119309361143974),(1395,139104932921525),(1396,8892357580805304238225),(1397,1117024664621359272),(1400,128105386942614),(1401,66528037666919),(1402,72846525446946367144100034),(1404,869290946692645017),(1406,134704335896755),(1407,1135035757280059467),(1410,96768768655499),(1412,8486475166888049688710),(1413,7969822195093433688199),(1414,9298280541963685331113),(1415,70730536080009972552138919),(1416,68915671633582329186009230),(1417,8892357563211104788625),(1418,106114214731921),(1419,1117027411990945979),(1420,9298276039463032750258),(1422,1085468127255675049),(1423,128106460790951),(1425,138548129792081),(1427,8744810635517526139046),(1428,4929100957977402469016370397888576),(1429,96768767614991),(1431,50031470288921),(1432,1058442681200550027),(1434,76171182131329593450250374),(1435,1925349),(1437,515041091275998237371667669128),(1438,16175112368),(1440,101167351849095),(1443,62129588363334),(1445,55616380669045303061651592),(1446,9298240006267967209642),(1448,1116991675178483832),(1449,139104530112690),(1450,8412584595155787833512),(1451,101167352135833),(1452,8892389116999019921579),(1453,76171477315281164759933111),(1455,1135043461781430389),(1457,68915892971991566296105094),(1458,124806650757288),(1459,8412557571359201657000),(1463,544999334170386488),(1464,123615100178949695544115210),(1466,1053969871388590215),(1467,842270998598623371),(1469,96218878623883),(1471,9298240006267967250602),(1472,534848131166699065170480726152),(1474,1040432681274720431),(1476,9150404801464227528795),(1477,1121521114201645228),(1479,810742502202212376),(1480,824254950418882710),(1481,1026919682631098536),(1483,65288783368158364753363089),(1484,8892199934474763706503),(1485,10469466139),(1486,10469466126),(1487,133605830836371),(1488,58827831918639),(1489,133605830877331),(1490,1139547611231748280),(1491,1035891143395270746),(1495,128108541304966),(1496,1035926881885814886),(1497,1089970077414260850),(1499,4966629423),(1500,797233352721899662),(1501,9335079424828491849896),(1502,7583834159),(1503,4362526745),(1504,873792346222944394),(1506,16711983320),(1507,138555110088899),(1509,1080980472493310064),(1510,15053106169082238533698),(1511,6863017558368784269427),(1512,133603750527158),(1513,1139543212648317132),(1514,9003105606937009897652),(1515,6107389994),(1516,14351864159359312551942),(1517,1237006),(1519,753681),(1520,96768768655375),(1521,579425760714622238660811366566),(1522,1121529912375124149),(1523,14351864157160289263626),(1525,8486367065094702366767),(1526,56628540203050),(1528,792729751214579738),(1529,9335137971074227364009),(1530,6107562013),(1531,9664159766),(1533,50583642456123),(1534,8389558363),(1537,50031738937369),(1538,950361788171845811),(1539,1139543212648169648),(1540,1080992560946315323),(1541,133599052128315),(1542,7181393937),(1543,96768768712870),(1544,11745468582),(1545,3691192337),(1546,1085494517279621265),(1547,1810545),(1548,12282405030),(1549,1085497264984948905),(1550,6107389999),(1551,116006866083914),(1552,58829979476015),(1553,4929105909737559610537468450955402),(1554,8120705079),(1555,101167352037423),(1556,136345482174519),(1557,828762948562706567),(1559,7181393949),(1560,76169411027718040785748122),(1561,1171478),(1562,1121528812326486185),(1563,8633913946610403524666),(1564,50583642447931),(1565,1094503917571121322),(1569,136905372786861),(1572,136905573728348),(1574,16107307089),(1577,8389353489),(1578,842269349196734606),(1580,792729753094332555),(1581,824254950418817166),(1582,824254950418858126),(1583,1139547609419391129),(1584,75263602025642968384438417),(1585,136901480038553),(1588,2028448957264014187373290934427658),(1589,1022423230030520473),(1590,9335119933581074186256),(1592,15369650290),(1593,136349643145306),(1596,16107307100),(1597,8966135548799832473751),(1598,9150404794861318774800),(1599,7158165463545855164550),(1602,1237039),(1603,68726658130002),(1604,8121000024),(1605,138551350657088),(1606,1425563),(1607,138548129538064),(1608,6107291677),(1609,8412557569709464420508),(1610,134702188167317),(1612,1085497268139008167),(1614,131949784858704),(1616,100617260572737),(1617,9335137998011658223760),(1618,16309346533),(1620,1121528813870317752),(1621,1085497266058682513),(1622,7969714102104837218440),(1624,15571148995),(1626,6107537434),(1628,10470252679),(1632,1103507265045233832),(1634,12483518599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1965475 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c4c48b820509bd 0x31cc0fc857f0b3e 0x195446083b50b3e 0x106422885d10bb2) (w 0x19542a9420581aa 0x17a1d8c0d50832 0x15fe00f84758132 0x299404d846f067d)) (q (w 0x7240c382f110c6 0x30843c548218396 0x1e2248bc7fd0fa6 0x2af2498c6cb062a) (w 0x7c26e8291183a 0x23041d483b11042 0x2e8c06a80370caa 0x27c436943b1840a))) (q (q (w 0x20860118917097a 0x2c1453281ed067d 0x218c0e4818705e2 0x1ea4410801f0396) (w 0x3541028ba30762 0x230432a84190752 0x1d0206ac0370aaa 0x27c0fc85bb163e)) (q (w 0xed45b180f91572 0xec654c8252840b 0x5b42848ae10719 0xec4042806106d2) (w 0x5b61da8b63040a 0xfba102c8f703f1 0x81428483690132 0xed42cf816d003e)))) (q (q (q (w 0x15542e885d90caa 0x3c0048419006e 0x3e452f80cd0912 0x179c22888c101aa) (w 0x23a4042806082db 0x1861b48acb0032 0x18428482211499 0x3c0b6801916c6)) (q (w 0x35407c8a5f0012 0x114432a8419076a 0x21aa030c0370aaa 0x1dcc6178705184a) (w 0xd045fe87fd1012 0x1cb42ce40d5856a 0x203431487cd1596 0x213406a87cb0fa6))) (q (q (w 0x19541d483b50396 0x155422885d10bb2 0x10644608061006e 0x1b8446686cc81ab) (w 0x18a4404416d8dc6 0xea6329816d118e 0xea41aa82050a11 0x35400c82b50b3e)) (q (w 0x17642aa803700c2 0x106446086550ba2 0x253201bc3b508a2 0xd540a0816d13e2) (w 0x14242ce8acb18e6 0x148c53581bf0a7a 0x266c300884d0906 0xad46528037178e))))) (q (q (q (q (w 0x7b444f847280c3 0x2eec06ac1bf1482 0x14ec64c851c8283 0x5b61b085910e2e) (w 0xe5c1e083b703f2 0x329401b814114d6 0x29b20a0c061056a 0x8f400883b709b6)) (q (w 0xad46528037155e 0xf043a78488840b 0xcc34583b70b9a 0xe8c3b643a9994a) (w 0xed624a89d50763 0xf061da81450ee1 0x1b4c36d8b470db9 0x12fc1b187028833))) (q (q (w 0x176420c83b50fa2 0x20ac1dc84830ba2 0x40c65283a90756 0xeda1dac2b9056a) (w 0x8141da896b02da 0x5040308ca5006e 0xe6c1cb821e80c3 0x40c01b8061074a)) (q (w 0x1222030c2b9056a 0x32c40d981418c2a 0x17420b6c39b072e 0x173430f41418282) (w 0xd5419b814108f2 0x329404987170a36 0x81615c82b50206 0x54410fcacb12ad)))) (q (q (q (w 0xd5420643b58a6e 0x11f424187eb076a 0xedc2ce823d040a 0x37c38b816d109a) (w 0xdc08180610126 0x18615c82b5194a 0x13ac0b6c04d1701 0x2134243859d192a)) (q (w 0x64658851b1446 0x24c38b84a101be 0x1344784205994a 0xd542ce84eb192a) (w 0x19a211ec7170032 0x8f434a87c308ee 0x1fac10285250c2e 0x128406f82b90ba2))) (q (q (w 0x24c38b8c430982 0x8160308019194a 0x167427588a302d9 0xe6c242884d06aa) (w 0x37c2508717040a 0x6465280370126 0xd844cd416d80c2 0x228c0ba8aa50fe2)) (q (w 0x16745bd84eb06aa 0x81638b8019006e 0x8144268361178d 0x5b40308ca50e2e) (w 0x186030801901aa 0x35652081ed1499 0xc844fa835f0dd5 0x5b615a81450ec6)))))) (q (q (q (q (q (w 0x2641af89f50d81 0x71438b816d0da6 0x7c1e28523194a 0x18603081cb0032) (w 0x5b655181290e31 0x5b43e984770f99 0x259c258416d8a4a 0x2a8c094816d0f96)) (q (w 0x120c28d85370892 0x7f20b6c3610bae 0x18040b680690422 0x79c44e8aa306c2) (w 0x174c241851b0a46 0x329401b80610bae 0x8dc222841a80c3 0x83402e89f304de))) (q (q (w 0x3314035814d14d6 0x1ae1c186a880bb 0x9641378c4d134a 0xfb4033887b04a6) (w 0x111411d841a80cf 0x29ac033806f0136 0x79c44e800700ee 0x1dea033c5230a36)) (q (w 0x30da037c7cb03be 0x264037813b097a 0x1be44689510e7e 0x72c4a280670339) (w 0x174c30b82f700ba 0xdc06f83b7090a 0x146c0f3889d0a6e 0x11542418523194a)))) (q (q (q (w 0xcc03085d70736 0x174037801e80bb 0x120c29181af0892 0x30ea02ec0610bae) (w 0x37c1db805d045e 0x146c0f3889d006e 0xe6c2418523194a 0x6419f405d8bae)) (q (w 0x19e07c887d05ee 0xc0c24685731015 0x183421885c112b6 0x1f443b187cd0c1e) (w 0x10444ad406f8e46 0x1ec43e587f717f6 0xc24337407780de 0xfcc3078431124e))) (q (q (w 0x1e0c3c4875b0f0a 0x1dc3bd870f0efa 0x149428283c90a72 0x1fc4329869882db) (w 0x2ba419c817509be 0x38c236836b0856 0x8940b6882b06e2 0x146c0f3889d0c46)) (q (w 0xe6c22484830a46 0x146c29181e700ce 0x17da033c4850906 0x17458c80670bda) (w 0x146c29181e7113a 0x174c22a84830bb2 0x18465280370bae 0x84c11d888e80bb))))) (q (q (q (q (w 0x1fdc610878480cf 0x8e4353416d8f9a 0x97c0b685b915d2 0x8d411d838304c2) (w 0x31fc01b80670046 0x1c5c1cd81cd05da 0x72400f8ca50386 0x115415d80f90a46)) (q (w 0x19e030805d0906 0x153c17988710751 0x32942c985970b1a 0x21d42bf41c58342) (w 0xdc41178235111e 0xbe20e2c5eb038a 0x14742918617090e 0x11f428b86208397))) (q (q (w 0x5060a0851a839b 0x72c17982ed039a 0xbc417c41cb8ba2 0x71438b82df0386) (w 0x329401b81cb0c02 0x19c2e8805d00c2 0x7c1e08418838b 0xe8a0e5c22101aa)) (q (w 0x7dc1a287850522 0x72c4ee853b111e 0x1c5c29d81f30246 0x17ac5e885d9052a) (w 0x77e29183b90a3a 0x8bc11a82510afd 0xdc42a7840b040b 0xedc2f581df0342)))) (q (q (q (w 0xce20efcbd10d1e 0x77c0f8871706d6 0xdc28e852308fa 0x334063800f194a) (w 0x17403081c514be 0x77e03385d10bd6 0x84e16f88bb1549 0x73c23681d911d1)) (q (w 0x14ec64c41d98e2e 0x25ac1db859103b2 0xee40fe81ca83b3 0x6fc28d8019043a) (w 0x286a0e5c1a103ce 0x23a404f84651192 0x20ac23e821306d6 0x2ac41d483ab06e2))) (q (q (w 0x7640e58717039e 0x329401b85eb03be 0x245e885d10bb2 0x297c06680c7001e) (w 0x1740308067038a 0xda404283ee8397 0x73c19b81d991d2 0x84e1c089be83bf)) (q (w 0x84c51c816909a9 0x73c01981df1446 0x83c0fe41df85fa 0x77c2ca88548427) (w 0x73c28b81cd0426 0x9bc60741cd88fa 0x2c20e7c639013e 0xda40bb823510b6))))))) (q (q (q (q (q (q (w 0x13c23a807d02ba 0x73c00c801f014a 0x8bc0fe404f8066 0x5041dc81cd009e) (w 0x24c06f8717076e 0x31c06681cb1336 0x297c004800f01a2 0x17403381c517a2)) (q (w 0x13e01b8ca500c2 0x152c1d5823b0145 0x255c124405d8342 0x2cd401c808500c3) (w 0x175c24284550906 0xdec3a6891f069a 0x1854440801f1596 0x7b40f98b4d03ee))) (q (q (w 0x2a3430b805d0022 0x98c1224067809e 0x12f42344093991e 0x1a8c0b2824511ae) (w 0x26412480610126 0x7dc0f981ed00ce 0x7c02e8b4d0022 0x2a3430b804f0032)) (q (w 0x10c44f7842480bb 0x1e1460186dc80c3 0x184033c76d0f9a 0x44107828e80c3) (w 0x18642980608127 0x38a052c1b516fd 0x1aca058cc95173e 0x298c3c840cd897a)))) (q (q (q (w 0x3364ab8c8f019a 0x37e3e688430f09 0x2c40b4816b019a 0x1845e08123024a) (w 0x214c5e88a8d006e 0x11bc5a68b05010a 0x24c0d081e703e6 0x185430b805d014a)) (q (w 0x2a3459b804f0a4a 0x15602a8b7e80bb 0x9d402a87530c41 0x15659b8b7f01a6) (w 0x1384030c43100cd 0x214c31088670916 0x2941988374814b 0x214c02a80930342))) (q (q (w 0x20dc2014055809e 0x7dc17e8331119e 0x872052c1a1169a 0x11e42eb834d11fa) (w 0x6845a680a50c42 0x15602a801f009e 0x44545822f0021 0x7e202ac05d00aa)) (q (w 0x26a4521405d9596 0x18045ea874d10a6 0x15601b80551632 0x1b1c10887ab1725) (w 0xad44a98a43030a 0x29659b874d123e 0x294066c0f906e9 0xdc02780551746))))) (q (q (q (q (w 0x13a2052ca8f045e 0x1d2c1ba4141973a 0x3e40528853036b 0x3e40da405580aa) (w 0x1bb43d58600814b 0x175a0e2cba312a6 0x28401c84851352 0xf0c3108049067a)) (q (w 0x341db8a0b0086 0x290c10e81c5009e 0x16240088543006e 0x15459b840b0146) (w 0x21e45f686648087 0x115415c85d68143 0x11e402485528397 0x10c1db899b0786))) (q (q (w 0x7140e580a1001a 0xdc521821d03ee 0x28c2c48011009e 0x7c00c8b370816) (w 0x21441ba404380aa 0x16240088bd50c02 0x15420580130146 0x10c10d8037166e)) (q (w 0x1624021821b019a 0x15459b840b0146 0x3e426b83748143 0x102c051858900d2) (w 0x7160218055166e 0x124025842b0715 0x6400f84790906 0xdc00983b70a8a)))) (q (q (q (w 0x102c05185890022 0x15b41f68055166e 0x12602180070142 0x188424481e91151) (w 0x40c024899b1416 0x3c1db8545038a 0x6402180070026 0x1624008804f006e)) (q (w 0x15459b840b0146 0x180442881b4800f 0x136c01b8bd117aa 0x28c2c48011000e) (w 0x4e02a8b370816 0x1c00984db0149 0x102c05185890022 0x2c32003c055166e))) (q (q (w 0x7844b940138b7a 0x10c57884128087 0x684009899b090a 0xbe42d480dc8027) (w 0x1c0d281a1133e 0x26441b80de8093 0x16a4025c01f0046 0x68417e832516b6)) (q (w 0x12140ab4055834a 0x7040dd80cd1252 0x24a2050c1a1009e 0x7b402440a588b2) (w 0x175c4cd82ef0c42 0x28401b847f090a 0x10c02a82f88093 0xdc00980a10092)))))) (q (q (q (q (q (w 0x2ef406f4013800e 0x15601180498132 0x2c1412a80310339 0x12241cb8055003e) (w 0x17444cd87170c32 0x4c5d18037114a 0x15617c82fb014a 0x21404e80cf00bd)) (q (w 0x2c1412a819d029a 0x1c5c02580f90066 0xc9c5e283ab01c2 0x1c02780371226) (w 0xbe417e80131746 0x15457e84790736 0x20ba025c2fb014a 0x9c22281a907d6))) (q (q (w 0x61c04e82210462 0x9541288b2707fe 0xcfc2a48019160a 0xe6c23c84830096) (w 0x13c01b803300aa 0x4c5d180f9000e 0x12e17c82fb014a 0x5dc04c8a3907dd)) (q (w 0x8a02ac0f90066 0x303c00f80a18702 0x4c0258b3d0e2e 0x12e17c82fd05f6) (w 0x532066c383153d 0x8d406640cf80c6 0x4c07c804b04b2 0x5dc0a680808097)))) (q (q (q (w 0x1d603c807500fa 0xd1c52e8c331675 0x152c12883a507c2 0x1d401d8235045e) (w 0x29407c804f0066 0x1c5c5d180e101ce 0x18844be8013114a 0x266c23f85d705de)) (q (w 0x40407e8037090a 0x83412b403b8096 0xec10240758c72 0x121445285d70e2e) (w 0x4c00380a50096 0xbcc24285d68077 0x9641c289be8097 0x60c1068a3d04a6))) (q (q (w 0xbf42bf80f9038e 0x175c17b889d0736 0x12c0098ba3110e 0x1c02f80850076) (w 0x2061f1829880fb 0x1f6c39e8c87012d 0x187c2bf81c70102 0x2b2c224847915fa)) (q (w 0x17c04280f902e6 0xe0c4df408185da 0x29651e825304b2 0x1c7434a81310e21) (w 0x294106867d0f86 0x1c5c2bf80f9038e 0x21403e8081114a 0x4c5d1800700be))))) (q (q (q (q (w 0x1734584405f8076 0x318c250886707d2 0xdc30083270cf6 0x640e3804b009e) (w 0x1ca404b407d8076 0x2b462c820d0fb6 0x11e4090812302ea 0x17440c182ed0892)) (q (w 0x71c03e81b30ba6 0x2b2c071805f0032 0x2e8c07c8007006e 0x17e01d804b0026) (w 0x964066826f18f1 0x8341a28a9a80fb 0x1f32040c29503ee 0x12f4052c7c9104a))) (q (q (w 0x1ea44b389070207 0x28f4626806b00fa 0x94c12c80cd04de 0x4c6304862680fb) (w 0x215c21984e10702 0x1f4404b86af0f22 0x210c3c1414d990e 0x15bc09841578f96)) (q (w 0x10cc52b84e10702 0x25c35787910a92 0x55c643814d0fa2 0x1f4042809b0e1a) (w 0xbb4224887f0102 0x6cc2e985d10306 0x3e45d18007009e 0xec00c81c70026)))) (q (q (q (w 0x17345d7848880fb 0xc9c63184a110ce 0x640e3807d0c02 0xec025804f006e) (w 0x28e406788e880fb 0x1c7442187108103 0x2292067c0850136 0x23a2098cbc508f2)) (q (w 0x71c0408177019e 0x279c024408181f2 0x8c0068cc500aa 0x2274040801f03a6) (w 0x1c02780330262 0x38402f803b0026 0x365d1803700fa 0x8d411d88ad0091))) (q (q (w 0x126040801f0046 0x2e3c54f89f116a1 0x1f4070800d0092 0x13c01b803300be) (w 0xec00980f91746 0x1261af889c801b 0x51c65c8b7703a5 0x18c4281889d0092)) (q (w 0x12c0068953056a 0x13c5d180130076 0xf3427a864e801b 0x4e408850f0a1a) (w 0x137c270846107ba 0xbc474403b8a4a 0x3402781d103aa 0x180c01d40498342)))))))) (q (q (q (q (q (q (q (w 0x55c32680de8077 0x1d4042870d0a4a 0x12e00380490032 0x19c371864d0db5) (w 0x149400680070096 0x1e4417083808097 0x1c340b284bd0ec6 0x26403a801e80ab)) (q (w 0x68415e405f810a 0x100402a803a80eb 0x17c38684bd00ea 0x15041db84df1596) (w 0x6a4003804f0096 0x2f543008bd10092 0x59201dc037001a 0x1c3425e804b91ae))) (q (q (w 0xec082805f09be 0xee0068049000e 0x15602480070409 0x3c04f405f86d2) (w 0x12460840098012 0x3840638b9e80eb 0x103418f803a80fb 0x297c23c82350476)) (q (w 0xcc0bb8a3901a2 0x345ea86010342 0x6403e805f00aa 0x103202ac03700ea) (w 0x19c218803b0de6 0x1d400c805513ce 0x2f445ea860100be 0xee0d0800d006e)))) (q (q (q (w 0x10ac2dc843102a1 0x2b2c1aa8a5b09be 0x1c551823b06be 0x82c12b40558076) (w 0x58c0428099003e 0x1d657f87d280bf 0x12402a812900bd 0x10ec5a8403b8076)) (q (w 0x228a024cbb1048e 0x7ac091812502aa 0x11e4242804903d2 0x13c01b8b191336) (w 0x12612c803b000e 0x12844338a230525 0x1cf41df824680ab 0x12402a81ed0fb6))) (q (q (w 0x12601d800704b2 0x2c2c09181550161 0x128454e8335124a 0x3ec00c80370262) (w 0x17e03a8a8680ab 0x2943e8407d9006 0x1ada040c42507e6 0x204052c96717be)) (q (w 0x9c02a8c4d00fa 0x9445828085013e 0x1c027804904aa 0x118a024c0190076) (w 0x1e8c3e287c9077a 0x109c05d83cd0e36 0x251c0868ac9130e 0x323c26f40558116))))) (q (q (q (q (w 0x269c35f405580aa 0x30d4510407580ea 0xccc64786af04ee 0x1d402a842b0866) (w 0xdc0248075814a 0x6401d8007009e 0x59425089b48093 0x66c1cd8397178e)) (q (w 0x9545828085013a 0x175a040c01904ea 0x24b422488a50e2e 0x1f6c39e809707e6) (w 0xec00380490102 0x229400540498396 0x59400f8449010a 0x3b41f9856b125a))) (q (q (w 0x1f6c39e8097171e 0x217443c4081945a 0x2c14042809d0d8a 0x266a052c27504aa) (w 0x2a1c22486dd161a 0x1b4c36d83f3125a 0x2ee541825910ba 0xbac17482c30181)) (q (w 0x2ee04c80ba8183 0x1b62068c1450dc5 0x2ee06880bb028a 0x1db44cd82891619) (w 0xfcc4968a870892 0x1d8c3b587730132 0xdc052801f0176 0xec02480810396)))) (q (q (q (w 0x2960278007001a 0x1d8c3b98c530d49 0x15460986e281a3 0x313426f8c8f01a2) (w 0x34405d801f00ea 0x13c01b8081014a 0x12401d800d000e 0x2c5444088188093)) (q (w 0x1374626848b12ae 0x7840f3841309be 0x1561ab8acb03c6 0x40c03ac3050c9d) (w 0x10c423b85290702 0x1f243b187910746 0x130c26288b90f8a 0x1d2040c571097a))) (q (q (w 0x12e41c083bb060e 0xe8c218844f1586 0x1f043f487730f42 0x259c04087f50fa6) (w 0x116c339407592ae 0x24b425983d10186 0x113c25e89a1130e 0x200c3ee87cd07e6)) (q (w 0x104c02a80750fee 0x1562df81e703c2 0x10ac21889231795 0x261c1d783b309fe) (w 0x15439e8097113a 0x1c02780370092 0x257a024c03b001a 0x1cf404b8247097a)))))) (q (q (q (q (q (w 0x20344b340558fb6 0x1cfc00e407592ae 0x1fa43c587730ffa 0x75c03a87c10e76) (w 0x200c15087cc80eb 0x15403a87850fee 0x7c04c867480ab 0x1d6586825904ee)) (q (w 0x1cf41f98c1f14bd 0x140c03a87db002a 0x15403a809717aa 0x1245ea85d90c02) (w 0xdc003800d0076 0x1ce452f4007809e 0x1f6c00a80971536 0xdb46128774801b))) (q (q (w 0x4ec3ad878911aa 0xee1f98729096a 0x94c1bf88450011 0x234c3c4404984ee) (w 0x7c5d086cb0eb6 0x3c11080490032 0x11242eb8a5f052a 0x31a201dcbd10076)) (q (w 0x12ec1fa881b12b2 0x1ec45fd84b50972 0x15609d872b0fb2 0x12600782210091) (w 0x6402a844914be 0x1e0c3fd88d30db6 0xee5e8803b0ed6 0x11845f383f110d9)))) (q (q (q (w 0x2fdc2ad805592b2 0x2ba42b784df09c2 0x79c2dd85b70856 0x7dc1108051160a) (w 0x154212407584ee 0x10ac5fb84df09c2 0x2142dd80510136 0x94c1bf81bd0306)) (q (w 0x9dc024807504a2 0x1f4446986d30032 0x1f143e587630ef6 0x242401d871b0f46) (w 0xdc0068bd10b7e 0x2f542f585bf1212 0x1ae2006c04f000e 0x2f542f5800d046a))) (q (q (w 0x22b2006c007009e 0x6842c982350cd6 0xee003804f0066 0x7c00c80990dad) (w 0x1b5a024c5b90856 0x15142dd80990856 0x6cc2e983b70e2e 0x164400f80190c5e)) (q (w 0x242401d85a90092 0x12600380370b7e 0x14607c833f0cfd 0x8a02ac0490019) (w 0x96413b801f0706 0x14407e82fa80eb 0x1d4028c89d0e2e 0x16fc003890900aa))))) (q (q (q (q (w 0x1c5a006c00d0076 0x22342f582030a8e 0xdc019803b001a 0x362df80071212) (w 0xa0438b80430091 0x2f5423c84850076 0x342ec85d30ba2 0x1c48480370066)) (q (w 0x2454400400d8b7e 0x1260118bbd0077 0xe0c3ba881b0f21 0x16a412c804301ce) (w 0x68407c8049003e 0x6407e8b908093 0x1c484804880ab 0x12602a800d0b7e))) (q (q (w 0x1fac03ac47913c9 0x1c5a024c0070092 0x206446866b0476 0x15fc12980850281) (w 0x2961b88235045e 0x1e0c3c284311589 0x29402840bb8ef6 0x242401980490102)) (q (w 0x31ea024c5bf000e 0x205c3074051890a 0x300c37040a58c22 0x19c05287710fa2) (w 0x1764329806782ce 0x1c5ea85eb009e 0x297a052c049001a 0x1124061c6730172)))) (q (q (q (w 0x8ac204858100de 0x10c44ad85ad09f2 0x1da037c5bf12ae 0x256c115806f0726) (w 0x4a03bc4310b5a 0x256421387f30c96 0x16b42048077079a 0xe8c230843112b6)) (q (w 0x113c327401392ae 0xf4c03bc7bd0fa2 0x1d6a070c4f70c16 0x118407041038a0e) (w 0x3864ab83a30026 0x1db43cd83071001 0x53608180e10263 0x1984307852d0039))) (q (q (w 0x1f7439787b51002 0x5460b387ef0eda 0x1da40b9c13b0039 0x14c43e487ad0e4e) (w 0xf4c03b84f716de 0x59c09e801309ee 0x5444ab83a308c2 0x294082814d027a)) (q (w 0x17ac02785d90c46 0x34003804917aa 0x210c17f881a80ef 0x1eb43938769089e) (w 0x123427b80a58f92 0x18443078b6f0922 0xeec25d80c2829b 0x2b0c4f5844908ba))))))) (q (q (q (q (q (q (w 0x1f943e8813b0e46 0x16fc218814d0fe6 0x30241b688388187 0x4f40b380c3029b) (w 0x4f60a687848187 0x4f4311810501c1 0x2f542ec85eb0186 0x256c30584e081c3)) (q (w 0x4c46a414d8862 0x168c306849512ae 0x10c41b6814d1092 0x17ac061813d0c46) (w 0xdb45c440138bb2 0x4c3c487d101c2 0x2f542f5804f00ee 0x36003800d0092))) (q (q (w 0xfb45eb89a50d5d 0x18bc2b3856503ee 0x2ac40088b15189a 0x235c0b040138032) (w 0x2fd455d84e08093 0x4c0308b9b0092 0x4e003800d17aa 0x122c148816f0241)) (q (w 0x10c45ef84e10d4e 0x4c3bd8785157e 0x2f5402880370162 0x42009c00706da) (w 0x19c00c832f1562 0x2f542ec801305fa 0x4e0278007001a 0x1263e48b6f0fa1)))) (q (q (q (w 0x2dbc4ac87d50149 0x186132829a80a3 0x1ef43f2879f070a 0x24402887710e6e) (w 0x75c0248843012a 0x642308ab10022 0x59c03383a309be 0x32d417f40498862)) (q (w 0x206c3088491091a 0x1ed440086611086 0x1db43ee872f0f9a 0x1ba024c0490f0a) (w 0xe8c2938491091a 0x19b2028c78d0f2e 0x1d941d18491091a 0x14418387690ebe))) (q (q (w 0xe0a028c1310206 0x210c04a809100c2 0x1ef43f287d10f3e 0x4c402887710e6e) (w 0x64558801103ae 0x188c02486530206 0x4c5ea85d90aa2 0x4e027800d000e)) (q (w 0x3172024c40b17a5 0x7c028c08501ce 0x18660e88431036 0x2312037caf30f99) (w 0x1e143ba89310522 0x18607c806f00c2 0x1be3f788150745 0x1ba03bc3151295))))) (q (q (q (q (w 0x144421406180c2 0x1f4460e801f103a 0x4402a80610f12 0x124051856f0b1a) (w 0x173444b8c5c80a3 0x1545638101094a 0x8bc1fd80110336 0x162c31a856500da)) (q (w 0x1441d583a7081e 0xdc01980131746 0x24240068049009e 0x202009c0070b7e) (w 0x4c3f5841d00ea 0x1c4848033001a 0x11e4492400d8b7e 0xcc2f587eb0102))) (q (q (w 0x4e2df80071212 0xe043ae89050d99 0x18600c865300a3 0x254c2e9829509b6) (w 0x1c00683590026 0x1e442c1872880db 0x1be32983810f32 0x48c090804502e9)) (q (w 0x1b403780191552 0xd641b1834d01c6 0x1c01b85d312a6 0x1124009800d0396) (w 0x2ee44f9406d890a 0x18e1a8814700c6 0xe408f809d02e9 0x8540cd81bd0082)))) (q (q (q (w 0x72c01b80b100c6 0x120c242839b001a 0xd8c00c806d0b9a 0x1c1ac800d000e) (w 0x234c3664039801a 0x194c1c0875d0f3e 0x1764006800706b2 0x252c3cd406f8026)) (q (w 0x1d63cb879f0d9a 0xe6036803900dd 0x173401c88271235 0xe6006848500da) (w 0x164457483d70885 0x1b61cb85b70b76 0xd3419d8aa90031 0x4c003806f86b2))) (q (q (w 0x3401c89290bae 0x7ac0ba80c48103 0x2c141b1835904ea 0x2c5c47140a38032) (w 0x2134346887900b2 0x24a400981cb006e 0x17642eb8295001a 0x26c0ba40598ba2)) (q (w 0xd8c1ac8253018a 0x85405181e103ca 0xdc00c80fb00b2 0x2040068039000e) (w 0xa5402840a3890e 0x1c1ac80518ca6 0x28c00980a58bae 0x28e00680391252)))))) (q (q (q (q (q (w 0x3401c89290149 0xac1e340a58026 0x641b180b107b2 0x2040518489014a) (w 0x13c01b80390ba2 0x342df80071212 0x79404d8a3a8057 0x28ea01cc25104a6)) (q (w 0x162040c1eb04ea 0x2041288039037a 0x2c41ac847d08fe 0x1bc1a6803706c6) (w 0x11e42eb89290ba2 0x1c00680130056 0x1661c080748073 0x207c32983e50b6a))) (q (q (w 0xe400c406f894a 0xdc1ac862f00de 0x17440098007009e 0xac23c800d1252) (w 0xd841b18c928027 0x1c484800d0026 0x269464740078b7e 0x2af2006c3f309be)) (q (w 0x7e2009c4e1130e 0xae56583371892 0xbc0c484eb18f1 0xac00c88e904a2) (w 0x296c1a682b50572 0xd7c2e588a11596 0xae0038b6506aa 0x16e42db85b300c1)))) (q (q (q (w 0xa5434b802b014e 0x8ec52d834d056a 0x2d941aa835f1142 0x22b40fc402b800e) (w 0x20b42dc854a805f 0x187c30e8499093a 0x24c00c8337005e 0x2b2c01584ed116e)) (q (w 0xd541af8a5b0476 0x13f42e582b51142 0x2a8a015c00716ca 0x1c5b2802b191a) (w 0x23a40428162805f 0xac5518129005e 0x764015c00716ca 0x2722017c00716ca))) (q (q (w 0x1a9a01bc4790936 0xe65ef86b70e62 0x323c1f98b231349 0xe601c8967097a) (w 0xbc027c4ed0125 0x3e40038b6504da 0x18646b856a805f 0x1be42181590eb5)) (q (w 0x3e404c806101f2 0xac0178019003e 0xbe0038b6506d6 0x802040c23b0cd5) (w 0x2d94015801906e2 0x298c06f4093800e 0x1e62051c06b0116 0x1ff2052c791001a))))) (q (q (q (q (w 0x292006c7d3001a 0x9c41378c4d0146 0x29c61440a384b2 0x1e443578a630f9a) (w 0x3600689870ec6 0x271437f40a5863e 0x1d8a058c4310fee 0x1f431584bd0946)) (q (w 0x42c4f98a388187 0x172424480f7021e 0xcc25088670c36 0xbc0158007073a) (w 0x24dc42b40c58032 0x30c03e815701be 0x145428c85b7018a 0x23a41bb8251010a))) (q (q (w 0x24c051822f0476 0x1c5b284e30d2e 0x24e00c802f0056 0x13a061ca8701bd) (w 0x2d9400c8093046a 0x22c0614093800e 0x28c035856907da 0x13f413880d3046e)) (q (w 0x8ec05240c396ca 0x30c052c04f0d2e 0xe402540c396ca 0x210c03040398132) (w 0x13b401c40c5844e 0x30c00f8099018a 0xbc049802b000e 0x26403780608073)))) (q (q (q (w 0x316049802b0187 0x96406280a5003d 0xbc0038b650072 0x1c11d8b648073) (w 0x16e411785b2814b 0x31613786970b6e 0x17c0ab89370095 0x138c05280c501be)) (q (w 0x9bc02780930056 0x12e003803916ca 0x17e36d843f0da5 0x2efc3b1843f0ed5) (w 0x24dc3c1405f80be 0x300c36640a58ef6 0x29402f875d0f22 0x1f4c4a187fc80bf))) (q (q (w 0x1f3415087f6818b 0x1814062805f0f0a 0x954129851503ee 0xbc271804b010a) (w 0x13c34b802b0126 0x1c01c8b6504de 0x12e04c806e8073 0xac01c80c3003d)) (q (w 0x1ae403340398126 0x163431a82350bb2 0x13e01980810d2e 0x2643a3806f0da5) (w 0x30843b5405f803e 0x17c033c7630eb6 0x1e6a070c01f018b 0xe041d185250bc6))))))))) (q (q (q (q (q (q (q (q (w 0x1dc2080c4950c26 0x4043c487d11806 0x4ec0c9801c8203 0x1b3c36586e111b2) (w 0x1b3436986c90d86 0x13b408086db0daa 0x2d940408653009e 0xbc0498039000e)) (q (w 0x1a1200ec0330056 0x172c17b80e706e2 0xcc040890b1556 0xe0c12c89028073) (w 0x1b3436986cb1086 0x9bc4d3806a809f 0xfb44ed8023003e 0x1a9a040c2590cf2))) (q (q (w 0x10ac219878509de 0x1aba049c4df12ae 0x251c04c8903062e 0xa94103410182c6) (w 0x190450a86570cba 0x240c0b280eb0c6e 0x4dc2a8822504b2 0x4041c18a1f0266)) (q (w 0x1e8c3e2877b0f22 0x20448141018e36 0x12f404940819086 0x404040c0810f16) (w 0xe416e85bf009e 0x302c3e8404f8d2e 0x224400f409393b2 0x210c12c80850132)))) (q (q (q (w 0x24e049897b0706 0x7240518be102c5 0x8c3c8801f0276 0x1a0c56d40938126) (w 0x270a080c1c90146 0x5b4085c9e70932 0x40400f8bbd0296 0x24c25e87a90f22)) (q (w 0x1e1408586a68127 0x1e0c3c480a5181a 0x138c1ce80930ef6 0x21403e409389da) (w 0x7240518255014e 0x245c404801f088e 0xa8a03ec4ed0126 0x208446640938146))) (q (q (w 0x24c00f89170046 0x13b403e86031216 0x303a01cc039009e 0x21f42e586350146) (w 0xcc27684470392 0x2c22027c0fd0032 0x318c3008037075a 0x3f422a82b70baa)) (q (w 0xbc00e8039009e 0xde0038b650056 0x12241dc8c4d084d 0x163c4118ca10b9e) (w 0xdc0c480cf10b2 0x94412981c7010a 0x1ba407e84fd073a 0x640278697041e))))) (q (q (q (q (w 0x2d94017801d0072 0xde4ed802b000e 0x1a5c01b80810f21 0xac0178039009e) (w 0xde003801d16ca 0x35c08b81150bf9 0x21644758183013e 0x2b1c17d823511d2)) (q (w 0x172c2e4814905ee 0x2aac45b83710b1a 0x3f40278697006e 0xbc00e80390032) (w 0xe740198b650056 0x308c128401d800e 0x6ec62d875905f6 0x7413a8007073a))) (q (q (w 0xbe13a8ad48057 0x129201bc8f9078d 0xcec01b848907ce 0xe60948162806f) (w 0xbc01b80d901ae 0x2f6c13a8255010a 0x18d41b985cb0be2 0x85c2b080850cd6)) (q (w 0x684019825104aa 0x66c22a802b09da 0x2cc4003839d005e 0x2d2a01bc01d04ea) (w 0x194c02c404f81ee 0x164027837280b3 0xe74017819b0342 0x78c5d28ac103ca)))) (q (q (q (w 0x1c276803703ce 0x7413a8b310056 0x21401c87088057 0x66c01588df042e) (w 0x2cc4003839d005e 0x1c22015c01d04ea 0xdf41ba82170286 0xe74017819b0342)) (q (w 0x7413a8b31000e 0x5a4656402b8056 0x16ec2b0837e806f 0x126414640598b72) (w 0x1f42a38a1680fb 0xe7401985eb0cd6 0x20600e800709fa 0xe0c1348c7d0701))) (q (q (w 0x24c09883808127 0x1aa409f89468127 0x24e31180930f22 0x1e4435489210ee9) (w 0xac04080928147 0x200c53186be8127 0x1aba052c02b130e 0x322c05287cd14c6)) (q (w 0x267a049c02b0126 0x2960dd8a5903d2 0x1c1c17a81ed0af9 0x6ec0d0839d1716) (w 0x1b4c03b87d0814f 0x1dc34d40cf8f92 0x33c49086bd0d6a 0x138203bc00709da)))))) (q (q (q (q (q (w 0x1de62680771032 0x24c43c0845f0f09 0x29c05180770f12 0x31340498055014a) (w 0xac00384ed003a 0x2b6c2b08c1a80ef 0x9dc1ce81bb163a 0x34461287a88127)) (q (w 0x137c24584890eae 0xc4052c03309c2 0x158c04f80a315ae 0x9445828255042e) (w 0x122407382ea814f 0x292080c2950b9e 0x34408085d5090a 0x157c2c3844307be))) (q (q (w 0x16dc4548c8b0c02 0x6bc0f381bd1582 0x24c02c8ab9014e 0x13b400e807704ee) (w 0x1ca015c02b000e 0xe742a1808107aa 0x7413b81a1000e 0x1cc215802a80e7)) (q (w 0x1dc13b809300b2 0xae00384ed003a 0x4e27080130881 0x1de56080738032) (w 0x194c1c0860f0f3d 0x149403988e10bb2 0xac00c803300ee 0xdd42e588e080e7)))) (q (q (q (w 0x79c0f8899f05ea 0x7044c240778342 0xdd42b0891d0286 0x1dc56085b706fa) (w 0x740d080070066 0x2384009407380e6 0x6427689e10b96 0xcac5f5407783d2)) (q (w 0xcc039825900ee 0x6400384ed003a 0x15a2039c02b003e 0x161c2da882d135a) (w 0x7a431080991416 0x1c27e839d04b2 0x1de00e807d0a86 0xf5c2e48bdb0911))) (q (q (w 0x26450583b7124a 0x1dc2dd85b70b0e 0x7c00384fd073a 0x7403e85430056) (w 0x3214021407380e6 0x79c0f88c2680ef 0xac00f80770b76 0x1de00e80730856)) (q (w 0x24e2dc81ed0b69 0x122c40a859b0911 0x39c46b89111342 0x15141db84510ad6) (w 0x138c1ce85250a86 0x6400f84ed09fa 0x161c00388610056 0x1cc215809300ee))))) (q (q (q (q (w 0x282c3104077803a 0x16ec0f482890aa6 0x2184049858700ee 0x13f41ce80730856) (w 0xac00c8007003a 0x11a41308c9c80e7 0x1de64583831916 0x10c436e885d0ed9)) (q (w 0x200203bc09900ee 0x1d441b86dd069e 0x13b403b80810ca6 0xac00c801f000e) (w 0x3074498407580e6 0x20dc17e890d056a 0x26401d8261019e 0x6400384ed0046))) (q (q (w 0xac00f807500e6 0x264c572403b8102 0x262417a4077924a 0x2e2c03b85cb0af2) (w 0x1de00e81a1000e 0x74414802b01b9 0x10c4009408180ea 0x20415a809901be)) (q (w 0x1cc03a803b00ee 0x13b40158019003e 0xbf4050402b800e 0x246c17c85a9003e) (w 0x70c0d084fd0086 0x74003802b0d2e 0x8c5de816c8077 0x7c4582899f003e)))) (q (q (q (w 0x1d64290853b03da 0x740e1803b090e 0xee003802b0d2e 0x10e015823f01c2) (w 0x1ce3ae84cd0f21 0x14fc2bb847d0c41 0x1b3c0b986da80eb 0x1b2c36a86d30d86)) (q (w 0x12541d14077977e 0x1dc3b886c90eda 0x2b8403a81d700e6 0x1a5c00e8043003e) (w 0x10e01d80070056 0x96413a86330d49 0x1ce042808b04aa 0x210c03bcc290ec5))) (q (q (w 0x28a039c0730176 0x1e443ba88431162 0x2b840df807500e6 0x1a5c00e80430032) (w 0x10e01d80070056 0x122c26e83a31071 0x115402785130912 0x28d4022818503ea)) (q (w 0xe745828a4d1782 0xac34b801d037e 0x5d42384045800e 0x2c2c0aa8122809f) (w 0x104027827f0916 0x2f04022809f0012 0x6fc5828a4d04aa 0xe7400e802b0d2e))))))) (q (q (q (q (q (q (w 0x5540ba4041800e 0x121c23e81250246 0x7b40f582750a42 0x1a5c00e81bf0082) (w 0x160a020c0070056 0xd8c32981f9070a 0x10c01d82590026 0x2af2022cc4d0082)) (q (w 0x4a027cabb13ea 0x21413f804f06c6 0x10c626804504aa 0x740158697037e) (w 0x1b32022c041000e 0x13e0b2875d01da 0x1192039c6530702 0x21403940818702))) (q (q (w 0x1a5c0df827504aa 0x104003801d0056 0x202020c0450076 0x11f40c4809f006e) (w 0x2c44582852116ea 0x7a40f881ef0676 0xec27e804105fa 0x1a5c00e81bf0086)) (q (w 0x30c201bc0070056 0x21429f88930072 0x13f40df80751622 0x11f449285cb0086) (w 0x7401586970aee 0x21aa01cc007006e 0x1e443cc879b087e 0xbf41a080390702)))) (q (q (q (w 0x7401b804300ea 0xde003802b0d2e 0x7c0a98bbd009d 0x26401d80370032) (w 0x154a01bc037003e 0xa24290847d1952 0x14ec47781e903c2 0x10632983808073)) (q (w 0xe429d81e9174a 0xdc396803b0032 0x1c34b839d09fa 0x102021c01d0056) (w 0x16ec55c806d11f6 0x6401c853b0086 0x13f401b872d0076 0x740158697073a))) (q (q (w 0x1445a94041800e 0x305444a83b700fa 0xd8c23280410512 0x1cb400c803b0072) (w 0x1a5c1ce84fd006e 0x31400e802b000e 0xdc396801f0032 0xec00e839d09fa)) (q (w 0xae01580070d2e 0x641ac80f901c1 0x13f434b88ef0e5a 0x1c1ce801d050e) (w 0x7c42dd40378056 0x154c00982850856 0xe740158851050e 0x24a01cc01d000e))))) (q (q (q (q (w 0x1374215844111a2 0x214401c8acb0026 0x74003839d0056 0x7c457485348027) (w 0x2384560836d0be2 0xe74019801310c2 0x74143800709fa 0x1222009c0370056)) (q (w 0x2f0404f80310de6 0x328c42c85c908de 0xcc2c288e11582 0x1642158b15073a) (w 0xdc27680f90032 0x741438013000e 0x40406840318056 0x6bc45485871046))) (q (q (w 0x9445cc888b00c6 0x85c475800906fe 0x16401888cb09a2 0x4c00c8b1518d6) (w 0xe74143803709da 0x3e400e800709fa 0x2c5404440138056 0x740158c6b0026)) (q (w 0x2f8a018c0070032 0xde0d08697161e 0x235428886fb0691 0xee447c81af09be) (w 0x17c44118489076e 0x1fc31a841b0b92 0x8642b085631782 0x138c1ce803303ee)))) (q (q (q (w 0x111463581a109fa 0x13b40098b15189a 0xcbc0188359006e 0x1c00e801904e6) (w 0x12141ec40398056 0x38c41185d507d6 0x2d4c2c5862f076e 0x2404f82bb10b2)) (q (w 0x94c0f381e5037a 0xd6401b803904a2 0x9cc63584450062 0xe7400c8b15065e) (w 0x3e400e800709fa 0x35a004c0130056 0x17c434280e501ce 0x94c2b086350b96))) (q (q (w 0x66c22a8141010a 0x5c40a48b31005e 0x24019838d06da 0x1c1ce835904e6) (w 0x502018c01d0056 0x78c12a808506da 0x7413983590062 0xfdc01540318056)) (q (w 0xc601583590062 0xda01cc3590055 0xe4070803784e6 0x3e400e80070062) (w 0x17a018c0090056 0x3e4004806701f2 0x1c00e8037003e 0x17fc3e940378056)))))) (q (q (q (q (q (w 0x7c1ab8acb0c52 0xcc430e80750bb2 0xc401b86970a7e 0xe6003801d0056) (w 0x4c01c835700b9 0xdc018802b0012 0xe660586ca806f 0x122c49285d917f9)) (q (w 0x4c25e81f91342 0x95201dc01d0012 0x122c04282731102 0x1841d18165003e) (w 0xcc407c88d70342 0x10e1ab821e8083 0x1043e8830b1295 0x1d8c3e487cd0da6))) (q (q (w 0x10c3c5404181f2 0x1dcc40186e31806 0x2400980410076 0x74018802b01f2) (w 0x1e003803709da 0x1c165822d0bf1 0x59409c82a68013 0x3b4601816105ce)) (q (w 0x2f9423c87488027 0x2022015c007003b 0xc2c00940318896 0x1f043e982c10b7e) (w 0x5bc13c89188027 0xd945658bdf0d7e 0x1dcc00986e30032 0x68c015803106ce)))) (q (q (q (w 0xb640034013800e 0xd4c1b286848057 0xc63b886e101da 0x12544d083650049) (w 0xd4c01c40258c46 0x7401880250da6 0x1aba00ec013000e 0x137c5ef885f0a5e)) (q (w 0x1c1b28acb0652 0x107c4a740258c46 0x137c342814102be 0x188c56580250063) (w 0x4c003836506a6 0xb5c3f84013803a 0xb2c00ec5d505a2 0xc442f4025800e))) (q (q (w 0x2b2c018c05709be 0x9f400380250be6 0xac00e40378032 0x760038037055e) (w 0xae23c84850245 0xaa01bc749000d 0xb44003803705ae 0x7600e80ad000e)) (q (w 0xde08e847f024d 0x175423c84850249 0x1c01b82db059a 0x137c219806a806f) (w 0x740ba80248073 0x2b2c01c403b8026 0x964003803b0be6 0x31e200ec013003a))))) (q (q (q (q (w 0x48456b803994f6 0x68c16d84dd0916 0x2b2c00e8019000e 0xee0098175006e) (w 0xe600381a30071 0x9e014802704a9 0x14f462685990019 0xec013831314f6)) (q (w 0x1c0d381a3006e 0x4c0ba801d0032 0x47c0138038801b 0xb4c2ea8479090a) (w 0x2b2c00682d50592 0x5d400e8019000e 0x17cc012400d8026 0x4c0038175001a))) (q (q (w 0x2fec4a18782801b 0xd22012c4df10be 0x277c01288d51736 0xedc0cf81f70432) (w 0x2324023803f04a6 0x11e424284550056 0xb4416b84e30892 0x4245a985d506ba)) (q (w 0x1c0d580330596 0x6cc006801d0032 0x15c058885e804b 0x94c209821509be) (w 0x67c582809b0a2a 0x2b2c0d38697146a 0x15844568030804f 0x68c29e828f042e)))) (q (q (q (w 0x2b2c00e8019000e 0x11541584029804a 0xa40134031800e 0x3400e8019000e) (w 0x9e01880250366 0xfc0cf8b310d41 0xb34164884b0056 0x174c2e88295055e)) (q (w 0x640098007004e 0x2b2c0d9800d003a 0x21fa006c031004a 0xb64003800d065a) (w 0x1254366400d800e 0x194c26e83811712 0x2b2c006801318e6 0xe0409f84b0803b))) (q (q (w 0x112434c865318e6 0x188c2f982cb0baa 0x4c0038653003a 0x11e42f2400d801a) (w 0x3400385ef0baa 0x741648c48803b 0x2456580070bde 0x640614009801a)) (q (w 0x3600382af047e 0x1b4c46b830505c5 0x30a200ec7630f22 0x1d8c3c8801d10fe) (w 0x1dcc605875a803b 0x12f461c4025909e 0x9e3d087751916 0x944048c0b0f11)))))))) (q (q (q (q (w 0x27a43714025804e 0x122c4d087730e7e 0x74012887f0c3e 0xa54004836f0026) (w 0x1c16482af059e 0x1bc325832a803b 0x2f0446486a6804b 0x94458282551086)) (q (w 0x941c182590c96 0x2684219848b0c3e 0x6cc16482cd130e 0x6bc006801f059e) (w 0xdbc1578027003a 0x3600980070012 0x34386864b0705 0xdbc1578027003a))) (q (q (w 0x3600980070012 0x1dc43f8bbf0da5 0x4c00687630f22 0x3600382c9059e) (w 0x76003835b0011 0x21412c8bf1003d 0x1e2c3868383183a 0x7425e87a10e7e)) (q (w 0x1c004836f0026 0x17bc43f86d2804b 0xe0403b8bbf05fa 0x1c00987630f22) (w 0x13b413e8058804f 0x10cc3c186610d4e 0x2fec258872912ae 0x10ac2e985d50892)))) (q (w 0x1cd40ee402989be 0xe0c246860f0456 0x1e2422789570c4a 0x1c3c3bb878b0206) (w 0x17642f78c390eea 0x137426f83d10582 0x57 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1338782651207984607975840436797446),(3,1990836),(4,16308945052),(5,8412526041763293757582),(6,16308945075),(8,129204697268392),(9,16309035190),(10,1026919682631073939),(12,1425561),(13,9740097065692600344590),(14,16308986038),(15,1425454),(17,12281446447),(18,133602877349979),(19,16308944986),(20,604188188277815711293550329947),(21,5111773884188798712252033122664539),(22,824254950485975175),(23,96218610016391),(30,1139543212648267957),(36,9335137998015148343476),(37,837769596450332719),(42,12282306713),(52,129207784136843),(53,105562780336144),(65,15052993570294320398402),(70,58639654561377445085495434),(71,8929264587446643253417),(75,98967590600794),(87,100617462104214),(90,62870636662092568835793031),(94,32437338038291),(96,2312358120432929795938135138451462),(102,864790096045735984),(105,1026919682966642856),(106,1040455770481967273),(121,14462490561363849658374),(124,1581239),(134,180241),(136,96768432914478),(137,1121529364297031849),(140,36558171682005433899783182154179158156),(160,12483526670),(162,3691372569),(173,7158178969948368552070),(188,80273610948643),(193,873790146729820294),(194,873792345753075846),(196,124804368777350),(204,14905419600110310195234),(206,873793445264703622),(207,873797843311214726),(214,107214464712872),(216,9335174024610325127337),(220,102265050603547),(234,1035927981128999046),(253,864789546289922112),(260,563016481593196635),(270,837765199746654346),(272,1053944578930204810),(273,1053944579064422538),(276,284756435575738605669514952710),(289,8412584595155519340700),(291,1080962878159519856),(295,1121529362283692178),(307,123616834470152191827386402),(321,1085466478122246234),(322,869295894494945425),(327,8486322025807343861928),(337,1040432681274704047),(350,106114147655770),(351,1089973376486105234),(354,112434676557185976996888658),(355,68725651284021),(367,127008761127081),(396,73146838206245638688153714),(398,62127104729102),(409,810742502202146832),(410,9187505471138766872729),(417,8670987639222433071242),(444,1026922431410167975),(447,8597218666330316988586),(451,136904701403248),(452,1094503917571096749),(465,925784),(472,131953609867318),(483,126457260597382),(485,102265051111446),(487,1135009369000992782),(492,7416487435122425118868),(508,1121528812863299737),(510,15052993573043099418649),(522,1040438178832326721),(523,1121515066753458342),(539,7583932464),(540,101167352160403),(542,517972787932651562),(551,745549),(555,133055135768722),(563,8929061901823307538601),(567,128104850071694),(573,1121528813870252205),(598,4243192539749491818523),(599,1089973924697964658),(613,2515266406971510306941989988876316),(615,73147133322625620112515186),(617,1117025758696325185),(621,1058470169796796585),(627,194620672491619),(631,1085496716772614289),(632,16242229475),(633,16242262243),(655,63228025987127),(661,563016481593196636),(663,1085473625417654417),(665,59380809293866),(678,1117020816129196200),(679,9150666051479267508390),(681,138555109343376),(693,385046),(698,7084373966059203543104),(701,2535581007851665260734022372622370),(718,8412557569709195894923),(723,297140974714950986839901093940),(725,1040455772025577647),(727,69519950035413760782459014),(736,544999334170198057),(750,544998782736703544),(756,112434676557185976996626482),(762,1810520),(764,139104932790453),(771,16309305525),(790,1121499123901980838),(795,14351864145614343323654),(796,8633913992245169733770),(797,14499438098204019736582),(798,75264229273503114548084790),(799,14315123789751604543522),(800,14942159955973048975366),(801,15089733908562725388294),(802,15089887040847405711394),(803,3350793),(804,136901546942569),(805,3288653839),(807,297135835857880420980431011864),(808,9150449830856921317392),(813,94012204007450),(815,80273610948709),(816,131953878499355),(817,14942313105852063088706),(818,1035908187906162790),(819,1089951383434608754),(820,1080944184179867760),(824,869295894964707473),(830,702641815480746012),(831,8412544060560386654376),(833,1515585),(834,12483526678),(836,132505110683753),(842,1053922586415644778),(866,684627416971264024),(883,7158165463547868733609),(884,132506923163821),(899,9187352347652193116329),(904,837749804301860922),(906,864771402066083904),(907,1026919683100868776),(910,80273610948698),(914,4464621021529241034800),(926,1135006073687965820),(932,16309174453),(936,9335169527061703000269),(983,1085494517749383337),(987,130304208887976),(993,1134987379708313724),(1014,133057014022225),(1031,7583907910),(1033,1044962118283689998),(1037,6107389974),(1041,1026940025743884441),(1048,1058448728514674830),(1049,828762948495417479),(1050,8929066404872709161106),(1052,131951865233501),(1053,828762947153240211),(1054,133050571571281),(1055,6752310054181652938822),(1056,9150670557827942711496),(1057,6107389966),(1059,8412557567510642491549),(1070,3691192334),(1071,16106864721),(1074,559606930624056423382736355374),(1075,136904768422041),(1076,12885639224),(1078,14315123807345938333762),(1079,8523413676186657964167),(1081,594245071879327059109264850984),(1082,1040432131049119914),(1083,16980418780),(1084,819735405792378934),(1086,1040432131183337622),(1087,136905573728409),(1089,76473450479740094021795985),(1090,76473745650164369345388712),(1091,16309330098),(1092,1058448728581857446),(1095,1094504467595583658),(1100,1044962120432017583),(1101,1040432130981970062),(1102,1026919682631073959),(1103,15503745190),(1105,116560246309013),(1107,842269899086766219),(1109,517946396431958042),(1111,1085494515534741673),(1113,842274297670213779),(1114,132505715417264),(1116,15704358979),(1118,8929287095548503801968),(1119,105560297529408),(1121,1089956879381520411),(1124,65288783350142316842197135),(1130,102265051127866),(1131,100065759412247),(1132,66524816007216),(1133,1139543212648317098),(1134,1121528814205984976),(1137,1116999922856960055),(1138,517967838720778295),(1139,1117027414004408500),(1140,11745468558),(1142,63225878470682),(1145,72846193157825370428661928),(1146,1062978719843836079),(1147,9298244509318174482601),(1151,96218407903247),(1152,136897587011649),(1157,1116998273120706712),(1159,102265050841115),(1170,136905573990569),(1173,563016481593032760),(1175,1121528813869793431),(1180,1121528813870252208),(1182,8892267458776856535065),(1185,58830449500202),(1187,213009),(1192,385050),(1195,925788),(1196,991305),(1197,7584186472),(1198,68727262249051),(1200,9298280542513306992820),(1203,138554169442397),(1204,1121523865061089449),(1211,116010826260627),(1212,1121523865060974759),(1215,1040455771153162409),(1216,1022418831984132266),(1217,842273192118280246),(1219,8389353552),(1221,1777756),(1224,50033147994126),(1226,623997044361407791257462669479),(1230,8389533787),(1232,8389353560),(1233,1121523862846480534),(1237,15089733908562725429258),(1239,7584055384),(1241,1058448728716075162),(1246,9298280542513239957673),(1261,1450049),(1265,8929061901822569136274),(1266,9335174016363987919017),(1269,58830046847002),(1270,563016481593057309),(1272,8120705049),(1274,6107144206),(1278,1765467133854670854),(1280,1062978719844114637),(1281,9597173830),(1283,8120926233),(1284,901257829432717505183217172523),(1285,1121521666105114818),(1286,1121502421899804825),(1288,15089733922307694616582),(1295,4362510361),(1297,1121523865061171353),(1300,102816485294234),(1301,4966195214),(1302,819754099772031030),(1305,1089954680828477532),(1306,1040428282691068039),(1307,1085463728873414798),(1311,1085463728604979342),(1312,1044962122311000233),(1318,1040428282691272873),(1328,8929066404873044705419),(1330,1040432681274695830),(1333,8523413684433464967302),(1336,517946396499173414),(1339,1121528813870399654),(1342,100617461899414),(1352,8929021365024385925136),(1358,8412526042313250930856),(1359,864790096045736000),(1360,58035339234529919429312576),(1363,1094503917638443174),(1365,139104597278893),(1371,68915671624570731414888598),(1374,136349643128921),(1377,58829979648070),(1378,58829979648014),(1379,100617260753031),(1380,720913),(1381,16912711773),(1382,1058470169796796554),(1385,1040455770549117063),(1395,139104932921525),(1397,1117024664621359272),(1402,72846525446946367144100034),(1404,869290946692645017),(1410,96768768655499),(1414,9298280541963685331113),(1418,106114214731921),(1423,128106460790951),(1428,4929100957977402469016370397888576),(1429,96768767614991),(1431,50031470288921),(1432,1058442681200550027),(1438,16175112368),(1440,101167351849095),(1445,55616380669045303061651592),(1450,8412584595155787833512),(1451,101167352135833),(1452,8892389116999019921579),(1455,1135043461781430389),(1458,124806650757288),(1459,8412557571359201657000),(1463,544999334170386488),(1464,123615100178949695544115210),(1474,1040432681274720431),(1479,810742502202212376),(1480,824254950418882710),(1483,65288783368158364753363089),(1485,10469466139),(1491,1035891143395270746),(1495,128108541304966),(1497,1089970077414260850),(1499,4966629423),(1502,7583834159),(1503,4362526745),(1504,873792346222944394),(1506,16711983320),(1510,15053106169082238533698),(1511,6863017558368784269427),(1512,133603750527158),(1513,1139543212648317132),(1515,6107389994),(1516,14351864159359312551942),(1519,753681),(1523,14351864157160289263626),(1529,9335137971074227364009),(1530,6107562013),(1538,950361788171845811),(1539,1139543212648169648),(1545,3691192337),(1547,1810545),(1548,12282405030),(1550,6107389999),(1554,8120705079),(1556,136345482174519),(1557,828762948562706567),(1559,7181393949),(1561,1171478),(1569,136905372786861),(1574,16107307089),(1578,842269349196734606),(1581,824254950418817166),(1583,1139547609419391129),(1584,75263602025642968384438417),(1590,9335119933581074186256),(1592,15369650290),(1599,7158165463545855164550),(1604,8121000024),(1607,138548129538064),(1608,6107291677),(1621,1085497266058682513),(1624,15571148995),(1632,1103507265045233832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1965475 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xa400c804b003d 0x3401380250056 0x1c009800906de 0x12140574009803a) (w 0x1d240048007055a 0x9dc4794007800e 0x13842178bcc8013 0x8ac31f400d89ba)) (q (w 0xe040ed862b058e 0x9dc37340138706 0x961c2879c803b 0x442013cb9b121d) (w 0x1e42014c0850132 0x7a015c6d3060a 0x5942b5808508de 0xce0e1862c8063))) (q (q (w 0xde35b85330d5d 0xe64748a7d0015 0x1e0201dcb91156d 0x2f4a020c78309ca) (w 0x2d9a021c5851402 0x13fc17c82fb03e2 0x137c2d2862a808b 0x12344d740478706)) (q (w 0x7c42a7404b8986 0x2d9453b404f8a3a 0x10ac3444051913a 0x214126881280af) (w 0x6044a1872a80b3 0x30bc3e7405d82fa 0x1ccc50f864480bf 0x3b42b5875480c3)))) (q (q (q (w 0x6407c876f0dbe 0x19e1c0879c80c7 0x20a036c3830f39 0x137427084b9085e) (w 0xe0a037c44f07fa 0x18c3ce875504b6 0x1f84030806e80e7 0x1b7c3e780730f72)) (q (w 0xe12030c0630f3a 0x1d54030825d0622 0x186031879d0dbe 0x4d40b080bf0969) (w 0x1ce0b4811880c7 0x90a030c01900c1 0x43435d407586aa 0x1b203bc061114e))) (q (q (w 0x1b6030825904f6 0x10c426f84bf0f9d 0x1fe1a4878680fb 0x27ac38084bd095d) (w 0x85c3fc87cf00be 0x17e03081f700fe 0x1f44c384af0e01 0x1aec51b87ff0862)) (q (w 0x1f3c0b18947010a 0x2a4203ec05f00c2 0xa412c807f8706 0x1843e78843128e) (w 0x17e03e878700be 0x2a424585f502b9 0x4a40738b4b1192 0x199c06c816900be))))) (q (q (q (q (w 0x594030809d0136 0x1f60308253010a 0x2063c3813b0f9d 0x2c344ca408980be) (w 0xd8c1ad8847037e 0xc1c4028089042e 0x9540d787e305d2 0x1e7403e8c3300c2)) (q (w 0x202044c169099e 0x1dbc62d8bb306b6 0x17c0308c330112 0x10c42b788bc8113) (w 0x1fe456285330856 0x1f3c4218787042e 0x1f40fb808902be 0x19a03ec05f00c2))) (q (q (w 0x1f417e8169099e 0xc8c18c40678d76 0x1c0409787ce80fb 0x19e02f80670113) (w 0x21c12a81af0181 0x1ee40b2808500a6 0x12ac5ef405380c2 0x14c0af87cf1456)) (q (w 0x39c03b405380be 0x22cc01d8c2b18fe 0xd04029876f00fa 0x19c03087bb0fc6) (w 0x92029c05f0102 0x963108a2305fa 0x14c4548808b0035 0x191c01288050e4a)))) (q (q (q (w 0x16b429283d30106 0x1843f087b9086e 0x11842458259020a 0x1ffa00dc4df09c2) (w 0x6e029801b00da 0x18441e827d0fd9 0x1dba00dc01b00a6 0x1b7c3ce80f91826)) (q (w 0x1fc12c801b0706 0x169a012c06104b2 0x18ac1e8848f080e 0x137c26e8a330c52) (w 0x1f3a029c6df0f72 0x201c029c053097a 0x1e1a033c2c10036 0xd741b7806d9186))) (q (q (w 0x1dba033c05f00ce 0x1843dd8707177e 0x2ecc012801b0dbe 0x6c269802580ce) (w 0xd641b6806c80cf 0x19e02f80670f3a 0x14c14b830105cd 0x3b403388070f0e)) (q (w 0x222029c01b0dbe 0x1dbc02f805306ae 0x27c4402405381f2 0x1b7c029879d004a) (w 0x211c3c3401b8036 0x1f8c097813b0e02 0x17c11a87cf00c2 0x21f200dc01b0342)))))) (q (q (q (q (q (w 0x5ac57c40258592 0x17e11a898080a7 0x2e12030c5b106fd 0x17e0e4825100be) (w 0x1e540f4823516cd 0x3e410b81c904a2 0x1b608686a880cf 0x2d040738c7f0136)) (q (w 0x1e3c159806714ca 0x19e07c81c91062 0x32c01680690e29 0x19c43e89b300be) (w 0x162016c0f9042e 0x30cc44d40598a4a 0x23202fc87d01ce 0x7243c7805f0432))) (q (q (w 0x1642d6405f81f2 0x1e6c3548259086a 0x7c4594405984de 0x3e4151825115a6) (w 0x8dc44740678392 0x19c0f680d3153e 0x1e5455384ed055a 0x19e02f81c901f2)) (q (w 0x1de07c81fb00bd 0x226c03b827100b1 0xb4033846701f2 0xaac2ba89e280b3) (w 0x119c02c821901a6 0xb40e480f90f2a 0x10a202cc06700be 0xee43c8834b095a)))) (q (q (q (w 0x25fc0f884e31132 0x7dc10780850e2e 0xa8c12882550592 0xa54033801b00b2) (w 0x1e54016877500be 0xb607c87430392 0xb43cc88bf0851 0x3e43a185ab0772)) (q (w 0x16601684f3010a 0x16ac0e48481082d 0x3e43a1802d09e6 0x19e13e806c80bf) (w 0x278c073805f0a9e 0x95431c80d3001e 0x7243ca808f00b2 0x3e43a1802d09e6))) (q (q (w 0x30645504059869a 0x3d4485405f81f2 0x1b607c8221033a 0x13c03680671609) (w 0x25fc02f80e70f1e 0x16443e8b85006a 0x72401684f30b56 0x23201ac0f90e86)) (q (w 0x1e3c18d80d3160a 0x2e144bf81c90f2a 0x1d0c01684f300b2 0x43201ac03501f2) (w 0x153c13e86a901ce 0x94401684f301aa 0x3e43a181c9006a 0x16618e86a8809f))))) (q (q (q (q (w 0x219407f87150136 0x141416e804f0c06 0x13cc43785ab0772 0xd444d8085005a) (w 0x1e6a027c0f90e86 0x2a7c004826f00b2 0x13c532887d0592 0x226c12880d5010a)) (q (w 0x13cc2d583b9006a 0xb43a181c90f2a 0x21b2004c00701f2 0x2eda016c4b90976) (w 0x330201ac38f0722 0x175c00d404f8a06 0x1e003801a80b3 0x283202fcc55156d))) (q (q (w 0x9bc005406784f2 0x16fc15f406d84ea 0x1f62df84f280ef 0x13c203fc5bf08ad) (w 0x16fc47340818b7e 0x2262df8750810f 0x2982047c5bf13c5 0x16fc4ca40938b7e)) (q (w 0x27e2df8b5e813b 0x6a050c5bf1379 0xe2400d40a38c0e 0x29e5e8801a814b) (w 0x2582054c5bf0225 0x16fc12740af8b7e 0x2ee2df88348163 0x1daa00dc8870035)))) (q (q (q (w 0x2e9c2ac40bf8a66 0x29c2061c5330183 0x68c44240c5860e 0x262c25f87628197) (w 0x2c5403a40cf8dd6 0x34609688ec80eb 0x34e3b087671415 0x26843b9836d019d)) (q (w 0x1b2206ac48b0ec6 0x3543ae882313e2 0x1d9c3b080d30ee2 0x3564d0876281a7) (w 0x122c06a83630ee5 0x24442140cf819e 0x354321806e81ab 0x1d9440d80eb01d2))) (q (q (w 0x33c3ad875f0e16 0x33e3b184a10d92 0x26843b980890761 0x33c26e84b70ec6) (w 0x60a044c0d30916 0x28fc05a80b300e2 0x11bc005407184fa 0x293410b807c8017)) (q (w 0x492067c1e905be 0x8c00440d3807e 0x1e444f686ee8013 0xa2c22140238f42) (w 0xecc1d785b5167a 0x31c206ac50109fe 0x6e0d5801b180a 0x6ac0d481a50199))))))) (q (q (q (q (q (q (w 0x21da066cb3d04b2 0x35e06687df182e 0x35c39e84bd008d 0x6ac0d281a9153e) (w 0x11e3e380cd0fbe 0x3e43b380d10035 0xdb437c83590efe 0xd5c37c40cd808e)) (q (w 0x1cf402389570992 0x6ac0d481a5019a 0xe8c3ef40d18fbe 0x3765e2848b01af) (w 0xc0c305857b12b5 0x12c3b387a70e42 0x6940d581a90e7a 0x6c066809f0b82))) (q (q (w 0x10c402380f901a2 0x1f9c06b84910fbe 0x6bc28e404b81ba 0x12c5b78a710fae) (w 0x6c06e87e7013e 0x13f43ef80d10efe 0x11c07c876709fe 0x6e02380d5019a)) (q (w 0x11e00d83691539 0x208a025c01b076d 0x6c00a409f8036 0x33600d8716802b) (w 0x2d9a068c01b1539 0x6c5aa40d58036 0x37600d8ab681af 0x19fa06fc01b1105)))) (q (q (q (w 0x6c2ce40e18036 0x39600d833481c7 0x227207ac01b108d 0x6c1bc40ff8036) (w 0xee00d803a8203 0x12201cc01b0071 0x6c02840498036 0x1b600d806c80a3)) (q (w 0x1d202fc01b00bd 0x6c00540758036 0x6e17083848017 0xd43a2827b01ad) (w 0x40e2a8835911ee 0xe4400f81ff0ab9 0x94a084c777072a 0x42e2ae81f71406))) (q (q (w 0x43e1ca8391071e 0x40c084827b0215 0x40e1ca8391071e 0x15bc46c88dd0f79) (w 0xe3c21188b90856 0x40c3c685510722 0x7a081c10f04b2 0x11a081c103006a)) (q (w 0x11e13d805306ca 0x14ec5268b591481 0x426457801080a7 0x42e374821706b6) (w 0x1c085851f0eed 0x40e3d181030f62 0x1e8c25f812f0961 0x40e1c981030de2))))) (q (q (q (q (w 0xe3c0818bb70e89 0xe5447241038722 0x1e32085c0070726 0x16ec12c827b070a) (w 0x1ddc10b88f500c2 0x1c04082dd0216 0xe3c211410b8206 0x42e085842b0722)) (q (w 0x43e3a281b70a21 0x1eb41ca838f0216 0x1924285410b8206 0xc1c18287bd0d9e) (w 0x40c3d68395071e 0x2cac214411185fa 0xe541c8838f0a22 0x1eb4088878d04f6))) (q (q (w 0xe3c087810b0206 0x42e08187ad072a 0x142c21180570aad 0x1eb41ca8391071e) (w 0x15e08587b10206 0x1ed41c8838f101d 0xe542e3405780ae 0x20fa081c0070726)) (q (w 0x1e32081c103052a 0x15c3af80f90706 0x90412a87448217 0x14440d7810b04b2) (w 0xe541c78165010a 0x1eb408180e70f5a 0x15c3af8395071e 0xe1447f81648207)))) (q (q (q (w 0x1ed451f86aa8217 0x10a44078433010a 0x7241c8838f0846 0xd43a280570ebe) (w 0x4e40b140358206 0x3a45b840578122 0x4d44d54103806a 0x15c081816102ca)) (q (w 0x1c4c3c986cd00de 0x28a4036410f806a 0x952088c0850052 0x10c01e411392f2) (w 0xa2457380508087 0x14623d89390a6e 0xb2033c16f00cd 0x10bc08ac05717ce))) (q (q (w 0x45e01a84e109ba 0x1a656680690125 0x136401683cd1585 0x79c3164119806a) (w 0x27f208ec32512d2 0x1094214863b085e 0x47e01a816501e2 0x1e6a021c0430091)) (q (w 0x28244a1404984f2 0xd408a412787e6 0x4b601a8640822b 0x132a098c0350c85) (w 0xd43314137806a 0x4fe01a886c827b 0x18da041c0350105 0xd431d4143806a)))))) (q (q (q (q (q (w 0x52601a8a10828f 0x2f9a0a5c0351799 0xd45ec414d806a 0x54e01a864e82a3) (w 0x1ba006c0350019 0xd4002406f806a 0xb601a802c800b 0x19a201ac14f0371)) (q (w 0x48409280d9007e 0x2440a1403f82d2 0x9f40244125805a 0x53e10b8a6a8093) (w 0x5561c385710a65 0x1c72053c0a70309 0x1c440fb88ab0276 0x16ac1a1822282af))) (q (q (w 0xe5c0c481570ec2 0x8720abc1850732 0x29c2d58223014a 0xe641cb818902ae) (w 0x39c0b040a5830a 0x1c74097810105ee 0x148c0e180a501aa 0x8bc0c28189072e)) (q (w 0x70c0d6835b0cfa 0xe5c0c4822f0a46 0x292053c0a5030a 0x79c07f40d586ba) (w 0x29ac65885230416 0x6140c48101872e 0x35606a80a5014e 0x1efc47185db0c1d)))) (q (q (q (w 0x62405180d702aa 0x149412581a30d2a 0x4045358cb10a46 0xe5c0c481f7029e) (w 0x29c43c80a5030a 0x28e06a87c30e3a 0x6241cd834d00b1 0x4e40814059830a)) (q (w 0x1c742b5895100de 0x197c0bc80190d8a 0x2f5c38840a5803e 0x10f43d98217014f) (w 0x1994052818503ee 0x29a051c71d0146 0x28c38e81f700b2 0x234563801700b3))) (q (q (w 0x1454444408d8592 0x20426d40a380d2 0x2f04464405380a6 0x960128a64814b) (w 0x236c040835d0211 0x38a053c6e9042e 0x4c403740d586b6 0x3a438587650203)) (q (w 0x15c2b5814501d6 0x25409a813081d3 0x1bc081816502c2 0x42602b870b0eca) (w 0x4e6358869f0201 0x4d409c82790ce1 0xc140b08095021e 0x4240768c1310ba))))) (q (q (q (q (w 0x41402b80e9003e 0xa1415e414585fa 0x1d8c086802b0d5e 0xbf4082814511ae) (w 0x284054809c828b 0x35c1ac82550346 0x21435787d104f2 0x1a14185802b003e)) (q (w 0x1d8c2b58165021a 0xae17e810511ae 0x1bdc37281350201 0x21745978161012a) (w 0xac02b810901da 0x9e4087402b828a 0xa7c12a810b0272 0xb9c0428095035e))) (q (q (w 0x3b4609885d05d2 0x15c0748109003e 0x9e43c8409d820a 0x1abc0d782550216) (w 0x434174801f010a 0x235c3b1856b02ca 0xae082802b013a 0x52a04ec0f910d1)) (q (w 0x1f4c009800d0926 0x50c3e286f506de 0x25438d80910262 0xd410a81108027) (w 0x38421c81830026 0x1e940968199044a 0x316c094871b0f8a 0xbf4042810d0d5e)))) (q (q (q (w 0x25404e8311061a 0x1e440b081650122 0x15ac00f81c701f2 0x1dea009c0070056) (w 0x4cc0c186f501aa 0x71c00980b90256 0x1abc62d81610f4a 0x7c0b28085021a)) (q (w 0x4e003802b0ad6 0x2865e7847f082d 0x1f44009862d05f2 0x1e4404e82fd062a) (w 0x4e003802b01f2 0x27607c86830f21 0x24ac2ee842d026d 0xc5450384e112b2))) (q (q (w 0x1f1408287d1157a 0x122c00687d28153 0x524054861f06de 0x13c3bd8027006a) (w 0x69c04e82f70552 0x1e4438d87c50346 0x39c003802b01f2 0x137a01ac01301d6)) (q (w 0x13e2168425080a 0x1e4404ec1070701 0x8ec04b40a981f2 0x1f442dc85bb0a86) (w 0x10ac357893d0506 0xe8c2708ac90f9a 0x3e43c880350152 0xd600980070056)))))))) (q (q (q (q (q (q (q (w 0x15bc04bc0c10f95 0x16e460381c903ee 0x1f4c51f827d146e 0x138400687cd0856) (w 0x40c04e87c50746 0x1abc0428091003e 0xd44a3816312a2 0x3e438d87910026)) (q (w 0x50a006c0070056 0x5940b08095026a 0x42009c0570206 0xc6c09c887309de) (w 0x187c5ef89570856 0x176425e8987124a 0x1cdc02e85c50bd2 0x4001818b031e))) (q (q (w 0x4c0bf8181031a 0x1bc09e813f0d22 0x12542458057089e 0x12000c493091e) (w 0x15c0b2881b012a 0x30744a3826a8007 0x141c286590276 0xc07581070286)) (q (w 0x256c2e285c3089a 0x6540c881970e3e 0x13ec27b84f509f2 0x602b82dd0002) (w 0x1f540b184210a15 0x170c3f280510952 0x32243f487dd0d62 0x10ac27d84f709ea)))) (q (q (q (w 0x1a7c01e80de8007 0x4c02e873b0e5e 0x10bc001806f027e 0x2b2425b84b90856) (w 0x268426e83a309c2 0x34227810f0002 0x414003802b01f2 0x6c419280328003)) (q (w 0x1604a82288007 0x58a006c12f13ea 0x18b40504005800a 0x4600381c914ca) (w 0x2ba009c019064e 0x1c49785371346 0x2ef436e402b8026 0x4c00486230056))) (q (q (w 0xae008801f0002 0xdbc019c371171d 0x436989f50d82 0xac37180030132) (w 0x40098011003e 0xc6c6218b8e8007 0x4c0008003064a 0xc9418d80328023)) (q (w 0xae00980010006 0xac36084bf12ad 0x436980110dba 0x310c36e40118026) (w 0x2e3c00886e3133a 0x1b4c001831b064a 0x1b32001c0010026 0x10a2008c0f91202))))) (q (q (q (q (w 0x1a1c0a18095077a 0xfcc272812700c6 0x1b0c36e80430db6 0x4e37186d300ae) (w 0x1b04019811d13c9 0xe8c0658bf50916 0x1b8c00985a10862 0x1b4c36c844f0022)) (q (w 0x25dc05840118102 0x219c2508baf0912 0x6407e83271066 0x400380030022) (w 0x9c32d80408007 0x5a402f82531662 0x48c02680ab015a 0x31fc1d6846b0242))) (q (q (w 0x11244bb85c700fe 0x1da008c8330736 0x228c1668c7f01c6 0xf1c1d683d9018e) (w 0xa540088489072e 0x640038b571066 0x1e7a008c05501fa 0xd8411a80f50046)) (q (w 0xbf407c80dd0702 0x1e4409d87748047 0xe2015c1630702 0x3e400c802b010a) (w 0x1c00882fd0046 0x15407e80190006 0xbf41c080088023 0x4400c80fd14ca)))) (q (q (q (w 0x2bac374807c8013 0x9444c85ab019a 0x20ec334401190fa 0x2d42dd809b0236) (w 0x9bc05980b700e6 0x2b2c647816900f2 0x8e25b80191556 0xec00a80ff011d)) (q (w 0x29f400c80870046 0xe8c26e842b0866 0x127c008854d09c2 0x154004848b08fa) (w 0xc003801901fa 0xe8c4d080128013 0x4636c80810da6 0x15bc2158cab1081))) (q (q (w 0x12f429589870aa6 0x113c36e80130c46 0x1b6404086d30dc2 0x177c1878b6e802b) (w 0x54218872504ce 0x1b64008848d0106 0x256422786c30daa 0x2fca00ac6e10da6)) (q (w 0xdbc5c7801d019e 0x2fd437186c106e2 0x5420a86dd130e 0x1b4c07c86cd0da2) (w 0x2400080070006 0x2c14046833e803b 0x9f415187af10ea 0x7421584330d36)))))) (q (q (q (q (q (w 0x540e484150dba 0x1b4407c86cd000e 0xe00080030012 0x8ec5c781e70089) (w 0x264421585bb0b72 0x1b0436586dd06b6 0x307412c826101ce 0xe0c2b58c9112a2)) (q (w 0x1b34001801f0132 0x407c80090da6 0x13642f086248007 0x442b7801302a6) (w 0x24e42dc80810db2 0x10ac369844f0daa 0x1b8421886dd085e 0xd5c3668c2513b6))) (q (q (w 0x4ec09786cb0d82 0x12004c6d30d92 0x24002c161022a 0x1b2436186d5085e) (w 0x2c08940098da6 0xdc42fc8b8f00da 0x1a6c09f89590dc2 0x251c0a6801f010a)) (q (w 0x1b540b0895102c6 0x118402b844f0d86 0x4625f86c10916 0x841e681430059) (w 0x4d42558423084a 0x138437180110027 0x15c004898709be 0x1b2436986d50d86)))) (q (q (q (w 0x4602b80128013 0x1e440d7830705d1 0xdbc036836d04aa 0x131426387d30dea) (w 0x118433b813f092e 0x5a45e080d28027 0x1bd4049815b05fa 0x4ac3bd80bb05ce)) (q (w 0x50c0a880b9053e 0x2540af86af0026 0x64042808b0122 0x1c00080030012) (w 0x4e3d281290916 0x3bc041805b0261 0x594027842501e2 0x138400884610026))) (q (q (w 0x192c175401389be 0x2a00ac29d0706 0x394433887f05b2 0x1dec00ec8e90222) (w 0x1abc0338791002a 0x109c042808b02be 0x4c4ac83cd0fa2 0x2400c81290022)) (q (w 0x137c00380010006 0x21400e401389c2 0x5a456540158032 0x2c16d8c5f0242) (w 0x1a0c00c886710fe 0x24614801918aa 0x137c00380010006 0x1d200ec4e10916))))) (q (q (q (q (w 0x2400e879106ae 0x7600380010006 0x1abc00e88ed0ef5 0x5840738947000e) (w 0x1aa200ec163010a 0x22ac64786a706b2 0x16b400d81f70092 0x6bc325825504ae)) (q (w 0x129c16284e70a1e 0x25641e683d30846 0x744c3802d0232 0x4c40a186810d26) (w 0x3c407780850122 0x4c0b08163128e 0x400180090032 0x138426f8461000e))) (q (q (w 0x2f40a380f28027 0x58c04a89830eb6 0x1d8c02b801102c2 0x138400080030026) (w 0x21fc39b401189be 0x171417e86090bb2 0x5ec0c0870b05ca 0x1f62009c00702fe)) (q (w 0x1fa42ab877d014e 0x261c253829d10e6 0x1f142e185c512b6 0x6440cb839f0eca) (w 0x13d427c83a1032a 0x4c00884fb09ee 0x6426f84e108c2 0x1c00080030012)))) (q (q (q (w 0x1dcc2ec895c8023 0x18f41968c5f10fe 0x16ec00380890ec6 0x4e3b685b90ade) (w 0x184457836f1459 0x2fc61781f70dd6 0x8243b98c070ed6 0x16ec3b180130ee2)) (q (w 0x6413e85b90ade 0x1a9400380010012 0x10c43b6842b0866 0x16e411d80030022) (w 0x643b686a504fa 0x1c00080030012 0x4421984310856 0x6e3d780d08027))) (q (q (w 0x6c13e82770665 0x76612879a8037 0x20046268247162a 0x10ac00c801b003f) (w 0x1c0c61286ee8043 0x2c5401780591696 0x9dc2dd81f303e2 0x14c35340238856)) (q (w 0x27d44218023006e 0x21403280e703ee 0x16ec005803106fe 0x2e219842b04ee) (w 0x2c068827d0665 0x10cc00c8021003e 0x2e218823b0ade 0x1fc06482d10245))))))) (q (q (q (q (q (w 0x7e1d680070912 0x7c07d85af1781 0xe9445a83db07d2 0x9f40d1828f0a9a) (w 0x5a4038401f8032 0x206c1e580850ef2 0x6407380f702ca 0x10ac00080030012)) (q (w 0x1c2010c0070022 0x8e0b4819f0136 0x210c1e782090f11 0x27c2298488804b) (w 0x88458f807b15ea 0x2140148a3f0166 0xdbc011800f004a 0x7c51a856f02d2))) (q (q (w 0x8ec005842b0b76 0x6413e80130022 0x1c00080030012 0x22ac46a400f8042) (w 0x107c01484b303ee 0x312011c0270282 0x1e3c3bc87bf035e 0x8c023800f113e)) (q (w 0x6413e85bb003e 0x4c008800b0856 0xc00380010012 0xa4031811e801f) (w 0x5c3d9805907e6 0x1bf200bc05d00ae 0x27d408f83f306b6 0x9605c805d00ae)))) (q (q (q (w 0x4fc013c48d09b9 0x14cc3fd87d9024a 0x254014814303ee 0x5c0cf80b9004a) (w 0x3c05188a700ba 0x16ec00f8505146a 0x10bc215801904fa 0x2c2b78057085a)) (q (w 0x400480110026 0x1a72007c0070006 0x1afc6368c2f06de 0x10c400786bd0412) (w 0x4c005856f0866 0xc00080090022 0x20e4006400f800e 0x3639787dd0dfe))) (q (q (w 0x53408b848d027d 0x341b2801c802f 0x24005800f1002 0x10bc21880010006) (w 0x2e00380130022 0x20a007c057002d 0x4d40988125004e 0x3c0b28161012a)) (q (w 0x10c440087dd0e5e 0x3e02b842d085e 0x96413e827b0ca1 0x64005800f0b72) (w 0x10ac00080030012 0x1c00980110866 0x9f413d806a8017 0x44219801904b2))))) (q (q (q (q (w 0x1c00080030012 0xdc2c3804a801f 0x8a00bc56f0d5a 0x5c16d8021172e) (w 0x1edc196887f0bf6 0x1840fb84a107f2 0xc00480191272 0x2c2dd85410002)) (q (w 0x4c215800f0b72 0x5e0088433000e 0x1a43fe89670c49 0x317c43f85d9002e) (w 0x7dc3db80c3065a 0x24e42b7808100c2 0xfe400785b90b76 0x1284008842b0032))) (q (q (w 0x400180090016 0xd7c123400f800e 0x3dc06c835b18c2 0x2d425088a70cd2) (w 0x1200bc01902d2 0xbf401f4005885e 0x59412c80e7070a 0x19840498015002e)) (q (w 0x19c3cd80050252 0x31343ee872f001a 0x6400584a1001e 0x10ac00080030012) (w 0x4c008842f0862 0x7dc04b4005800e 0x15bc040806100d2 0x309429787908017)))) (q (q (q (w 0x16e411d801b05a2 0x1abc13e89390fa2 0x16e42dd800b0856 0x10ac21986af04fa) (w 0x7dc014400b90be 0x292006c1631156 0x39412a8b0501b6 0x1840ea87b70466)) (q (w 0x1f4425083f91272 0x5a43c88c25016a 0x1dec0068b9b008e 0x9f42dc85bb0016) (w 0x143d2885f0d5e 0x4421584330026 0x400180090032 0xe))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h48 h55 h59 h61 h64 h79 h94 h95 h107 h112 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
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
  have u103 := (R u39 Z1958 39)
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s1965475 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4163,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1039,Z1905,Z3017⟩,⟨(R Z296 u66 66),Z1223,(R u107 Z2205 107),Z3774⟩,⟨(R u107 Z558 107),Z1397,(R u98 (R u82 Z2586 82) 98),Z3958⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64) u160 160),Z2778,Z4059⟩⟩,⟨⟨(R u1 Z101 1),Z1074,(R u39 Z1965 39),(R (R Z3122 u123 123) u128 128)⟩,⟨(R (R Z350 u79 79) u103 103),Z1254,(R u107 Z2259 107),Z3899⟩,⟨Z614,Z1427,(R (R Z2645 u119 119) u123 123),Z4002⟩,⟨(R u82 Z906 82),(R u34 Z1724 34),Z2859,Z4078⟩⟩,⟨⟨Z175,Z1135,(R (R Z2058 u103 103) u112 112),Z3325⟩,⟨(R u1 Z423 1),Z1288,Z2339,Z3918⟩,⟨Z643,Z1447,Z2690,Z4018⟩,⟨Z951,(R u107 Z1780 107),Z2920,Z4101⟩⟩,⟨⟨(R u65 Z227 65),Z1191,(R u34 Z2128 34),Z3632⟩,⟨(R Z509 u66 66),Z1349,(R (R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64) u176 176),Z3938⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R u94 Z1535 94),Z2733,Z4037⟩,⟨(R u82 Z997 82),(R u98 Z1837 98),Z2971,Z4147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4167,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1048,(R u34 Z1922 34),Z3087⟩,⟨(R u15 Z308 15),Z1227,(R (R u107 Z2220 107) u123 123),Z3813⟩,⟨(R (R Z590 u16 16) u140 140),Z1403,Z2604,Z3982⟩,⟨(R u82 (R u65 Z866 65) 82),(R u94 Z1646 94),Z2783,Z4063⟩⟩,⟨⟨(R u65 Z117 65),(R u18 Z1083 18),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),(R (R (R (R Z3200 u30 30) u61 61) u64 64) u190 190)⟩,⟨Z380,Z1262,Z2283,Z3903⟩,⟨Z618,Z1432,Z2653,Z4006⟩,⟨(R u82 Z912 82),(R u98 Z1732 98),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4089⟩⟩,⟨⟨Z186,(R (R (R Z1155 u31 31) u55 55) u151 151),Z2064,Z3424⟩,⟨(R u65 Z441 65),(R u82 Z1316 82),(R u48 Z2345 48),Z3923⟩,⟨(R (R Z667 u79 79) u109 109),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),Z2695,(R Z4024 u109 109)⟩,⟨Z961,Z1799,Z2946,(R Z4127 u109 109)⟩⟩,⟨⟨(R u65 Z237 65),Z1202,(R u98 Z2151 98),Z3639⟩,⟨(R u15 Z513 15),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2512,Z3943⟩,⟨Z814,(R u94 Z1540 94),(R (R Z2750 u119 119) u125 125),Z4044⟩,⟨(R u82 Z1007 82),(R u98 Z1841 98),Z2991,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1058,(R u98 Z1942 98),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨(R u39 (R u15 Z315 15) 39),Z1231,(R u48 Z2240 48),Z3848⟩,⟨Z598,Z1411,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3986⟩,⟨(R u18 Z893 18),(R u34 (R u1 Z1666 1) 34),Z2793,(R Z4069 u109 109)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1108 82),(R u48 (R u39 Z2019 39) 48),(R u94 Z3222 94)⟩,⟨Z402,Z1271,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3910⟩,⟨Z628,Z1438,Z2665,Z4010⟩,⟨Z922,(R u98 Z1739 98),Z2898,Z4093⟩⟩,⟨⟨Z194,(R (R Z1177 u95 95) u119 119),(R u107 Z2093 107),Z3495⟩,⟨(R u65 Z449 65),(R u94 (R u82 Z1325 82) 94),(R (R Z2376 u109 109) u112 112),Z3927⟩,⟨(R u94 Z700 94),(R (R Z1499 u95 95) u125 125),Z2700,Z4029⟩,⟨Z965,(R u34 Z1810 34),(R (R Z2959 u123 123) u125 125),(R Z4131 u109 109)⟩⟩,⟨⟨Z275,Z1212,(R u98 Z2158 98),Z3661⟩,⟨(R u15 Z529 15),Z1375,Z2538,Z3947⟩,⟨(R (R Z825 u79 79) u112 112),(R u94 Z1546 94),Z2755,Z4048⟩,⟨(R u82 Z1011 82),(R u39 Z1855 39),Z2997,Z4155⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1065,(R u98 Z1950 98),Z3113⟩,⟨(R u39 (R u15 Z320 15) 39),Z1239,(R u107 Z2252 107),Z3868⟩,⟨Z606,Z1423,Z2636,Z3992⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 (R u65 Z1692 65) 98),Z2801,Z4074⟩⟩,⟨⟨Z139,(R u94 (R u82 Z1119 82) 94),(R u48 Z2028 48),Z3318⟩,⟨Z406,Z1280,(R u48 Z2330 48),Z3914⟩,⟨(R u15 Z633 15),Z1442,Z2679,Z4014⟩,⟨Z936,Z1746,(R (R Z2909 u119 119) u128 128),Z4097⟩⟩,⟨⟨(R u1 Z211 1),Z1182,Z2117,Z3545⟩,⟨Z486,(R u94 (R u82 Z1332 82) 94),(R u48 Z2446 48),Z3934⟩,⟨(R u94 Z713 94),(R u94 Z1530 94),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4033⟩,⟨(R u18 Z971 18),(R u98 Z1827 98),Z2965,Z4143⟩⟩,⟨⟨Z287,Z1216,(R u111 (R u107 Z2197 107) 111),Z3726⟩,⟨Z546,(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3954⟩,⟨Z830,(R u94 Z1550 94),Z2762,Z4052⟩,⟨Z1025,Z1877,Z3004,Z4159⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4164,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1043,(R u34 Z1906 34),Z3071⟩,⟨(R Z298 u66 66),Z1224,(R u111 (R u107 Z2207 107) 111),Z3794⟩,⟨(R Z559 u79 79),Z1398,(R u98 (R u82 Z2587 82) 98),Z3959⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R (R (R (R Z1630 u16 16) u30 30) u31 31) u64 64) u160 160),Z2779,Z4060⟩⟩,⟨⟨(R u1 Z102 1),Z1075,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3177⟩,⟨(R (R Z351 u79 79) u103 103),Z1256,Z2265,Z3900⟩,⟨Z615,Z1428,(R (R Z2646 u119 119) u123 123),Z4003⟩,⟨(R u82 Z907 82),(R u34 (R Z1729 u2 2) 34),Z2872,(R Z4083 u109 109)⟩⟩,⟨⟨Z177,(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R Z2059 u103 103) u112 112),Z3327⟩,⟨(R u1 Z424 1),(R u18 Z1290 18),(R u48 Z2341 48),Z3920⟩,⟨Z650,Z1464,Z2691,Z4019⟩,⟨Z952,(R u107 Z1781 107),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4102⟩⟩,⟨⟨(R u65 Z231 65),Z1192,(R u34 Z2131 34),Z3633⟩,⟨(R Z510 u66 66),(R (R Z1362 u31 31) u155 155),Z2488,Z3939⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u94 Z1536 94),Z2745,(R Z4040 u109 109)⟩,⟨(R u82 Z998 82),(R u98 Z1838 98),Z2977,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1051,(R u98 Z1932 98),Z3091⟩,⟨(R u39 (R u15 Z309 15) 39),Z1228,Z2223,Z3816⟩,⟨Z594,Z1404,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3983⟩,⟨(R u18 Z885 18),Z1649,Z2787,Z4064⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1089 18),Z2011,(R (R (R (R Z3201 u30 30) u61 61) u64 64) u190 190)⟩,⟨Z384,Z1264,Z2285,Z3904⟩,⟨(R u15 Z619 15),Z1433,Z2655,Z4007⟩,⟨(R u82 Z914 82),(R u98 Z1735 98),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4090⟩⟩,⟨⟨(R Z188 u66 66),Z1156,Z2070,Z3445⟩,⟨(R u65 Z443 65),(R u94 (R u82 Z1319 82) 94),Z2354,Z3924⟩,⟨(R (R Z668 u79 79) u109 109),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2696,Z4026⟩,⟨Z962,(R u34 Z1800 34),Z2947,(R Z4128 u109 109)⟩⟩,⟨⟨(R u65 Z238 65),Z1205,(R u98 Z2152 98),Z3641⟩,⟨(R u15 Z517 15),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2513,Z3944⟩,⟨Z815,(R u94 Z1541 94),(R Z2751 u125 125),Z4045⟩,⟨(R u82 Z1008 82),Z1850,Z2992,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1059,(R u98 Z1943 98),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨(R u15 Z317 15),Z1234,(R u48 Z2241 48),Z3849⟩,⟨Z599,Z1412,Z2623,Z3987⟩,⟨(R u18 Z894 18),(R u34 (R u1 Z1668 1) 34),Z2794,Z4071⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1109 82),(R u48 (R u39 Z2020 39) 48),(R u94 Z3223 94)⟩,⟨Z403,Z1273,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3911⟩,⟨(R u15 Z630 15),Z1439,Z2670,Z4011⟩,⟨Z924,(R u98 Z1740 98),Z2904,Z4094⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1179 u95 95) u119 119),(R u107 Z2094 107),Z3496⟩,⟨(R u65 Z450 65),(R u82 Z1328 82),(R (R Z2377 u109 109) u112 112),(R Z3930 u109 109)⟩,⟨(R u94 Z707 94),(R u94 Z1527 94),Z2707,Z4030⟩,⟨Z966,(R u34 Z1813 34),(R (R Z2960 u123 123) u125 125),(R Z4132 u109 109)⟩⟩,⟨⟨Z276,Z1213,(R u98 Z2160 98),Z3697⟩,⟨(R Z536 u43 43),Z1381,Z2539,Z3948⟩,⟨(R (R Z826 u79 79) u112 112),(R u94 Z1547 94),Z2756,Z4049⟩,⟨(R u82 Z1012 82),(R u39 Z1866 39),Z2998,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1069,Z1955,(R (R Z3118 u123 123) u128 128)⟩,⟨Z329,Z1247,(R u107 Z2253 107),Z3895⟩,⟨Z611,Z1424,(R (R Z2641 u119 119) u123 123),(R Z3997 u109 109)⟩,⟨(R u82 Z901 82),(R u98 (R u65 Z1694 65) 98),Z2802,Z4075⟩⟩,⟨⟨Z141,(R u94 (R u82 Z1120 82) 94),(R u48 Z2031 48),Z3319⟩,⟨(R u1 Z417 1),Z1282,(R u48 Z2331 48),Z3915⟩,⟨(R u15 Z634 15),Z1443,Z2680,Z4015⟩,⟨Z948,(R u39 Z1752 39),(R (R Z2910 u119 119) u128 128),Z4098⟩⟩,⟨⟨(R u1 Z212 1),Z1184,(R u34 Z2119 34),Z3559⟩,⟨Z497,(R u82 Z1334 82),(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),Z3935⟩,⟨(R u94 Z716 94),(R u94 Z1532 94),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4034⟩,⟨(R u18 Z981 18),(R u98 Z1828 98),Z2966,Z4144⟩⟩,⟨⟨Z288,Z1217,(R u107 Z2200 107),Z3745⟩,⟨(R u107 Z547 107),(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3955⟩,⟨(R u18 (R u1 Z833 1) 18),(R u94 Z1551 94),Z2767,(R Z4055 u109 109)⟩,⟨Z1027,Z1888,Z3007,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4165,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1044,(R u34 Z1910 34),Z3085⟩,⟨Z300,Z1225,(R u111 (R u107 Z2209 107) 111),Z3799⟩,⟨Z565,Z1400,Z2594,Z3960⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),Z2781,Z4061⟩⟩,⟨⟨(R u1 Z103 1),Z1076,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R (R Z352 u79 79) u103 103),Z1259,(R Z2275 u112 112),Z3901⟩,⟨Z616,Z1429,Z2647,Z4004⟩,⟨(R u82 Z909 82),(R u98 Z1730 98),Z2875,(R Z4084 u109 109)⟩⟩,⟨⟨Z184,(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R Z2061 u103 103) u112 112),Z3328⟩,⟨(R u65 Z434 65),(R u18 Z1297 18),(R u48 Z2343 48),Z3921⟩,⟨Z652,(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),Z2692,Z4020⟩,⟨Z953,(R u107 Z1792 107),(R (R (R Z2934 u59 59) u61 61) u185 185),(R Z4125 u109 109)⟩⟩,⟨⟨(R u65 Z232 65),Z1197,(R u98 Z2145 98),Z3635⟩,⟨(R Z511 u66 66),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2499,Z3941⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u94 Z1538 94),(R (R Z2747 u119 119) u125 125),Z4042⟩,⟨(R u82 Z999 82),(R u98 Z1839 98),Z2989,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1052,(R u98 Z1936 98),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨(R u39 Z310 39),Z1229,(R u48 Z2235 48),Z3823⟩,⟨Z596,Z1406,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3984⟩,⟨(R u18 Z886 18),(R (R Z1657 u95 95) u128 128),Z2788,Z4065⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1103 82),(R u48 (R u39 Z2013 39) 48),Z3220⟩,⟨Z396,Z1265,Z2294,Z3905⟩,⟨(R u15 Z621 15),Z1436,Z2656,Z4008⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1736 98),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4091⟩⟩,⟨⟨(R Z190 u66 66),Z1161,Z2083,Z3488⟩,⟨(R u65 Z446 65),(R u82 Z1322 82),Z2374,Z3925⟩,⟨(R (R Z670 u79 79) u109 109),(R u94 Z1478 94),Z2697,Z4027⟩,⟨Z963,(R u34 Z1801 34),Z2948,(R Z4129 u109 109)⟩⟩,⟨⟨(R u65 Z239 65),Z1210,(R u98 Z2154 98),Z3644⟩,⟨(R u15 Z518 15),Z1369,Z2525,Z3945⟩,⟨Z817,(R u94 Z1542 94),(R (R Z2752 u119 119) u125 125),Z4046⟩,⟨(R u82 Z1009 82),Z1852,Z2994,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1063,(R u98 Z1948 98),Z3111⟩,⟨(R u39 (R u15 Z318 15) 39),Z1235,(R u48 Z2242 48),Z3854⟩,⟨Z603,Z1413,Z2624,Z3988⟩,⟨(R u18 Z896 18),(R u34 (R u1 Z1669 1) 34),Z2795,Z4072⟩⟩,⟨⟨(R u65 Z129 65),(R u94 (R u82 Z1113 82) 94),(R u39 Z2021 39),(R (R Z3224 u125 125) u128 128)⟩,⟨Z404,Z1274,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3912⟩,⟨(R u15 Z631 15),Z1440,Z2671,Z4012⟩,⟨Z934,(R u98 Z1742 98),(R (R Z2906 u119 119) u128 128),Z4095⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1180 u95 95) u119 119),(R u107 Z2106 107),Z3517⟩,⟨(R u65 Z452 65),(R u82 Z1329 82),(R (R Z2378 u109 109) u112 112),Z3932⟩,⟨(R u94 Z709 94),(R u94 Z1528 94),Z2710,Z4031⟩,⟨Z967,(R u34 Z1814 34),(R (R Z2961 u123 123) u125 125),Z4141⟩⟩,⟨⟨Z281,Z1214,(R u98 Z2163 98),Z3703⟩,⟨Z541,(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),(R Z3951 u109 109)⟩,⟨(R (R Z827 u79 79) u112 112),(R u94 Z1548 94),Z2757,Z4050⟩,⟨Z1021,(R u39 Z1867 39),Z3001,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1070,(R u39 Z1959 39),(R (R Z3119 u123 123) u128 128)⟩,⟨Z332,Z1248,(R u107 Z2257 107),Z3896⟩,⟨Z612,Z1425,(R (R Z2642 u119 119) u123 123),(R Z3998 u109 109)⟩,⟨(R u82 Z902 82),(R u98 (R u65 Z1695 65) 98),Z2804,Z4076⟩⟩,⟨⟨(R Z165 u2 2),(R u82 Z1121 82),Z2053,Z3321⟩,⟨(R u1 Z420 1),Z1285,(R u48 Z2332 48),Z3916⟩,⟨Z637,Z1445,Z2681,Z4016⟩,⟨Z949,(R u39 Z1765 39),(R Z2911 u128 128),Z4099⟩⟩,⟨⟨(R u65 Z225 65),Z1187,(R u34 Z2122 34),Z3560⟩,⟨Z498,Z1341,(R (R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64) u176 176),Z3936⟩,⟨Z719,(R u94 Z1533 94),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4035⟩,⟨(R u18 Z983 18),(R u98 Z1829 98),Z2968,Z4145⟩⟩,⟨⟨Z293,Z1218,(R u111 (R u107 Z2201 107) 111),Z3756⟩,⟨(R u107 Z548 107),Z1394,(R u98 (R u82 Z2577 82) 98),Z3956⟩,⟨(R u18 (R u1 Z836 1) 18),(R u94 Z1552 94),Z2768,Z4057⟩,⟨Z1032,(R (R Z1900 u103 103) u109 109),Z3015,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4166,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1046,(R u34 Z1917 34),Z3086⟩,⟨(R u15 Z305 15),Z1226,(R u111 (R u107 Z2214 107) 111),Z3810⟩,⟨Z575,Z1401,Z2597,Z3981⟩,⟨(R u82 (R u65 Z864 65) 82),(R u94 Z1643 94),Z2782,Z4062⟩⟩,⟨⟨(R u65 Z115 65),(R u18 Z1077 18),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),(R (R (R (R Z3199 u30 30) u61 61) u64 64) u190 190)⟩,⟨(R (R Z378 u16 16) u136 136),Z1260,Z2281,Z3902⟩,⟨Z617,Z1430,Z2652,Z4005⟩,⟨(R u82 Z910 82),(R u98 Z1731 98),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4088⟩⟩,⟨⟨Z185,(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R Z2062 u103 103) u112 112),Z3359⟩,⟨(R u65 Z440 65),(R u18 Z1303 18),(R u48 Z2344 48),Z3922⟩,⟨(R (R Z666 u79 79) u109 109),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),Z2693,Z4021⟩,⟨Z960,(R Z1795 u103 103),(R (R (R Z2938 u59 59) u61 61) u185 185),(R Z4126 u109 109)⟩⟩,⟨⟨(R u65 Z233 65),Z1200,(R u98 Z2148 98),Z3637⟩,⟨Z512,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2511,Z3942⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u94 Z1539 94),(R (R Z2748 u119 119) u125 125),Z4043⟩,⟨(R u82 Z1000 82),(R u98 Z1840 98),Z2990,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1053,(R u98 Z1937 98),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨(R u15 Z314 15),Z1230,(R u48 Z2236 48),Z3847⟩,⟨Z597,Z1407,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3985⟩,⟨(R u18 Z887 18),(R u34 (R u1 Z1663 1) 34),Z2789,Z4066⟩⟩,⟨⟨(R u65 Z126 65),(R u94 (R u82 Z1107 82) 94),(R u48 (R u39 Z2016 39) 48),(R u94 Z3221 94)⟩,⟨Z400,Z1268,(R (R (R Z2297 u47 47) u61 61) u173 173),(R Z3908 u109 109)⟩,⟨(R u15 Z622 15),Z1437,Z2664,Z4009⟩,⟨Z917,(R u98 Z1737 98),Z2897,Z4092⟩⟩,⟨⟨(R Z191 u66 66),(R Z1176 u95 95),(R Z2088 u43 43),Z3489⟩,⟨(R u65 Z447 65),(R u82 Z1323 82),Z2375,Z3926⟩,⟨Z671,(R u94 Z1479 94),Z2699,Z4028⟩,⟨Z964,(R u34 Z1802 34),Z2958,(R Z4130 u109 109)⟩⟩,⟨⟨Z244,Z1211,(R u98 Z2157 98),Z3651⟩,⟨(R u15 Z524 15),Z1370,Z2537,Z3946⟩,⟨Z820,(R u94 Z1545 94),Z2753,Z4047⟩,⟨(R u82 Z1010 82),(R u39 Z1854 39),Z2995,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1064,(R u98 Z1949 98),Z3112⟩,⟨(R u39 Z319 39),Z1236,(R Z2247 u43 43),Z3866⟩,⟨Z605,Z1421,Z2630,Z3990⟩,⟨(R u18 Z898 18),(R u98 (R u65 Z1689 65) 98),Z2799,Z4073⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1115 82),(R u48 Z2025 48),Z3317⟩,⟨Z405,Z1277,Z2329,Z3913⟩,⟨(R u15 Z632 15),Z1441,Z2678,Z4013⟩,⟨Z935,(R u98 (R Z1745 u66 66) 98),(R (R Z2907 u119 119) u128 128),Z4096⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1181 u95 95) u119 119),(R Z2115 u109 109),Z3524⟩,⟨Z455,(R u94 (R u82 Z1331 82) 94),(R (R Z2379 u109 109) u112 112),Z3933⟩,⟨(R u94 Z711 94),(R u94 Z1529 94),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4032⟩,⟨Z970,(R u98 Z1826 98),(R (R Z2964 u123 123) u125 125),Z4142⟩⟩,⟨⟨Z283,Z1215,Z2166,Z3725⟩,⟨(R u107 Z542 107),(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3953⟩,⟨(R (R Z828 u79 79) u112 112),(R u94 Z1549 94),Z2761,Z4051⟩,⟨Z1023,(R u39 Z1868 39),Z3003,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1072,(R u39 Z1962 39),(R (R Z3120 u123 123) u128 128)⟩,⟨(R (R Z348 u79 79) u103 103),Z1251,(R u107 Z2258 107),Z3898⟩,⟨Z613,Z1426,(R Z2644 u123 123),Z4001⟩,⟨(R u82 Z903 82),(R u34 Z1721 34),Z2805,Z4077⟩⟩,⟨⟨Z172,Z1129,Z2056,Z3323⟩,⟨(R u1 Z421 1),Z1286,(R u48 Z2333 48),Z3917⟩,⟨Z638,Z1446,Z2682,Z4017⟩,⟨Z950,(R Z1770 u43 43),Z2912,Z4100⟩⟩,⟨⟨(R u65 Z226 65),Z1190,(R u34 Z2125 34),Z3613⟩,⟨Z501,Z1344,(R (R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64) u176 176),Z3937⟩,⟨(R u15 Z735 15),(R u94 Z1534 94),Z2732,Z4036⟩,⟨(R u18 Z985 18),(R u98 Z1836 98),Z2969,Z4146⟩⟩,⟨⟨(R Z294 u66 66),Z1222,(R u111 (R u107 Z2203 107) 111),Z3773⟩,⟨(R u107 Z554 107),Z1395,(R u98 (R u82 Z2583 82) 98),Z3957⟩,⟨(R u18 (R u1 Z838 1) 18),Z1606,Z2776,Z4058⟩,⟨Z1038,(R (R Z1904 u103 103) u109 109),Z3016,Z4162⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
