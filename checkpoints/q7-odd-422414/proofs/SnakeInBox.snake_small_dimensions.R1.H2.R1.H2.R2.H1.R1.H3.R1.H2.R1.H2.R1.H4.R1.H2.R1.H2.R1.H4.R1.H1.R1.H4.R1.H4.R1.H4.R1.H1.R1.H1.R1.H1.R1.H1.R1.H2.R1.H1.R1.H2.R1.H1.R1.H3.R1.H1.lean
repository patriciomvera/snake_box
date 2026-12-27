import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1360112928808026126) (lf 48934106488855) (lf 3473719)) (node (lf 7674638247921714299016) (lf 16443154581) (lf 778327) (lf 3449251)) (node (lf 50031738707987) (lf 4094124077) (lf 8389500973) (lf 50031738707987)) (node (lf 1035927981128999046) (lf 12175328519691929477130) (lf 1693419987324829752) (lf 1035927981128999046))) (node (node (lf 13355901063) (lf 401455) (lf 66526426882121) (lf 3293509)) (node (lf 12013756563) (lf 828762948696850582) (lf 1612345848116068390) (lf 102264782405656)) (node (lf 85837127663781805736280084) (lf 1135011022429913260) (lf 7315529777) (lf 85837127663781805736280084)) (node (lf 8560118009301034123400) (lf 15906513101) (lf 1711436585662906428) (lf 8560118009301034123400))) (node (node (lf 2885902347) (lf 32439284424723) (lf 51133398278171) (lf 3318163)) (node (lf 47832446984199) (lf 101717107974297) (lf 7047274537) (lf 138550679928886)) (node (lf 14899429518) (lf 14228750536) (lf 134706483585203) (lf 14899429518)) (node (lf 129205167038635) (lf 14027423944) (lf 3260675) (lf 129205167038635))) (node (node (lf 3154255887) (lf 1089973376486105234) (lf 999919527894007962) (lf 3342701)) (node (lf 1253401) (lf 32439015923739) (lf 131407546245347) (lf 2064508)) (node (lf 30239724199943) (lf 99135754527527676485877768) (lf 136905641320661) (lf 30239724199943)) (node (lf 12684992683) (lf 7852433491) (lf 3309861) (lf 12684992683)))) (node (node (node (lf 9799024774) (lf 131403384971407) (lf 12617996333166656798742) (lf 3391803)) (node (lf 1204243) (lf 31339772796951) (lf 1859683) (lf 3416479)) (node (lf 12550643867) (lf 68723570860061) (lf 130307900154029) (lf 12550643867)) (node (lf 7046832169) (lf 119860459298954) (lf 136904835801273) (lf 7046832169))) (node (node (lf 84122371432583) (lf 401449) (lf 136903762043093) (lf 3359055)) (node (lf 29139004497941) (lf 3825655861) (lf 128108608643239) (lf 138548666662936)) (node (lf 990878240020267148) (lf 4094042145) (lf 202317387923504) (lf 990878240020267148)) (node (lf 58827831877675) (lf 15906480269) (lf 139104664395965) (lf 58827831877675))) (node (node (lf 13624270987) (lf 11289920813158069854226) (lf 12765570287955624935450) (lf 3342691)) (node (lf 12282175639) (lf 136901614297241) (lf 136904835915977) (lf 128655343566906)) (node (lf 2214830097) (lf 6912925767) (lf 134156727763122) (lf 2214830097)) (node (lf 129204361715851) (lf 63228026216531) (lf 3449251) (lf 129204361715851))) (node (node (lf 96216999387275) (lf 4094107701) (lf 139103053766869) (lf 3482023)) (node (lf 31337759285257) (lf 1414162721943142426) (lf 130307900137643) (lf 138553901154406)) (node (lf 10847144912192706764806) (lf 13490512009) (lf 139104933028053) (lf 10847144912192706764806)) (node (lf 11879686285) (lf 14564368595) (lf 3162411) (lf 11879686285)))) (node (node (node (lf 79187223900077411688054791) (lf 1071953480082833550) (lf 119311441649815) (lf 3350935)) (node (lf 5570256915) (lf 1396146674501828630) (lf 194621209395299) (lf 3441023)) (node (lf 12550627475) (lf 103916399665309) (lf 130307833036972) (lf 12550627475)) (node (lf 11342766217) (lf 6241755211) (lf 1121530463204868280) (lf 11342766217))) (node (node (lf 92919001391241) (lf 97318457409704) (lf 136903762043033) (lf 3424599)) (node (lf 117110136316053) (lf 8120639543) (lf 1071984270166999238) (lf 138548935098396)) (node (lf 990895282651824268) (lf 175925887369248) (lf 64329148424243) (lf 990895282651824268)) (node (lf 58827831861259) (lf 1504253957957566478) (lf 139104597278908) (lf 58827831861259))) (node (node (lf 7453250302387237781643) (lf 102816485367955) (lf 121510733439131) (lf 3457383)) (node (lf 12282159251) (lf 1116994424628740264) (lf 136355079848104) (lf 128657222615126)) (node (lf 160532187676712) (lf 118210990497927) (lf 66528306159701) (lf 160532187676712)) (node (lf 1053944578930204810) (lf 133605361361107) (lf 3383707) (lf 1053944578930204810))) (node (node (lf 11745222795) (lf 12685058227) (lf 139103053652125) (lf 3424627)) (node (lf 119309428007061) (lf 102816351084699) (lf 1071986469458690218) (lf 119309428007061)) (node (lf 100616656707719) (lf 15638143177) (lf 1117027414004367540) (lf 100616656707719)) (node (lf 15906218125) (lf 16443449557) (lf 3440943) (lf 15906218125)))) (node (node (node (lf 10134610055) (lf 3288719405) (lf 999917328870719638) (lf 3473729)) (node (lf 14161191059) (lf 101717107957911) (lf 16242262243) (lf 100065222246416)) (node (lf 14698373275) (lf 139100906021021) (lf 16040911023) (lf 14698373275)) (node (lf 15637815465) (lf 14832738507) (lf 68727329366109) (lf 15637815465))) (node (node (lf 900812294652502150) (lf 1466419) (lf 977398781112287384) (lf 3178841)) (node (lf 47830433718291) (lf 8120639541) (lf 1071983720075411622) (lf 1490998)) (node (lf 14966513807) (lf 178126521466952) (lf 1666395641519685682) (lf 14966513807)) (node (lf 102816082665643) (lf 663629) (lf 1958111) (lf 102816082665643))) (node (node (lf 95118293082253) (lf 133602945163411) (lf 999920078253867210) (lf 3391851)) (node (lf 14429642887) (lf 1531963) (lf 1630362445917470794) (lf 1884262)) (node (lf 12081004712) (lf 126457260597382) (lf 13724918087124272185396) (lf 12081004712)) (node (lf 7315234859) (lf 1089990970954121427) (lf 3244321) (lf 7315234859))) (node (node (lf 44533509398543) (lf 12416622741) (lf 1135028616763637916) (lf 3342709)) (node (lf 972878684850667656) (lf 846779546229620890) (lf 1941613) (lf 972878684850667656)) (node (lf 127005338427527) (lf 6107537483) (lf 66528306077753) (lf 127005338427527)) (node (lf 26941189316623) (lf 16443416725) (lf 3277107) (lf 26941189316623))))) (node (node (node (node (lf 1138823) (lf 97318524510375) (lf 47834326425623) (lf 3506487)) (node (lf 936845489248256140) (lf 9002857885867424759956) (lf 14967070935) (lf 3187075)) (node (lf 50031738707979) (lf 4094124061) (lf 13429788191944845393964) (lf 50031738707979)) (node (lf 1384489) (lf 129207314784459) (lf 136905641238745) (lf 1384489))) (node (node (lf 13356032135) (lf 3288719377) (lf 48934106505241) (lf 3342661)) (node (lf 14161240211) (lf 101167352037526) (lf 1612345298024710182) (lf 119856968712216)) (node (lf 121506572230797) (lf 1135011022027194524) (lf 7047094321) (lf 121506572230797)) (node (lf 1400875) (lf 14027432077) (lf 1711436585126035516) (lf 1400875))) (node (node (lf 11476770955) (lf 63225878470707) (lf 50033349713947) (lf 3514795)) (node (lf 10268893331) (lf 136901614297269) (lf 8121032777) (lf 119859250413626)) (node (lf 14899396750) (lf 1630279) (lf 133605898215603) (lf 14899396750)) (node (lf 129204227498123) (lf 1728595) (lf 3293443) (lf 129204227498123))) (node (node (lf 3154239499) (lf 1482805) (lf 1810525) (lf 3285391)) (node (lf 31338296188951) (lf 1414163272303001642) (lf 131407546245323) (lf 128658296356966)) (node (lf 56628540203047) (lf 14027399367) (lf 136905641320629) (lf 56628540203047)) (node (lf 11611234445) (lf 6241853525) (lf 3326245) (lf 11611234445)))) (node (node (node (lf 1543626759) (lf 792729753094504590) (lf 12617996332616565440534) (lf 3473723)) (node (lf 3422740499) (lf 31339772698647) (lf 63229100089443) (lf 3359103)) (node (lf 14698127515) (lf 8389107765) (lf 139104127393965) (lf 14698127515)) (node (lf 7046897705) (lf 128656552321162) (lf 136905574121688) (lf 7046897705))) (node (node (lf 110510650499207) (lf 401425) (lf 119311441764505) (lf 3457359)) (node (lf 46731190542357) (lf 66524279136309) (lf 131407143526599) (lf 102265050841116)) (node (lf 990895282651873428) (lf 3825606689) (lf 202317119488048) (lf 990895282651873428)) (node (lf 32438747488267) (lf 5436399631) (lf 139104127525053) (lf 32438747488267))) (node (node (lf 11476885643) (lf 102816619602099) (lf 12765570287405265141786) (lf 3359079)) (node (lf 14429659287) (lf 136901614280857) (lf 136904835915945) (lf 138550948364346)) (node (lf 2214797329) (lf 5839052807) (lf 133605831098546) (lf 2214797329)) (node (lf 129205167022219) (lf 50033618214931) (lf 3482023) (lf 129205167022219))) (node (node (lf 9731956871) (lf 7852204085) (lf 139103053766861) (lf 3539313)) (node (lf 48932092911641) (lf 103916399648939) (lf 131407411962059) (lf 136355146301546)) (node (lf 100617059377319) (lf 14564335817) (lf 139104933028021) (lf 100617059377319)) (node (lf 15906250925) (lf 14832804051) (lf 3244331) (lf 15906250925)))) (node (node (node (lf 9597689991) (lf 1071952929991475342) (lf 999917878962176198) (lf 3375425)) (node (lf 10134659219) (lf 1396146674501730326) (lf 133606435250403) (lf 3473791)) (node (lf 14698111123) (lf 139100906021045) (lf 138554371571884) (lf 14698111123)) (node (lf 15637749927) (lf 6241787981) (lf 136904768684216) (lf 15637749927))) (node (node (lf 110511187435657) (lf 97318457409680) (lf 136903762026649) (lf 3473751)) (node (lf 954862087250813074) (lf 66524279136297) (lf 1071984270166999206) (lf 1425454)) (node (lf 10403111055) (lf 175925618933792) (lf 63228563054643) (lf 10403111055)) (node (lf 10994520702001000833034) (lf 1504253957957533710) (lf 139104060407996) (lf 10994520702001000833034))) (node (node (lf 86321394720907) (lf 133603213615283) (lf 122610245066955) (lf 3539303)) (node (lf 14429642899) (lf 1116994424628740248) (lf 1925227) (lf 1785946)) (node (lf 1417385) (lf 127008023044231) (lf 68727329415253) (lf 1417385)) (node (lf 1417261) (lf 133605361377491) (lf 3424519) (lf 1417261))) (node (node (lf 11745222791) (lf 12148170901) (lf 1135028616763703500) (lf 3506547)) (node (lf 828746454143238280) (lf 103366643826858) (lf 1071986469458493610) (lf 828746454143238280)) (node (lf 127005875314855) (lf 14564270217) (lf 1135041812513849524) (lf 127005875314855)) (node (lf 8707709976289488486540) (lf 14564368533) (lf 3457327) (lf 8707709976289488486540)))) (node (node (node (lf 11208351879) (lf 3288719401) (lf 1777753) (lf 3522881)) (node (lf 10403111059) (lf 100617327796375) (lf 1892455) (lf 1179664)) (node (lf 120409073868939) (lf 139100905971869) (lf 131407344877742) (lf 120409073868939)) (node (lf 12416524425) (lf 15906480331) (lf 68727329366077) (lf 12416524425))) (node (node (lf 1812062219) (lf 32439284441139) (lf 1117012018962530456) (lf 3359067)) (node (lf 47830433718279) (lf 3825541145) (lf 1908841) (lf 126456051843126)) (node (lf 10335993998) (lf 1679561) (lf 1666395090623021106) (lf 10335993998)) (node (lf 96218878664843) (lf 663625) (lf 1949918) (lf 96218878664843))) (node (node (lf 112710479126669) (lf 133603213598867) (lf 999920078253867162) (lf 3457387)) (node (lf 14429905047) (lf 33539064487979) (lf 1630362445917470762) (lf 1917034)) (node (lf 1368103) (lf 5973352521) (lf 13724936101522781667380) (lf 1368103)) (node (lf 4094042157) (lf 981902380739747986) (lf 3293473) (lf 4094042157))) (node (node (lf 97316510998665) (lf 16443187381) (lf 1826911) (lf 3252619)) (node (lf 972878684850651272) (lf 102816283967642) (lf 8389501035) (lf 972878684850651272)) (node (lf 127005875298439) (lf 7181393995) (lf 1693419988130267224) (lf 127005875298439)) (node (lf 1360113478899417126) (lf 1761367) (lf 3309875) (lf 1360113478899417126))))) (node (node (node (node (lf 1204359) (lf 97318524510351) (lf 12617996333166656897094) (lf 3522871)) (node (lf 936845489248256136) (lf 1499191) (lf 1827035) (lf 3375485)) (node (lf 10537361555) (lf 8389107771) (lf 139104127639757) (lf 10537361555)) (node (lf 3825541159) (lf 129207314768011) (lf 136905641238713) (lf 3825541159))) (node (node (lf 7305658333200028598407) (lf 401453) (lf 66526426882073) (lf 3375433)) (node (lf 14161436819) (lf 100617260679318) (lf 131407277777123) (lf 1245208)) (node (lf 103914386137229) (lf 4094107697) (lf 202317388120144) (lf 103914386137229)) (node (lf 32438747504683) (lf 15906611405) (lf 139104664527069) (lf 32438747504683))) (node (node (lf 10403045515) (lf 63225610002451) (lf 12765570287955625001034) (lf 3162467)) (node (lf 100615582834835) (lf 101717107875993) (lf 8121032745) (lf 1523770)) (node (lf 122056126677134) (lf 5839069255) (lf 134156727894226) (lf 122056126677134)) (node (lf 102816082649227) (lf 50033618231379) (lf 3326211) (lf 102816082649227))) (node (node (lf 3154239495) (lf 4094074931) (lf 68725718605901) (lf 3375473)) (node (lf 48930482233367) (lf 1414163272303001626) (lf 131407546245291) (lf 133056342933606)) (node (lf 56628540137479) (lf 14564270279) (lf 139104664576213) (lf 56628540137479)) (node (lf 15906218155) (lf 7852466261) (lf 3162407) (lf 15906218155)))) (node (node (node (lf 2617368583) (lf 1071953480082866342) (lf 122610110882003) (lf 3506491)) (node (lf 5570224147) (lf 30239992635415) (lf 194620672491619) (lf 3383707)) (node (lf 102814874558611) (lf 8389107757) (lf 138554371817676) (lf 102814874558611)) (node (lf 11879653543) (lf 1679437) (lf 136905574121656) (lf 11879653543))) (node (node (lf 92919001325703) (lf 97318524526737) (lf 136903762043081) (lf 3490127)) (node (lf 86321931657363) (lf 3825655849) (lf 131407143526567) (lf 1277980)) (node (lf 990895282651873420) (lf 175925887434800) (lf 1990771) (lf 990895282651873420)) (node (lf 58827831894059) (lf 5033746447) (lf 139104597410012) (lf 58827831894059))) (node (node (lf 13624369291) (lf 100617462112403) (lf 122610379350227) (lf 3408231)) (node (lf 100615582834823) (lf 136901614182553) (lf 136904835670185) (lf 119861129461846)) (node (lf 1297054836503805968) (lf 56630687883271) (lf 2007157) (lf 1297054836503805968)) (node (lf 837765199746654346) (lf 63227757748243) (lf 3514795) (lf 837765199746654346))) (node (node (lf 96216999387271) (lf 7852236853) (lf 139103053766813) (lf 3359091)) (node (lf 84122774184073) (lf 103916399648923) (lf 131407411962027) (lf 138554169589866)) (node (lf 96218610196615) (lf 15638077641) (lf 136905641074869) (lf 96218610196615)) (node (lf 12684992653) (lf 16443416787) (lf 3309867) (lf 12684992653)))) (node (node (node (lf 11208302727) (lf 1450033) (lf 999917878962176150) (lf 3408193)) (node (lf 10403094675) (lf 1396146124410372118) (lf 15705358563) (lf 3506559)) (node (lf 12550627467) (lf 103916399599773) (lf 16040943847) (lf 12550627467)) (node (lf 12416589993) (lf 7315529805) (lf 1121530463204868280) (lf 12416589993))) (node (node (lf 110512261177481) (lf 97318457376912) (lf 136903761928345) (lf 3490135)) (node (lf 954862087519248530) (lf 66524279136281) (lf 1044962122311188646) (lf 102266795671606)) (node (lf 14966546583) (lf 1441184869865881632) (lf 1666395641519816786) (lf 14966546583)) (node (lf 10994736874783114616842) (lf 1504253957554880526) (lf 1139544861982818492) (lf 10994736874783114616842))) (node (node (lf 95117487743115) (lf 102816619585683) (lf 122610245066907) (lf 3342697)) (node (lf 118209782145171) (lf 1116994424628641944) (lf 59930565173291) (lf 126458467762266)) (node (lf 1482921) (lf 126458200129735) (lf 68727597867093) (lf 1482921)) (node (lf 3288703019) (lf 120410953375891) (lf 3375389) (lf 3288703019))) (node (node (lf 783705509597364358) (lf 16443154611) (lf 995415378645057692) (lf 3539315)) (node (lf 972861642219094152) (lf 103366643826842) (lf 1062978719843958954) (lf 972861642219094152)) (node (lf 100617059360903) (lf 15638012041) (lf 1135043461982617780) (lf 100617059360903)) (node (lf 1433647) (lf 16443482325) (lf 3506479) (lf 1433647)))) (node (node (node (lf 13355835527) (lf 3288719401) (lf 66526426882133) (lf 3547567)) (node (lf 12013723795) (lf 101167352135846) (lf 1612345848116297798) (lf 126453501706256)) (node (lf 8043618171440365453450) (lf 139100905906333) (lf 7315726417) (lf 8043618171440365453450)) (node (lf 15637881001) (lf 13758980237) (lf 1711436585663037532) (lf 15637881001))) (node (node (lf 2885804043) (lf 63225610018867) (lf 1117012018962432152) (lf 3391835)) (node (lf 47832447000599) (lf 8120639529) (lf 8121032807) (lf 128655075131446)) (node (lf 122056126677134) (lf 1745097) (lf 134706483716307) (lf 122056126677134)) (node (lf 129204361732267) (lf 663569) (lf 3162371) (lf 129204361732267))) (node (node (lf 918828892453707914) (lf 837769598330101906) (lf 999920078253801626) (lf 3539307)) (node (lf 118209782145159) (lf 33539064487963) (lf 1630362445917274154) (lf 1982578)) (node (lf 30239724216359) (lf 7047094345) (lf 13724936103172250435636) (lf 30239724216359)) (node (lf 7315365933) (lf 1089988771796639890) (lf 3178789) (lf 7315365933))) (node (node (lf 792713258540826760) (lf 12685058197) (lf 6376087639) (lf 3375481)) (node (lf 1269787) (lf 1548349) (lf 7315742765) (lf 1269787)) (node (lf 819750800968704134) (lf 6107521035) (lf 1693419988130267192) (lf 819750800968704134)) (node (lf 1360113478899417102) (lf 48934106587207) (lf 3359031) (lf 1360113478899417102))))) (node (node (node (node (lf 1204363) (lf 96218744414351) (lf 12617996333166656897046) (lf 3359035)) (node (lf 936845489248239752) (lf 31339772796967) (lf 1827031) (lf 3391869)) (node (lf 10537361547) (lf 68723570860085) (lf 139104127639725) (lf 10537361547)) (node (lf 3825606697) (lf 128657491853515) (lf 136905641107641) (lf 3825606697))) (node (node (lf 1122313) (lf 3288670225) (lf 12691900403601361141784) (lf 3293515)) (node (lf 7748434236364146507923) (lf 1515577) (lf 128108608643271) (lf 136349643374616)) (node (lf 846763051944411276) (lf 4094107681) (lf 202317388120112) (lf 846763051944411276)) (node (lf 58827026571307) (lf 14832738445) (lf 139104664527037) (lf 58827026571307))) (node (node (lf 11476787339) (lf 11289668611578937106450) (lf 12765570287955625000986) (lf 3309923)) (node (lf 10268893319) (lf 136901614297257) (lf 13282196222757367775272) (lf 126456320278586)) (node (lf 2214830105) (lf 6912811079) (lf 134156727894194) (lf 2214830105)) (node (lf 129205167055019) (lf 63227757764691) (lf 3350935) (lf 129205167055019))) (node (node (lf 9731956875) (lf 7852171315) (lf 68725718605853) (lf 3457393)) (node (lf 48932092846103) (lf 1414163272302936090) (lf 130307900334251) (lf 136354877866086)) (node (lf 10847144907794660253702) (lf 15638012103) (lf 139104664576181) (lf 10847144907794660253702)) (node (lf 12685025453) (lf 7852499029) (lf 3309863) (lf 12685025453)))) (node (node (node (lf 2617434119) (lf 1071953480082866318) (lf 119311441748119) (lf 3522875)) (node (lf 3422773267) (lf 1396146674501828646) (lf 194621209362531) (lf 3408255)) (node (lf 102814874558603) (lf 8389107741) (lf 138554371817644) (lf 102814874558603)) (node (lf 12416524455) (lf 5436448843) (lf 136905573990584) (lf 12416524455))) (node (node (lf 110511187370119) (lf 97318524493969) (lf 119311441666201) (lf 3359063)) (node (lf 99516339658901) (lf 3825655833) (lf 131407143297191) (lf 128653330300956)) (node (lf 8117414155484147122316) (lf 175925887434784) (lf 64329148555315) (lf 8117414155484147122316)) (node (lf 58827026554891) (lf 1504253957957566534) (lf 139104597409980) (lf 58827026554891))) (node (node (lf 13624500363) (lf 133602945179827) (lf 121510733439179) (lf 3424615)) (node (lf 118207768879239) (lf 833265998702641304) (lf 128108541313192) (lf 1753174)) (node (lf 434217) (lf 127008023060679) (lf 68727597867123) (lf 434217)) (node (lf 1053937981860438154) (lf 133605092925651) (lf 3547567) (lf 1053937981860438154))) (node (node (lf 11745239183) (lf 12416622771) (lf 139103053717661) (lf 3391859)) (node (lf 101715094462613) (lf 103916399583387) (lf 1071986469458690250) (lf 101715094462613)) (node (lf 127005338443943) (lf 14027399305) (lf 1135043461982863540) (lf 127005338443943)) (node (lf 15906349229) (lf 14832836821) (lf 3359023) (lf 15906349229)))) (node (node (node (lf 13355786375) (lf 3288719405) (lf 999917878962077846) (lf 3440961)) (node (lf 12013707411) (lf 101717107957927) (lf 16242229475) (lf 3539327)) (node (lf 14698111115) (lf 139100906021037) (lf 16040943791) (lf 14698111115)) (node (lf 11879653513) (lf 14027432139) (lf 2072701) (lf 11879653513))) (node (node (lf 900812294115631238) (lf 97318323159184) (lf 1117012018962530504) (lf 3539287)) (node (lf 1237015) (lf 3825639449) (lf 1071984270166769830) (lf 119858981978166)) (node (lf 14966546575) (lf 630857) (lf 1666395641519816754) (lf 14966546575)) (node (lf 10994736881380184383498) (lf 1712209) (lf 3129438) (lf 10994736881380184383498))) (node (node (lf 95118293049483) (lf 133603213631667) (lf 120410684874907) (lf 3359083)) (node (lf 12282159239) (lf 1116994424494424216) (lf 59930564976683) (lf 136354072559706)) (node (lf 1482925) (lf 117661167575174) (lf 68727597867061) (lf 1482925)) (node (lf 4094009387) (lf 133605092909203) (lf 3178785) (lf 4094009387))) (node (node (lf 44532435656719) (lf 12685090997) (lf 1135028616763703452) (lf 3309941)) (node (lf 972878684850667668) (lf 103366643761306) (lf 1071985919098699946) (lf 972878684850667668)) (node (lf 127005875364007) (lf 1663051) (lf 2039929) (lf 127005875364007)) (node (lf 26941189349415) (lf 14832803989) (lf 3522863) (lf 26941189349415)))) (node (node (node (lf 11208417415) (lf 3288719377) (lf 48934106603545) (lf 3178821)) (node (lf 14161207443) (lf 101167352135830) (lf 1612345848116297766) (lf 100065759117336)) (node (lf 1286173) (lf 851282596235411612) (lf 7315726385) (lf 1286173)) (node (lf 15637749897) (lf 14832771277) (lf 1711436585663037500) (lf 15637749897))) (node (node (lf 5033287691) (lf 63225878454323) (lf 1117012018828214424) (lf 3490139)) (node (lf 47832446984211) (lf 8120639513) (lf 7047274569) (lf 136351656640566)) (node (lf 14899429526) (lf 1745101) (lf 134706483716275) (lf 14899429526)) (node (lf 102815948431499) (lf 5436448785) (lf 3187075) (lf 102815948431499))) (node (node (lf 1171471) (lf 1089971177462849682) (lf 990912328639266970) (lf 3244397)) (node (lf 7896026202252887867526) (lf 33539064422427) (lf 1630361895557480490) (lf 2031736)) (node (lf 56628540153895) (lf 7047159881) (lf 139104933028083) (lf 56628540153895)) (node (lf 11879686315) (lf 1089990970819895442) (lf 3227941) (lf 11879686315))) (node (node (lf 936828446616682632) (lf 16443220149) (lf 778331) (lf 3424633)) (node (lf 50031738724379) (lf 4094124085) (lf 8389501005) (lf 50031738724379)) (node (lf 1035923583082487942) (lf 7181262859) (lf 1693419988130136120) (lf 1035923583082487942)) (node (lf 1360113478899384334) (lf 48934106587159) (lf 3424567) (lf 1360113478899384334))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bbe34d82230d65 0x192a378c36b0681 0x1a042f8464b8d1a 0x1b6425e86de8be3) (w 0x1bd634686128de7 0x19fa30dc5cf0c35 0x1bde30b867f8d02 0xd0237cc4930961)) (q (w 0x1a342f746fb885e 0x15ee25e857a8dfb 0x17462e8868b0b6d 0x1a2a37fc68d0cf9) (w 0x1a3430347018d1a 0x1c0e2e586508c0f 0x63c14f47058946 0x1c0433e4707854a))) (q (q (w 0x17ba384c5b70e03 0x1bfc2fe45ef8dea 0x1c2e0c984d08dff 0x1a2c386c68d0cc9) (w 0x1c462db852b0e1f 0x140c2ef867b0cbd 0x1c4e0e382128cbf 0xa8a38ac16303f5)) (q (w 0xcca38bc0cd02ea 0x1a542db47198442 0x16dc2e786968e37 0x128c0ad82a48e3b) (w 0x33e06784168e3f 0x22390c1ad03f9 0x36c0a2472384b6 0x1c9e158828e8e4b)))) (q (q (q (w 0x15d2394c3050659 0x1314293472b84f6 0x5401c421d843a 0x1cbe137825c8e5b) (w 0x1cc60f081e50b5d 0x4fa399c55f0a91 0x1cde24387358196 0x18b239cc6690c55)) (q (w 0x17d62fa862d8c86 0x18522e4c5c90bfd 0x18ea39dc6870d12 0x1734306463b8d1a) (w 0x183634486088b9b 0x1a122e6c5cd0c7d 0x171c311473d8c76 0x16da39fc5e30672))) (q (q (w 0x1c7430246918d22 0x10ae21586fa8e3b 0x17ca37dc1770419 0x18640ff87418b96) (w 0x1d1624086ce8e87 0x44c3a3c1170011 0x17f634685fc8e93 0x8e4172474b8c26)) (q (w 0x18c634086308e9b 0x18be33e868d0c5d 0x16dc2f986690d25 0x17da3a7c1ff0be7) (w 0x1d460ff85f78b9e 0xd023a9c1770549 0x1a24343475588d6 0x1d660c981588eaf))))) (q (q (q (q (w 0x1ae43adc2b10dbd 0x5442e385e28ebb 0x178e03881408b8f 0x4443afc0c3027d) (w 0x1d8e2af858e8ec3 0x163c2c985630eb1 0xbd402582f28eb3 0x1d9e02382fa8ecb)) (q (w 0x223b4c1190289 0x1db6359876b838a 0x4543b7c1110011 0x1dce0e3820c8ee3) (w 0x13ca3bac0710289 0x197c0a84777838e 0x1de62af85468cbf 0xcc23bdc49309e1))) (q (q (w 0x44c09f47438e86 0x1dfe34686288efb 0x162a31ec6890c79 0x1c0c31947818abe) (w 0x17c62f885fe8f07 0x17fe0bb8519096d 0x1b523c2c1770425 0x1ac2372c6e50792)) (q (w 0x1a2a358c3050606 0x1a2e2db83310dea 0xc3c37646f5861e 0x12f425046af8d5e) (w 0x1e2624586da8f0f 0x83a3c5c2730169 0x190c34a478d838a 0x1e3e12a829e8d2b)))) (q (q (q (w 0x172c3334791818a 0x1b8423386d28f27 0x7bc27947958d5a 0xe84289479783c2) (w 0x195e34686568f33 0xb4e16a815505a5 0x19c216ac21f0665 0x11fc36946718d02)) (q (w 0x19b6346866c8f37 0x1a360a9815705a1 0x1e7635b81630da9 0xbca3cfc6570d09) (w 0xbd23d0c1a30472 0x16f23d1c26f04ee 0x42ee87a58d06 0x69c0d787a782a2))) (q (q (w 0x6be344866e834f 0x19323d4c1ad0401 0x14ec251866f0d12 0x19be1f980b48c9b) (w 0xcc23d5c373006d 0x22f7c1fd0bde 0x167a2dec5bf0b7a 0x1bfc2c045bf8a9a)) (q (w 0x77c0e846ff8526 0xabc15886a68f5b 0x173e2e7860e8d4f 0x1802307c1630945) (w 0xbec36246018b96 0x13da3d7c2390486 0x13da3d8c04b009a 0xcca3d9c0470092)))))) (q (q (q (q (q (w 0x12f42c047b58562 0x18a638686288f6f 0x172e33385cb0c31 0x199e2a682fd0b61) (w 0x4fa234c4690ea9 0x1d2c148470d813e 0x1ee622882f68eab 0x1eee231854d0b61)) (q (w 0x16b232dc6690cb5 0x83a3dec5b304fe 0x83a3dfc1e103ce 0x180432847c1831a) (w 0x194612182e48c03 0x19623e1c1ad09b9 0x173c17146598d12 0x1f1e0b1828e8f8b))) (q (q (w 0xa4a3e4c3f50b65 0x13ec2d147cb82b6 0x1f3e1e984608f9b 0x193a3e8c4fb0a51) (w 0xfbc1a0464f8d02 0x1f561cc845a8fa7 0x8da3ebc1130289 0x8e415247d982ae)) (q (w 0x1f760a982d68fb7 0x8ca3efc4250afd 0xbea119c23502a6 0x180414942358472) (w 0x9bc16746018942 0x163c0ce84ce8fc3 0x6642c947e38b16 0x1f9e0e482128fcb)))) (q (q (q (w 0x7f226ec65b09b9 0x5fa305c60b0e82 0xa943f4c29f031e 0x34409f80a10fd7) (w 0x43d2861e8fdb 0x145c24a461f8672 0x9043d347a58a32 0x9fc2ba47ef8476)) (q (w 0x19c0a047f18b52 0x1fd624485468fe7 0xbea3fbc2570549 0x1cfc0a847f984ae) (w 0x1fee1f885ac8e7f 0xd023fec55f0b59 0xd941ab4035806a 0x11dc19f84788fff))) (q (q (w 0x33e21580ce88ef 0x162a23cc3f50a89 0x163a400c4cd085a 0xcca401c58b033a) (w 0x1dea3a5c2910e96 0x1f54230477b8a2a 0x201612b854a8fab 0x15fa126c24d053d)) (q (w 0x1a3a2bfc5b70e02 0x16dc22287018c7a 0xde41be861e900f 0xdb41b184b69013) (w 0x203608c82f49017 0x1362407c2e10a75 0xda401c481189f6 0xf1430f4369802e))))) (q (q (q (q (w 0x6ec0ac43cb8796 0x204e0bc816f0012 0x205613a827f05e5 0x151a3e0c7c10425) (w 0x8e42a4481784ae 0x206e38e82909033 0x19c09d481d8472 0x1a4e34985b6903f)) (q (w 0x18ae1da862b0cd2 0x1fe2334c54d1031 0x1a3c2db48198396 0x1a1c344c6890d1f) (w 0x16dc34a86348d0f 0x2086343859c8d2b 0x5c4411c2c50545 0x188e3118338904b))) (q (q (w 0x1c8a31ac6430c69 0x173c34b48278396 0x104a414c5b705d2 0x1874302482b86b2) (w 0x2f415a881a8c0b 0x104c01084148c3b 0x20be18482e4905b 0x20aa418c6050529)) (q (w 0xb1c2c9482b905a 0x15ee384857a905b 0xa7414f801f02fd 0x20d61a484049067) (w 0x1272387c70f0b6d 0x6541514837897a 0x20ee04f829e9073 0x20f625c80210549)))) (q (q (q (w 0x12cc41fc18f0b25 0x5cc25948418996 0x158c12785469087 0x211e28a85ba908b) (w 0x2126259802306ad 0x1c2c25c484b8962 0x1a24304470b8962 0x133a344c2e70c13)) (q (w 0x213e2c9884d8326 0x21463f1854d0b41 0x214e2b1824f0a91 0x151219cc6210671) (w 0x1c242c046218912 0x18fe321863e8e13 0xe2208dc11b08c1 0x190e27884ef009e))) (q (q (w 0x111a304c60905c9 0x3fc380c5b70e02 0x215e1a483ae90ab 0xa7242cc2af0665) (w 0x1cb242dc29f003e 0x25c3c5472d8322 0x1f3e24187ce8f17 0x1f9a3f8c3f50fe1)) (q (w 0x33441247e780e2 0x170e2e18000904b 0x22e2c5c50001 0x174c00840018b82) (w 0x17062ee81508023 0x5422e9c5df02a1 0x18941b041518bc2 0x16de34b85b686c3))))))) (q (q (q (q (q (q (w 0x1912008c6810021 0x1a0c2f245dd8d06 0x178634185e88bbf 0x22e9c67b0ba5) (w 0x19042ed40018cc6 0x179632086268bb7 0xce22e1c6410b85 0x18442e243398c82)) (q (w 0x17a628b87e68b8b 0x1846210841d0671 0x20ba312c37b10ad 0x2942a3462781fe) (w 0x1eda320c54507b6 0x112a322c5d10cfa 0xc0c197466386f6 0x1a0631e868e8cf7))) (q (q (w 0x37a341c37b100d 0x27c3f546978032 0x7840e747b7800a 0x28c3f3c2fb05ea) (w 0x17443094807800e 0x215e3878528905f 0x217619885cb0a51 0x152a23cc3eb08f1)) (q (w 0x14421f6c54707da 0xbd242fc5b103de 0xc342e348618212 0x168c39e844890c7) (w 0x2196184846701fe 0x219e06b80d10011 0x1882387c70f0a49 0x27c1ed46218786)))) (q (q (q (w 0x21ae0bd82a290d3 0xcca436c047039d 0x1bdc2c0486f905e 0xf0c2a446f78666) (w 0x14a2439c23910e3 0x1408e4875877a 0x21e60d4873e90ef 0xa7a3fac2390fe9)) (q (w 0xa7243dc25901a2 0x215a43ec58d0952 0xf5c20c485789f6 0x22061a9841890ff) (w 0x111a441c0d30011 0xc2407f85a10e7a 0x189c29884468e7b 0x6c00445318b42))) (q (q (w 0x12242a685348c4f 0x221e0358142910b 0x1cfa39ec4670e79 0x16b239fc50109fe) (w 0x22262b4885f90be 0x1684153854d0b1d 0x119c07f85309117 0xccc2e5852a8a63)) (q (w 0x1ede05287b6911b 0xed2447c01d0831 0x16ea448c14100be 0x11c41a04893890e) (w 0x5cc411489588de 0x1fee1f787fa9047 0x1be244bc0cb082d 0x2c1da46f98a2a))))) (q (q (q (q (w 0x13ba44cc34b0812 0x227628a889b8926 0xf3e2b283cf0a89 0xeba44fc5670a8d) (w 0x16ea1c8c3930722 0xfc1c048a18906 0x1fa01fc3b3075e 0x3744404381873a)) (q (w 0x228e1a184169103 0x104a32ac5c70ca9 0xd9c259434f869e 0xc5c0e748a58972) (w 0x16a417a48a785f6 0xe6432145a98a92 0x105a44dc4931136 0x9c412f48a986a6))) (q (q (w 0x22b617d88ab85ee 0x72c457c10f05ed 0x22ce30983329163 0x1ca245ac0a1053d) (w 0x1a2a45bc229057a 0x29440348b9860a 0xaf4114832c900f 0x16842ab85550e7e)) (q (w 0x70428948bb8b46 0xbda45ec4f709de 0x13fc29248bf8382 0xd2c40444ff8772) (w 0x23061c5845c8a4b 0x2d2461c2570539 0x231607c80fb0126 0x231e2bf8667065d)))) (q (q (q (w 0x6d62e985eb0369 0x17ae242810b027d 0x12cc258802302f9 0xa8c13782609193) (w 0x35c0bd88cb854a 0x233e20d858e919b 0x10a621684290681 0x212a454c0dd1151)) (q (w 0xd02468c4b106ca 0x1bc2469c4350866 0x562378c3ef073e 0xc1419748d584ee) (w 0x2366182833091af 0x236e2b582c30b19 0x237628383170b65 0x237e2b583130b61))) (q (q (w 0xbcc17b80a104bd 0x238e28a849691c3 0x239634886710a69 0x354473c2550549) (w 0x23ae161858e91d3 0x23b6188824b05e9 0x20b2477c487108d 0xc407c48f18996)) (q (w 0x23d625482a291e7 0x1ffa47bc3010b81 0x3f409d48f98042 0x20d61e4883491f7) (w 0x158c47546958d2a 0x95c0e082f291d7 0x210642088c891fb 0x16c2464c4690ff9)))))) (q (q (q (q (q (w 0xe6c22c48ff83de 0x11ac3fe4459874a 0x21ae066886a9203 0xf4c24184590851) (w 0x241612b82f49207 0x241e2b182530a91 0x240621489031201 0x1f2481c239051d)) (q (w 0xc6423a490980b2 0x242e2af87fd0b5e 0x206a486c4890c81 0xc24298490f817e) (w 0x24460cc84ce8a63 0x1f8a489c1e50399 0xd0248ac33d0ad2 0xa9c2c848899112))) (q (q (w 0x15342ca45918a9a 0x245e2a785a08b2b 0x171a48cc33d08e9 0x156248dc2250452) (w 0x1f4a48ec3390cee 0x35420a491f8732 0xf5c20a492187ae 0xcec19f84369247)) (q (w 0x2496138825c886f 0x91a493c25b05f5 0xfa41ef42478bf2 0x19ce31a86728bf3) (w 0x24a626582cd0b25 0x225a495c3c9080d 0xf2420248978856 0x24be39182f4925b)))) (q (q (q (w 0xb9a498c0d1027d 0x15ac2c745cd8b9a 0x24d62b585b09267 0x15ca49bc1eb0b5d) (w 0x344130493987e2 0x50a49dc29d0546 0x155439f493d8192 0x3fc223493f8aae)) (q (w 0x1c2e249870a9283 0x12524a1c75d0af9 0x25160e3821102f2 0x6da4a3c0d90289) (w 0xbda2f0c5c10bc2 0x4140044949838a 0x25360d181fc9297 0x1d235fc2bf0d7d))) (q (q (w 0x71c17d494f83ea 0x254e24984f692a3 0x83a4aac82f0e51 0xdec22449578346) (w 0x252e083894a92b3 0x1f424adc1cb05f5 0x86c2e045cb8b96 0x86c0a8495d842e)) (q (w 0x9c417d4217842e 0xfa42a2421b85ee 0x1b4108495f87e2 0x258e0e382f692c3) (w 0x5124b2c49312bd 0xf6a4b3c1130186 0x1eb4109496987d2 0x5bc25947ad8422))))) (q (q (q (q (w 0x25b6084814092d7 0x137a434c3e910d1 0xe6c1c4496f86f6 0x25ce27b897189e2) (w 0x10ee21d833d0879 0xda221ec25b05e9 0xda603f8083032e 0x1bde11084bd0ded)) (q (w 0xd024bac1930301 0x14544b288d106e2 0x158c2a349778926 0x1884408497984a6) (w 0x25f60b7820c92f7 0x25fe17b80a105e5 0xabc3ae84310d49 0x260e13a825e9303))) (q (q (w 0x261604e80190011 0x1b824c3c5f703f9 0x34c3eb49899022 0x79c13883228faf) (w 0x263614d82fa9317 0x105a3a5c2af0e95 0x364004498f8bf2 0x264e04e80089323)) (q (w 0x152c2a2827504b9 0x84c02587ac932b 0x50406c8746932f 0x1e6c23d87d70286) (w 0x34c3be47d78e8a 0x1c403980090efb 0x1d143cd847b0fae 0x266e1b283589333)))) (q (q (q (w 0xf544cec419082a 0x267e0eb87a687ab 0x1e6a4d0c1c51159 0x172c46c49a38e92) (w 0x5dc15145cb8456 0x269e06c8142934b 0x26a618181490661 0x1ae24c0c9810d71)) (q (w 0xb9411c8243054a 0x26a436e86130c0e 0x1a6c20c821f07a6 0x1ac00d801d0606) (w 0x268c09986c50d5a 0x11ec07e81190216 0x4ce3a289990d66 0x52c36e87af0e95))) (q (q (w 0x11c34d87cf043e 0x1a9400480670092 0x36406580d30d72 0x4cc09f80b701b6) (w 0x1e6c23d87450fae 0x13ba099c9990d66 0x4fa3a2c4f71226 0xdc425b474b81a6)) (q (w 0x63c130829e8f37 0x1ebe465817f02aa 0x16c42d783a508e9 0x1f5e2a382ed0f9f) (w 0x13ca489c2430a71 0x8d24ccc37709f2 0x6bc29c42358346 0x26a62fb81fa9347)))))))) (q (q (q (q (q (q (q (w 0x90c14749ab8346 0x21661108858935b 0x26be1b88367082d 0x7fa0fbc1f705c5) (w 0x744cd49b180c2 0x13d24cdc419082a 0x26ce1c1845d074a 0x232a4dac1ef0a25)) (q (w 0x228a3d7c7af0036 0x7425c48a38836 0x27c0a249b78036 0x229c17a49b98226) (w 0xf741f5845c914f 0x1c06f411b8236 0x35c4c949bb8006 0xf724dec2a3053a))) (q (q (w 0x58c36c49bf87d6 0x270e2a486dc9383 0xc1e11d830705c5 0x205a4e2c50b0b65) (w 0xbac12e49c78abe 0x16bc1cc827109ea 0x13d24e4c5050b5a 0x16b42d7844f05d6)) (q (w 0x16ae2d587b8889f 0x1ee627b85b908b9 0x138e27184530b75 0x16ac2d882ed0f71) (w 0x16ec22685b08b57 0x138c2d584e505d6 0x19042c6872f089e 0x27241a0842906e2)))) (q (q (q (w 0x157c2a38545014a 0xc5c2d742eb92be 0x1cbc13781590a0e 0x294175858f1006) (w 0xbae2af85470a8a 0xe6e278839b09ed 0x113e20684850c81 0x13962a2895f0b76)) (q (w 0x14aa2d5c3490765 0x17cc10047b9877a 0x36406384388403 0x16e44af813f06e2) (w 0x974178882709ca 0x2941b884cf02aa 0xc8a272c5470a8a 0x58c3a745f38252))) (q (q (w 0xe941d485f28e9f 0x272e4e086b89393 0x17ca4e6c3bd0d35 0x272427a8399073a) (w 0xbdc32084310166 0x9740a982eb1366 0x151c05284cf02aa 0xdc41a0839b0b72)) (q (w 0x1ab22f9c54512be 0x272637089b3861e 0x19ac2fb89c103fd 0x273e4e6852a8cd7) (w 0x1bbc4e7866b0d71 0x114004805f00d6 0x257c320840f0286 0x1acc2a38545014a))))) (q (q (q (q (w 0x17cc2dc84bb0232 0x151c052815504ba 0x13941cd8517099e 0x15144af83710682) (w 0x14240e084f489cb 0xe0c21c82cd02b2 0x22421c1c26f0676 0xd2420286330e72)) (q (w 0x115c36c86cf0836 0x114e1e1837708a6 0x1ae42f9c7c70d65 0xd2420286370c0a) (w 0x145c36c86cf0836 0xf4c1c18453117a 0x257c1e1823905d6 0x16343978133054e))) (q (q (w 0x151c2a280a509ca 0x114e084813e8707 0x1ae436c871d0be5 0x190420685bb0a2e) (w 0x163415381330706 0x151c2a2823909ca 0x113c423438392be 0xe0e1c1895f0a8a)) (q (w 0x103617b804d0711 0xf4427881ef09ee 0x5640e0839b0682 0x163c397880304de) (w 0x15141c18547014a 0x1514271864087a3 0x113c1e9840c889f 0x13c40f783d1067a)))) (q (q (q (w 0x1cbc0e0839b09ee 0x200c2c7826f02b2 0x151c2a280a50706 0x26bc06582ce87a3) (w 0x163c13785150fc6 0xe0c2c585471006 0x3d2206c3d10b72 0xb3c18a878b018e)) (q (w 0x115c1c282f70012 0x1cbc13781590382 0x46417b444f814a 0x190422784f503de) (w 0x1f8c19e8375081a 0x5640e083d10a2a 0x200c2c5872f04de 0x151405283830b1e))) (q (q (w 0x26d417b43838a8e 0x16da1e8c39b09e2 0x113e182840d8f8a 0x6cc22bc5c30bd9) (w 0x138e08c82fa8367 0x31c272c0730285 0x17ce089875e8bdb 0x83c10585190301)) (q (w 0x83402286268c67 0x45417b4627841e 0xbdc4bf86268cd7 0x15c23e2c1b90e3b) (w 0xa923e3c5af07ea 0x1caa448c175019a 0x50a395c54707da 0x1cc00448bd8036)))))) (q (q (q (q (q (w 0xa924e7c071136b 0x121c0a149d18142 0xbec0f082f493a7 0x275e452835693ab) (w 0x276627881ef05e5 0x12e24edc5b90285 0x124c25949dd8926 0x278613b82f293bf)) (q (w 0x8324f1c0a30a91 0x23724f2c195031e 0x1f1e18b85070f8e 0x23824f3c3430971) (w 0xfac1ed49e9862e 0x11843ea838a93d7 0x15c63e485708717 0x16c42d783a50a21))) (q (q (w 0x14460f285108f93 0x1eb23eac8ff0b59 0x13c247fc213037a 0x27b628b81bd0a0e) (w 0x27be0a285b911fd 0x27c60dc87bf05ed 0x27824f9c5170b75 0x15c42b749e184de)) (q (w 0x15c63b886c48adf 0x27d64cd817700e9 0x16ea4fbc7a50a8d 0x1c0c25049f98a32) (w 0x10542c3854493f7 0x27fe28c899c93fb 0xeba500c77f0761 0x4143a54a0386f6)))) (q (q (q (w 0x281e1eb899c940b 0x1d2e24381110e95 0x282606c80730289 0x25ca505c1750549) (w 0x29417d4a0d8a2e 0x19c0358008941f 0x284e28a84b69423 0x285606d8487027d)) (q (w 0xbda50bc25f05e9 0x1e8c50b4a19837e 0x50402382f6942f 0x261417a4a1b822a) (w 0x157c2d749858282 0x2141d1805c943b 0x286c4c24a1f80fa 0x3e433780f2930b))) (q (q (w 0x286e063802d0cdf 0xde61be83790795 0xbca21bc43701ed 0x65c0794a218626) (w 0x444061813a9447 0x28360e38a0c944b 0x7c389c5170e25 0x21c62a68870944f)) (q (w 0x1c242870d0715 0x28a60e389e48e1b 0x27aa4f1c9e30879 0x7c1084a2b88a2) (w 0x264c2dc8a2d8032 0x11d2517c2a3053a 0xfd444a839f08d2 0x163c1b8884c9463))))) (q (q (q (q (w 0xcf4427484d8b1a 0x213e426857307e2 0x9fc40a804b05e9 0x7ac1064a3384ea) (w 0x74251ac5b903ca 0x279451bc211008e 0x28e60ca818f02a6 0x88451dc4bd0a4d)) (q (w 0x28fe29f8496947b 0x28c62d78a310b65 0x29062b583130b5d 0x290e347863d12b1) (w 0x25a2387c4fb0e1d 0xdc42684a458852 0x922523c589033a 0x179c2fd8169029e))) (q (q (w 0xb9c006808f0b86 0x181c0fd81fd05c6 0x6b419686130dfa 0x7f401d82e6829f) (w 0x53c30986fd0c0e 0x136a0a7c1ad065a 0xd9437c4249835a 0x132c25945e786e2)) (q (w 0x29262fa81fe8bf7 0x1a4a395c72b053d 0x1342382c48b0e0a 0x10943524a4b86da) (w 0x27444984a4d8dbe 0xd2425049d181a2 0x294652686ce949f 0x20aa3c2c5190f09)))) (q (q (q (w 0x832529c41306ce 0xd6420b4a55808e 0x295652a821094af 0xf2449586730a75) (w 0x6640c982108ce7 0x296e3b8872494b3 0x1e323c7c0d10f1d 0x94417a4a5d80e2)) (q (w 0x164c52842518222 0x5bc0ac4a5f8836 0x14142d94a61892a 0x299605780fa94c7) (w 0x10e2533c0c70011 0x21a2534c33b067e 0x145c3bb4869881e 0x1c9624387248eef))) (q (q (w 0x1df24b3c48512cd 0x12144dc477d890e 0x24ae23e892a9373 0x221a4bec51912f9) (w 0x12142f94a6b818e 0x282e06e8a0a8be7 0x20d2312c47f0c49 0x16e44ff483588fe)) (q (w 0x1f1e0ab87c693ff 0x1a52466c0051199 0x121c44b469588fe 0x286e0aa8a1a912f) (w 0x2262089c1130e19 0x1e944a2470d8902 0x251600d89f49133 0x278a496c47d1259))))))) (q (q (q (q (q (q (w 0x1c4d049e384b6 0x27d60028a1a9343 0x1a0a50dc48714b5 0x145444d468388fe) (w 0x1c2e28a870a9137 0x15d61f685750a8d 0x232a447c019111d 0x124c4244a5b82ea)) (q (w 0x146444946f98df2 0x224e245849e9093 0xa7a43bc00310ed 0x140bf4a6d84e2) (w 0x64151426184c2 0x29c6082893094df 0x152a539c1771099 0x9641524a758146))) (q (q (w 0x29cc1514a7781a2 0x189e025862694e7 0x29e625988a509a1 0x29ee06888b51261) (w 0x1c4107804b0275 0x29fe064813e94fb 0x13c4277804f0399 0x131e32a84c69503)) (q (w 0x192e332864b106d 0x19564de81750011 0x50a541c0d70011 0x9d414f4a8580de) (w 0xe6c2894a878b1a 0x275c25c4a8989e2 0x22d606888b493af 0x1c408b84850281)))) (q (q (q (w 0x2a3608b81409517 0x2a3e369892b0d9d 0x2dc09d4a918dba 0x2a56243899c9527) (w 0x125254bc09b05e9 0x95c461857502e6 0x2a6e0f282f29533 0x2a76105829705e5)) (q (w 0x15f254fc24b02b1 0x1b41094aa1897a 0x13cc47184f49547 0x2a9612b82f291c7) (w 0x95c461801f053d 0x5c454f829e954f 0x15bc2d74aa9803e 0x10641b287d29557))) (q (q (w 0x6c53747d3882a 0xdb41b5859294df 0x1f963f2820c86db 0x2a2654481eb09e1) (w 0xa72556c37708c1 0x5cc54f4aaf82ee 0x245a558c29f0546 0x21c42d046878d0e)) (q (w 0x18fc3428871888e 0x164a48bc71b0ba2 0x1bfa559c58d1272 0x1bfe15a8425017a) (w 0xa4255ac0db1349 0x27940ac4ab78486 0xb1c0ac4ab993c2 0xc4c17a4abb8586))))) (q (q (q (q (w 0x2afe167858e957b 0xa8a560c8070a91 0x25fa561c2c502d6 0x157c2c64ac58372) (w 0x2b261bd86d2958f 0x2b2e004818114a9 0x2b360ad81a30419 0x83a300c1630c01)) (q (w 0x11fc5014acf83a2 0x198e23f86629407 0xec2173c60b05cd 0x16da2fac1fd0bea) (w 0xf44cf460b9352 0x84a4cfc1ff03f6 0x15343fa49a980e6 0x193c2be8727093e))) (q (q (w 0xcc23fac67f0b92 0x90414a4ad18442 0x2b562b386dc95a7 0x4cc38d4ad78dc2) (w 0x28cc54b800895b3 0xa7414f801f04fe 0x1b7256dc27504f6 0xafc2bf4add8ac6)) (q (w 0x4cc06486a514a2 0x9d414f854d0dbe 0xe9c0954adf84f6 0x13243568341024e) (w 0x2a441e48a5f0e7a 0x32424281350da6 0x158c2b686e10dba 0x121c3678adf0ad6)))) (q (q (q (w 0x2b6c3628ad90c6a 0x4cc14f8833016e 0x9fc13a854d02aa 0x1e5239ec27b0502) (w 0xc142d084630256 0x1d7455b4adb8dc2 0x2b6c2b3856b0dba 0x16dc2e886050d0a)) (q (w 0x15340998485026a 0x1cf435c828104fe 0x1d7440d4567816e 0xbd256dc6b90266) (w 0x9d42b386c5026a 0x16c239456784fe 0x2b7256fc12b024e 0x8840fe4ae18486))) (q (q (w 0x16dc2fb86b315c7 0x2b843ae4ae58266 0x2b8635c8293052a 0x123456d853715b9) (w 0x171c2e186490482 0x6ac0d681a502a2 0x1a44338854d04c6 0x2b840b1816102ba)) (q (w 0x1ae409985b70c0a 0x1b74121844e8483 0x4cc2b585630dc2 0x2adc3948ad695b7) (w 0x2b940fc8adb0eba 0x186c3028ae10482 0x1ae435981330b6e 0x121c52842418e7a)))))) (q (q (q (q (q (w 0x1d742bf841b01ee 0x15340998ad78dbe 0x159c39e827b0502 0xc3c08486ac95b7) (w 0xa4c0fc832d15c3 0x4cc2db86050c36 0x171c280852695cf 0x123425986490976)) (q (w 0xa1c36c85370912 0x16e40fd815b02c6 0x17dc35c86b304c6 0x19c434987930b6e) (w 0xab411081330d22 0x1b8436e8ae515ce 0x134c56d856b0ac6 0x205417a81a3039e))) (q (q (w 0x55c12086c51466 0x1acc13f82750a9a 0x2a42120c73d0d72 0x158c56b4a338c6a) (w 0x9ec140854d0266 0x1a6a56bc73d0ace 0x2b94079802900c2 0x205417a81a30ae2)) (q (w 0x19c429c82430d8a 0x2f41e486a50d22 0x2b5c36e84870d9e 0x159c12084850da6) (w 0x4cc359873d0d72 0xa0413f82750a9a 0xf24489424184f6 0x1cf62a688ce8acf)))) (q (q (q (w 0xec41a4837b0dc5 0x65411848cf8766 0x244e003825c8463 0x1522437c2b110dd) (w 0x1d5442c4ad784ae 0x1e3c32a4755855e 0x55c3ee478f94ba 0x17362e684488fbb)) (q (w 0x20a52ec1771469 0x4b256dc1f103d6 0x5b41084ae588c6 0x1cc063813a95cf) (w 0x2bae0e3871c95d3 0x22431c30b10c5 0x261409f4aed820e 0x246c33c49858212))) (q (q (w 0x8b4117815895df 0x9ac577855895e3 0x2bbe296893a84d7 0xd8e25883631095) (w 0x7ec0fe800d02d1 0x3e0078166801b 0x59e2598a5914f1 0x5a615982ab0b8d)) (q (w 0x167a086c10d0011 0x1d7a155c5270af2 0x177c006475f820a 0x1bc0a0400d8b82) (w 0x2bd60e4820e95e7 0x26dc1ab4af78f66 0x1e3257cc8a50972 0x196c26d478d80d2))))) (q (q (q (q (w 0x2bf608387f295f7 0x124c57fc16f0bf5 0x8ac3dc4b018a2e 0x2c1609985d09607) (w 0x13ec2cf8b078d0a 0x30c082813a9613 0x152c1f683da9617 0x1d5c31e8870961b)) (q (w 0x3cc00a87aa90e3 0x2c3e13b827d01ee 0x17021f0c3e10ab9 0x2c14309455d8bbe) (w 0x16da588c32f0bbf 0x157c2d84b138266 0x2c5e1218608962b 0x16fa58cc2211171))) (q (q (w 0x16fe3bd838309f2 0x17dc4aa828703f5 0x16fa58dc44f0b6e 0x6b420645bf8926) (w 0xa5402f8a92881b 0x8841964b1d83fe 0x2c8611081fe963f 0x14ea591c22103f5)) (q (w 0x12341f0c53707c2 0x17042e385dd0cf2 0x2c9e24982ea964b 0x7ea594c4fd0491) (w 0x29412e4b2b834a 0x284c24c84b4965b 0x2cbe24989d69427 0x2cc60ef81eb09e5)))) (q (q (q (w 0x264a599c1ad05c5 0x269414e8a55145a 0x9d44274a2d82ee 0x17c47d4b35909a) (w 0x9ec13b85ae966f 0x28be52a8a2e9673 0x1a2a59dc48b0a75 0xdc44884b3d85fa)) (q (w 0x2252488c763158e 0x1d8c5638b1506e2 0x133c1b8858e967f 0x210a46dc8db0ad6) (w 0x4cc59e4843833a 0xa860ad82a0967b 0x2d06249824f113d 0x15f42c083e50ab5))) (q (q (w 0x2d0e110868a8afb 0xf8259ec2211679 0x12f438843e18cf2 0x3f43ed82e88e23) (w 0x7ec02f815b0276 0x17dc2e781ad0e42 0x132421a85928fb7 0xdec3e14b458592)) (q (w 0xb9e0d682e68f87 0xc8a5a3c06103f9 0x7144574b4983ce 0xbec0f08322915f) (w 0x79417b4b4b85ea 0x1aca5a7c1ef169b 0x56c0fc8b518422 0xcca0fcc21500be))))))))) (q (q (q (q (q (q (q (q (w 0xbd2113c2ad044e 0x14242794b53862a 0x2d561a4860e8a13 0xe0a551c1c71545) (w 0x163a5abc5410a86 0x1cf429c4b5991a6 0xa9c31a8671080e 0x1cf640d871b0d22)) (q (w 0x56201bc375006d 0x25e42598b5b8996 0x132c25b4b5d8926 0x174430982d496bf) (w 0xfbc1b8843896c3 0x83a5b1c58f0b1a 0x2d9e0dc8b65845a 0x1a7e35386bf0d3d))) (q (q (w 0x1a9e2b582cb0b1d 0x56235fc55f0c81 0x5625b4c3170626 0x2a6a5b5c2c50582) (w 0x2dac14f4a9b862e 0x58c1a4870496d7 0x22fe18b88be96db 0x234a5a6c3171699)) (q (w 0x190424a8b6f8a0a 0x200c56384330996 0x157c1298159059a 0xe64469880296e3) (w 0x157c2dc84f302b2 0xf243414b738ffa 0x287436d84630dba 0xc5c45f8b4d0b66)))) (q (q (q (w 0x95c5a68aaa917f 0x54c18b82f502b2 0x2541fc80b4969b 0x2dde1fc878a96eb) (w 0x2de612b84930e55 0x2daa5bdca9b16d5 0x29242d54b7d953e 0x8e43044a4982c6)) (q (w 0x2e060b9893a96ff 0xccc0ad82a70545 0x7044704b8383fe 0x2e1e5938159170b) (w 0x13c25c4caa70011 0x2e2e2dc8b4f0382 0x3e407983f30f15 0x56454f8abc8f17))) (q (q (w 0xede1db8086957b 0x56250cc3151431 0x9d40ac4b8d862e 0xa8c00a878a971f) (w 0x3ca3c5c0cd10b6 0xa6c07c485b815e 0xd045a283751066 0x234c2c9858f0ad2)) (q (w 0x11c44e245698592 0x64c49d49c5863a 0x24ea5a2c5930ec6 0xc744e28569167e) (w 0x15a6164815702a6 0x2ac25c8c1910545 0x23f25c9cb7d058a 0x95c5b58b95862e))))) (q (q (q (q (w 0x23ce16288f2972f 0x28725ccc25716d5 0x24725cdc507063a 0x884437491d86ba) (w 0xca44a682f6973b 0x9042b7494d85fa 0x14e43dd84468adf 0x12244f347bb8792)) (q (w 0x2e861c484f2973f 0x16e40ce818f0965 0x2e963ae89549747 0x69a5d3c89b0b65) (w 0x2ea615682a9017e 0x2ea240ec0b71039 0x8e414a828f0182 0x181430581a305e6))) (q (q (w 0x299c09d4ba98b6e 0x22c651281091162 0x25ca533c5b915f1 0x2dc417949738b72) (w 0x2874175850709ce 0x29045b786a695f3 0x234c44a8a629483 0xbc1a04a63886a)) (q (w 0x3cc00483a507de 0x27842d785b101ee 0x4d408a8273102a 0xbcc17b897f11c2) (w 0x13643108682805f 0x287458a84f908c6 0x20da310c37b0abe 0x12242514b6f8692)))) (q (q (q (w 0x1e2e3c580088947 0x4445b8c17b0011 0x1cac17a8765092a 0x16ca5d5c2570fee) (w 0x111c11c846316f6 0x12523ddc3c90f76 0x4445868b7196e2 0x95c3fb82f50eca)) (q (w 0x4543c54765890a 0x2e623c5c7910212 0x1e843054b7b91fa 0x1e862db86050e4e) (w 0x2e6616585630b1d 0x2102527c163149d 0x1ac09d484191a2 0x20be417832c975b))) (q (q (w 0x17dc30582351639 0x56211ac5b70c0a 0x132c2c64b1d8622 0x17c3a84baf859a) (w 0xbb40ad813b0b6e 0x25ca3a8c29f0546 0x41c40f4bb18f66 0x2ed60d6896e9767)) (q (w 0x2ede12183c90a75 0x181430582db051d 0x2cdc3044bb98b6e 0xa7c0ad823903fe) (w 0x186c19682a70546 0x4a20ffc5b70bee 0x7fa59bc32103da 0x2d625ddc0c90442)))))) (q (q (q (q (q (w 0x2a022d3c5a70a0a 0x2a062dc84f103c2 0x2d660ad80b70525 0x7de12181f71359) (w 0x15142a380a50e5d 0xe6e1cd83408e5f 0x16b25dec1030b85 0x137c27c848908f2)) (q (w 0x1b4c56481ad0f86 0x88435945658aca 0x2a0420686da977f 0xb6435985af05fa) (w 0x12ec469858a9783 0x1f0c36d85270a0a 0x15342448bc109f2 0x1acc2b38bb70486))) (q (q (w 0x12ec3978ac69783 0x157c5aa8a4f0912 0x159448684de9787 0x2c9c36d8ac9035a) (w 0x1b742af8bc30db2 0x1c0c32d86711782 0x174434986910cca 0x1b4c16c86b30d9e)) (q (w 0x243c2e145658d72 0x1840fe81ab05b6 0x5740a885db029a 0xc0417f8bb902c2) (w 0x186c2fb832d0606 0x1b7c3ae85b710de 0x1b3c07086b90aca 0x2efc24286b3090e)))) (q (q (q (w 0x1a9c5a2815883fb 0x1596164856914c6 0x14d22b4c56f0b5d 0x177419c848d0aa2) (w 0x5442e083bb0772 0x13e410e8a3d0a52 0x1acc36e83c90ad2 0x28fc38f421d8dbe)) (q (w 0x1b6432183490912 0x16bc2d9889b08e2 0x23cc0ac43398b72 0x1b644e68b4112ee) (w 0x14142838a3d0a52 0x1b7c10e833909f2 0xbfc36d86ad0aca 0x19c417e83030602))) (q (q (w 0x7fc3ed86650e06 0x16dc2e886930d22 0xb6435984870d9e 0x7f406484850da6) (w 0x2ec409d41fd977e 0x3f405b81a30db6 0x1cf4227840d0912 0xf241218bb70ca2)) (q (w 0xc1424386cf0b72 0x1a4433885b70b9e 0x2d520ffc4850da6 0x16fc2ee86d90922) (w 0xaa415686db0b82 0x25540d181ad034a 0x7fc36e8bbf1636 0x1a1418284870d9e))))) (q (q (q (q (w 0x1acc34987030ba2 0x8845d241ff8d72 0x1acc0fe86e103fe 0x1b8418286b31776) (w 0x4544b941fd83fa 0x1b6c10ec1a303ff 0x58c5b6860b046a 0x121c36786d9092e)) (q (w 0x17ea19cc4850dba 0x22fc11a815902b6 0x112c23180fd11be 0x1b6c24c8ac90d06) (w 0x1c6c31f83c90b72 0x1b3c24286d30dba 0x8d22a8c339090e 0x876242860b043a))) (q (q (w 0x1596143828b0e79 0x16322b7cb69170d 0x24a426588d1110a 0x1544520856f059a) (w 0xf2434886710672 0x121436985b90dba 0x154624386cf0d72 0x12ec2658a4f0db1)) (q (w 0x18845b482cd158e 0x15be34987030cb6 0x169c32989ab16e5 0x1224166816316aa) (w 0xe0c5b483170db2 0x1b6c5208af9164e 0x8842a8855f0ade 0x121436984870d9e)))) (q (q (q (w 0x12ec42045518d72 0x12642b7c4fb0a4e 0x1ab22d3c5b90db6 0xcb417e830f1162) (w 0x8740ad856514ce 0x1b4c1e485b70c36 0x159624386cf090a 0xeec19682ad0e7d)) (q (w 0x166e293852b0b36 0xcb40ac82fd1709 0x163415382cb059a 0x15342a9859b0976) (w 0x122429d8535047a 0xce41e485a70aca 0x19942db861b0dba 0x2efc34886710ba2))) (q (q (w 0x1acc36985510dc2 0x121c24286cf0d72 0x4243ca85a28673 0x182c11a82fd09aa) (w 0x12140b18b551752 0x1a4c38185d10d0a 0x14d62dc856e846b 0x1b6429a84891021)) (q (w 0x17443328ac9046a 0x1b843498bbf0cb6 0x1b3c35c86b30aa2 0x87211ac487090a) (w 0x1c0c0b18b550912 0x7041cd45358d26 0x15840ad8b5d114a 0x1b642498383043a))))))) (q (q (q (q (q (q (w 0xce411a86db0a6a 0x1ae435985b9177e 0x7f436284870d9e 0xbcc29f85ae843b) (w 0x137c26c81a309f2 0x27d211ac4890932 0x4ec2688109033a 0x275c53384b3018e)) (q (w 0x121c2dc8235114a 0x8d624286db1592 0x176c4a680610299 0xc3435681510212) (w 0x8d4370830f0616 0x56c0b1815d0db2 0x196c19682fd0f42 0x1a4c437861b0bee))) (q (q (w 0x88436f80e10b6e 0x1b6211ac6b90eba 0x121c11086cf0a6a 0xce65d385688617) (w 0x12cc24984e7005d 0xce427c85270976 0xcb417e87a102b6 0x16dc2e8861b0cca)) (q (w 0x121411086df0b72 0x1b1435986b90616 0x22c402f894c805f 0xbf418786ad0212) (w 0x21bc30d85f7065a 0x8d401786e10b6e 0x87436f875d0442 0x7f436286b30d72)))) (q (q (q (w 0xd24245864c805f 0x6fc3a882f6843b 0x21ac2b880090442 0x1b6c10e86d91726) (w 0x56c11c87910d66 0x95c36e83c90546 0x1b1406482c9053e 0x121c36784850da6)) (q (w 0x125c5a78b92843b 0x72c3d9804911c6 0x1e2c09d8a6f0012 0x1e4414f8257043a) (w 0x32436285b90592 0xf2440286dc843b 0x4ec07e844b0786 0x12541a483b500be))) (q (q (w 0x1eec36e42358db2 0xc5c5a6876501fa 0x1b4c24380c90d9e 0x2d4a185c157090a) (w 0x14e43ca80fd0472 0xf242a786830896 0xc542b88b4a8673 0x95c3fb8bab02f6)) (q (w 0xc2c37083390dba 0x19c411a8b9302ae 0x1c6c348862d0c7e 0x1b4c36786db1592) (w 0x121c06486c5090a 0x7f4017821d0dbe 0xb145c880f8846b 0x1f1c34a8b7d0836))))) (q (q (q (q (w 0x7fa185cb970dba 0x8e45b58b8b0382 0x125c1e4854f0a72 0x1b4c24386cf0dba) (w 0x128a0ffc0c9090a 0x95c3fb872b02b6 0x1a44381867103fe 0xd2436f80c90d26)) (q (w 0x1b8424386cf0db2 0x121c36786d90616 0x7fe06484850da6 0xc2e3e3831716f5) (w 0x239411c848913b1 0xf242a786710a72 0x1b845bc86dd0d22 0x7fc5c981c10616))) (q (q (w 0x32410e86df046a 0x1b4c0fe86c5005e 0x16e424384850d9e 0x7f60808bbc805f) (w 0x16ba0ffc3c308bd 0x1c2a10ec54d05fa 0x56c4f342358676 0xce60ef81588617)) (q (w 0x3d21cdc1631125 0x9fc2a3401f803e 0xf0c341445f84e2 0x14d606482a28947) (w 0x15ac2a8cb630b61 0x159616189328aa7 0x15a64a981e51139 0x23b22b7c10905ed)))) (q (q (q (w 0xfdc059459b8212 0x9541fbc127025a 0x257c26684388b4f 0x1fda2dfcac70ec6) (w 0x8c4ce45c38032 0x22011c2a30832 0x2e022edc0d501ba 0x24dc3e445fb82aa)) (q (w 0x10641b2843e8c43 0x157c426464d882a 0x8420887fe8ca7 0x936062824c8823) (w 0x98641982611275 0x2082353c0ad01e5 0x29bc004470b89f6 0x4fc0a181070e3f))) (q (q (w 0x2a32395c87b1506 0x5ec4de473d80ce 0xe8456d47518012 0x221a286c50f0a1a) (w 0x36c0a1450f81ae 0xf4c44747659422 0x20c1b780388f17 0x41c09f403980fa)) (q (w 0x1e461408b7486df 0x254a017c47b005d 0x43c50c447b8a2a 0x15a628a85688f43) (w 0x1cf2240c4810b55 0xb0c54345ab890a 0x1be628a86f88e7b 0x2ae23ddc09d152d)))))) (q (q (q (q (q (w 0x146451647a58f4a 0x20860aa8b0e8f8f 0x1d92419c5b9145d 0x9dc5364765890e) (w 0x213612d8ac09083 0x2a62435c47d119d 0x54c565488582aa 0x18ae23f862a913b)) (q (w 0x2562458c5171545 0x11f4339447f88fe 0x46e024811a88fb 0xf741f5833f1181) (w 0x744c743dd8716 0x7940ac4673911e 0x22fe0fa851a83cb 0x1c7a460c4e10929))) (q (q (w 0x4fc0a1804514f6 0x13ec36d471f81b6 0x14ac3148480919f 0x237e42386d88c53) (w 0x22476ca7b0ea1 0x1e5434348f395fa 0x1a1e36f86dd0dc2 0x1dca486c3bd0901)) (q (w 0x22487c16b0a2e 0x146453c493784aa 0x145c575493b82ee 0x60008246929b) (w 0xa7a123c51709e1 0x3fc23f495381b6 0xb94439894092ab 0xd02439c6070c76)))) (q (q (q (w 0x28ec36b434f869e 0x122c5b749418daa 0x25de51b820c92b3 0x8344c7c1b902b1) (w 0x1a457a4297852e 0x15241f8864c80d3 0xf5c490825901aa 0x83c0f180388c9b)) (q (w 0x1bde15f86f69243 0x1fa612b87e90fed 0x26ae15280a51195 0x276617b83171579) (w 0x2af24f3c0670289 0x26124ecc9d9037e 0xbf42f749858632 0x24dc17a45ef8346))) (q (q (w 0x2866236845a93eb 0x3ca516c31913e9 0x1a23d5c0f70f56 0xfa452b40698a2e) (w 0x2cea517c3df067a 0x28bc4ce4a378792 0x1ede3db899c945f 0x231a51ec3990711)) (q (w 0x27d2463c5d10c26 0x29441d49499292 0x28fe0508a749077 0x20aa520c1bd1741) (w 0x122c4b74a4f87de 0x298e23c847294af 0x19ca150c2a70541 0xf5c2a54673800a))))) (q (q (q (q (w 0x9544534a6d84b2 0xf5606a83d494df 0x126400485db10fd 0x21fe11085268bb7) (w 0x286c12b81150ecd 0x210e42185fa8ecf 0x2a12443c0d9110d 0x34c4914a1b8196)) (q (w 0x21d611588749247 0x163c40187e10a8d 0xe1e1cc83868fc3 0x29d600e8019082d) (w 0x36c392841706b2 0x1c9609988b886b3 0x22e6153871f1301 0x245a340c1330d01))) (q (q (w 0x11ca48bc13316fe 0x1a6a541c33b067a 0x8020a5c6a50296 0x298a100c13302c6) (w 0x298e44d8493074a 0x290e0998a430db5 0x1d5c18288cf0b45 0x2a1e23181330d1e)) (q (w 0xc2618480ff122d 0x7f435c81650f0d 0x1b6449f8151068e 0x155c07e848706b2) (w 0x168c2d088b70a02 0x1d5c2db861b122e 0x4cc348864f0d1e 0x2a0c53186df060a)))) (q (q (q (w 0xa4a1acca8708c6 0xfa48bc2b302be 0x54436a85e5068e 0x13e428085571136) (w 0x168c2d083370776 0x1d5c31688b71176 0x16dc347871b0c36 0x4cc18284d308c6)) (q (w 0xfe1ac8a870dae 0x2a1a19bc0670011 0x1d5c428435994c6 0xfda280c1330d1e) (w 0x1f8c24385630e6a 0x3f41d3850105fa 0xf0c1f5844708e6 0x118c24389231056))) (q (q (w 0x2a0c23b868f0c7a 0xfe099803f06b2 0x104c2c584a70a89 0x1b8401f86d286b3) (w 0xfde5388764807f 0x1acc11088b9105d 0x2a1c099830513e6 0x13ec3e1403f807e)) (q (w 0x129e1bd88108827 0xfe3708487007d 0x248c20a80db1329 0x33e1a880ce8a03) (w 0x118c1a8c6830db5 0x1ab236bc6d30bcb 0x1a3c31e86db12aa 0x173239ac1330e37)))))))) (q (q (q (q (q (q (q (w 0x2b240d680ff0606 0x173609986db0d5a 0x1ab239ac7350da5 0x118c39a47c381fe) (w 0xd3c1e185e48e6b 0x1cd4369847108de 0xf0c36b434f807e 0xb641a784950a02)) (q (w 0x11d2280c487069f 0x226c24983a5079e 0x1b5e19d89188bcb 0x20be09988550d59) (w 0x58c38883ab0f0d 0x1acc35c82210e9e 0x193c49189f30eca 0x2c0c34d81330d22))) (q (q (w 0x1b642e886650de6 0x4cc28086df108e 0x138459c43ab890e 0x36c17582cf0b76) (w 0x157c36b87e289c3 0x27344464501908e 0x26bc44b84e08ba3 0x1404238889506ce)) (q (w 0x162c4018763069e 0x121c01f83ab0abe 0x4cc231871a869f 0x15ec334860886cf) (w 0x1b6407f83030786 0x4cc36f86ad105e 0x106c23183670bca 0xd9e369834f007e)))) (q (q (q (w 0x36c11c881b0d71 0x15343e98549016e 0x118c341857f0786 0x1a9415f81330db6) (w 0x191436c43ab8dbe 0x1a9415f83ab0bce 0x106c36f88950856 0xfc1b38471069e)) (q (w 0xd9e24386d30266 0x10b401f88950e69 0xd821d5c34f06ce 0x188c1dd8347097e) (w 0xcc4197891b01d2 0x175409080a90156 0x3fc0a388730c26 0x106c35286ad0db2))) (q (q (w 0x4cc17e84310abe 0x1f3c23a838d0da6 0xeac2f2855f07de 0xd3c1b38463007e) (w 0xd3c1b3842d112a 0x4cc345403f807e 0x19642a6897a8153 0xdec347870b0d06)) (q (w 0x280430940ab8266 0x1d9c00440e980c2 0xd1e39d8ad08243 0xd3e34e81630d31) (w 0x24ba1b0c253131d 0x121c50d4367915e 0xbdc1b082f48757 0x10b60bc896086c3))))) (q (q (q (q (w 0x1fda25fc7230fcd 0x1cda270c17b01ba 0x121c38f45018212 0x1b8405586da8af7) (w 0xc540ac40ab88c6 0x17464c085d08bab 0x19a628c816f16bd 0x436457810d06cd)) (q (w 0x1b821b3c51915fd 0x5cc14e4699919e 0x1f3234ec2571576 0x1e840ac4347868e) (w 0x2ae05586d28e17 0x1b12388c109128d 0xbf438e471b807e 0x1dda38fc32f042a))) (q (q (w 0x1fd239ac3a50732 0xfac52747378562 0xc4427685748e77 0x1c423bbc2f505f6) (w 0x13d4413871194ea 0x10fc41587770a86 0x1cec08485010b76 0x1cec23983a50732)) (q (w 0x298c541871b08ee 0x2b5a21fc4870156 0x223bbc3eb07ea 0x14f427a81cb0e22) (w 0x13d641587e307ae 0x2bf4377814b0d15 0xbf409f80d90012 0x4cc08482f7124e)))) (q (q (q (w 0x25b402f8ae28a7b 0x17dc359853d0346 0x13d421881330b6e 0xe641d2843f08ee) (w 0x1cec239871b0e6a 0x2ae0558a8314c6 0xfd44838803157d 0x121c05543f587d6)) (q (w 0x10fe09986908157 0x2e7223bc13310dd 0x207409f44f58266 0x18f423f80fd0b52) (w 0x118c34183c30d1e 0x121c15886db0266 0x1c6c05586df0da6 0x1794055453d8d72))) (q (q (w 0x185c0b187368b53 0xac438c86d90de6 0x27cc35986b90dbe 0xcca29ec53d0b52) (w 0x121c29e45b78e3e 0x29ac2b8813e8a7b 0x524352869b0196 0x14f424386ad028e)) (q (w 0x2614055403f807e 0xfe243871b007e 0x244229ec1330e01 0x21a409f4617832a) (w 0x15143eb87e30d17 0x1c6c4fc8495079e 0x2ac01f86d70abe 0x1f5c34587e0879f)))))) (q (q (q (q (q (w 0xfbc1fa468b8a8a 0x66c508808087eb 0x12940ac8ac70462 0x52c07482d48103) (w 0x1b6c34d89cd1592 0x12940408ac7054e 0x1a2c099851b0d66 0xc4c1e785bb109a)) (q (w 0xe7c2af87cf062e 0x1c6c1fa8475074e 0x1f3a040c0ab007e 0x1c6c39d80e9971a) (w 0x1b5c055803f0abe 0xd641f580e88463 0x1d8c40182cb0462 0x157c38d80810862))) (q (q (w 0x20624380ab007e 0x21c110814b0ba1 0xe9c1cf84bb033e 0x58c0a5874281d3) (w 0x17c11086b90db2 0x152443481430463 0xbb4118814085ab 0x21c17e86b305aa)) (q (w 0x185c0748ac70336 0xe9c1cf89f30d66 0x564401843108ea 0x1cec3e78313062e) (w 0x20438d85a90dae 0x121c01f80ab0abe 0x2408781268103 0x33e4d780cf01de)))) (q (q (q (w 0x33c2dc871d005d 0x7c43bc87e104b6 0x1f243108511092a 0x10a42c584c9167e) (w 0x562067c55f0632 0xbac28384e713c2 0x11c459f8801019e 0x242c18c88950abe)) (q (w 0xfc040847108de 0x2a9201fc0ab0e36 0x482040c9050096 0x33e01f871b09c2) (w 0x282c3f880810011 0x33c24a851b102e 0xfc38d85bb04ae 0x176c255899c819f))) (q (q (w 0x19341eb80c514da 0x16ec0678005000e 0x1fa2062c487007e 0x1cd406d87f7117a) (w 0x2ac3bb85e508ea 0x31601f871b018a 0x31418c81091209 0x121c055803f0e36)) (q (w 0xc5c34e8158818b 0x138400480810626 0x33e2af8ad707ae 0x2aec3b18869053d) (w 0x2b5c0678495172a 0x1c6c2af89c704ae 0xfe055803f018a 0x1122055c1330809))))) (q (q (q (q (w 0x4cc22340c58266 0x3a60998444819f 0x102a077c1330811 0x4cc203410f8266) (w 0x8c6099844a8243 0xeca16ac1330761 0x4cc1d742ed8266 0xebe09983b486b3)) (q (w 0x206a1d8c1330de9 0x4cc30e43b38266 0xf3e099857e876b 0x1a4a1ebc1330d1d) (w 0x4cc41443f58266 0x101e0998530880b 0xe42204c13310c9 0x4cc22743918266))) (q (q (w 0x1116099870e8817 0x2392223c1330e09 0x4cc2fa44498266 0x113e09986088897) (w 0x215a206c1330819 0x4cc58c446f8266 0x138609988708957 0x1d3a288c1330c15)) (q (w 0x4cc52445318266 0x16a609986888aff 0x2c5a2e8c1331685 0x4cc32245db8266) (w 0x17d609986868bcb 0x2d82304c1330e11 0x4cc463460b8266 0x1e3c14b82fa8267)))) (q (q (q (w 0x8340b5820f026e 0x18d407742978b72 0x188639c83ae8c3b 0x1b42322c01b0301) (w 0x1b32326c37b10d6 0x131a240c6d50902 0x1a1e295852903ba 0xb3a339c0190ce5)) (q (w 0x1464359468984f6 0x8543e386b28d17 0xcc4568832f054e 0x275c0de84988d1f) (w 0x1464116842d041a 0x23c43ff84b48d23 0x120c1ea46938996 0x6160c281fa87ab))) (q (q (w 0x140a34ec0050f6d 0x131a281c1ad11b2 0x614006418b8316 0x186c2fb8b82830b) (w 0x1fe091807e898f 0x168a091c11512b5 0x177c19646cd960e 0x189e00386268bbf)) (q (w 0x1b4602981070251 0x1b5628b81c70f81 0x56237ac1ad0809 0x1c060e289f10f82) (w 0x1f7a382c06f11f5 0xf2429e47098a9e 0x1c3e160829e8a7b 0x1c462dc817b1079))))))) (q (q (q (q (q (q (w 0x18c414a830b021d 0x270a185c5b90b92 0x1b6238dc3c30792 0x16e41a18349096e) (w 0x1c7e1e482308e3b 0x163a39ac2770b61 0x3da39bc56b1672 0x2784470473b96ee)) (q (w 0x1d3e12182948e87 0x162a225c0610895 0xec2de477794a6 0x1fac05081448f1f) (w 0x344003800500ea 0x1f4e58288b28f6f 0x43a3ebc11513b1 0x19ec35647df8792))) (q (q (w 0x35c46547e18d8a 0xe5c32147e3800a 0x5ac41947eb89de 0x1e4c1fa47f1858e) (w 0xc2623383088feb 0x84a400c22b08ed 0x12ca40bc48914ce 0x16e453c8a6714b2)) (q (w 0x207623384e09037 0x43a413c1bd16c9 0x8843e948298c6a 0x193632682d49057) (w 0x1522417c9a307ad 0xfd2419c27f04e2 0x23e42c9483d8e72 0x13741fa48518546)))) (q (q (q (w 0x161c13d82d089bb 0x215e18a8b1c90ab 0x164a432c02f0871 0xfd2344c58b0d12) (w 0x234c5b148698cb6 0xf6a435c55f0ec6 0x152c1f680a308aa 0xfb6129845f05ea)) (q (w 0x11560f781eb1299 0x191610786450419 0x97a437c70307e9 0xa9c4154871814a) (w 0x22363028b1290e7 0x16de0e385170b6d 0x225e0ab856b0f91 0x152244dc06f0275))) (q (q (w 0x55412983611456 0xdec26e454993c6 0x114405183da89bb 0xf2433148af87d6) (w 0x1892331c6b70d7a 0xee43114625907a 0x1f040c043b98776 0xc0c05446b78426)) (q (w 0xd2430e8ad89167 0x1b3618286cc8c3b 0x137a45bc49312e5 0x72c455486990d2) (w 0x20c458948ab8246 0x22e620087869063 0x1562202c2430809 0xc14366859f07ce))))) (q (q (q (q (w 0xe022accb050d0a 0xc642b74381872e 0x15be18c8860872f 0x1faa335c1cb0cd5) (w 0x2c4a3ccc5b90f32 0x1e2436c48bb930e 0x1b3c23e86d28f13 0x1f4245ec6dd08fb)) (q (w 0xd243ef47d18442 0x231e3fa852a8fbf 0x482472c0d7126d 0x18c4367861d0dca) (w 0x1e2445e48f9887e 0x1a6443f48bd8dba 0x14e424586e491f7 0x23e229cc6dd0a6e))) (q (q (w 0x10e2372c19914be 0x16340d083f106e6 0xcfc44448f98b26 0x160e2c1886516c6) (w 0x10fc36786710a71 0x160c2c7854d0db6 0x275c37288f9099a 0x1f5c24c80030b72)) (q (w 0x2c1425d866511f6 0x275c45e8a5f0d66 0x2dc2dc81390e02 0x45406480db0006) (w 0x1fd447d45398932 0x1f5c55986b30976 0xc2dd851b0d26 0x239429c849901b6)))) (q (q (q (w 0x95c12582990536 0x8e429c85e30472 0xa6c14c824b04ae 0x2a228dc8e5022a) (w 0x3ac54845398dde 0x184c31a832d0d4a 0x8842e88b0515b2 0x17a433582fd0d66)) (q (w 0xa6c05b82570a36 0xa6e47280c901b6 0xa6c242811b0281 0x95412b80db022a) (w 0x2ac459a411b91ca 0x52c03380388537 0x1acc59e851b8006 0x7b44c58297005e))) (q (q (w 0x54c0df87a105ee 0xa8a0f6c1150496 0x95c0ac82c70536 0x7b60f6811b0496) (w 0x92e369853d0d9d 0xfa123c1c7048d 0x190214bc5b91142 0xa6e23c8545089a)) (q (w 0x62a226c24f0e1d 0x1e8c0ac418b86ba 0x26dc47f4583831e 0x5dc28c89d70006) (w 0x1b9605e80ee8d27 0x1c3e0ac816b12ed 0xa8a3d0c2390e35 0x6c2e148a18236)))))) (q (q (q (q (q (w 0x1fe40f085828b87 0x22f63dd80088b07 0xa7c15285831209 0x55c4f4458384ae) (w 0x2286450829c91cb 0x51247cc171058e 0x157c2a248ff8f76 0x244628a89de9217)) (q (w 0x93214bc2970535 0x141ea424d8582 0xf5628c842c8537 0x25aa216c0811179) (w 0xc3b348bd8a32 0x24660038a6e8ecf 0x1fb2123c455048d 0x4543804455800a))) (q (q (w 0x1fb600388aa8e03 0x1b4a455c1531241 0x76428145cd8b9a 0x12d4208882c8a07) (w 0x132c0b982c70546 0x71c28b820e896b 0x236e16188da9243 0x1c0234ec0d50d39)) (q (w 0x8b4455470180e2 0x248e26584949157 0x82e039816d0415 0xd042d883a51439) (w 0x157c26584c916d2 0x24fe5b485b0925f 0x2b92240c64d0901 0x193611880e901fa)))) (q (q (q (w 0x26c24a3c1c112e5 0x1ab24a6c69b0dde 0x1b8436286d30612 0x243641e890c8613) (w 0x1b524a2c4871289 0x15d24aaca0d0f66 0x91c4f688b71226 0x124c0ac893b037a)) (q (w 0x22de28986428aeb 0x1ece3d98a89041d 0x432489cb370255 0x6644be495b8632) (w 0x6f432248bd917a 0x13ba4b0c5b902b2 0xe762dc83a9073a 0x1ece2dc87b312e5))) (q (q (w 0x137241cc18d1071 0x25ae36986db0d32 0x2c543fe81ef02b1 0x1b7c379894292db) (w 0x2c540f787fc9287 0x268e15888d692f7 0x1a24d7c9cd05a9 0x6544614069845a)) (q (w 0x842487c16b121e 0x26c62dc80150026 0x1ac4355830f0d95 0x1aae1a480aa861f) (w 0x117622e89bf08c1 0x125c29d82390ea5 0x43a358c52d0912 0x52434d47838f06))))) (q (q (q (q (w 0x21141c141498d5a 0x1cc01243838ac6 0x192c51d4025818e 0x50406387468ac7) (w 0x6d2325c4850286 0xb94171804103aa 0x7561538952836b 0xeca3a3caa70fd1)) (q (w 0xa448447e9816e 0x12f4314406d80da 0x24b4073810e8c53 0x88c2bf40e78792) (w 0x1ed4375422380c2 0x18841fa47b58d7a 0x3e413c80f48c43 0x254e0248a3c9213))) (q (q (w 0x16a24dfc55f1005 0x199c2b349c7835a 0x27660d7860d0ca2 0x562351c2af0d45) (w 0x1a0423f49df937e 0x1cd613d873488ff 0x278e07f83030b51 0x27a60028487140d)) (q (w 0x1702500cac316f9 0xaa4156895d1656 0x6ac0318200940f 0x80605f8ad28357) (w 0xe3e1c7839509b1 0x2c543b189bf11a9 0x28462498a3e91ab 0x1ca250dc7290d89)))) (q (q (q (w 0x10342888613050e 0x28ae18281ad160a 0x1ab2524c72f0b1d 0x1b1a527c6a5028e) (w 0xba529c6c90916 0x1c52531c5b90c8a 0x14544ee4a6d835a 0x120e241878a93bb)) (q (w 0x23523c5c72312a1 0x100414948d592f6 0x124432481690c12 0x18141fa8703093e) (w 0x67c01b41699626 0x127e05680f4806f 0x179e4b285e70681 0x4b200fc029003d))) (q (q (w 0x1c02980b304fa 0x1b6c3c489888167 0x26265198ad892cb 0x1b8237bc6f70d49) (w 0x482519c6c50956 0x1452d4a6f8c6a 0x29e6160885a94b7 0xc7409881f10b69)) (q (w 0x28c04f8582950f 0x27e12b8805161a 0x59a3ecc1550fb1 0x16720b3c9b702f2) (w 0x188c2aa83cf07c6 0x1a14309832d10c6 0x199429384c3160a 0x33452d459d960a)))))))))) (q (q (q (q (q (q (w 0x57c45c8608819b 0x181425e82b3122e 0x41c4f342b39626 0x27342e5869a900b) (w 0x71444189d68b97 0x146425c82130042 0x12c420886888043 0x2403987ac8823)) (q (w 0x31c43b813a9107 0x1224533487780e6 0x245e2438a049173 0x1b7a4d3c487134d) (w 0x1bfe35c86a50dfe 0x14bc2acc6790ab1 0xc1c26d840b1236 0x173c1fa865b09f6))) (q (q (w 0x26de1828b091626 0x149a2acc91b0ab1 0x102c4db852f123a 0x196c3c9830709b6) (w 0xf9c58985cf07ea 0x1b341c983051612 0xd7443c430789f6 0x149c1568393060e)) (q (w 0xfd43c9872908de 0x2c241f38b130c36 0xc1e27d86cd060a 0xa921c9c1791351) (w 0xe5432f446f90ce 0x14be0398a2689b7 0x71c4f088150b19 0x109621286e48cbf)))) (q (q (q (w 0x25da372c1c71029 0xa7a40ac1530326 0xa9c3e948798592 0x26a61378752923b) (w 0x8424dbc0c91349 0x4244b149e780de 0x5e44584a058622 0xbcc0f387a49163)) (q (w 0x14640bb820d155e 0x289e28a8b2e8f4b 0x1c0c449851f0a21 0xa9c2bd451f87ea) (w 0x224e41e8a028e07 0x222e182888b11ad 0xa4a501c1771141 0xc443dd4a8d911a))) (q (q (w 0x27764ee86dc8623 0x2c8a54bc1a31645 0x1a040744a9982b6 0x2a8e48b80088d03) (w 0x2ca557c0b30da1 0x2ce08386d107e6 0x102a175c2eb0db9 0x2b2422543f38486)) (q (w 0x273436d869b0dde 0x2734111444b8d66 0x88e35c869b0db2 0x272c36c84bd0dfd) (w 0x2f454846d18dbe 0x266c0a246ff8d4a 0x121c20a4a91890e 0x152e2a586dc882b))))) (q (q (q (q (w 0x152a555c52d1555 0x14ce1e184890a66 0x2762537c3c314dd 0x1ccc36e49d988c6) (w 0x2ac601f87fc8e67 0xdfe0d8837f09bd 0x1b7226fc5470db9 0x2f41d945479492)) (q (w 0xe2e242838a9493 0x136434185990891 0x16661bd83f50cb6 0x56232dc48513e5) (w 0x86c28b86d513e2 0x249c36e49f1838e 0x27a64f486dc924f 0x2b6c0a98a4b06c5))) (q (q (w 0x18221b1c643116e 0x130c1dd852b0656 0xaaa195cb050cca 0xcb415c82bd0e7e) (w 0x59a155c6231236 0x14586899516ae 0xeee24984870b72 0x22da261c1bd0f65)) (q (w 0x8d624985b9046a 0x23544b684cb11a1 0x121c2dc855f052e 0x21ac01782ce8e7f) (w 0x16bc0f5850b0f8a 0x16e40ac8b69127e 0x2f4352450b890e 0x1bee2dc86fa8f67)))) (q (q (q (w 0x153e1e4854f0891 0x61c12182a90369 0x3f454983b2830f 0xd3a0dac4050486) (w 0x1dec36e434f80c2 0x1f1624983828ef7 0x1b72325c9670c95 0x93c36e43d387a6)) (q (w 0x94e12986dc849f 0x1b722a2c5450db9 0x14b42b944938926 0x1c8e39186dc8ae7) (w 0x1b7224cc52d0931 0x150c36e453f8a7e 0x97e296825e8a87 0x1b721efc52d07bd))) (q (q (w 0x14b41ec455f8abe 0x15062a086dc87b3 0x1b7212bc2570db9 0x96c36e45618ac2) (w 0x96612c86dc84b7 0x125a3acc7590db9 0x206436e44978a5a 0x1ff63fe86dc9033)) (q (w 0x1b723fbc7f70db9 0x21ec36e485390a6 0x11e623c86dc90f7 0x1b72466c52d1199) (w 0x190436e48d19202 0x23ae47586dc8c83 0x232a480c95f0db9 0x25e436e48cb8a5a)))))) (q (q (q (q (q (w 0x259e29689a092bf 0x1b723d7c52d0f5d 0x14b4427497993fa 0x10f621e86dc909f) (w 0x1b724d0c52d142d 0x27dc36e47798ef2 0x1be637c86dc93ef 0x1b724fecaa70db9)) (q (w 0x230c36e4a17954a 0x221644286dc9187 0x1b7250eca1d0db9 0x2b1c36e489f913e) (w 0x241e48386dc9497 0x1b724cac9950db9 0x23f436e48c99192 0x213642686dc91fb))) (q (q (w 0x238a49cc52d1271 0x2c5436e48e38a5a 0x1d8e3b186dc9527 0x1b72552cb3f0db9) (w 0x2c3436e4845908a 0x138627086dc954f 0x1b72559cb270db9 0x2c0436e447b88f6)) (q (w 0x2af65c486dc9573 0x1b72470c52d11c1 0x117c36e472f8e5e 0x15a62b486dc88bf) (w 0x17d2130c52d04c1 0x1cac36e45f58a5a 0x16fe2df86dc8e57 0x17ea329c6530db9)))) (q (q (q (w 0x14b433945fb8a5a 0x26ae29689aa8ce7 0x210a517c52d145d 0x1d9c36e48438a5a) (w 0x28fe51f86dc8ecf 0x1b7201fc03f0db9 0x20436e410d821a 0xd861b086dc8103)) (q (w 0x1b7255fcb9b0db9 0x2d5c36e4ac1972a 0x12fe25f86dc958f 0x1f8a30bc6170db9) (w 0x14b450947e38a5a 0x1fe63fc86dc9427 0x1d0a1eec52d07b9 0x1afc36e47438a5a))) (q (q (w 0x242e48586dc8d7f 0x1a423c0c7810db9 0x14b44c146918a5a 0xfb61f686dc9307) (w 0x1b72488c9110db9 0x241436e45498a92 0x20ce41986dc920b 0x1b723f6c52d0fd9)) (q (w 0x24bc36e4297852e 0x207640e86dc925f 0x1b722c1c5830db9 0x14b4456442d885a) (w 0x17e629685f8915b 0x1b72184c3090db9 0x14b447245c38b86 0x1176296845c91cb))))) (q (q (q (q (w 0x1b724bdc97b0db9 0x277c36e495b92b6 0xe0e1c186dc93bf 0x1b724b6c96d0db9) (w 0x26fc36e45758aea 0x1d1e3a386dc937f 0x1b72487c90f0db9 0x284436e486b90d6)) (q (w 0x179e2f386dc9423 0x33252dc52d14b5 0x235436e40cd8a5a 0x1e2e3c586dc91ab) (w 0x1b72438c52d10e1 0x14b44c4409f813e 0x29de53b86dc9313 0x1b72241c4830db9))) (q (q (w 0x14b437f4a27944e 0x1bfe55886dc8a5b 0x1b72558cb990db9 0xeec36e444d889a) (w 0x8d611a86dc8777 0x1b7239fc73f0db9 0x1f1436e450b8a16 0x13cc02489b48dbb)) (q (w 0x5dc0de8213146a 0xf2436940498b72 0x184c336853b0f8b 0x49c1878149066a) (w 0x25c42484850d9e 0x12240248ac50142 0x85411681e703d2 0x6f43bd820d09e2)))) (q (w 0x8e40bb85b9146a 0x1f4a024c9a5054e 0xcd634d81e98456 0x1ce44d74849854e) (w 0x52c2f98ac907ea 0x2402f86db1092 0x4dac07300e2 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(6,6125540256393235927987932551790632),(7,10847144907794660253719),(8,127242025229758921382625287),(15,7969745625102869995655),(16,69823804853335500283633806),(17,69521425950599285541626006),(18,7305698874393506152583),(23,14966702233),(26,954875282531164297),(27,128102769434758),(28,53198934853679317580349574),(31,121510666362994),(36,5111749121762379230422769056718998),(52,1058442131310518411),(54,53199193202678539496857735),(63,66800826086393288456257672),(64,846779546564911218),(79,8338910223695779127410),(84,4026925088),(85,1540279456911474758),(89,8117544759873206624395),(98,1558296054712582170),(102,6863013050369298194547),(103,1558296054712647706),(115,103367400738063147178860569),(116,1558296054712647754),(119,1540279456911376406),(134,6936818041062914310258),(135,1540278906820018198),(137,15705268371),(141,1121499123834839191),(144,1540279456911474710),(145,129205167079563),(153,9335043359741414146080),(164,10470162465),(165,10201727009),(167,2312459644814519774913872125100079),(168,222104838832168),(179,9150657044280012824711),(180,20106885893416393068330141798646513702),(194,6125540257300004097690147737665578),(195,6368961373794408245402899765927982),(197,36271648864106050285371436),(211,32340684347767820887670790),(213,463903200903553035),(215,3416435),(217,17531121683048928624328710),(218,5239393263330011832362),(234,118209782366265),(242,130304208887976),(244,3758358545),(246,76171514118675878886400139),(251,6369444173129812637842476311650351),(252,130845172359183),(254,1824007880823758854),(255,990912328102002771),(256,11437373171306787553299),(261,792729753094529159),(267,222104838873135),(269,102816485294234),(270,139104059564093),(273,1035927979517730863),(275,1441182120080048145),(280,1558295504352788506),(281,11879694480),(282,5111781309412621797995152076537970),(288,134705141162158),(291,1058470169796796589),(292,13355929156955920621615),(293,981902374229213210),(294,100617461899411),(295,100617462112370),(296,103366643851411),(297,102816485367922),(299,102816619585650),(300,100617327632498),(301,102816350888050),(303,819754100241612915),(304,569508639911113083534869594227),(309,4427745561524495130673),(331,1099002568859426930),(333,1035948325248360595),(336,824256598410469415),(341,63145794518837056316643591041623490612),(345,13208413748961638539305),(361,136351858475160),(362,183623811153934),(371,32340979549718945017839630),(373,9335174026812032729202),(374,183623811121166),(387,37783359563452451415031856),(388,1135026965348319346),(389,8539466439748039542110470267093014),(391,138550948626493),(392,842272646657925267),(405,66526359658529),(410,9664135200),(411,80274080784518),(412,98967926169768),(419,4612167954169078341664),(423,8486322008206566809615),(424,128649035210834),(428,183623811153990),(432,6936818041063652671602),(433,343045836751970690874508304907271201235086),(435,1121523315976298665),(436,7674741834561635860620),(438,136903225057464),(439,122056328003723),(444,3357699280217485934598),(447,1630361895557357579),(448,923349533773119624),(449,1121525514999603314),(451,128657693294795),(453,1053962723422060682),(455,1630361895557537869),(456,183624683593798),(457,1071983716652630151),(459,139100771664029),(461,108203104088588605979025455),(462,1058470172212961421),(469,118209245290641),(471,183623408467982),(472,68722698223645),(473,30790016974870),(474,544983387359035417),(475,792713258406576209),(476,27381104721),(477,4766938252561950457015919296176242),(485,27506272503542194532073478),(487,66528238829624),(488,76171108344370893549813914),(489,120410953375858),(490,1040428282691068039),(491,416),(492,981902380739747955),(494,579423041849184339849221587059),(495,981901281160478835),(496,1010270902270517682980094640178),(502,8338932741693915963506),(505,563013179299782698),(506,424),(507,999917327058444433),(514,517946396431958042),(515,940939013525403965817992208413),(516,4612172457219889520669),(517,68723436568618),(518,481918149437308975),(520,5050909320894186727897846118547607),(521,13356005718149116157999),(522,118761685926038),(530,12618117929805699014681),(532,136903762043084),(533,119311441690777),(534,6936818045460558168178),(539,74961296945909645469466772),(541,136354006220952),(542,846779544618819698),(543,420),(546,68726658236496),(547,517972787932479526),(548,63779392733266),(549,1053962171250245674),(550,824258247879999602),(551,32989308665882),(553,122058341326998),(554,1035949972368244883),(555,164378196393990),(556,1067475172176052429),(558,67103463626397585247453299),(559,124257498996850),(564,139103053766856),(567,100617260679306),(571,66524144861216),(572,124259646742642),(573,1058472919582457970),(574,65894352893428676832935958),(575,58830046847002),(576,100953940049995807582715918),(577,986406525491798130),(585,129208120270962),(587,15436898419),(588,15705333875),(591,7969700589106730524808),(593,116005658132571),(595,1630371791766306907),(597,68723436544032),(602,1121523315976364201),(607,70729060313450380912541810),(609,76170997623372407459143853),(611,130872972157180921396854798),(621,37480722275687667310362664),(622,59380809293866),(623,134155586650226),(624,1032495794575179479632694444058),(625,120409074057386),(626,122057535963271),(634,66524144853024),(639,202318528970829),(640,118210050629785),(641,7383589410300383433029353218596896),(644,8781708637711677890730),(645,5132066197616139823258006413705330),(646,1135037413929918606),(647,122058072793223),(648,26391433527334),(653,6494010602255440502817),(655,34760639186070445586989094),(658,27506272508045244404129810),(662,846816881224260179239895752759),(663,1058448728514551943),(664,463901001410535438),(665,97863179329587),(666,101167352037529),(668,95667175784480),(670,517964540790104090),(671,134705409581170),(672,134704335839346),(673,124808731189362),(674,134155586912370),(675,75264635300050911911919730),(676,604181540218852525506794217586),(677,124258908258418),(679,4612231017210795745367),(680,76473745668169972097417368),(681,76473745533047689356681368),(684,37783359595004587109941297),(686,162181455118376),(687,139104933027954),(688,136905641074802),(689,4464598511228893577264),(690,1139547609419407541),(691,111829918476942290041921591),(692,1058472919582482546),(695,139100771729565),(696,10402971706),(697,1135041810500321395),(698,5030619483347772706353516765315186),(701,14429913271),(702,931043344219167655751412285492),(703,31133049948863736691679246),(705,842273745968218226),(712,1121523865060548665),(714,1121523865061097589),(716,4612203991214985011282),(717,102816619602077),(718,37783396461453544377417768),(723,3813556050376204653391370993729676),(724,32989308600346),(725,14698029195),(731,11806974655902626807840),(734,213856219643910),(735,626472923849565622568469332082),(736,213308745809960),(737,842273745229897842),(738,224851335921670),(739,224853617901608),(740,3449143),(741,648587072999219232),(742,8634058096982918389807),(743,3547451),(744,4026916896),(745,218256548134952),(746,851283145991192733),(749,517946946456313882),(750,3187043),(751,4026990640),(752,32038674276311596202786826),(753,122057535996043),(754,66527366414392),(755,1058472920589369458),(756,129204361674891),(757,14698127510),(758,122057535987847),(759,6973639401789924311054),(760,2548015),(761,14698094739),(762,9298276025714439249980),(763,3547439),(764,981904029939548275),(765,8523233532751855820915),(766,3383607),(767,1044962120432017583),(768,31435871654542306642878486),(770,3547447),(771,3383611),(772,66527433523256),(773,30789479956497),(774,3416379),(775,13208332681418425950255),(776,1824024375511933004),(779,9335174024059965218930),(781,3547457),(782,56630755123222),(783,3099395317538511470598),(784,4966629390),(785,224306009833544),(786,481941791085092944),(787,1071953480082743435),(788,4464575984433455562766),(789,50032745693198),(790,3514703),(791,3088727),(792,3449175),(793,55012618834602977764950150),(794,3514711),(797,3383643),(798,3416411),(799,3514715),(800,9003029041347177382002),(801,8781713157805590659276),(802,71939572589096243238879400),(805,14698094734),(806,104579020079579251822182474),(807,3449191),(808,11585073225236054728730),(809,9335174024060434964594),(810,828762948495360138),(811,3383659),(812,3416427),(813,15772377263),(815,9187537022175688433839),(817,856725237389530740534217719834),(819,139102985822269),(820,1121523314097250473),(821,129205234262155),(822,3383667),(823,55617229232785142051913864),(824,3449203),(825,8191336271652905345139),(829,1441184320109936669),(831,3449209),(832,50583642456138),(833,58830046847058),(835,7464223870583803410796113511710760),(836,9187523502580377649304),(837,16040910894),(838,136351858475181),(839,1441278886632980512),(840,69823362077433436214272115),(841,69823804974938738677637293),(842,517970588104065111),(843,7896026202252887867535),(844,16913350765),(846,8486502191233452327059),(847,136351656902713),(849,981868287690743863),(851,6789108968389319221384),(853,1540287703315832914),(855,1135035759427665981),(856,111834013960417611940257874),(859,71939572589095693147291782),(863,76473745587107379573063794),(870,68726725247035),(872,9150620988539992203311),(874,1058448728514699406),(875,121510666248348),(878,1121525515335147634),(882,1103511113872875695),(887,11678122033),(888,14832836817),(889,16644882537),(890,481917599077490714),(891,5608355190593370316832),(892,8671014676764995158130),(893,8523400165387843002538),(894,3383599),(895,9335174027361251942514),(896,1071959527732404363),(897,14429904953),(898,96217334947867),(899,100617260703894),(900,113643639274792352479641625),(901,842272097640358027),(902,12619077197077225750535),(903,589330187723301519778324537516),(904,8523413698177427456135),(905,1058448728514674830),(906,11142297321521979711530),(907,828762948495417479),(908,175925618925600),(909,1098976171720892499),(910,1044957720237236295),(911,12765664862997775466522),(912,11142315338119512449038),(913,842271545871089778),(914,68723436552224),(915,1396182408629731366),(916,1441220604195176496),(917,8191183131674328252530),(918,109962371203209),(919,9003029023753044934770),(920,139104596893867),(921,1139547609016713330),(922,139102986379445),(923,1139547610761855157),(924,3481935),(925,74054676273596627674144918),(926,1121523862846480534),(927,76473745609629776360145010),(928,3481903),(929,6936818046562150465651),(930,71939757254709658328088714),(931,69520134538887693346193522),(932,14698111110),(933,14429937811),(934,1414228693312036890),(935,11437499272096353927190),(936,1040432681274458250),(937,1040432131183337622),(938,2029367053930090143766),(939,3416445),(940,9187451427393482580082),(941,16643465271),(942,16644489273),(943,122056328028307),(944,122058341294227),(945,1139547609419415666),(946,118209782104209),(947,968376736503914610),(948,999919526350078094),(949,842269349062525062),(950,842267148361449518),(951,102814740201606),(952,12550627462),(953,8781708627814328426662),(954,999895334879674507),(955,75264635318068610969821394),(956,1139547610090455154),(957,1062978720179241074),(958,14698602643),(959,3383631),(960,1139547610493419634),(961,1616840100485316630),(962,1040432130981970062),(963,1612355193964904486),(964,128658296430691),(965,71031291772857637833588850),(966,8781492448984833335435),(967,1751915099662180358),(968,134700644655253),(969,3481969),(970,138553096110173),(971,1071985917487980717),(972,76170997623372407459422380),(973,8781690629910171271334),(974,8486484158686758821927),(975,3121515),(976,1098928342696615987),(977,102816753819802),(978,69823841746828046554751146),(979,1918659564040838266886),(980,11142315338119445266446),(981,55616786497414924738887814),(982,71939720181062681064751242),(983,569508639874179046496250486899),(984,1071985919098314891),(985,83568722632727),(986,96723216208173269390852128),(987,8486502173640662081680),(988,202317119225873),(989,103366643605651),(990,139104060407989),(991,1071960626908471438),(992,1071952929991499918),(993,85768014356507),(994,119854485659731),(995,1040432681274704047),(996,1139544861848338604),(997,1396207697464320022),(998,1711436585058926652),(999,9335151499467107565724),(1000,1657393389530382383),(1001,3758489632),(1002,139104597278893),(1003,1139513522344231051),(1004,12148154512),(1005,130872972157213357795311663),(1006,136351858401432),(1007,12618090917005437362198),(1008,1441254145809383456),(1009,837770147146031219),(1010,616566078620208645728298672294),(1011,8633918497494601515146),(1012,83016886444082),(1013,8781713157805590659281),(1014,8670811987839701573747),(1015,17833685210871661313736710),(1016,9187482952041386860713),(1017,122056126636171),(1018,369),(1019,842273746773524594),(1020,842273747041992818),(1021,139104060383445),(1022,1139547610761887858),(1023,119311374540934),(1024,66524144730129),(1025,136905573990569),(1026,999885439006548107),(1027,1053958323832209555),(1028,3357685765020355543046),(1029,1071983718934585510),(1030,120409141239986),(1031,111829881506887999276015643),(1032,1630371791766306890),(1033,8523206506205483950226),(1034,71939720392737911536476329),(1035,589329282394135479100217016419),(1036,8670811988389457387634),(1037,74961924229805188339589286),(1038,1032495794575179479080858001434),(1039,84672462856331),(1040,6973684503214254375056),(1041,1040432130579177622),(1042,100616656593031),(1043,8781708621217057087630),(1044,1932092074401251350),(1045,3758481440),(1046,1121523865061089449),(1047,63779392602162),(1048,30239925518358),(1049,115461405974642),(1050,12618090917005437370455),(1051,1612355193965133894),(1052,100617193595030),(1053,116010826260627),(1054,335),(1055,1121523865060974759),(1056,103916131229846),(1057,71939609680748272357286003),(1058,1121520564311597170),(1059,15772475614),(1060,12416319520),(1061,8781695141208057888968),(1062,9003065053099081228402),(1063,76171514150199426809127027),(1064,75264192524140601371189414),(1065,1121511768218574962),(1066,1103501218134016168),(1067,103916399558813),(1068,1441182120482701337),(1069,6789217056979600720008),(1070,486432744248049696),(1071,1139544861848600780),(1072,103366643826845),(1073,224858516987944),(1074,8228225255655572308142),(1075,12282159242),(1076,58830449360938),(1077,76473745564587181741637746),(1078,1053937981860438159),(1079,359),(1080,950359589014364275),(1081,12415524896),(1082,24696946705),(1083,8043618181885793083527),(1084,1121496924475826326),(1085,101167351881842),(1086,75264635322574957228515506),(1087,202317388120111),(1088,8523395679382683443335),(1089,71939720181062681064784010),(1090,623996741834566266351730892914),(1091,122060220276871),(1092,9335174026261874442440),(1093,940931153109909574209830871072),(1094,311),(1095,999917328870269063),(1096,824256600088977543),(1097,58829979648070),(1098,139103053611165),(1099,1139547610627408053),(1100,68613440138143526198296711),(1101,96217603424401),(1102,589328978649876424613101191302),(1103,1139534962686836850),(1104,1121499123901980838),(1105,999917324843294791),(1106,1071983720075436198),(1107,76473192009122789901680778),(1108,8523395679932774801543),(1109,71937543406702542388838534),(1110,6899902032168378056819),(1111,121510397894811),(1112,8671010148973494280327),(1113,32438814507037),(1114,101167351947411),(1115,76171108344370895630467244),(1116,8523400182429601882211),(1117,26391433527310),(1118,1040455770481967273),(1119,131407344877615),(1120,131407546204387),(1121,842274297670320242),(1122,65289816507438526236926088),(1123,6979977264),(1124,9335174027361318928498),(1125,6863013045421294633075),(1126,1040433780785995891),(1127,15704498285),(1128,9335174018015335997554),(1129,136903761952921),(1130,1139547609688113266),(1131,1441220604195176480),(1132,1441220604195110944),(1133,9335174024060367970472),(1134,1139539913106481325),(1135,15772401766),(1136,6936818044912748806259),(1137,1062978718233084019),(1138,9334894774494520754291),(1139,842273746773524627),(1140,968376736504135827),(1141,1121515066753458290),(1142,1040453572062797962),(1143,15772475607),(1144,1121523315305275561),(1145,999885438738112646),(1146,8597223194669492920470),(1147,1747430194484248616),(1148,1121499123834757255),(1149,1657463217041768495),(1150,8670816494190054449266),(1151,8191201148271659737230),(1152,124259378307186),(1153,1396214294534086694),(1154,846779546565034098),(1155,1121511768487010418),(1156,972877035583225992),(1157,1139547610090717298),(1158,56630687440910),(1159,8670811988390866919538),(1160,1058473471284396146),(1161,76170444040882567483965588),(1162,1139547610359202005),(1163,14429692051),(1164,76473192009125538680750227),(1165,27447951409),(1166,12415533088),(1167,121510599155912),(1168,1058448728581857422),(1169,1121524965713928361),(1170,851282596369686674),(1171,842266599142613106),(1172,1121523315305160857),(1173,12618090910408166268950),(1174,12618090910408166268998),(1175,76473745618639723655815282),(1176,122058072866963),(1177,1139547609419415733),(1178,1139547609687883957),(1179,842273747645841542),(1180,1135041810835865715),(1181,9150625516330956480680),(1182,122058072858766),(1183,1139544860908806312),(1184,111230326025554212321706032),(1185,1693489814769680500),(1186,532377692250503800826799186058),(1187,71032730835103356953141386),(1188,6936818045462168944774),(1189,10537361542),(1190,1360182754641567782),(1191,648596970684858415),(1192,1058448728716075162),(1193,121510666264719),(1194,71939757254718454488228009),(1195,1071953480082636843),(1196,13208413755560050876503),(1197,9334894770645156020338),(1198,213308745850927),(1199,1121520564580032626),(1200,581901339926824181354634535080),(1201,1058449279075868826),(1202,13356577745130109165642),(1203,6899902034917157068915),(1204,981904030141407378),(1205,138554170359850),(1206,9335174018562608398450),(1207,1630361895557619754),(1208,71939757254718455561928842),(1209,8670987650769452613770),(1210,1049465169229701254),(1211,71939720181063231424790694),(1212,616562452064250361556197621874),(1213,1139547609687761010),(1214,1040428282691272873),(1215,103366643761299),(1216,119311441510457),(1217,1103481976277581939),(1218,139103120613533),(1219,1950085030084952078),(1220,981902374229180438),(1221,1135011021960126620),(1222,6899906535768877908119),(1223,842272098110234792),(1224,118207634620554),(1225,98416425255046),(1226,8338874179505261527154),(1227,71939720181062681064857742),(1228,1071985915339841611),(1229,8486502191235264069775),(1230,8486502191235264069766),(1231,6125438744705404038538038238920710),(1232,56826413437437135541125235),(1233,11806479223651947700256),(1234,1040432681274695830),(1235,14429569159),(1236,8523229028602338467990),(1237,7785363769252576936051),(1238,11437499272096421175334),(1239,183628106121230),(1240,1004399485672038535),(1241,10470006845),(1242,1053944029375496335),(1243,1040432681274695833),(1244,120410684416142),(1245,963870386017198219),(1246,101167352037514),(1247,1139547609419292786),(1248,126447528566823),(1249,134154512908402),(1250,139101979648157),(1251,481918149437284378),(1252,16912711741),(1253,126456051392551),(1254,1179729),(1255,11745247375),(1256,122058072965267),(1257,14429634702),(1258,102816283992218),(1259,8781690634858845749382),(1260,8458391237142673787398800298926106),(1261,16040247438),(1262,1058472919313989746),(1263,9335174016363585175666),(1264,102816753819818),(1265,50031738830877),(1266,1071958427885191337),(1267,1071953480082833553),(1268,1035946121862733938),(1269,995415378779332754),(1270,1139539913509036205),(1271,460566591502090734002978799754),(1272,1058448728514576526),(1273,15772401839),(1274,6936818045460759527558),(1275,1099009712664731762),(1276,15503966383),(1277,1914087023149891622),(1278,842274297670066290),(1279,8818512056613516525702),(1280,6899906538517992513686),(1281,9187518983037966016687),(1282,1058448728917401757),(1283,117276946601783268303298598),(1284,999917326521548935),(1285,968374537145409671),(1286,8670987648018593210506),(1287,950362337122140307),(1288,1058472916428152946),(1289,1044962120431878259),(1290,14429905050),(1291,846779546565165170),(1292,9335052420824926757018),(1293,1441254143729008688),(1294,1139547610761625714),(1295,53199082445646305766228104),(1296,1139513522210095274),(1297,6789199049178161004692),(1298,102814606057614),(1299,8671010163816297185394),(1300,8781708627814932406441),(1301,4612167936026800947247),(1302,76471457997153916479946886),(1303,569519521498012310903213572211),(1304,1139540462124204220),(1305,138550947733536),(1307,111829881547431942942285874),(1308,8781704123665549222057),(1309,1657391190574424112),(1310,121510666264714),(1311,124255217016946),(1312,589330793994149885497478324362),(1313,128649035210778),(1314,9187460452737296728210),(1315,15638143161),(1316,391843957598208025),(1317,1139547610493157490),(1318,136349643120727),(1319,10470228001),(1320,136353804386393),(1321,8634112156672665083962),(1322,1071953480082833547),(1323,13355960682153648021546),(1324,1071984816164249742),(1325,6863013050369096867955),(1326,8744797145060078903469),(1327,1044952773643403353),(1328,8634098642579275219111),(1329,69521462695449952620183705),(1330,7969822201690302128264),(1331,8523413698179507732623),(1332,119311374590104),(1333,122056059527303),(1334,91277847448039477437923375),(1335,1932160244524965910),(1336,122058072891539),(1337,9187577528183787217046),(1338,999917878961627271),(1339,100616455217266),(1340,6752323568832181616776),(1341,122058140213395),(1342,1071953480082702475),(1343,122058072866969),(1344,71335294344913888814252206),(1345,138553297944777),(1346,122057535963281),(1347,9335151500564001693844),(1348,9298230999068712509610),(1349,14698274955),(1350,30790016876566),(1351,12618554848791562485782),(1352,1035946125889323158),(1353,1139547609687883890),(1354,1035946125889290374),(1355,166037731794982),(1356,166037463359530),(1357,1139541010403442861),(1358,465521978879489530049099808910),(1359,842273747646120104),(1360,1693419988130259000),(1361,118208037208198),(1362,9335174000970690699378),(1363,8338910223695174844530),(1364,6899911046515666509959),(1365,9335169523759611019379),(1366,999919527893614667),(1367,66498742205441671552966795),(1368,1121515066619011186),(1369,9335174026812368273522),(1370,1040449723772100783),(1371,11437499272096421175318),(1372,9187537021625127215218),(1373,136901614297260),(1374,6899911046513921441906),(1375,9335174026808475754610),(1376,9335110950026084720754),(1377,824254950418882710),(1379,9187537010630480781426),(1380,14630608971),(1382,1071953480081825831),(1383,589330187723269991831885168778),(1384,175925887361056),(1386,139104664068210),(1388,428),(1390,136905640812658),(1391,623987674079266906143974391953),(1392,102814740095037),(1395,8781442908838773768327),(1396,96217603448967),(1398,86322065850502),(1399,6863017558368784269427),(1400,98967926202513),(1401,122057535996049),(1402,8781708621766947094667),(1403,8781708649254805168267),(1405,1914089222441812010),(1406,122056327962763),(1409,24696913937),(1410,413),(1411,381),(1412,68727262240828),(1413,86321931640974),(1416,4026990624),(1417,432),(1422,851283145454321821),(1423,175925887434799),(1424,166029410222094),(1425,166029410254886),(1426,61479310120983581885907971940762877992),(1428,13355924648405873582125),(1430,950361788171845811),(1432,1071985917487882413),(1433,11585037196439035723823),(1436,139104060121269),(1438,12683960352),(1443,1360113478899417105),(1444,1135011022027235484),(1448,1071953479478657070),(1450,13208332681419566800943),(1452,1396207703839670327),(1453,1121524415823511724),(1457,9187577548526832779416),(1459,8781492448434943303822),(1460,139100906021032),(1464,8634098644228005576842),(1467,134702188167317),(1479,134702188298408),(1487,1071983716048068679),(1489,1040455773703315625),(1494,84672462856327),(1495,1121530463137374361),(1497,86321730297995),(1498,13355924648408021164079),(1499,111829881506892948957519927),(1503,1425457)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5644e285071481 0x5242f982c1058a 0x26d40f485170296 0x1c4004869b054e) (w 0x1bcc58149b580e6 0x26945828665146b 0x24068869b136a 0x1b3a4dac07300e2)) (q (w 0x20ec36c8945121a 0x17c34d89a50546 0x1cc038800901a2 0x105e2438416921b) (w 0xb0c05089ef02b1 0xa8c47382a5058e 0x50a050c0d1000e 0x27ec1fa48e781a2))) (q (q (w 0x121c3678349128b 0x5dc36c88e713df 0x7a24fdc0a102b6 0x145c413869b0296) (w 0x22ac4e641e982b2 0x121c36986cf0c4a 0x1b6400288e7090a 0x7a436d80d113b6)) (q (w 0xa9c16482c302b2 0x7a6050817702d6 0x164c369841b1069 0x10fc36784850c62) (w 0x20ec45a8a91028a 0x27ec25d81e910f6 0x34405081770db2 0xb240a5884883d3)))) (q (q (q (w 0x7a60f4806f121a 0xc2241ac1050291 0x1834362811f080e 0x1b4c1eb87570c7a) (w 0x1cc4d344078dc2 0x101e20386ac9093 0x22d621e876b05ed 0x11fa473cac912c9)) (q (w 0x2124004446788ce 0x2436088811508ff 0x16624d3c2af0765 0x166626986d30f12) (w 0x16ec1048a0f13fd 0x11fc0698487028a 0x178a23fc849121a 0x11fe486847f090e))) (q (q (w 0xc03881c90d6d 0x1dd400448498a2e 0x20c23bac4871412 0x90c1d948318486) (w 0x72424c89d6921b 0x9745308aa693b7 0xfd42458afa84bb 0x27fe2fb8b1293f7)) (q (w 0x282636484470d8d 0x62e294818b0a4d 0x236a1f0c91b07c1 0xe6c35a48db82aa) (w 0x1f821cdc6c90d8e 0x246e589861b149e 0x23ca507c8870011 0x90c37a48f3910e))))) (q (q (q (q (w 0x270c2a683ce8deb 0x29860dc88e49483 0x10fa562c0730d65 0x24ae4958acb8c62) (w 0x5bc28c822f13cd 0x2b4e10a85de93cf 0x84410788131139 0x1b60ac8af100da)) (q (w 0x151244ec2391385 0xc145884ad78786 0x2c14332852695b7 0x1b0636086bd09f6) (w 0x176a571c3c9105d 0xbf45884ae58606 0x2be63ae87e095d7 0x290c3e1c7c30da5))) (q (q (w 0xa44007828e95f7 0x2bfe2648780801f 0x1b0a3cdc3650f35 0x1b0e1d9892b0486) (w 0x2adc35180eb1255 0x2c0636787b3111a 0x33c07481010a49 0x2b6431a863f021e)) (q (w 0x108c20f86d30792 0x118c23686cf0d4a 0xcb2080c46d1312 0x14ec11f82dd042e) (w 0x10fc0fe86130ce2 0x1d141258489160a 0x41409d806f0d66 0x1b4c2318009147a)))) (q (q (q (w 0x1b6c28a88cd1766 0x52c34a86830db2 0x2ec07286d30792 0x1ae408080b701c6) (w 0x1b3c35286c51602 0x269a080c46308da 0x19c51686b90f66 0x15bc11c810900d6)) (q (w 0x19ac1a842178296 0x2944547423f9326 0x26844c18acb16c6 0x2dc04e823f01ae) (w 0x4242b782170276 0x40436983c90632 0x1b3c231846d0d4a 0x85e3f488048203))) (q (q (w 0x283a11fc0d31321 0x90c10b8917090e 0x1ae210bc487055e 0x2614362821707ee) (w 0x40435284870296 0x2f43614101949e 0x14544e78af4842f 0x240aa818102fa)) (q (w 0x92e3c880f682fb 0x2d416ec0990a95 0x2d61fc828116ee 0x11221fbc54d1139) (w 0x221a1e3c3c707ce 0x25c12f4525890e 0x9ce17a812b04e6 0x9fc07b813515bd)))))) (q (q (q (q (q (w 0x121405789330ada 0x2964585806d0b1e 0xbc2dc859300de 0x15cc05a80f680db) (w 0xcfc4098a310186 0x164c01784a90782 0x1cec43c40b58b1e 0x92c09d456d8192)) (q (w 0x3b414088c48497 0x2d404140ed87f2 0x8440f181e512ea 0x56457887bf041e) (w 0x15b42dc859314b2 0x3b407d8033018e 0x163c017806f0496 0xbd424284068067))) (q (q (w 0xcc13a893304fe 0x1bc2c7824b026a 0x1f545ad4033805e 0x1ae205acb630b1a) (w 0x1b3c21f86310a5a 0x78e10b86b881db 0x275c0ac80490931 0xb1406481770ea6)) (q (w 0xbc24385b9119a 0x2edc338843e8093 0xb0402442178912 0x56c45c40498d72) (w 0x2dc1478bb70276 0xecc2e4867101fa 0x90c243843f089e 0x121c36782a7060a)))) (q (q (q (w 0x121436986e10092 0x1262024c6c50d4a 0x8441068a67037a 0x26b435c41bd8b72) (w 0x17240de815b0497 0xbc2438159087e 0x10fc2e4824a84ff 0x254c59884988497)) (q (w 0x92c0ad82130966 0x7ac2d785b30b0a 0xce401784850b72 0xb2c15382c904fe) (w 0xb2c0ac82fd059a 0x2b34171424b859a 0x183435c8243135a 0x2b4c21f83d70b92))) (q (q (w 0xbc15385b90496 0x12436286a50592 0xb7c0da86b88497 0x1bc2ef86d30a7a) (w 0xb0439a87d908c6 0x85401782a7090a 0x29740f38aaa836b 0x6540da82d102b2)) (q (w 0x6f40ac41b5805e 0xa06162827f82ee 0x25f451c84e71555 0x16e414082d11746) (w 0x243ff849e858b 0x295425b80730272 0x63c0ce819b0422 0x16e434682d1063e))))) (q (q (q (q (w 0xb14140802f090e 0x206a0cec02f090e 0xa062dc820d09ce 0x212a162c3eb07b1) (w 0x83c36b84e709a2 0x16e40538137020a 0x5f40618487090a 0x121c3e4828102f2)) (q (w 0x5f60ab8155005e 0x16e409b8627159d 0x9e4162817c8503 0x1cd413d826f1672) (w 0x6d40ce82c104ee 0x1a9424386cf090a 0x12602486c50496 0x2e8c4be81c70931))) (q (q (w 0x4443b5417d832a 0x27840e3849902ce 0xbc2dc82cb0f46 0x1d4c1788784833b) (w 0x83c5a48742836b 0x29840ac424b931e 0x4d409b81b50496 0xbc0be85b90212)) (q (w 0xf241a841b5833a 0x184c2db42798da6 0x9e435c828f0bfa 0x1bc0de814902b6) (w 0x1e54125898b0646 0xa9c24285b916d2 0x5f417d823905ee 0x1b3c0da802f033a)))) (q (q (q (w 0xbc0be85d5090e 0x6f60da82f7033a 0x6f437d81e702b1 0x674017817d05ee) (w 0x5f40ce898f036a 0x12602486a5005e 0x15c40bc80290049 0x5f6017806f0276)) (q (w 0x1f4c05482a90d0d 0x273434d822b044e 0x24b41a1834502fa 0x18c43098665016e) (w 0x1ae421f8b051256 0x26dc36782d90936 0x1b4c0178577090e 0x1b4019417d890a))) (q (q (w 0x1a6c11588c68067 0x164c25d8033139a 0xbc4db817d0836 0x126403986d48067) (w 0x24a433483670ffe 0x259a036c02f090e 0x1c4c24c417d822a 0x16e4039816702f2)) (q (w 0x79c5118236833b 0x16e4389820d00de 0xe220dac02f038e 0x5bc0ac8797086e) (w 0x86c17d8097036a 0x2408880c312fe 0x121c24285b9038e 0x2da42fa41b5805e))))))) (q (q (q (q (q (q (w 0x81c4bf885705fa 0x30c09d802f090a 0x206c0b780090222 0xcc0ce81b50932) (w 0xbc4db817d090e 0x5f451280088067 0x215c4bf419d805e 0x1bc10389cf0292)) (q (w 0xbc0b78179033a 0x2c43e7896a833b 0x3cc08482ef0f22 0x5c09d81a30672) (w 0x275c108821300da 0x299c40d84b90042 0x12142dc8499033a 0xcc243802f136e))) (q (q (w 0x258c03685d4802f 0x4dc0da81490fb2 0x1c4c106807300de 0x5c0e380330b72) (w 0xce01789b702fa 0x164c32f8b691271 0x240da897f0b1a 0xcc0b784a902f2)) (q (w 0x121400b81c7141a 0x1a9401789b702fa 0xc0459240178092 0x1b624286d28067) (w 0x2c636289e30d59 0x15342c684bb0f71 0x854582882f0cca 0x56c40b419d8d36)))) (q (q (q (w 0x17f43368727176e 0x1b7c3ae832d0c26 0xf2401785b9033a 0x67610a86b90486) (w 0x6d62d781eb046d 0x6d40dec54d105d 0x85c35c41b5917a 0x1b1424386cf00da)) (q (w 0x12401789b7002e 0x90c1e481b501c2 0x67418286e105fa 0x1b1402489b70d72) (w 0x38400b86cf00da 0x220cec487005e 0x5c36241b593b6 0xb419c421781c2))) (q (q (w 0xb607b80f9015e 0x19d44968b9f0a75 0x90c17485cf0c6e 0x89e1e4841b0d72) (w 0x25408e802d0369 0x3f4025822701ee 0x26dc24285b90276 0x38400b86cf0092)) (q (w 0x80c0d1806d090e 0x6d2016c02f040a 0x85c01680c3018e 0x121c2dc819d0406) (w 0x68c058402d805e 0x2dc41886b8833b 0x56c0708049136e 0x121c06180c7036a))))) (q (q (q (q (w 0x5c362802f0b72 0x16e453e420581c2 0x2405680b0842f 0xbc01680f7042e) (w 0x38400b806d0092 0xa407c42278346 0x1cc0bc8211005a 0x384024802f0b72)) (q (w 0x89e10282270497 0x3dc02580950011 0x92c113806f0276 0x8140708049005e) (w 0x2408280b0812b 0x12da025c1a30096 0x1bc10380f3006e 0xbc2dc8b0b015a))) (q (q (w 0x5c0ce806c8163 0x2c400440f781c2 0x226c01680f7042e 0x121c00b87ff0096) (w 0xbc04a820500da 0x21da025c0e10092 0xb4578802910b6 0x12c03981790422)) (q (w 0xbc2dc8485040a 0x12e07080170092 0x1ab204acb0b15d9 0x2c636286b915ca) (w 0x25609d80fd012a 0x3de36287c30161 0x106c495419d890a 0xddc2318680840b)))) (q (q (q (w 0x1ec00480510252 0x1b3c1e4820514ca 0xbc2dc820f090e 0x30c09a819d015e) (w 0xb45788095016e 0x1b402489b7041e 0x12c1c980e1002e 0x2203dc5b9005e)) (q (w 0x4e43d58071015a 0x2c204ac02f00de 0x25436286ad01fe 0x1ec037802d12fa) (w 0x26dc036804b0726 0x3840178049002e 0xa9c52f40178b72 0x8ac58187d30976))) (q (q (w 0x1a6c016cb050cca 0x9bc23740498296 0x16e40bb87c714aa 0x1b624386ce8097) (w 0x1a6c05b8061098d 0x7d43778b131312 0x256024814b00f7 0x12e243804b04fd)) (q (w 0x26d4244854f0dc1 0x1f1c108804b1746 0x1b4c36f86b302ee 0x1aca058c4850b72) (w 0x25405888f10096 0x5c242848700da 0x1a6c01680ec812b 0x25400b814b090a)))))) (q (q (q (q (q (w 0xabc305402d890e 0x52c35286b90d36 0xb420d80ec812b 0x2c62428487002e) (w 0x12e3e382c70095 0x12c242807b0d65 0x10ec20d814b0162 0xb600b8487005a)) (q (w 0x12e01681f50465 0x12600b84870091 0x5dc318871d01cd 0x3b421f84bb0fa6) (w 0x52c46386d30d4a 0x121c24289cd00da 0x1acc0168215002e 0x22016c0490096))) (q (q (w 0x59c00440499162 0x9440248499112e 0x16e4578817d0626 0x26b43504049805a) (w 0x10fc0f1815b0b92 0x294435c84991036 0xac03f404b8d9e 0x139c3de88951016)) (q (w 0x240bc839302ce 0x16e4578869f0096 0x3dc082810700de 0x12142438017005a) (w 0x2427383928057 0x80c452889480f7 0x24d42d7807b12e6 0x41401588970ad6)))) (q (q (q (w 0x4ec07b831b020e 0x16e457884850092 0x12e2015c02d00de 0x22dc101805b06d2) (w 0x8b42dc8a890f32 0x68c20286b88093 0x1ee2dc80090726 0x1b1203fc1790011)) (q (w 0x424083810500f6 0xb4037813b01fa 0x1b841d886ac80f7 0x854015807b149e) (w 0x944004402b802e 0x24840ac896b0626 0x121407b878d16ce 0x1bc2dc820f0346))) (q (q (w 0x1bc4a5813a80f7 0x279c01583d500f6 0xcec396402b805a 0x22ac01c8a1f00ba) (w 0x8202ec3d50422 0x80c0e380218932 0x17457880f70436 0x279c03785b9090a)) (q (w 0xac4dd8135005a 0x8202ec017090e 0x86016806f140a 0x1ee35c824308f9) (w 0x294403d40b18836 0xfcc370407b8d8a 0x2c403d87370d72 0x1b140d1848909ce))))) (q (q (q (q (w 0x24d2070c487090a 0x3de18d80ed912a 0x38440d8049114a 0x1214109802103a2) (w 0x5c01589bb016e 0x16e42438af100ba 0x86016822d00de 0x1224058c0b10d11)) (q (w 0x225c44a89730992 0x3fe18d856b0b62 0x2c624484a90161 0x10fc2e4874f0d81) (w 0x2c402484110976 0x8544dd80b701fe 0x80c0ad85b915e2 0x12c24489728093))) (q (q (w 0x1b14024869f00f6 0x2bc401082030436 0xb44f3806f090a 0xac4dd8135016e) (w 0x8602e8017090e 0xc6c09585a50505 0x2dc070836309de 0xe2404e8093026a)) (q (w 0x744242803900b6 0x1744f381590622 0x83c1ea88ab01be 0xb403785b90042) (w 0xb4c243802b1376 0x13240764049802e 0x12445b84110636 0x16c18881d101c2)))) (q (q (q (w 0x37c455803902b2 0x17401083d5041e 0x279c01580b71376 0x16e4243848500de) (w 0xc2a010c02d002e 0xf245db84890f66 0x90c21f86710d46 0x5c36286cf0d72)) (q (w 0xeca015c487090a 0x90c01580398f66 0x121c36786b90d8a 0x118c139402b802e) (w 0x3a452782fd01fa 0x202442c8b1f0e3e 0xf244958423083e 0x2c4c30d8ad90c7e))) (q (q (w 0xa4c0b083b3048a 0x1ae421f85c9017a 0x1a9415786d30d9e 0x5c24286b90056) (w 0x8601086b3090e 0x1b7c58f8667079d 0x20aa015cb130c36 0x1b7a015c02b0202)) (q (w 0xae528802b057e 0x19fc15f87090dc1 0x1b3c01586df087e 0x245b481ec8057) (w 0x27540d1825505ee 0xb640a985711646 0x56c0bd8b130bee 0x5c010802b1142)))))))) (q (q (q (q (q (q (q (w 0x12244074049890e 0x7ac1bb84f10e3e 0x12e0d183c91662 0x101c51980570a35) (w 0x12245b187d512e6 0x121c417853b0a9a 0x121421f867102a6 0x2dc0758a8e80bb)) (q (w 0xb6c14f868f163e 0x1b6c025805d0472 0x1b1459181a3035a 0x18fc338861b0bee) (w 0x2b6421f8b130c6a 0x55c0248aef02b6 0x5c01586d30792 0x121401085b9090e))) (q (q (w 0x4042d9404980da 0x286c17e86e10a0e 0x12e110882b163e 0x1b6c4eb81ad1531) (w 0x2334362804b0932 0x8400b84870b72 0x12e58985f70c36 0x42402c85a713a9)) (q (w 0x20ac58f8a4f05fa 0x5c589861b0096 0xa9c0ab8021005a 0x22842fd40498092) (w 0x106c120858e8097 0xcfc45b88fa80bb 0x2e3c2c785510872 0xa7c42084bb0992)))) (q (q (q (w 0x17454780b70e7a 0x18d40fa84b502b2 0x2aec1fa879315b2 0x121400b802b0092) (w 0x1ee2dc84870042 0x2a3c05b88f50e79 0x5cc025405d80ba 0x2aec03d805d02b2)) (q (w 0xac0248ad90c6a 0x5c242848703ea 0xc0da402b8042 0x1a440508abb0caa) (w 0x840bb8213090e 0x126016806f0b72 0x7244de88671351 0x564024893b0932))) (q (q (w 0x1bc4f386910426 0xb42dc848702ee 0xac35240218042 0x5e01080170d66) (w 0x8635985190b76 0x1f32015c2b1065d 0x2f430e402d960e 0x186c3818b1e8093)) (q (w 0x20ac359404b9626 0x1ee20d86aa80bb 0x296a050c4850ed1 0x13e429340b181ba) (w 0x386317858081bf 0x261a076c82915b1 0x3fe2888b13069e 0x26bc00481131591))))) (q (q (q (q (w 0x17c038807300de 0x40636d8ad90c5a 0x4041088b590275 0x4a621f85c90d72) (w 0x1224095c69909b1 0x2a41f3826a8277 0xb6584802d1622 0x2c420b3c92f0929)) (q (w 0x292c15382cd149e 0xbf45b483190996 0x4841e1873282f3 0x2b641d986350472) (w 0x1a94153819d817a 0x28741d288d310d6 0x1ae436781791526 0x20c0a541798836))) (q (q (w 0x17dc390833300be 0x92432e82210c36 0x2aec35981eb03e2 0xd940ce86b90bfe) (w 0x1afc1a086a50912 0xfbc37888d30d9e 0x162c153841b0852 0x13e436d855f1496)) (q (w 0x6d65498a1d074a 0x6d4264889515f5 0x2a4c23186c50da6 0x74624a872e836b) (w 0x55c1618aa91141 0x235c0c388d883c7 0x75c2f04187860a 0x7b6480864083d7)))) (q (q (q (w 0x78e0f188f902b1 0x96451f82dd025d 0x13a4004839d1502 0x1d144b98389147a) (w 0x11ea097c487013e 0x2c741b041f192e2 0x1c4c36a81808407 0x81648b87648303)) (q (w 0x28a210bc4cb1221 0x16e43b942278b72 0xf0c56581208467 0x1c8c35c80a7017a) (w 0x121c36789130b06 0x1d043d486da814f 0x6841fa84f302b6 0x10f42c386c5039a))) (q (q (w 0x26404b81251386 0x5542898473014e 0x106c3528a4f02a6 0x4e402f808706e2) (w 0x19c0048389026e 0x29a401a808500d6 0x121c432814b06d6 0x67435c40358b72)) (q (w 0xd452582a7058e 0xdc420d86a50d9e 0xd6359848710ca 0x1b644de89cb13dd) (w 0x12ec2c484cb0326 0xb1c52486b8812f 0x1b3c04b858d054e 0x2cc4e18239090e)))))) (q (q (q (q (q (w 0xd41f783e907e2 0x1a94359814b149e 0x1a641bc84d8806b 0x85c21185330db6) (w 0x272c0b080ef01da 0xecc149871d0472 0x20b4153818f0d72 0x1a9424386cf0b26)) (q (w 0x18d40a9815513be 0x17241eb865915b2 0xedc4634097887e 0x67c1a0805b0442) (w 0x1ae202dc4bb099a 0x16c41680970f66 0x52c52784870d9e 0x1b4c01a88030ac2))) (q (q (w 0x1c7407740358d66 0x1ae405e8ad90c6a 0x158423980b3137a 0x297c2c68a4b14d2) (w 0x6340ca81990b26 0x293c0a586a5006a 0x10e201ac4870d9e 0x2142c6836d0ac2)) (q (w 0x29641088191031e 0x16e40a5822f00de 0x84202dc035090e 0x8bc0378a59107e) (w 0x16e401a805b0296 0xbc4e78210806b 0x3ec07c80930b72 0x1d642c9819f0332)))) (q (q (q (w 0x16e01a82cd02a6 0x21403e83a311a5 0x16c017803100de 0x4e43534093806a) (w 0x97204bc02f139e 0x5b43b580090392 0x16e410887c11616 0x2660a98155090e)) (q (w 0xc8448983a7024d 0x25aa053c15302aa 0x8340d180a70466 0x2b401b81911496) (w 0x273c0398137012e 0x5241a087f10132 0x10d416685b90126 0xd402d8433005e))) (q (q (w 0x24e0648838806f 0x21241aa80250011 0x68c049896b1572 0x25c52582131616) (w 0x8bc0cb81990292 0x10d40178037031a 0x16e401a82cd00b6 0xc143704035890e)) (q (w 0x16e36280a9006f 0x16c0c081370f15 0x164c21a8355004a 0x65c0cc80930bd2) (w 0xd42438215031a 0x24e0178ab9059a 0x4dc04bc9270011 0x2484053c1c700e6))))) (q (q (q (q (w 0x3ee115869a81f3 0x26450f405b80b6 0x2660a9803100de 0xd442480f900b6) (w 0x24e01780931572 0xc7a092c16b0a69 0x2407985af015a 0x3e401281390a0a)) (q (w 0x64c52c835511a6 0x292c21a819f0332 0x212404989bf0abe 0x55424385b91572) (w 0xb34017812502a6 0x6640b388148127 0x157c52584330c82 0xb3424385b9137e))) (q (q (w 0x4dc04b805a81f3 0x1f04105806f00e2 0x16e401a896b0346 0x25e017809301f2) (w 0xe4c092c1a312d5 0x59e2dc86690ffe 0x68c17e857105ed 0x25ac054802505b2)) (q (w 0x10d40b3835500b6 0x8bc0cb81990b26 0x3e404b8215031a 0xb3401a84870126) (w 0x4344d94025805e 0x1c3a049c2fd0dc2 0x16e40b5829d04ae 0x12da04bc15302aa)))) (q (q (q (w 0x16e4163817310a2 0x248c52540a98996 0xfbc44440f98b7e 0x29a42dc879b0872) (w 0x9407c818f137e 0x240435f410d890e 0x43424a4167890e 0x2c42086c9bf02ce)) (q (w 0xbf401a816d854e 0x6064df83ef1526 0x194c10685d10d65 0x2a4c27382fd0302) (w 0xd42dc83ef0ff6 0x4342f3861702ce 0x26fc243802514d2 0x139c57585ae8303))) (q (q (w 0xa9c41586b313ca 0x60421c83711496 0x26fc2af8167021a 0x9401a84870b72) (w 0x59e24381ec821b 0x270c11c80390d71 0x12543cd843907d2 0xa9c36780250b72)) (q (w 0x121c2c38167031e 0x1a9402486d88303 0x121c36780250323 0x106c0c085e70d72) (w 0x606243802514d2 0x10e41b2866900b9 0x644265858d0ac2 0x1ae420d86a5055e))))))) (q (q (q (q (q (q (w 0x1b3c01a80250302 0x434370405d890e 0x2af409184948303 0x2a20cbc09f04ae) (w 0x121c0cb40a9890e 0x21402d419790f6 0x1c1c0c680858272 0xdcc1b582c7053a)) (q (w 0x25c117805a831b 0x16e445b8a330d66 0x10e40c6853f02a6 0x2a416381970ac2) (w 0x174243802514d2 0xb1c2c68035021a 0x214151409780ba 0x67c0cc81930782))) (q (q (w 0x2a40cb8097099a 0x121c534805d058e 0x1760868025006a 0x230c3f88a330d65) (w 0xb1c2c987590332 0x174086803502a6 0x25e1578ada810b 0x1b8435286b90d8a)) (q (w 0x71c3ac87e48153 0x54e0a985b9044e 0xbd410a813715cd 0x8e43e982fd0126) (w 0x54c36d80391612 0x1ae4157882b0d66 0x1b3c05481810d4a 0x174401854d010a)))) (q (q (q (w 0x16e401a8025021a 0x4944be4025890e 0x16741df869a806b 0xd410a822f0a52) (w 0x1d7434c83f50f26 0x56201ac1830dc2 0xfb42dc824712aa 0x51c33d4039890e)) (q (w 0x2163ae882a80bb 0x19603280630b79 0x24e132826d15c5 0x12541b8891f0a11) (w 0x292c3b1873110d6 0x16e42af897b052e 0x1cd405189ea8153 0x2b54127829f1386))) (q (q (w 0x49618b82f6821b 0x124c36e84c302b1 0x51e24280251566 0x27341bb883d06b1) (w 0x5644b0822d1662 0xd2424280250b72 0x121c36781470db2 0x127438d878282a7)) (q (w 0x163c25d80bd04de 0x2b7434486a50912 0x1b3c35c8ab10706 0x54c2428025090e) (w 0x1b3c0a386d90692 0x157c4b54181890e 0x2d9c32285470346 0x16e40ac89cd15e2))))) (q (q (q (q (w 0x60e24a8485004a 0x60c56e83ed0a8d 0xd2431283af00be 0x1b6c1bd84950db2) (w 0x121c36783f50e72 0x137c44b813a8307 0x2b742c7826f04ee 0x1bc34d413b8db6)) (q (w 0x12ec2548b030426 0x1a620c6c5b90b16 0x25bc0d1818d0abe 0x1b6c1bd848909b2) (w 0x1bc5788632831b 0x68c43a83930d36 0x63439f896b0d32 0x19643c981830276))) (q (q (w 0x1b6c1eb83f506f6 0x12142dc80250302 0x8c438289cc8277 0x2dc20083ff1126) (w 0x121c40d815b0526 0x1e4199418186f6 0xdec44983af00ee 0x2c4c30d83f50e72)) (q (w 0x18f40c086da80ef 0x1e621f85c907ae 0x23c02082e10365 0x10041fe83b30462) (w 0x23e1eb863d0696 0x233c131851d0af9 0x1844107867715e2 0x1dc1c7805f0d36)))) (q (q (q (w 0x7640478893075e 0x16e426c896f0346 0x1b6c1bd86df03ea 0x10fc33f83d70cb2) (w 0x28ea047c3f50e72 0x68c26a820f042a 0x9b42ef41818b72 0x13f42908aa10b8e)) (q (w 0x13741ca86230566 0x18941d7805f0302 0x122403c86d90692 0x193c3c98739011e) (w 0x10fc1fa837b0cfe 0x1b7c20e84210db6 0x191c1c6861080f3 0x16e424484910c86))) (q (q (w 0x2c2c203408f89a6 0x2e3c5788009113e 0x190404180290062 0x13c19f839d0702) (w 0x13bc27887eb0c86 0x209c24384850072 0x20da014c5b900de 0x20e36f803190de)) (q (w 0x124c36c83490061 0x1b3c242808f0052 0xa62438a510dbe 0x83c1a482150ac5) (w 0x122424984e70db2 0x13e403786df0b72 0x102c2d886e08063 0x8e4492854113d6)))))) (q (q (q (q (q (w 0x1ab45858aa7132a 0x1b142428a5113c6 0x240c553408f890e 0x25cc109800702b6) (w 0x10fc04785c90346 0x1bc01480310072 0x1ae403c84850b72 0x21d2014c4870d9e)) (q (w 0xa434d83f50f26 0x9c008402989f2 0x202407a81650182 0x1ce435683af015a) (w 0x10fc1fa89e30692 0x81c0448a270db2 0x4e44b980090346 0x121c02f807300e2))) (q (q (w 0x68c0474011890a 0x1b14008802909e2 0x12142dc841b0072 0x1b7c20e842114a2) (w 0x121c36786b900f2 0x1b641a480828023 0x1e400884890926 0x1ae420d813b0eba)) (q (w 0x187a008c4870d9e 0x8c401d80278722 0x1074404862b01d2 0x18e2014c3c90842) (w 0x109c1d782310f1e 0x24c47b40319012 0x1c4c2ef85bd0d8a 0x57c0fc837d00be)))) (q (q (q (w 0xbb43c4815b0516 0xd6c24e84a106b2 0x10fc32785b906be 0x30405f83f50e72) (w 0xf2436c834901da 0x8e44a886c480e7 0x2b8c2b380fd0db6 0xf8c1f2853d0d06)) (q (w 0x30401480730062 0x1ce407680bd017e 0xfd41a4863d035e 0xf2400b86d907ae) (w 0x121c36786b90022 0x1a243ef80248023 0x180430184bb0c6a 0x1b644e583490526))) (q (q (w 0x1a9405e82af090a 0xa624386cf0d72 0xbf44318a1d0dc1 0x5741dc84f90bbe) (w 0x1fd4149852b0a4e 0x1a2425d8221111a 0x107c0148017004a 0x1ae435282af017a)) (q (w 0x1b3c35984850836 0x121c008802f14a2 0x4b2008c4850da6 0x41c3df8051070e) (w 0x6ec02b85b900e2 0x3f42704029805e 0x95c47e89d505fa 0xcb410a8a6280a3))))) (q (q (q (q (w 0x184c0d18289004a 0x2c142d4844f0bb6 0x28343d8896680af 0x64c45040718b72) (w 0x2882039c2c7105a 0xf4203cc159153e 0x145423d8493009a 0xa34087404d8396)) (q (w 0x27fc3904083888e 0x2b60bb8a76811f 0x3d63bc889f05ad 0xeca087c1090ff1) (w 0xfb2096c3cf07ee 0x145c413415f890e 0x51e00b81468303 0x1baa0c1c48712f1))) (q (q (w 0x1bb435e86c91346 0x64e1e9845a831b 0x6662f288a30f0d 0x121c24a85431101) (w 0x68610f8b46833b 0x214c161883b12d1 0x219c3a941b391d6 0xa7a0e2c7a5038a)) (q (w 0x72612b89fd085a 0x1a402a850d03e5 0x2b5a02ac1bb045a 0x10417240698a9a) (w 0xc9c171404185c6 0x2c4c2e485cf156e 0x27ea0ddc243087e 0xd2431041cd8a3e)))) (q (q (q (w 0x7b62dc8af683b3 0x77e0ef81e705ed 0x130a0f9c9a91349 0x2bc410841f993da) (w 0x1f343cf8412840f 0x245c24388f28417 0x15c43f98008841b 0x149424382d90e96)) (q (w 0x85e2f88292841f 0x1b12113c9cb0a21 0xfa047c6db011e 0x19ca03ac0750906) (w 0x12c35c422d890e 0x211c36c85310097 0xc1410f82e70db6 0x17c37086c50d36))) (q (q (w 0x17b4359813f01fa 0x52428080d9090e 0x237c047422f80d6 0x8c624386b90a62) (w 0x3c40ac8541150d 0x8c41518825054a 0x121c03a8a75111e 0x52400d805f0006)) (q (w 0x19cc359869b043e 0x17ac280822f090e 0x36403585ed0292 0xea42da401b890e) (w 0x225407988550262 0x8bc0578a790636 0x2424217842b0292 0x1ac06c801b02aa))))))))) (q (q (q (q (q (q (q (q (w 0x17e420c40138026 0x50a00dc487082e 0x4e06c84870026 0x4c4e9806b0295) (w 0x65419c401381b2 0x17aa03ac2110426 0x4c00440f18196 0x16ac0a540f38efa)) (q (w 0x4f2078c0f301e2 0x293c0a480cb066e 0x1df4009848701e2 0x176a078c0130e92) (w 0x271c36d40f3861e 0x4c607e89e91422 0xc0c09885db0095 0x3c407e811d0d5a))) (q (q (w 0x52454286b30d8a 0x4fc52780cb090e 0x12e52780cb090e 0x52402580670285) (w 0x12e2438a4f0196 0x12a078c107155d 0x4c551411d841a 0x52c065848706de)) (q (w 0x28aa009c04b023a 0xc9c486404b8442 0x28c1ef411d8bb6 0x4c621888d48147) (w 0x52209ec4870831 0x52a108c013041e 0x4c1088501041a 0xa9c4c085928027)))) (q (q (q (w 0x87e28287fc8423 0xba0b4c1691289 0x285a117c13f1136 0x241a0f2c2c303ca) (w 0x79428587a3115e 0x7962438b690b5e 0x9a118c1b90d65 0x202438f80e90206)) (q (w 0xd243ef80b90176 0x107c21180170db2 0x18b436983c90d4a 0x1b3c56c863f0c6a) (w 0x9940004027890e 0x28dc58881d9007a 0x2e405d837b14ae 0xd243ef86db01ce))) (q (q (w 0x1f5c36c8497128e 0x1b4c14286a5002e 0x6bc32c8ad90c6a 0x9c36286cf07ae) (w 0x294420d856502b2 0x1944ae4001890e 0x2024359809303b2 0x2ec2db87d31622)) (q (w 0x1f7c36d80e70172 0x5c36c85990692 0xf24352841f0846 0x184c56c86350da6) (w 0x1b1424386cf160a 0x121400086e1004e 0xd2400b86d88003 0x19607684870d9e))))) (q (q (q (q (w 0x2f4049c6d30792 0x1b3c35280010d72 0x192000c485090e 0x1b1403986b9017a) (w 0x1a9436980270792 0x121c52880010d9e 0x24a000c4850836 0x436786a501ca)) (q (w 0x1252000c485090e 0x1f8455f8027836a 0x2c14588861305fa 0x1d8c2af82a7052e) (w 0x106c475815912f6 0x121c5288001004a 0x171c232862280cb 0x1a1415d82b71116))) (q (q (w 0xc145828b110c26 0x5640e980650dc2 0x107c211841b11d6 0x9436986a50d9e) (w 0x1b142438a510002 0x2a6c50e40658022 0x26cc0b6407396d2 0x1b842b8810913fa)) (q (w 0x95c0ac89d500e6 0x4012841b11d6 0x19416c848714a2 0x132423440658022) (w 0x192039c8d50f02 0x1544414065890a 0x273c0bb87bf0302 0x2a0202ac5b903d2)))) (q (q (q (w 0x184c31d864d03de 0x24e3598493163e 0x2afc18e8027052d 0x1aca013c8d50abe) (w 0x26c403e40b9963e 0x16e40f489cf1156 0x286c10a80b901cb 0x184c01386e1060a)) (q (w 0x293c0ac8059160a 0x3ac20d88eb0296 0x401286a500ca 0x44362848714a2) (w 0x56408489d4804f 0x444758257149e 0x294420d8025004e 0x121403284870002))) (q (q (w 0x9e15387e08003 0xa54032c2390a65 0x1b6205cc16316aa 0x1b400b80e78d2a) (w 0x3ae24286d30002 0x612081c10d05ad 0x1c1c081410d8602 0x124c43381970b06)) (q (w 0x121c04f82570246 0xa5c24986f28207 0x153418286e10266 0x1b1430483cf1622) (w 0x2b8458841338dbe 0x48c37088670b06 0x409982570206 0x40e36f82bf01d6)))))) (q (q (q (q (q (w 0x48406780bb03f9 0xc142ad83c507ce 0x22640e740bb84da 0x285c3ee8571026e) (w 0x27c0e48081120a 0x54433c80bb0d8a 0x76c17e826d0b8e 0x18d431f8189042a)) (q (w 0x18241e787d31622 0x4369810315b2 0xafc24386cf01d6 0x11b435640818dbe) (w 0x20624280808177 0x124c37c833d0c81 0x2ed2067c485090e 0x17fc25886b30912))) (q (q (w 0xe3c1e541038b72 0xd742a2848906fe 0xd0c05588930786 0x1b6c564870d0206) (w 0x12ec2a686f3019e 0xf3c31686350cb2 0x121456c83d70c12 0x1b3c00086c50dbe)) (q (w 0xafc24286d3090e 0x1f2055c0eb0dbe 0x10c442819b032a 0x4e443381590396) (w 0x15bc2cd858313aa 0x2ac12b810f0212 0x3ac040814b149e 0x2b64537812c8087)))) (q (q (q (w 0x1ae415a80bd00fb 0x1b3c07580010dbe 0x1aca021c4870086 0xc541b0408193e2) (w 0x2d52081c2030157 0x10c352410f90de 0x29a441d8a448087 0x121c47588530586)) (q (w 0x93c43e412d8086 0x2aec0ac8add108a 0x4e624381b28267 0x1aca073c0e70da5) (w 0x54620984890d26 0xabc09087a10765 0x2b6431a86b9017a 0x10c56e812d0303))) (q (q (w 0x1b4c00080eb00da 0x173437d86b2825b 0x1b140da831d03ce 0x118c5b181e50926) (w 0x157c4bd873f0e62 0x6160218025090e 0x1a607480690b41 0xcfc25d80df0c85)) (q (w 0x121c2dc8641019e 0x8e438840cf8926 0x68c0e182e3025e 0x15342cf84f90ef6) (w 0x1e4c0348795019e 0x1864303863b0eae 0x88434786130c2a 0xddc36286b3060a))))) (q (q (q (q (w 0x124c2b4809f0d26 0x33e37084870b72 0x184c32b8151094d 0x37e36283050d1e) (w 0x10c243855f0169 0x129c244809e816b 0x33c32c86db01be 0x121c0c286e107ae)) (q (w 0x33e021802502b2 0xbf44d9823910c1 0x25c58883b30d8a 0x1ae437080bd055e) (w 0x1b406782cf016a 0x10c0758025025a 0x1a2036c4850da6 0x246a034c63b0eae))) (q (q (w 0x7941538495157e 0x157c4bd80a9052e 0x25e2438043004a 0x14447e83150f29) (w 0x1acc10a80e480a3 0x16c519872500b2 0x25c37086c50612 0x10c012813902b2)) (q (w 0x27c028849480b7 0x25c37083d700b6 0x9409c81590da6 0x1b40758043090e) (w 0x12435c405b890a 0x1b3c03680010db2 0xd02024c48700b6 0x16e54184790732)))) (q (q (q (w 0x163c3a8856101e1 0x1852036c04310f6 0x1d42034c61300d2 0x1b643d806d0166) (w 0x181c220874d0a95 0x24c30980690786 0x16c03682a7163e 0xddc36286b3060a)) (q (w 0x124c2b4809f0d26 0x6143708059090e 0x9409986d30272 0x16e021814b149e) (w 0x154182820b0d65 0x1b840a580430d8a 0x42438587e680d3 0x121c12b809f038a))) (q (q (w 0x1b4153814e8127 0xc1435984630442 0x24c362805500d2 0x614370805b0db6) (w 0x126c14281390266 0x52c02180250da6 0x60202ac049149e 0x1b4c021800115ba)) (q (w 0x121c367801700aa 0x157c18e855080b7 0x1b6a034c043090e 0xd0c03289dd094e) (w 0xa4c077812102b6 0xecc32c86050c62 0xabc1eb8b13087e 0x56416780690dc2))))))) (q (q (q (q (q (q (w 0x15435c87b300b6 0x1b4c00b8025149e 0x12436780430002 0x2efa02ac485090e) (w 0x14450d821501ca 0x2c4c30d83d70086 0x1a642cf40518dc2 0x1514362854d060a)) (q (w 0xf0c0288495013e 0x38c3ab86310d56 0x1b8430e83d7087e 0x56402c80970db2) (w 0x121c36780010272 0x293c0a580550da6 0x12424280eb004a 0x64435c40438086))) (q (q (w 0x121c36780010086 0x24ea000c6a500aa 0xb2450140439086 0x1c40648a008093) (w 0x1462428001005e 0x7b43d8881f046d 0x40648ac30b72 0x2b0c0ac824d0012)) (q (w 0x7e406680010192 0x40178017092e 0x15400880e680ab 0x121424386cf002e) (w 0x154123805080ab 0x5c24b8001005e 0x4434a86d280a3 0x2bba02ac6cf090a)))) (q (q (q (w 0xb2414e858d04ea 0x127436f815b0976 0x41a48959088e 0x10fc32784870d9e) (w 0x56c16488a080b3 0xd244ac84470dbe 0x1b6c36c878900b2 0x10fc32780010d9e)) (q (w 0x1460288487002e 0x5c36c848700a9 0x184c0c3401780a2 0x1461eb860d160a) (w 0x5dc160824f0539 0x269202ac0170002 0x234c57f405980ea 0x44bd89c5112a))) (q (q (w 0xc14016405b802e 0x157c55f81d080cb 0x1a600b84870152 0x117c56a82970b61) (w 0xcec1ab406d802e 0xeec0368235116e 0x5c24385b90926 0x1fba036c05502ae)) (q (w 0x30426281a90362 0x182418189e3089e 0x1b7c3e186db00fa 0x1d7436986c50d5a) (w 0x121c36786b9002e 0x1fc4cb40718022 0x2c2c2dc822f1766 0x49a03ec00100de))))) (q (q (q (q (w 0x241e180531066 0x2dc06381350242 0x5c0378b0b00fa 0x405784870d9e) (w 0xa043ae812880a7 0x18d403880530fb2 0x154008806d15b2 0x401785b902ae)) (q (w 0x2b44e7807480a7 0x42dc8177136e 0x5bc513406d802e 0x5c24385750776) (w 0x404578895680e3 0x1b14356814913c6 0x186c2dc8af90da6 0x14c03680711626))) (q (q (w 0x2203ec001005e 0x56458583d50052 0xbc4f3806f15e2 0x874196407f8002) (w 0x8ac1e784f90d32 0x1a6c3ae86df10ea 0x186c332807d00fe 0x440388b13160a)) (q (w 0x4017805300da 0x4064844c80a7 0x1d742f2406d802e 0x1b400886d90dbe) (w 0x2bc404c406d80a6 0x81a038c0170002 0x56c51a869b00de 0x12f458289ef0cca)))) (q (q (q (w 0x14c03686d90dbe 0x14e000802f0b72 0xf6c419889712d5 0x84c3d681a3000e) (w 0x12a44bb87d900de 0x1b74219858d02ce 0x55c5588add0596 0x401780170b72)) (q (w 0x26da036c053090e 0x118c57d407d8592 0x51c00b897b00b6 0x14c03e86c50da6) (w 0x1a6a02dc001005e 0x101c34c807f10ea 0x51c582866500b6 0xbc036815900fa))) (q (q (w 0x5c02980250002 0x4e4054815880b7 0x9400084870592 0x7e4014406d802e) (w 0x29cc00484070a7e 0x1b438b815910f2 0xb2409c80c903d2 0x14c0128001005e)) (q (w 0x15a014c05b002e 0x435687c30606 0x4430e86b90d8a 0x16c36c80530052) (w 0x562036c4870d9e 0x5c012806901ee 0x226c4e6835880d3 0xc1402b80fd0886)))))) (q (q (q (q (q (w 0x2dc03680690dc2 0x4ec30e86ab086a 0x18d401480110d72 0x1b141a48ad90c5a) (w 0x5c02d86d30db2 0x121c3678001005e 0x152449f402980a6 0x5c243831315aa)) (q (w 0x24088892680a7 0x5c0ac81b90726 0x208a02bc5b90e02 0x40a02dc0010192) (w 0x142a034c01702aa 0x1b600b80250abe 0x121c04f890f0929 0x25a400f407d802e))) (q (q (w 0x270c004882104fa 0x4dc09a821305e6 0x25440e386e50222 0x57c12984950246) (w 0x5c00084870b72 0x22443b787f8803f 0x1fe00b800104ae 0x1adc10980150cdd)) (q (w 0x77c0888137026a 0x6e403f82d10c8a 0x7c380800102b2 0x29c36a40158b72) (w 0x562049c017092a 0x204bc0170156 0x128c520409995d2 0x443ae87950db6)))) (q (q (q (w 0x94c02a80530926 0x4017801702be 0x15c36f86d30052 0x460148001005e) (w 0x57c24481790255 0xf5c32c86db002e 0x4014802f0092 0x26cc3e64053890e)) (q (w 0x14c03687950dc2 0x1b6c5648b050d0a 0x4402481470276 0xa4000802f002e) (w 0x200435c40118da6 0x16c36f81490d36 0x5c008802513ce 0x1b7a008c001005e))) (q (q (w 0x1e2c012805b006a 0x264380809712b6 0x16e4008810900d2 0xa4000802f002e) (w 0x3f40a98a428023 0x191403681df0f2a 0x540ac81b900fe 0x7c38086d3002e)) (q (w 0x401780290022 0x1dc36d40158b72 0x24c3ae869b0072 0x5c012807d00e2) (w 0x1b3c36c83490da6 0x4400f8701090e 0x16e4000802f0052 0x540848096802f))))) (q (q (q (q (w 0xbc008801f002e 0xc1a000c0290002 0x141446440118ab2 0x3a00ac43511a6) (w 0x1214000400f8aba 0x12442e286488003 0x5dc0f98058802f 0x9615f805c803f)) (q (w 0x7a014c00113e5 0x4423401f8a32 0xd601486b2805f 0x1aca01cc0010b75) (w 0x8a400740498086 0x10a007c30105fe 0x3c01540438a32 0xae52186d2801f))) (q (q (w 0x14e3698ac90e3d 0x20ec0ad82a70331 0x2c44ce8a2f1356 0x13d400740558002) (w 0x1aec12184770562 0x10fc2e48b050c26 0x15e0ee84da801f 0xaf41928a3b0a56)) (q (w 0x20ac02cc4bd0572 0x2864356405b8ba2 0x19e42be405d8002 0x93c03a40698b8e) (w 0x145c0ba8a0b0546 0x4011406d81ba 0x3144cc85a28047 0x1b3c210832a80e3)))) (q (q (q (w 0x8a419940758026 0x1f600089f880ef 0x1da03fc03f0261 0x12ec2c84077855a) (w 0xc142228b0911ae 0x87c21488d48127 0x5ac20782a2812f 0x23544b6890b058e)) (q (w 0x1f603e86b28133 0x1252053c8d100e5 0x1dda014c90b0052 0x41e9855f11a2) (w 0x2ae02886ec8153 0x16b2056c40b0dd1 0x15341e1885f08b2 0x69a057c5370a76))) (q (q (w 0x91411e81cd069a 0xe6c14a8a090982 0x1b2435a86c702c6 0x2ce21f864f0b92) (w 0x1aca05ac0e10849 0xe1422e40c58cb6 0x31e0008007022e 0x3b2066c0010eed)) (q (w 0x80400b80c10172 0x58c1a48b550356 0x193c589860509a6 0x123429d4017887e) (w 0x2be00080ae8173 0x33e3bc8b2d1215 0x14ec1e18aad10d1 0x376000843f0ce2)))))))) (q (q (q (q (q (w 0x50a06fc00108c1 0x40a240e18002 0x396000813e81c7 0x1d82073c0010281) (w 0x445440e98002 0x3be000893081d7 0x17b2078c0011335 0x453540f78002)) (q (w 0x40e00089d08203 0x29c208bc00114f5 0x447641218002 0x4a6000872a824f) (w 0x143a095c00115f9 0x422a412d8002 0x4c600085e2825f 0x1fca099c001145d))) (q (q (w 0x453f41358002 0x4e60008a18826f 0xf7209dc00115e5 0x434e413f8002) (w 0x50e00084528283 0x1d7a0a2c0010f6d 0x447f41478002 0x5460008a84829f)) (q (w 0x24f20a9c00108b9 0x44c2415f8002 0x5ae000819282cf 0x14f2000c00109c9) (w 0x90c057416f93b2 0x5d602f80e6815f 0x1aca0bcc5170d65 0x7d40e74181838e)))) (q (q (q (w 0x5de0bb86b2830b 0x1aca037c06f0d65 0x7d40bf41878412 0x6262f486b282ff) (w 0x1aca0c8c1f5100d 0x7d4453419392ce 0x6660fa87ae832f 0x1aca07bc0f70d65)) (q (w 0x27dc35941a9941a 0x6be50586b28357 0x1aca0d8c9cf0d65 0x29cc35941b38caa) (w 0x6e655a86b2836b 0x9820e1c1f51099 0x2a7435941c583ea 0x72e0fa886c838f))) (q (q (w 0x1aca097c1f5025d 0x252435941318262 0x73e0fa87e6839b 0x1aca0e8c1f5097d) (w 0x7d40a0413b8276 0x74e4a886b28283 0x24620a2c1f50289 0xeac35941d983ea)) (q (w 0x7760fa894c83b7 0x14e20a8c1510d65 0x1ac435941df83ea 0x79e0fa874683cb) (w 0x1aca0f6c78b0d65 0x7d422541ef8a5e 0x7d63ba86b283e7 0x1aca0fcc8b50d65))))) (q (q (q (q (w 0x7a435941fd9092 0x80e23f86b283d3 0x1aca0bec17d0d65 0x43594207932e) (w 0x26604c86b28003 0x1aca02ac0550d65 0xa4359401f803e 0x10e02186b28053)) (q (w 0x1aca058c0b10d65 0x1b435942099516 0x82e00986ce80db 0x4c072869701cd) (w 0xddc38f89408427 0xca427884f709f2 0x3f420286510346 0x18fc2e780b701ca))) (q (q (w 0x2b6458983b30cca 0x82c1588497160a 0x8545a8421d8486 0x18144d687d302b6) (w 0x1bc07d422f9626 0x21423b8179045e 0x2207dc2b1050a 0x31c4e080010be6)) (q (w 0x3ec009820b0f66 0x1c9c15883b3016e 0x31e1218b130c0a 0x3943ce80fd02dd) (w 0x3ec105821d02f2 0x181405b8727018e 0x90c58983d70766 0x1b7c14282b10d8a)))) (q (q (q (w 0x69410c81fa818f 0x12f458981690bee 0xbfc03440fb82c6 0x2c4433e8229044a) (w 0x1a61588b0508ee 0x1b3c3528a510169 0x1a63798068816b 0x5a62cb80c70d8a)) (q (w 0x30c07281511069 0xd2405a80f70012 0x82c15886d90de6 0xa140fe81690026) (w 0xa1404240b58dbe 0x1b620b7c0b502d3 0x5bc10586c501f6 0x1b7c05a80c709a6))) (q (w 0x1b1401b8b10816b 0xaaa01bc0b50562 0x13fc18285550aae 0x1bcc370894300ea) (w 0x184c332867d0d0a 0xdc14286c5160a 0x1bc6df016a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,10067435566),(6,6125540256393235927987932551790632),(7,69519949787682791498407968),(8,309521281802277603993387982900),(9,1761313),(10,76473745627640326176055410),(11,71028598223926864126599215),(13,8043748798918967836787),(15,1040432129304018990),(16,15503089710),(17,8486470663287348846742),(18,1441218405171699737),(19,1441254147756359712),(20,9335174024062179360814),(21,128657490935834),(22,4612226513062016286752),(23,1925351),(24,3858483556528270033699254185809302377705127942),(25,503638508511097502809358146676074482122792),(26,1925166),(27,1117021915640709175),(28,238),(31,121510666362994),(32,1414163272303001611),(33,74961924229784845293609006),(36,614090199095229364622322458670),(37,563008781253271599),(38,9298217486068189585522),(40,37783175091508114692096032),(41,12766128746954876444698),(42,487322569157760360045658084251689139626030),(43,37480722275687667914407976),(44,111225750742069999982583865),(45,111225750742069999982469152),(46,1139531116342099996),(50,4612226513062016278560),(52,614087777295513986038514507808),(54,71032324826547965316186158),(55,9731956782),(56,63145348102836856805096877026569584666),(57,9335174024612539990130),(59,175925551767584),(60,9334894775044209459368),(61,1540350376485249106),(62,1892398),(63,9335174017465445458034),(64,1058448727105191982),(65,6936868843000473018281953585455155),(66,136351656042528),(71,1053944570607689742),(73,792356888744470835226753851424),(74,100065759854639),(75,9335174026811630346354),(76,5132066192175863080629072191963182),(79,8338910223695779127410),(80,120409073827982),(81,981901281160552563),(83,9335174024612539981938),(84,9335174024062784168050),(85,623992506203507665308861448224),(86,9298194897142962077738),(87,7505118021741274460479367745593399),(88,7932937721840172687406),(89,4746653355894327899014987094810646),(92,111838699127129623132520498),(93,139103053766684),(98,15772377134),(102,9187577553474769576146),(103,76473745587089785239273586),(110,66194370739048437453832234),(111,120410617757850),(112,1228942),(113,10335993998),(114,1261718),(115,1261710),(116,12550611091),(117,1040450275608289415),(118,47834259308566),(119,12282183827),(120,1035946125889290383),(121,76169189527141825707958298),(122,76472896852210410891444338),(123,10268762158),(124,626472924144713527747822157938),(127,8486322008206633984042),(128,10268844167),(129,12282282131),(134,50180425797706665224329715836525076522),(135,463924643527843887),(137,15705268371),(139,12349530259),(141,1121499123834839191),(142,4243016879569996300310),(144,12282208403),(145,129205167079563),(146,1139513521673158810),(147,127005942538378),(148,828762947287335026),(149,10537279627),(150,12282110087),(151,126456119320623),(152,10335903790),(153,69521278376613707965841523),(154,10335953035),(155,12282183833),(156,1139531116342124698),(157,10335952942),(158,118211594469526),(159,70730241085215083955568755),(160,1035946124077326383),(161,12550643862),(162,1035928529475338287),(163,10537345171),(164,10470162465),(165,10201727009),(167,846779544618819726),(168,10067517486),(169,8080637785666051260531),(175,12282175630),(179,16980074653),(180,136343133216800),(181,990912328974418034),(182,12415631392),(186,1261583),(187,127005875298350),(188,16040943662),(190,842273195205484590),(191,1035920284480225327),(192,129205167022126),(193,75263971167721363864731762),(194,1053936882281431087),(195,131403116306478),(196,129203757473838),(197,911160140673584439623822999596),(198,792357796619918102712984354848),(200,1053958323831988271),(201,6899902023371278147630),(203,76473192009122788559372335),(204,569508639874070957905968783407),(206,70730536237639808068935794),(208,166029410254865),(211,32340684347767820887670790),(212,8670987648018592907310),(213,1099009712664231982),(215,968374537145081902),(216,9799065646),(217,828762946549137454),(218,9187577528183787012142),(220,1040449723772100654),(221,4243016879570600337430),(222,134697892593714),(225,9003065053097269018671),(226,569508639911113083534466506799),(227,465521978879489530048764035118),(228,846779546632380530),(229,1053936882281472047),(230,6936818045460759494702),(231,8633918497493259206703),(232,70729060223369592003510319),(233,1058448728715903022),(234,118209782366265),(236,76473192009125537338515503),(237,118207768829998),(238,166035919855654),(239,79168864116768),(241,1121499123834781831),(242,111834013960403865695830062),(243,69520134538887691735285807),(244,136901479784494),(245,32038784983802034270830602),(246,71031291678273249297186862),(247,1058448726903808046),(248,589330491615157065743772762226),(249,1053962169236185130),(250,968358592347521070),(251,6369444173129812637842476311650351),(252,6936818029516498550830),(254,1058472368484212782),(255,990912328102002771),(256,11437373171306787553299),(257,14429937710),(258,118209782194321),(259,71939720181057732524228654),(260,14697979950),(261,704545),(262,14429692049),(263,14429937809),(264,1121523864993972281),(265,819739804778512417),(267,1364621477110136854),(269,102816485294234),(271,9335174026811630264434),(273,1035927979517730863),(275,1035927973074952234),(278,981902925864427635),(280,102815948431406),(287,14429642890),(292,13355929156955920621615),(297,102816485367922),(299,102816619585650),(301,102816350888050),(303,819754100241612915),(333,1035948325248360595),(336,824256598410469415),(362,183623811153934),(373,9335174026812032729202),(410,9664135200),(411,80274080784518),(419,4612167954169078341664),(447,1630361895557357579),(453,1053962723422060682),(459,139100771664029),(461,7261682063565781206096727329161263),(473,30790016974870),(474,544983387359035417),(483,517967839459205205),(489,120410953375858),(491,416),(496,916113110199326002456767643697),(506,424),(516,4612172457219889520669),(517,68723436568618),(518,481918149437308975),(522,118761685926038),(523,118761685827734),(530,12618117929805699014681),(534,6936818045460558168178),(543,420),(547,517972787932479526),(548,63779392733266),(555,164378196393990),(563,563008783400542234),(576,100953940049995807582715918),(585,129208120270962),(587,15436898419),(588,15705333875),(597,68723436544032),(611,130872972157180921396854798),(623,134155586650226),(625,120409074057386),(634,66524144853024),(640,118210050629785),(641,7383589410300383433029353218596896),(648,26391433527334),(664,463901001410535438),(681,76473745533047689356681368),(687,139104933027954),(701,14429913271),(703,31133049948863736691679246),(705,842273745968218226),(714,1121523865061097589),(734,213856219643910),(736,213308745809960),(737,842273745229897842),(739,224853617901608),(741,648587072999219232),(743,3547451),(744,4026916896),(745,218256548134952),(749,517946946456313882),(750,3187043),(759,6973639401789924311054),(763,3547439),(770,3547447),(775,13208332681418425950255),(779,9335174024059965218930),(781,3547457),(782,56630755123222),(788,4464575984433455562766),(790,3514703),(792,3449175),(794,3514711),(799,3514715),(805,14698094734),(807,3449191),(812,3416427),(817,856725237389530740534217719834),(821,129205234262155),(824,3449203),(833,58830046847058),(837,16040910894),(839,1441278886632980512),(842,517970588104065111),(844,16913350765),(847,136351656902713),(855,1135035759427665981),(870,68726725247035),(872,9150620988539992203311),(889,16644882537),(890,4243233054552609906714),(891,5608355190593370316832),(892,8671014676764995158130),(894,3383599),(895,9335174027361251942514),(906,11142297321521979711530),(908,175925618925600),(912,11142315338119512449038),(913,842271545871089778),(914,68723436552224),(916,1441220604195176496),(928,3481903),(932,14698111110),(936,1040432681274458250),(938,2029367053930090143766),(941,16643465271),(942,16644489273),(945,1139547609419415666),(947,968376736503914610),(950,842267148361449518),(952,12550627462),(956,1139547610090455154),(959,3383631),(960,1139547610493419634),(964,128658296430691),(969,3481969),(970,138553096110173),(979,1918659564040838266886),(984,1071985919098314891),(986,96723216208173269390852128),(989,103366643605651),(994,119854485659731),(997,1396207697464320022),(999,9335151499467107565724),(1000,1657393389530382383),(1001,3758489632),(1003,1139513522344231051),(1005,130872972157213357795311663),(1007,12618090917005437362198),(1008,1441254145809383456),(1009,837770147146031219),(1014,8670811987839701573747),(1015,17833685210871661313736710),(1019,842273746773524594),(1021,139104060383445),(1022,1139547610761887858),(1030,120409141239986),(1032,1630371791766306890),(1036,8670811988389457387634),(1038,1032495794575179479080858001434),(1039,84672462856331),(1045,3758481440),(1047,63779392602162),(1063,76171514150199426809127027),(1068,1441182120482701337),(1070,486432744248049696),(1071,1139544861848600780),(1075,12282159242),(1077,76473745564587181741637746),(1080,950359589014364275),(1081,12415524896),(1082,24696946705),(1087,202317388120111),(1097,58829979648070),(1099,1139547610627408053),(1104,1121499123901980838),(1110,6899902032168378056819),(1111,121510397894811),(1113,32438814507037),(1115,76171108344370895630467244),(1117,26391433527310),(1119,131407344877615),(1120,131407546204387),(1121,842274297670320242),(1123,6979977264),(1125,6863013045421294633075),(1126,1040433780785995891),(1129,136903761952921),(1130,1139547609688113266),(1131,1441220604195176480),(1133,1139547610358931637),(1134,1139539913106481325),(1136,6936818044912748806259),(1137,1062978718233084019),(1138,9334894774494520754291),(1139,109417084888105861197488235),(1140,968376736504135827),(1143,15772475607),(1155,1121511768487010418),(1157,1139547610090717298),(1162,1139547610359202005),(1166,12415533088),(1172,1121523315305160857),(1179,842273747645841542),(1185,1693489814769680500),(1189,10537361542),(1191,648596970684858415),(1199,1121520564580032626),(1202,13356577745130109165642),(1204,981904030141407378),(1205,138554170359850),(1206,9335174018562608398450),(1213,1139547609687761010),(1216,119311441510457),(1222,6899906535768877908119),(1225,98416425255046),(1231,6125438744705404038538038238920710),(1237,7785363769252576936051),(1238,11437499272096421175334),(1241,10470006845),(1244,120410684416142),(1247,1139547609419292786),(1252,16912711741),(1253,126456051392551),(1254,1179729),(1262,1058472919313989746),(1263,9335174016363585175666),(1269,995415378779332754),(1274,6936818045460759527558),(1283,117276946601783268303298598),(1289,1044962120431878259),(1290,14429905050),(1294,1139547610761625714),(1305,138550947733536),(1306,202326784393233),(1307,111829881547431942942285874),(1310,121510666264714),(1315,15638143161),(1317,1139547610493157490),(1318,136349643120727),(1319,10470228001),(1320,136353804386393),(1321,8634112156672665083962),(1332,119311374590104),(1334,91277847448039477437923375),(1350,30790016876566),(1352,1035946125889323158),(1353,1139547609687883890),(1354,1035946125889290374),(1355,166037731794982),(1359,842273747646120104),(1362,9335174000970690699378),(1363,8338910223695174844530),(1368,1121515066619011186),(1369,9335174026812368273522),(1371,11437499272096421175318),(1373,136901614297260),(1375,9335174026808475754610),(1376,9335110950026084720754),(1378,9597673518),(1379,9187537010630480781426),(1380,14630608971),(1384,175925887361056),(1388,428),(1399,6863017558368784269427),(1404,11807033202148497391648),(1410,413),(1416,4026990624),(1417,432),(1423,175925887434799),(1424,166029410222094),(1425,166029410254886),(1426,61479310120983581885907971940762877992),(1428,13355924648405873582125),(1433,11585037196439035723823),(1438,12683960352),(1457,9187577548526832779416),(1460,139100906021032),(1464,8634098644228005576842),(1494,84672462856327),(1495,1121530463137374361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x277a03ac1470291 0xfa05acabf1562 0x87a04bc0970152 0x2a605a88d308e2) (w 0xa5410080c1133d 0xf40f540b582c6 0x31e36385310e2a 0x90c18080b51649)) (q (w 0x1dc4158269018e 0x2c1430982210ba2 0x19c458986050bee 0x21ac54940b5887e) (w 0x174441582fd054e 0x231c02b852681f7 0x165c14282110976 0x9a41108b050cca))) (q (q (w 0x15c05a86ce80af 0x15dc2e880771056 0x15e58286130b2e 0x28720a3c0c10b79) (w 0x174407d82fd0a0a 0xd42698057012e 0x22c22b4057806e 0xf400581d7036e)) (q (w 0x1c544d6828f0526 0x2c92045c1630a62 0xc044d682ff02ba 0x2c7c04586c70486) (w 0x69459240fb8442 0x22c58f416f85c6 0x51c2e0408b8442 0x90c10081a5052a)))) (q (q (q (w 0x22c15682a90d8a 0x58c2988715007a 0x5ba01ec22109a6 0x3ec19382ad0552) (w 0x134c01e86c70486 0x82c2cb80370aee 0x18142fb8b050c26 0x10fc3388b130b9e)) (q (w 0x82a01ec057006a 0xbac24486d9021e 0x15c01e8037050a 0xaa4063403d806a) (w 0x20ac11085d100ee 0x2c4c2fb8b050c26 0xa5400585bc80af 0x17040b185310402))) (q (q (w 0x10417181a5164a 0x3ec19382ad0552 0x2e121820b0442 0x128441784bb0b29) (w 0x105c20a83430786 0x2c4c3028295016e 0x1b82063c43f0c9e 0x1b1401e84d300a2)) (q (w 0x1b3c21880c680a3 0x1ba405a86a902c6 0x20ac2558859054e 0x90c58286130aee) (w 0x134c0288057016b 0x6c2028c03d006e 0x394073814b0186 0x176c07e80578276))))) (q (q (q (q (w 0xf436286e1060a 0x184c00540c780a2 0x173c30285f7160a 0x3ee21f86711626) (w 0x2e2087c0b701c9 0x17042de8649079a 0xaa40b181610b8e 0x43c1d98295055a)) (q (w 0x176c02081a501fa 0x90c07d83050816 0x18142e786710d8a 0x82c0638b13087e) (w 0xdc2bb84d300a2 0x14607e810e806f 0x80406080410b79 0xd2020ca07052a))) (q (q (w 0x1b1201ec03d1466 0xf41058035002e 0x1ca200bc6d9006e 0x186c30285cf03ee) (w 0x58414a4037860a 0xbc00b403d8182 0x1dc1548032802f 0x2ba019c82b0ba2)) (q (w 0x1b9a057c43f0ce2 0x11b457c400f801e 0x1b6c007848b015e 0x1b145828613050a) (w 0xaa41f040b9802e 0x11b405d87e11166 0x2e42bb8789015e 0x19c41218b050c26)))) (q (q (q (w 0x1b142cb8017087e 0x89417f87a6815f 0x1f4c5888165011a 0x2c4c30289ad156e) (w 0x236582861300ee 0x122c29d875d06fe 0x19c414286db001e 0x90c1eb8659087e)) (q (w 0x2344c080cc801f 0xdfc36783c30a9a 0x1e2451b853b0a6e 0x3c36d86d90da6) (w 0x10fc3388285015e 0x90c00b83d70cb2 0x42c079400f8d8a 0x118c0ff408d81fa))) (q (q (w 0x2594366853b06ee 0x23434c86e10f12 0xf5c32c843f0ce2 0x3c3628243002e) (w 0x23447380aa811b 0xf5c32c86c5001e 0x2dc08e408d802e 0x4fc07080ab81fa)) (q (w 0x4c10481130362 0x38405580e6815f 0x1bc4e684808157 0x2b6431680ab00be) (w 0x23436280af0026 0xc944d6408d802e 0x90c206816314da 0x14ec13384488157)))))) (q (q (q (q (q (w 0x2fc5918403034e 0x58c30784c10182 0x294c1cd86c90166 0x2c4c2fb82850d8e) (w 0x5c21f86710c9e 0xac404540af811a 0x2c1430986e30016 0x2c4c2e786050bee)) (q (w 0x23400b843f0ce2 0x3c10580af0b2e 0x1bd402881ba8017 0x82c057800b035a) (w 0x2c82005c08d001e 0x58c3078811075a 0x1b1c52986c90d96 0x10fc3278b130bee))) (q (q (w 0x23400b83d70cb2 0x2d40c6400f8016 0x5c5828613050a 0x146007800b011a) (w 0x90c0d680ab0159 0x58c020820a8117 0x1b8c0288037060a 0x3c121808b0dda)) (q (w 0x18142e7808d0016 0x2e00b8b130bee 0x54434d400f80fa 0x6c403a814a806f) (w 0xc340c5404180de 0x8843da405189f6 0x2c14309803280eb 0xce21f86710486)))) (q (q (q (w 0x16f404881bd0b5d 0x62c0b0803b09f2 0x1c6459187210b82 0x1994309822100ee) (w 0x6b458985f7160a 0xc0417f82fd0dea 0xcc03bc243081a 0x13d403b40338aee)) (q (w 0x2c14309828500ea 0x2c24d85970066 0x28cc3628017001e 0x5743d3400b801e) (w 0x2c8c17f8301017e 0x1bd4206803b0376 0x17dc36d808f035a 0x2c4c3028243007a))) (q (q (w 0x1b14110820b002e 0x225a005c00b001e 0xa143bc80cf04e2 0x1252007c00b002e) (w 0x81a019c00f00fa 0xb5201dc0b70f96 0x21d403083bd09ae 0x1a436f403d8342)) (q (w 0x18600585970d8a 0x8e426f854d1285 0x125400582b10766 0x2dc00b8b050cfa) (w 0x1b7c142804101c2 0x884113406180c2 0x1840d6828500d3 0x18600b86db0d8a))))) (q (q (q (q (w 0x1de0b4807580fa 0x17742e9848f1651 0x532045c5d70bb2 0x18c04587ef076a) (w 0xc0c17f8301007a 0x2c7c390815d02c2 0x126c15882211646 0x2c1433286130416)) (q (w 0x2b643168b130bee 0x1b6c0d683d70cb2 0x18436280750dbe 0x18600b80770016) (w 0xce03080170065 0xbf41818aa50d59 0x18e41585d1054e 0x88419682870a21))) (q (q (w 0x13e450e82fd1666 0x184c2e786590492 0x6b45828b1307ae 0x3c24480330db6) (w 0x1b14005801700c2 0x1d6c46b86e0801f 0x3c3628b050c26 0x192c0858a4e8067)) (q (w 0x26c1488239154e 0x10407080e7016e 0x4c00584950eb6 0x5c0198b130c0a) (w 0x38401d80e680c3 0x1a2c3ad80170082 0xcc589860500c2 0xee02586e08067)))) (q (q (q (w 0x3c36286db0066 0x2dc01b4033802e 0x8ec39483b30456 0x1a6437080110552) (w 0xec36d8b050c26 0x3c01985770db6 0x2e362800b002e 0x122007c2fd03bd)) (q (w 0x12ac02d40118932 0x2c1433286c50db2 0x20ac1508b22802f 0x1b6452886f68067) (w 0x2409586ac806f 0xe54281403b8296 0x14dc2bc887f118e 0xb6c3248661091a))) (q (q (w 0x17dc338800d0b8e 0xc0415e86130cca 0x2c14589843f05fe 0x3611085d11056) (w 0x20ac2fb82ff0219 0x6b41108b130ba2 0x293a024c00b0db6 0x9a4028404b82be)) (q (w 0x25a44f588d480a3 0x1d6439875080c3 0x36c14d874903e9 0x22e064815080ef) (w 0x232c0bb80770265 0x15203bc0b101b6 0x2c35c86d90536 0xa9c037833480ab))))))) (q (q (q (q (q (q (w 0x193c02a81b9003e 0x1dc0f486df087e 0x15600586b901b6 0x293435282bf0b01) (w 0x28d4379869b0116 0x1743e2406f8dbe 0x219c08289ab03ca 0x62437086ad0012)) (q (w 0x1a3c00883050606 0x1a2c0218177119a 0x1b1400586b900de 0x2c1433e86650c26) (w 0x154367843f0ce2 0x4e401385928023 0x1c942918092804f 0xf0c3a480270dc2))) (q (q (w 0x187407686d30836 0x232c3f180b70fbe 0x111c24e815b0976 0x1b1436c83490f12) (w 0x2b6431a8b050c26 0x2c35c843f0c9e 0x7a401a80210db6 0x1ae402a86cf0022)) (q (w 0x88426340118016 0x164006402180be 0xafc35280c90fb6 0x2c4c25582210d72) (w 0x174458286651056 0x56c09581dc801b 0x71457781710012 0x2c35c812111b6)))) (q (q (q (w 0x126c0178048804f 0x1ab400686df004e 0x17442fb82a70606 0x1b145198b131056) (w 0x262006c00b0022 0x4601a88db092a 0x60c036819d035d 0xf4c0118a9501e2)) (q (w 0x7e0d8801e8047 0xb1c4b6845101c9 0x25b2013c55f036a 0xa64021c0f916c6) (w 0x29403080270192 0x236c014849509be 0xe2013c0350abe 0x131c5894029917e))) (q (q (w 0x1ab401286a480ab 0x1a6c367820503b6 0x186c33e8a3500de 0xfd45898b050f26) (w 0x1b1400586b90dbe 0x19401a86da804b 0x15dc36280270dc2 0x2c35c800d004a)) (q (w 0x1ab410285ca804f 0x1b6c34c8ac90812 0x1b4c00886e1006a 0x36c0114011807e) (w 0x1b1401280270022 0x46006800b0d72 0x1ae400b87db1625 0x4411086c50016))))) (q (q (q (q (w 0x32401b40178dbe 0x1ae436f801701b6 0x28ca00bc0110016 0x44362800d00c6) (w 0x4603e800d802e 0x3424d80490d89 0x36006802f0022 0x2008c0b701d9)) (q (w 0x4ac025401781ae 0x94097800900ce 0x2c00686b9025a 0x10411086288047) (w 0x1b644e6815f00be 0x1ae4105814b0dbe 0x8e011800b001a 0x22c09d894b149d))) (q (q (w 0x56c5904025825a 0x17c02280090206 0x2c35c813702be 0x22013c3f50e82) (w 0x12e09080498256 0x12c0128027149d 0x2c00686b9025a 0x8844ee808e804b)) (q (w 0x17c466817b003a 0x3240af8009003e 0x52c0908137020e 0x2c00686b90292) (w 0x2200ec0250046 0x4dc0af8117008a 0x48401d401f8592 0x4b400f8a4f023e)))) (q (q (q (w 0x4a409381988047 0xb24064815f0366 0x52c0908137020e 0x2c35c80230292) (w 0x122005c00d003a 0x242a006c14b025a 0x21c41c5401d80c2 0x2c10d82fb0326)) (q (w 0x9e129800a804b 0x2a01dc3130015 0x60400540458382 0x12e391800a8093) (w 0x2a02cc1190015 0x424005405d822a 0x18e088800a80c3 0x2a032c2f30015))) (q (q (w 0xbe4005406d85ee 0x22e17a800a80ef 0x2a046c2fb0015 0x8c4005408f84ae) (w 0x24e12d800a8123 0x2a04cc2550015 0xc5c005409b837e 0x2b6074800a8157)) (q (w 0x2a057c7710015 0x1fdc00540b19032 0x2d60c8800a8167 0x2a05cc8dd0015) (w 0x64c00540bb92be 0x3360cb800a818f 0x2a067c1a90015 0x230c00540e9953e)))))) (q (q (q (q (q (w 0x3ce483800a81e3 0x2a07cc1c30015 0x73400540fb838e 0x4164fa800a8207) (w 0x2a083c5010015 0x7440054109839e 0x436474800a8217 0x2a088c1430015)) (q (w 0x48c005411591c2 0x4760e9800a8233 0x2a08fc1d90015 0xe5c00541218fae) (w 0x49e3dd800a8247 0x2a094c7ed0015 0x2da4005412b8cd6 0x4be450800a825b))) (q (q (w 0x2a08dc11b0015 0x160c0054133829e 0x4ee216800a8273 0x2a0a1c8ad0015) (w 0x170c0054147901a 0x53e472800a829b 0x2a0a8c1e70015 0x27c005416583da)) (q (w 0x5a60f7800a813f 0x2a0b7c7670015 0x2b0400541778436 0x59e0b3800a8303) (w 0x2a0c1c4e30015 0x7e400541898eda 0x636101800a8317 0x2a0bec17d0015)))) (q (q (q (w 0x78c0054191926e 0x65e4c6800a8327 0x2a050c0a10015 0x49400540818102) (w 0x1e603c800a824b 0x2a026c04d0015 0x83c00541998392 0x68c024896a8017)) (q (w 0x5e43d880ce833b 0x68406380ce8343 0x105448a80a2818f 0x31e24b80c68147) (w 0x33e04881930311 0x4fc4dc81870071 0x5f402c838b004a 0x20a062c18d018a))) (q (q (w 0x1b6c1a48a370792 0x19c435c86d90da6 0x31c367843f0c62 0x202062c18d018a) (w 0x2060fe8165158a 0x20407381130361 0x2ba062c0c500b2 0x10452780e701ee)) (q (w 0x4c4004404182ce 0x1a9405680f7015e 0x2b641a48635084a 0x1b3c35c86d90dbe) (w 0x19f403740f7831a 0x2c140c686cf0cca 0x34527406f81ee 0x50c04e80e4801b))))) (q (q (q (q (w 0x1640248081023a 0xe2c1e180828093 0x1e240be81a301ba 0x1b6c35c8059004a) (w 0x18d436c86cf0692 0x277a012c18d15b2 0x242c05583c300f6 0xb4370407b8176)) (q (w 0x940c582fd00f6 0x1bc2bb8ad90c6a 0x125436c80590d9e 0x960c680490db6) (w 0xe2c05083c30021 0xd240128003158a 0x1b3c02c86d90092 0x31c0404011831a))) (q (q (w 0xd424a801c804b 0xd6c1e38030806b 0x18fc06080bd017e 0x3b444986830c5a) (w 0x1a5436d8ad90f12 0x1b4c35c80c70792 0x6aa018c6d90692 0xe42af80350126)) (q (w 0x63436780110062 0xb201ac06f0aee 0x9403686db05fa 0x6343678031033a) (w 0xd4370806f0aee 0x26cc03840258022 0x1843ca802b02f2 0x18fc342802501fa)))) (q (q (q (w 0x1b840ce8ad9160a 0x4600886d3006a 0x119c36d402580ae 0x1b4c370800102d2) (w 0x3f403080af0d5a 0x4402080c5004a 0x33c0cb80e28003 0xa9c08b812f0362)) (q (w 0x2440c940119622 0x4417e806d0206 0x6ca008c00100de 0x2b140044025822e) (w 0x1f4c17e821501f6 0xa9c031805d1622 0x1740318025019e 0x4603780010022))) (q (q (w 0x8c00b801f0295 0x603780010022 0x2008c19f099d 0x5dc0ac400180fa) (w 0x5cc0974017829e 0x28f4471401f858e 0x64c02280b90a0e 0xae0228124804b)) (q (w 0x4f2016c0370dbd 0x35405a810d095e 0x174433280508063 0x284a01acb051056) (w 0x225a01bc17b06a6 0x554427403b8076 0x20ac153812f02fe 0x16c36f40418002)))))))) (q (q (q (q (q (q (q (w 0x12658286650db2 0x68c00481270065 0x42e882fd00ca 0x644a740338322) (w 0x39a00cc0e701ca 0x21643524057866e 0x186c00086b900b7 0x2cf404540659626)) (q (w 0x2e00586ce80df 0x34c54880a500dd 0x2c4c30d805a80df 0x5a038c6b900b7) (w 0x38c494894f008e 0x403280cb0862 0x33200bc6cf0016 0x196001800504be))) (q (q (w 0xbc01d8001002e 0xd4c06c801a802f 0x5c02c8063015e 0x6400040178d9e) (w 0x1d4200cc01f0242 0x2401b80eb148e 0x7c09086cf0062 0x40178039002e)) (q (w 0x6e0378142802f 0x1c406c84310145 0x68c00d8059015e 0x6e11086cf01fe) (w 0x164004822d01c1 0x1b3c06d8a1500ba 0x2c00b801b028a 0x68c08a400b8002)))) (q (q (q (w 0x8842e888bb05fa 0x3344c980e300be 0x1940008057000e 0x40402d40178002) (w 0x3f402c8663015e 0x2b6431f8001002e 0x97c007808a802f 0x253c4c980e28037)) (q (w 0x33400280318002 0xde000801b000e 0xbf408a81a303e5 0x5c01b805903be) (w 0x46c5d640178002 0x408f80cd0012 0x16e1538718806f 0x401b80630ea2))) (q (q (w 0xde00f8121005e 0x1d42032c05f1175 0x88400c8063123a 0x5c00f8121006e) (w 0xbc01d8b130c36 0x2c8a00bc00b0002 0x40a181a31396 0x19200ccb130bee)) (q (w 0x1b409980378346 0x884568806585fa 0x4589861b0032 0x154c08a4019802e) (w 0xbf415380690346 0x2bc0808ad11056 0x400c8b130c36 0x6600b800b07f6))))) (q (q (q (q (w 0x1a60a181a301fd 0x2c00080190445 0x46c071400b802e 0xca00cc11900ce) (w 0x2eb2019cb130bee 0x22fc00c803301ae 0x400b800b0072 0x16401280ae8033)) (q (w 0x3c095402580ba 0x3e00088bf0066 0x64007802b0325 0x2c01c88bf004a) (w 0x1aba005c001002e 0x2b4441586e100a2 0x2404e81110442 0x2c14332861b0212))) (q (q (w 0x2c2bb80011626 0x3e09a802f0936 0x97c00bc1570309 0x3c00281090286) (w 0x3e000802f026a 0x6600080310211 0x11c07180cb0129 0x400c80070286)) (q (w 0x50a012c02f001e 0x1406c80e3006e 0x960008221004a 0x68c027815312d5) (w 0x2c00c80070286 0x660178025001e 0x140a180170035 0x3c01780190006)))) (q (q (q (w 0x1942e840038002 0x1ac073400f8442 0x4094800f0012 0x3c0148000801f) (w 0x1c018400f8006 0x3fc0d18143011a 0x400782210006 0x141108068800f)) (q (w 0x4001800f000e 0x1e4e485d08007 0x4001800f80c2 0x1d400040038016) (w 0x22c04d80e8802f 0x88419882fd00da 0x7c00b8b130c36 0xa7a00bc0010006))) (q (q (w 0x6604c80d100b6 0x6e06b802101c5 0x2c4c30d8019002d 0xc02080030002) (w 0x4589801b0016 0x4005800f0006 0x22ec0d181428007 0x2e073805f0442)) (q (w 0x22ec01781a70db5 0x58c11e82210db2 0xa4c1d9815d02c2 0x22405686a5055e) (w 0x1ae458986050016 0x39c02f80e5016e 0x404057400b8002 0x5e0308149149e)))))) (q (q (q (q (q (w 0x2c06480230295 0xe001801701ca 0x200cc001010a 0x32440f401b810a) (w 0xafc01e86a50d36 0x41409586df0db6 0x18b42fb866505fa 0x2c4c582882b0ba2)) (q (w 0x64001800115b2 0x88402f8054803f 0x400f80d701c6 0x24742bd401f8032) (w 0x1b3c02980488043 0x18fc15385970ea2 0x8456c87d3000e 0x18c07e80010442))) (q (q (w 0x164030801900ba 0x2a001c003003e 0x32005c003002e 0x2c006c0ef026e) (w 0x22001c003002e 0x22bc03b400b80ba 0x16bc01380f309ce 0x26fc46a812d059e)) (q (w 0x5e175855f0ec6 0x29a00cc55f0085 0xabc546401f8006 0x84c002810a8043) (w 0x293c0a58061026a 0x542002c0030002 0x6040178abb10ce 0xc04781190002)))) (q (q (q (w 0x16443381388047 0x2cf409540258006 0x17ba013c013047e 0x38c045808d00be) (w 0x2a44563802b8002 0x23bc00082210026 0x4013800f0006 0xc47780970026)) (q (w 0x37c5638182804f 0x1ff4091847500b2 0x23042768a690ff6 0xe4175801709d6) (w 0x85c59140179566 0x1a9435c89cb055e 0xc600081830346 0x84c35287550d71))) (q (q (w 0x40188239013a 0x16407280b700b2 0x132c37c4031805e 0x11445b81590676) (w 0x7c424980bb0a2a 0xce28a8493009a 0x1a9435c89cb0041 0x1a010c10f0002)) (q (w 0xcc0108061149e 0xc01380170062 0x4c04240078002 0x1b4200bc0070002) (w 0x1c00b86cf005e 0x65404340078002 0x132c4e68a4b0336 0x5641d483a110ba))))) (q (q (q (q (w 0x16c44bd885f05fa 0x7c37f803f09f2 0x884009855f0076 0x5aa00bc0010006) (w 0xd1c231879500b2 0xf434d820d1366 0x186437e877f0f26 0x1b6c37088590c26)) (q (w 0x4c00086a50d72 0xa400380170006 0x62009c0070002 0xc000803b10e6) (w 0x4e0038013000a 0x88436d80350dc1 0x126c0078020802f 0x15dc0028013002e))) (q (q (w 0x20aa007c001000e 0x1c007869f000a 0x5b407840058002 0x7840e580e6800f) (w 0x940c181470162 0x14047800100b2 0x1bf454b400f8006 0x56c0b8861300f2)) (q (w 0x50400480b30e32 0x46400080db03aa 0xbc0018181011e 0x4011802f005a) (w 0x63c07a4013800a 0x2cc14f806316e2 0x40b780db0212 0x660018005011e)))) (q (q (q (w 0x3c40cc81730259 0x27c24a882b054e 0x1400080130032 0x2072009c00f0006) (w 0x185435686d31366 0x3f403082a70666 0x6609c829f0442 0x1b84047800101b6)) (q (w 0x64000401f8006 0x4c00186e1011e 0x1a00cc005001e 0x46424a8039095a) (w 0x35c09d886705fa 0x4c00f809f0032 0x3c0018005011e 0x293c030800c800f))) (q (q (w 0x2872002c005000e 0x26fc4ef812d0a0e 0x1e00280031562 0x360028003002a) (w 0x2a2007c3750021 0x25b2008c0050006 0x157c4698baf08d6 0x14001803b00e6)) (q (w 0xe9446987808027 0x2ac00e8a1d094a 0x3e40ac807f12f6 0x157c01c803b175e) (w 0xc00280010026 0x15dc24d80168027 0x6c000802f0026 0x2bc09a810a8027))))))) (q (q (q (w 0x1400180010202 0x1b844e687d0802b 0x45828665002a 0x2bc02b40158db6) (w 0x59c0a480178202 0x540028013015a 0x21c1114013805e 0xb3430b8a4b001e)) (q (w 0xe7c1d387cf025a 0x234c21986cf043e 0x440068007012e 0x157c00980050002) (w 0x401c88bf0006 0x22003c01b0026 0x12c002802b0186 0x40400581350006))) (q (q (w 0x41108005015a 0x1b844d981de8017 0x1c0058005020e 0x88c36740078002) (w 0x4c0058001000e 0x140568016800f 0x15fc03081748017 0x1b641108149139a)) (q (w 0x1c10586b90016 0x57a000c0130002 0x1740318009029a 0xc00080c90272) (w 0xa 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  intro h31 h32 h39 h48 h55 h56 h59 h61 h79 h80 h95 h96 h97 h112 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1155 u31 31) u55 55),Z2179,Z3577⟩,⟨Z402,(R u82 Z1334 82),(R u63 (R u39 Z2399 39) 63),Z3861⟩,⟨Z637,(R u32 Z1502 32),(R u56 Z2768 56),Z637⟩,⟨(R Z967 u81 81),(R Z1877 u33 33),(R (R Z3096 u59 59) u64 64),(R Z967 u81 81)⟩⟩,⟨⟨(R u65 Z129 65),(R u56 (R u32 Z1191 32) 56),Z2231,Z3639⟩,⟨(R u65 Z449 65),(R Z1391 u123 123),(R (R Z2619 u55 55) u59 59),Z3924⟩,⟨Z694,(R Z1548 u96 96),(R u56 Z2875 56),Z694⟩,⟨Z1021,(R u98 Z1943 98),(R (R Z3200 u61 61) u64 64),Z1021⟩⟩,⟨⟨(R u1 Z211 1),Z1247,Z2283,Z3756⟩,⟨Z532,Z1423,(R u56 Z2654 56),Z4049⟩,⟨(R (R (R u79 Z774 79) u80 80) u95 95),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2948,(R (R (R u79 Z774 79) u80 80) u95 95)⟩,⟨Z1058,(R (R (R Z2058 u103 103) u112 112) u120 120),Z3323,Z1058⟩⟩,⟨⟨(R u39 Z310 39),(R Z1286 u81 81),(R Z2328 u125 125),Z3817⟩,⟨Z565,Z1464,Z2727,(R (R Z4140 u48 48) u112 112)⟩,⟨Z934,Z1824,Z2994,Z934⟩,⟨(R u82 Z1107 82),(R u34 Z2125 34),Z3495,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1171,(R Z2195 u59 59),Z3591⟩,⟨Z406,Z1344,Z2488,Z3875⟩,⟨(R u79 Z647 79),Z1510,Z2789,(R u79 Z647 79)⟩,⟨(R u18 Z983 18),(R (R Z1900 u97 97) u103 103),Z3117,(R u18 Z983 18)⟩⟩,⟨⟨Z172,(R u56 (R u32 Z1200 32) 56),Z2252,Z3680⟩,⟨Z471,(R u32 Z1395 32),Z2624,Z3939⟩,⟨(R Z719 u80 80),(R u32 Z1620 32),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R Z719 u80 80)⟩,⟨Z1032,(R u98 Z1950 98),Z3222,Z1032⟩⟩,⟨⟨(R u65 Z233 65),(R Z1259 u17 17),(R Z2300 u61 61),Z3774⟩,⟨(R u79 Z544 79),Z1430,Z2681,Z4060⟩,⟨(R u32 Z791 32),(R u39 Z1763 39),(R (R Z2961 u123 123) u125 125),(R u32 Z791 32)⟩,⟨Z1065,Z2076,Z3333,Z1065⟩⟩,⟨⟨Z329,(R u18 Z1299 18),Z2361,Z3830⟩,⟨Z579,(R (R Z1473 u31 31) u61 61),Z2736,Z4157⟩,⟨(R Z941 u17 17),(R u98 Z1829 98),Z3003,(R Z941 u17 17)⟩,⟨(R u82 Z1114 82),(R u98 Z2145 98),Z3517,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨Z113,(R Z1180 u95 95),Z2205,Z3613⟩,⟨(R u1 Z424 1),(R (R Z1364 u31 31) u59 59),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3883⟩,⟨(R u79 Z656 79),Z1532,(R (R Z2802 u114 114) u120 120),(R u79 Z656 79)⟩,⟨(R u82 Z999 82),(R u34 Z1910 34),(R Z3121 u123 123),(R u82 Z999 82)⟩⟩,⟨⟨Z184,(R (R Z1230 u96 96) u120 120),Z2259,Z3719⟩,⟨Z501,(R u32 Z1401 32),(R Z2641 u123 123),Z3960⟩,⟨(R Z723 u80 80),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2922,(R Z723 u80 80)⟩,⟨Z1043,(R (R u39 Z1982 39) u55 55),(R (R Z3226 u125 125) u128 128),Z1043⟩⟩,⟨⟨Z244,Z1267,Z2309,Z3789⟩,⟨(R u79 Z550 79),(R Z1442 u96 96),(R (R Z2699 u114 114) u120 120),Z4119⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1781,Z2968,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1074 u81 81),Z2096,Z3341,(R Z1074 u81 81)⟩⟩,⟨⟨(R u79 Z340 79),(R u82 Z1319 82),Z2375,Z3837⟩,⟨Z607,Z1490,(R Z2748 u125 125),Z607⟩,⟨Z951,(R u98 Z1839 98),(R Z3015 u114 114),Z951⟩,⟨(R u82 Z1121 82),(R u98 Z2157 98),Z3539,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u56 Z1186 56),(R Z2222 u123 123),Z3617⟩,⟨(R u65 Z441 65),Z1370,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3901⟩,⟨(R u79 Z660 79),Z1536,(R u127 Z2850 127),(R u79 Z660 79)⟩,⟨(R u82 Z1009 82),(R u98 Z1936 98),Z3194,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1235,(R Z2271 u112 112),Z3725⟩,⟨Z516,(R u32 Z1407 32),(R Z2646 u123 123),(R (R Z4041 u48 48) u112 112)⟩,⟨(R u79 Z768 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2935 u59 59) u61 61),(R u79 Z768 79)⟩,⟨Z1051,(R u56 (R u39 Z2014 39) 56),(R u127 Z3260 127),Z1051⟩⟩,⟨⟨Z287,Z1277,(R Z2323 u125 125),Z3803⟩,⟨(R u79 Z556 79),Z1447,(R (R Z2721 u55 55) u61 61),(R (R Z4135 u48 48) u112 112)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z1795 u97 97) u103 103),(R Z2989 u50 50),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u18 Z1083 18),(R Z2111 u97 97),Z3471,(R u18 Z1083 18)⟩⟩,⟨⟨Z363,(R u82 Z1328 82),(R Z2379 u112 112),Z3849⟩,⟨(R Z616 u80 80),(R Z1498 u125 125),Z2753,(R Z616 u80 80)⟩,⟨Z962,(R u39 Z1854 39),Z3086,Z962⟩,⟨Z1135,(R u98 Z2163 98),Z3559,Z1135⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1156,Z2185,Z3578⟩,⟨(R Z403 u80 80),Z1337,(R u127 Z2420 127),Z3866⟩,⟨Z638,(R u32 Z1503 32),(R Z2778 u50 50),Z638⟩,⟨Z970,Z1886,Z3111,Z970⟩⟩,⟨⟨(R u65 Z130 65),(R u56 Z1192 56),Z2232,Z3641⟩,⟨(R u65 Z450 65),(R (R Z1392 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),Z3930⟩,⟨Z706,(R Z1552 u96 96),(R u56 Z2878 56),Z706⟩,⟨Z1023,(R u98 Z1944 98),(R (R Z3201 u61 61) u64 64),Z1023⟩⟩,⟨⟨(R u65 Z226 65),Z1248,Z2294,Z3763⟩,⟨(R u79 Z539 79),Z1424,(R u56 Z2664 56),Z4055⟩,⟨(R (R (R u79 Z775 79) u80 80) u95 95),Z1746,Z2958,(R (R (R u79 Z775 79) u80 80) u95 95)⟩,⟨Z1059,Z2064,Z3325,Z1059⟩⟩,⟨⟨(R u39 Z316 39),Z1288,Z2329,Z3823⟩,⟨Z571,(R (R Z1469 u31 31) u61 61),Z2729,Z4153⟩,⟨Z935,(R u98 Z1826 98),Z2995,Z935⟩,⟨(R u82 Z1108 82),(R u34 Z2128 34),Z3496,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1176 u95 95),(R Z2196 u59 59),Z3594⟩,⟨(R u1 Z420 1),Z1349,Z2499,Z3880⟩,⟨(R u79 Z648 79),(R u32 Z1513 32),Z2799,(R u79 Z648 79)⟩,⟨(R u18 Z985 18),(R (R Z1901 u97 97) u103 103),(R (R Z3118 u123 123) u128 128),(R u18 Z985 18)⟩⟩,⟨⟨Z174,(R u56 (R u32 Z1202 32) 56),Z2253,Z3684⟩,⟨Z472,Z1398,Z2632,Z3945⟩,⟨(R Z720 u80 80),(R u32 Z1623 32),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R Z720 u80 80)⟩,⟨Z1037,(R u39 Z1965 39),Z3223,Z1037⟩⟩,⟨⟨(R u65 Z237 65),Z1262,(R Z2302 u61 61),Z3784⟩,⟨(R u79 Z545 79),Z1436,Z2682,Z4064⟩,⟨(R u32 Z794 32),(R u39 Z1764 39),(R (R Z2964 u123 123) u125 125),(R u32 Z794 32)⟩,⟨Z1069,Z2077,Z3335,Z1069⟩⟩,⟨⟨(R u79 Z331 79),(R u18 Z1303 18),Z2363,Z3832⟩,⟨Z584,Z1478,Z2738,Z4160⟩,⟨Z948,(R u98 Z1836 98),Z3004,Z948⟩,⟨(R u82 Z1115 82),(R u98 Z2148 98),Z3521,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1181 u95 95),(R Z2217 u123 123),Z3614⟩,⟨(R u65 Z434 65),(R (R Z1366 u31 31) u59 59),Z2525,Z3884⟩,⟨(R u79 Z657 79),Z1533,(R (R Z2805 u114 114) u120 120),(R u79 Z657 79)⟩,⟨(R u82 Z1000 82),(R u34 Z1916 34),(R (R Z3122 u123 123) u128 128),(R u82 Z1000 82)⟩⟩,⟨⟨Z185,(R (R Z1232 u96 96) u120 120),Z2265,Z3721⟩,⟨(R Z509 u66 66),Z1403,(R Z2642 u123 123),(R (R Z4025 u48 48) u112 112)⟩,⟨(R u79 Z761 79),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2932,(R u79 Z761 79)⟩,⟨(R Z1044 u17 17),(R (R u39 Z1983 39) u55 55),(R (R Z3227 u125 125) u128 128),(R Z1044 u17 17)⟩⟩,⟨⟨Z275,Z1268,Z2313,Z3792⟩,⟨(R u79 Z551 79),(R Z1443 u96 96),Z2700,(R (R Z4124 u48 48) u112 112)⟩,⟨(R u82 Z906 82),Z1792,Z2971,(R u82 Z906 82)⟩,⟨Z1076,Z2102,Z3343,Z1076⟩⟩,⟨⟨(R u79 Z343 79),(R u82 Z1322 82),(R Z2376 u112 112),Z3840⟩,⟨(R Z612 u80 80),(R (R Z1495 u95 95) u125 125),(R Z2750 u125 125),(R Z612 u80 80)⟩,⟨Z952,(R u98 Z1840 98),(R Z3016 u114 114),Z952⟩,⟨Z1126,(R u98 Z2158 98),Z3540,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u32 Z1187 32),Z2223,Z3619⟩,⟨(R u65 Z443 65),Z1381,Z2594,(R (R Z3909 u48 48) u112 112)⟩,⟨Z664,Z1545,(R (R Z2855 u103 103) u120 120),Z664⟩,⟨(R u82 Z1010 82),(R u98 Z1937 98),Z3195,(R u82 Z1010 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1236,(R Z2272 u112 112),Z3733⟩,⟨Z521,(R u32 Z1411 32),Z2647,Z4044⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u98 Z1735 98),(R (R Z2938 u59 59) u61 61),(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨Z1052,(R u56 (R u39 Z2017 39) 56),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z1052⟩⟩,⟨⟨Z288,Z1280,(R Z2325 u125 125),Z3806⟩,⟨(R u79 Z557 79),Z1452,(R (R Z2722 u55 55) u61 61),(R (R Z4136 u48 48) u112 112)⟩,⟨Z917,(R u34 Z1810 34),(R Z2990 u50 50),Z917⟩,⟨(R u18 Z1087 18),(R Z2112 u97 97),Z3473,(R u18 Z1087 18)⟩⟩,⟨⟨Z391,(R u82 Z1329 82),Z2382,Z3854⟩,⟨(R Z617 u80 80),(R (R Z1499 u95 95) u125 125),(R u56 Z2755 56),(R Z617 u80 80)⟩,⟨Z963,(R u39 Z1866 39),(R (R Z3092 u59 59) u64 64),Z963⟩,⟨(R (R Z1151 u31 31) u55 55),Z2170,Z3560,(R (R Z1151 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1158,(R Z2191 u59 59),Z3579⟩,⟨(R Z404 u80 80),Z1341,(R u127 (R u79 Z2424 79) 127),Z3873⟩,⟨(R u79 Z645 79),(R u32 Z1504 32),Z2787,(R u79 Z645 79)⟩,⟨(R u18 Z972 18),Z1898,Z3112,(R u18 Z972 18)⟩⟩,⟨⟨Z139,(R u56 (R u32 Z1197 32) 56),Z2233,Z3652⟩,⟨(R u65 Z452 65),(R (R Z1393 u95 95) u123 123),Z2621,(R (R Z3931 u48 48) u112 112)⟩,⟨Z714,(R u32 Z1617 32),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z714⟩,⟨Z1025,(R u98 Z1948 98),Z3220,Z1025⟩⟩,⟨⟨(R u65 Z231 65),Z1251,(R Z2297 u61 61),Z3765⟩,⟨Z541,Z1428,(R u56 Z2665 56),(R (R Z4056 u48 48) u112 112)⟩,⟨(R (R u79 Z776 79) u95 95),(R u39 Z1751 39),(R (R Z2959 u123 123) u125 125),(R (R u79 Z776 79) u95 95)⟩,⟨Z1063,Z2065,Z3327,Z1063⟩⟩,⟨⟨(R u39 Z319 39),(R u18 Z1293 18),Z2337,Z3826⟩,⟨Z572,(R (R Z1470 u31 31) u61 61),Z2730,Z4155⟩,⟨Z937,(R u98 Z1827 98),Z2997,Z937⟩,⟨(R u82 Z1109 82),(R u34 Z2131 34),Z3498,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1177 u95 95),Z2197,Z3595⟩,⟨(R u1 Z421 1),Z1355,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3881⟩,⟨Z650,(R u32 Z1515 32),(R (R Z2800 u114 114) u120 120),Z650⟩,⟨(R u82 Z997 82),Z1905,(R (R Z3119 u123 123) u128 128),(R u82 Z997 82)⟩⟩,⟨⟨Z175,Z1211,Z2257,Z3686⟩,⟨Z486,(R u32 Z1399 32),Z2633,(R (R Z3952 u48 48) u112 112)⟩,⟨(R Z721 u80 80),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2912,(R Z721 u80 80)⟩,⟨Z1038,(R u39 Z1971 39),(R (R Z3224 u125 125) u128 128),Z1038⟩⟩,⟨⟨(R u65 Z238 65),Z1264,Z2303,Z3786⟩,⟨Z546,Z1440,Z2693,Z4114⟩,⟨(R (R Z799 u15 15) u48 48),Z1766,Z2965,(R (R Z799 u15 15) u48 48)⟩,⟨(R Z1070 u81 81),Z2080,Z3337,(R Z1070 u81 81)⟩⟩,⟨⟨Z332,(R u18 Z1306 18),Z2365,Z3833⟩,⟨Z593,Z1479,Z2739,Z4161⟩,⟨Z949,(R u98 Z1837 98),Z3007,Z949⟩,⟨(R u82 Z1119 82),(R u98 Z2151 98),Z3524,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1182,(R Z2219 u123 123),Z3615⟩,⟨(R u65 Z437 65),(R (R Z1367 u31 31) u59 59),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3885⟩,⟨(R u79 Z658 79),Z1534,(R u127 Z2843 127),(R u79 Z658 79)⟩,⟨(R u82 Z1007 82),(R u34 Z1917 34),(R Z3123 u128 128),(R u82 Z1007 82)⟩⟩,⟨⟨Z186,(R (R Z1233 u96 96) u120 120),Z2269,Z3722⟩,⟨(R Z510 u66 66),Z1404,(R Z2644 u123 123),Z4034⟩,⟨(R u79 Z763 79),(R (R u32 Z1632 32) u64 64),(R (R Z2933 u59 59) u61 61),(R u79 Z763 79)⟩,⟨(R Z1046 u17 17),(R (R u39 Z1984 39) u55 55),(R Z3229 u128 128),(R Z1046 u17 17)⟩⟩,⟨⟨Z276,Z1273,Z2315,Z3800⟩,⟨Z554,(R Z1445 u96 96),Z2707,Z4127⟩,⟨(R u82 Z907 82),(R (R Z1793 u97 97) u103 103),Z2977,(R u82 Z907 82)⟩,⟨(R u18 Z1077 18),Z2103,Z3451,(R u18 Z1077 18)⟩⟩,⟨⟨(R Z349 u103 103),(R u82 Z1323 82),(R Z2377 u112 112),Z3841⟩,⟨(R Z613 u80 80),(R (R Z1496 u95 95) u125 125),(R Z2751 u125 125),(R Z613 u80 80)⟩,⟨Z960,(R u98 Z1841 98),(R Z3017 u114 114),Z960⟩,⟨Z1129,(R u98 Z2160 98),Z3542,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u56 Z1189 56),Z2226,Z3620⟩,⟨(R u65 Z446 65),(R (R Z1389 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3912⟩,⟨Z669,Z1546,(R u56 Z2871 56),Z669⟩,⟨(R u82 Z1011 82),(R u98 Z1938 98),(R (R Z3198 u61 61) u64 64),(R u82 Z1011 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1239,(R Z2274 u112 112),Z3735⟩,⟨Z522,(R u32 Z1412 32),(R u56 Z2652 56),Z4045⟩,⟨(R (R u79 Z772 79) u80 80),(R u98 Z1736 98),Z2946,(R (R u79 Z772 79) u80 80)⟩,⟨Z1053,(R u56 (R u39 Z2021 39) 56),Z3317,Z1053⟩⟩,⟨⟨(R Z298 u66 66),(R Z1282 u81 81),(R Z2326 u125 125),Z3809⟩,⟨Z558,Z1453,(R (R Z2724 u55 55) u61 61),(R (R Z4138 u48 48) u112 112)⟩,⟨Z922,(R u34 Z1811 34),(R Z2991 u50 50),Z922⟩,⟨(R u18 Z1094 18),(R Z2114 u97 97),Z3488,(R u18 Z1094 18)⟩⟩,⟨⟨(R Z400 u80 80),(R u82 Z1331 82),(R u63 Z2394 63),Z3858⟩,⟨Z618,Z1500,(R u56 Z2757 56),Z618⟩,⟨(R Z964 u81 81),(R u39 Z1867 39),(R (R Z3093 u59 59) u64 64),(R Z964 u81 81)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2172,Z3572,(R (R Z1153 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1167,(R Z2193 u59 59),Z3589⟩,⟨(R Z405 u80 80),Z1343,(R u127 (R u79 Z2427 79) 127),Z3874⟩,⟨(R u79 Z646 79),Z1507,Z2788,(R u79 Z646 79)⟩,⟨(R u18 Z981 18),(R (R Z1899 u97 97) u103 103),Z3113,(R u18 Z981 18)⟩⟩,⟨⟨Z141,(R u32 Z1199 32),(R Z2249 u48 48),Z3668⟩,⟨Z455,Z1394,Z2623,Z3938⟩,⟨(R Z718 u80 80),(R u32 Z1618 32),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R Z718 u80 80)⟩,⟨Z1027,(R u98 Z1949 98),Z3221,Z1027⟩⟩,⟨⟨(R u65 Z232 65),(R Z1256 u17 17),(R Z2299 u61 61),Z3773⟩,⟨(R u79 Z543 79),Z1429,(R Z2671 u50 50),Z4059⟩,⟨(R u32 Z789 32),(R u39 Z1752 39),(R (R Z2960 u123 123) u125 125),(R u32 Z789 32)⟩,⟨Z1064,Z2067,Z3328,Z1064⟩⟩,⟨⟨(R u79 Z328 79),(R u18 Z1297 18),Z2339,Z3829⟩,⟨Z575,(R (R Z1471 u31 31) u61 61),Z2733,Z4156⟩,⟨(R Z940 u17 17),(R u98 Z1828 98),Z2998,(R Z940 u17 17)⟩,⟨(R u82 Z1113 82),(R u34 Z2134 34),Z3505,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1179 u95 95),Z2200,Z3596⟩,⟨(R u1 Z423 1),(R (R Z1363 u31 31) u59 59),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3882⟩,⟨Z652,(R u32 Z1516 32),(R (R Z2801 u114 114) u120 120),Z652⟩,⟨(R u82 Z998 82),(R u34 Z1906 34),(R (R Z3120 u123 123) u128 128),(R u82 Z998 82)⟩⟩,⟨⟨Z176,Z1214,Z2258,Z3716⟩,⟨Z497,(R u32 Z1400 32),Z2639,Z3956⟩,⟨Z722,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2921,Z722⟩,⟨Z1039,(R (R u39 Z1979 39) u55 55),(R (R Z3225 u125 125) u128 128),Z1039⟩⟩,⟨⟨(R u65 Z239 65),Z1265,Z2307,Z3787⟩,⟨Z547,(R Z1441 u96 96),(R (R Z2696 u114 114) u120 120),(R (R Z4115 u48 48) u112 112)⟩,⟨(R u18 Z891 18),Z1780,Z2966,(R u18 Z891 18)⟩,⟨(R Z1072 u81 81),Z2093,Z3339,(R Z1072 u81 81)⟩⟩,⟨⟨(R u79 Z334 79),(R u82 Z1316 82),Z2374,Z3835⟩,⟨Z594,Z1481,(R Z2747 u125 125),Z594⟩,⟨Z950,(R u98 Z1838 98),(R Z3013 u114 114),Z950⟩,⟨(R u82 Z1120 82),(R u98 Z2154 98),Z3536,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u32 Z1184 32),(R Z2221 u123 123),Z3616⟩,⟨(R u65 Z440 65),Z1369,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3886⟩,⟨(R u79 Z659 79),Z1535,(R u127 Z2847 127),(R u79 Z659 79)⟩,⟨(R u82 Z1008 82),(R u98 Z1932 98),Z3177,(R u82 Z1008 82)⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1234 u96 96) u120 120),(R Z2270 u112 112),Z3724⟩,⟨Z512,(R u32 Z1406 32),(R Z2645 u123 123),Z4040⟩,⟨(R u79 Z765 79),(R u34 Z1719 34),(R (R Z2934 u59 59) u61 61),(R u79 Z765 79)⟩,⟨(R Z1048 u17 17),Z2011,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z1048 u17 17)⟩⟩,⟨⟨Z281,Z1274,Z2320,Z3801⟩,⟨(R u79 Z555 79),(R Z1446 u96 96),Z2710,Z4131⟩,⟨(R u82 Z910 82),(R (R Z1794 u97 97) u103 103),Z2978,(R u82 Z910 82)⟩,⟨(R u18 Z1081 18),Z2106,Z3469,(R u18 Z1081 18)⟩⟩,⟨⟨Z362,(R u82 Z1325 82),(R Z2378 u112 112),Z3848⟩,⟨(R Z614 u80 80),(R (R Z1497 u95 95) u125 125),(R Z2752 u125 125),(R Z614 u80 80)⟩,⟨Z961,Z1852,Z3071,Z961⟩,⟨Z1130,(R u98 Z2161 98),Z3543,Z1130⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u32 Z1190 32),Z2227,Z3632⟩,⟨(R u65 Z447 65),(R (R Z1390 u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z3923⟩,⟨Z671,(R Z1547 u96 96),(R u56 Z2872 56),Z671⟩,⟨(R u82 Z1012 82),(R u98 Z1942 98),(R (R Z3199 u61 61) u64 64),(R u82 Z1012 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1242,(R Z2275 u112 112),Z3739⟩,⟨Z528,(R u32 Z1413 32),(R u56 Z2653 56),Z4048⟩,⟨(R (R (R u79 Z773 79) u80 80) u95 95),(R u98 Z1739 98),Z2947,(R (R (R u79 Z773 79) u80 80) u95 95)⟩,⟨Z1057,(R u56 Z2027 56),Z3318,Z1057⟩⟩,⟨⟨Z300,(R Z1285 u81 81),(R Z2327 u125 125),Z3813⟩,⟨Z562,Z1455,(R (R Z2726 u55 55) u61 61),(R (R Z4139 u48 48) u112 112)⟩,⟨Z926,(R u34 Z1813 34),Z2992,Z926⟩,⟨(R u82 Z1103 82),(R Z2115 u97 97),Z3491,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z401 u80 80),(R u82 Z1332 82),(R u63 (R u39 Z2396 39) 63),Z3860⟩,⟨Z628,(R u32 Z1501 32),(R u56 Z2767 56),Z628⟩,⟨(R Z966 u81 81),(R u39 Z1868 39),(R (R Z3094 u59 59) u64 64),(R Z966 u81 81)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2174,Z3575,(R (R Z1154 u31 31) u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
