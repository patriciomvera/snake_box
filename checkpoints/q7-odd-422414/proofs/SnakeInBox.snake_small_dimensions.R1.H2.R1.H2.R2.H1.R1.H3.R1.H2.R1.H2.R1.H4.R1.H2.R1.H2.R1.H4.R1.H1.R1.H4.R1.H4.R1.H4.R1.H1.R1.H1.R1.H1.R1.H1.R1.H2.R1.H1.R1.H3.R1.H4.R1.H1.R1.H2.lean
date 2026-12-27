import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2576113 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16241680498) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637881001) (lf 50033618214931) (lf 8121131093)) (node (node (lf 1140973575) (lf 123159932829786) (lf 1140973575) (lf 1140973575)) (lf 92487031319405306755432466) (lf 136903762043093) (lf 3260709)) (node (lf 12282175639) (lf 172627285393450) (lf 6510338139) (lf 3375457)) (node (lf 1261718) (lf 15638012041) (lf 8121032745) (lf 117657408552976))) (node (node (node (lf 2617434119) (lf 102266795671606) (lf 2617434119) (lf 2617434119)) (lf 6862972516324592599178) (lf 1744981) (lf 1693419987324829752)) (node (node (lf 114908697059469) (lf 15705350250) (lf 114908697059469) (lf 114908697059469)) (lf 1482931) (lf 8265118743802991411352) (lf 3309875)) (node (lf 48932092846103) (lf 1507504) (lf 123709890961617) (lf 3391851)) (node (lf 1368227) (lf 6241755211) (lf 15772246187) (lf 117657945423896))) (node (node (node (lf 40133852274697) (lf 123157785346106) (lf 40133852274697) (lf 40133852274697)) (lf 1360113478899417102) (lf 1761367) (lf 3187075)) (node (lf 5570256915) (lf 101717107859607) (lf 121510733373595) (lf 3547567)) (node (lf 50031738724379) (lf 1876169) (lf 1876069) (lf 3309941)) (node (lf 1368103) (lf 5436432455) (lf 15705358510) (lf 117658213859356))) (node (node (node (lf 11476787339) (lf 15435874371) (lf 11476787339) (lf 11476787339)) (lf 3288670225) (lf 53332287348821) (lf 3375377)) (node (lf 86321931657363) (lf 136901614297269) (lf 53332555702301) (lf 3277139)) (node (lf 8043618171440365453450) (lf 963880284776317062) (lf 1612345848116068390) (lf 3359103)) (node (lf 8486322021408760414342) (lf 6510223437) (lf 1666395090623021106) (lf 1335363)))) (node (node (node (node (lf 1597575) (lf 102266258800686) (lf 1597575) (lf 1597575)) (lf 25841543503883) (lf 102158438002440724053245970) (lf 136905641320629)) (node (node (lf 9731956875) (lf 128657491050586) (lf 9731956875) (lf 9731956875)) (lf 133603213615283) (lf 123709622509721) (lf 3309863)) (node (lf 12282159251) (lf 12550824107) (lf 778331) (lf 3490145)) (node (lf 18143888220177) (lf 7181393995) (lf 1049465172316979368) (lf 126453501706256))) (node (node (node (lf 10134560903) (lf 119858981978166) (lf 10134560903) (lf 10134560903)) (lf 3288703019) (lf 6241853525) (lf 136905574121656)) (node (node (lf 114910844559497) (lf 16644874360) (lf 114910844559497) (lf 114910844559497)) (lf 16443187381) (lf 9150593986187708924056) (lf 3408183)) (node (lf 101715094462601) (lf 680003) (lf 15101296848) (lf 3285391)) (node (lf 434221) (lf 7315628109) (lf 893035) (lf 15369175064))) (node (node (node (lf 110512261177481) (lf 128655343566906) (lf 110512261177481) (lf 110512261177481)) (lf 11879702695) (lf 12617996333166656897046) (lf 3326211)) (node (lf 12013707411) (lf 101167352037526) (lf 120960977551514) (lf 3260741)) (node (lf 10537361547) (lf 1026937276964864194) (lf 958565) (lf 3408249)) (node (lf 30239724199943) (lf 1504253957957566534) (lf 202317388120144) (lf 15369207836))) (node (node (node (lf 15944059559947) (lf 16241279043) (lf 15944059559947) (lf 15944059559947)) (lf 11879702673) (lf 53332287348761) (lf 3277079)) (node (lf 1237015) (lf 136901614297257) (lf 123709890978005) (lf 3408215)) (node (lf 51129237069837) (lf 5973286983) (lf 15638257863) (lf 3473791)) (node (lf 3825606697) (lf 6510223377) (lf 133605898215603) (lf 14630469667)))) (node (node (node (node (lf 1335443) (lf 119858445107246) (lf 1335443) (lf 1335443)) (lf 58827831894059) (lf 133605361361107) (lf 2039929)) (node (node (lf 11745239183) (lf 15369764960) (lf 11745239183) (lf 11745239183)) (lf 6863008549520194945170) (lf 136904298930389) (lf 3359023)) (node (lf 14429642887) (lf 102816283967642) (lf 53332555800609) (lf 3342691)) (node (lf 1297089471455658008) (lf 129207314784459) (lf 1630362445917470794) (lf 85772107743256))) (node (node (node (lf 11208351879) (lf 126456051843126) (lf 11208351879) (lf 11208351879)) (lf 1450157) (lf 16443416787) (lf 7852630109)) (node (node (lf 936845489248256136) (lf 133056611369066) (lf 936845489248256136) (lf 936845489248256136)) (lf 31339772796951) (lf 51133398212635) (lf 3309881)) (node (lf 972861642219094152) (lf 1728707) (lf 63229100089443) (lf 3457393)) (node (lf 1482915) (lf 15906480331) (lf 7315742765) (lf 136349643374616))) (node (node (node (lf 1812062219) (lf 14362894422) (lf 1812062219) (lf 1812062219)) (lf 792729753094504590) (lf 119311441649815) (lf 3482023)) (node (lf 14161207443) (lf 66524279136309) (lf 53332555817037) (lf 3162443)) (node (lf 120407060603019) (lf 4899528711) (lf 2007269) (lf 3506553)) (node (lf 88859811120682653817520134) (lf 1712209) (lf 1990771) (lf 136349911810076))) (node (node (node (lf 95117487743115) (lf 119861129461846) (lf 95117487743115) (lf 95117487743115)) (lf 1466419) (lf 53332287332377) (lf 3522841)) (node (lf 47830433718279) (lf 136901614280857) (lf 121510733389981) (lf 3178841)) (node (lf 10537361549) (lf 14564270279) (lf 127008828350631) (lf 85771570872336)) (node (lf 11879653543) (lf 114912656949392) (lf 1099011914909499570) (lf 1876003)))) (node (node (node (node (lf 2617319431) (lf 126455514972206) (lf 2617319431) (lf 2617319431)) (lf 90068884532266470469812234) (lf 133605361344659) (lf 66527500640313)) (node (node (lf 1187857) (lf 136354475212896) (lf 1187857) (lf 1187857)) (lf 3825639475) (lf 123709622395033) (lf 3506479)) (node (lf 1253401) (lf 1482909) (lf 12986944728738600517664) (lf 3457383)) (node (lf 319523) (lf 981896882577490058) (lf 15906726115) (lf 100065759117336))) (node (node (node (lf 13356032135) (lf 12482797626) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 14564368533) (lf 25502253148)) (node (lf 1812127763) (lf 1396146674501828630) (lf 12765570287955625000986) (lf 3473723)) (node (lf 1269787) (lf 1679555) (lf 133606435250403) (lf 3359091)) (node (lf 1482925) (lf 15906611405) (lf 130307430383788) (lf 100066027552796))) (node (node (node (lf 9597722763) (lf 15033983072) (lf 9597722763) (lf 9597722763)) (lf 26941189333009) (lf 972895731106496662) (lf 3424519)) (node (lf 15944596496403) (lf 66524279119897) (lf 6241869901) (lf 3440975)) (node (lf 14698111115) (lf 98531217821732469624815622) (lf 57731273252903) (lf 3375485)) (node (lf 127005875364007) (lf 663625) (lf 63228563054643) (lf 12215148598))) (node (node (node (lf 918828891648401546) (lf 126458199326806) (lf 918828891648401546) (lf 918828891648401546)) (lf 63225878454323) (lf 66526963769369) (lf 3293473)) (node (lf 10256632912558071889926) (lf 136901614182553) (lf 1008927827197329564) (lf 3473755)) (node (lf 990878240020267148) (lf 15638077641) (lf 8121032807) (lf 100065222246416)) (node (lf 12416589993) (lf 50033618231379) (lf 8121131123) (lf 15436374118))))) (node (node (node (node (node (lf 1138823) (lf 16643981347) (lf 1138823) (lf 1138823)) (lf 15637749897) (lf 63227757748243) (lf 8121131061)) (node (node (lf 3154255887) (lf 14630559834) (lf 3154255887) (lf 3154255887)) (lf 102816619602099) (lf 119311441764505) (lf 3309861)) (node (lf 14429659287) (lf 172627285393434) (lf 6510338135) (lf 3408225)) (node (lf 1261710) (lf 8560262142083443769480) (lf 108807751456828358694338600) (lf 119856431841296))) (node (node (node (lf 4764917767) (lf 12214362166) (lf 4764917767) (lf 4764917767)) (lf 8633859947400709554314) (lf 5973385299) (lf 136905641107641)) (node (node (lf 97316511015049) (lf 16241279077) (lf 97316511015049) (lf 97316511015049)) (lf 12148170901) (lf 9150593986187843240088) (lf 3326259)) (node (lf 84628054252200188107210772) (lf 1597507) (lf 123709823844560) (lf 3457387)) (node (lf 1400995) (lf 7315497035) (lf 129207851638955) (lf 119856968712216))) (node (node (node (lf 9740205152083657170950) (lf 12483076154) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1360113478899384334) (lf 48934106587207) (lf 3260675)) (node (lf 5570453523) (lf 828762948696850582) (lf 120960977617098) (lf 3178821)) (node (lf 50031738707987) (lf 1745101) (lf 827491) (lf 3342709)) (node (lf 30239724216359) (lf 5436432399) (lf 7315726417) (lf 119857237147676))) (node (node (node (lf 13624270987) (lf 15436636262) (lf 13624270987) (lf 13624270987)) (lf 11879702701) (lf 66526426882133) (lf 3490065)) (node (lf 117108525703317) (lf 12416639145) (lf 6510321693) (lf 3293523)) (node (lf 1286173) (lf 1035937878814244998) (lf 1612345298024710182) (lf 3383707)) (node (lf 1384489) (lf 5436448785) (lf 134706483716307) (lf 1597603)))) (node (node (node (node (lf 1204363) (lf 11677491246) (lf 1204363) (lf 1204363)) (lf 58827026571307) (lf 102158438020455122562727954) (lf 136905641074869)) (node (node (lf 96216999387275) (lf 133055537627226) (lf 96216999387275) (lf 96216999387275)) (lf 133603213631667) (lf 136903762043081) (lf 3326247)) (node (lf 14429642899) (lf 12550824091) (lf 778327) (lf 3514795)) (node (lf 53328528777241) (lf 6107521035) (lf 1117020815994978472) (lf 128652524994576))) (node (node (node (lf 11208302727) (lf 123157516910646) (lf 11208302727) (lf 11208302727)) (lf 7315234859) (lf 7852499029) (lf 136905573990584)) (node (node (lf 792713258540826760) (lf 128658296356966) (lf 792713258540826760) (lf 792713258540826760)) (lf 1482901) (lf 1794139) (lf 3424567)) (node (lf 119309428007063) (lf 811075) (lf 15101264080) (lf 3375473)) (node (lf 10773348927599370633250) (lf 7315496973) (lf 7315742797) (lf 126454038577176))) (node (node (node (lf 900812294115631238) (lf 133053390143546) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879702671) (lf 12617996333166656798742) (lf 3350935)) (node (lf 14161191059) (lf 100617260679318) (lf 120410617757850) (lf 3293509)) (node (lf 12550643867) (lf 1630279) (lf 1876195) (lf 3424633)) (node (lf 56628540203047) (lf 1504253957957566478) (lf 202317388120112) (lf 126454307012636))) (node (node (node (lf 9887797121270329483274) (lf 16241942642) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 11879686289) (lf 66526426882121) (lf 3375385)) (node (lf 30238247673875) (lf 136901614297241) (lf 123709890977997) (lf 3424599)) (node (lf 10478164982626875817996) (lf 7047028807) (lf 15638257831) (lf 3506559)) (node (lf 7046832169) (lf 123709085556881) (lf 134156727894226) (lf 14631067738)))) (node (node (node (node (lf 1597587) (lf 123156980039726) (lf 1597587) (lf 1597587)) (lf 58827026554891) (lf 133605361377491) (lf 66528306077785)) (node (node (lf 11745222795) (lf 126458870415456) (lf 11745222795) (lf 11745222795)) (lf 8929043885775664726162) (lf 123709622493337) (lf 3408175)) (node (lf 14429905047) (lf 1532085) (lf 53332555735073) (lf 3359079)) (node (lf 1297089471455658000) (lf 120410282221707) (lf 1630362445917470762) (lf 10200834072))) (node (node (node (lf 13355835527) (lf 128655075131446) (lf 13355835527) (lf 13355835527)) (lf 11879686285) (lf 14295916693) (lf 208914994790492)) (node (node (lf 936845489248239752) (lf 136355146301546) (lf 936845489248239752) (lf 936845489248239752)) (lf 31339772698647) (lf 52232909905947) (lf 3359035)) (node (lf 972878684850667668) (lf 1859779) (lf 106993846205060452603936802) (lf 3482023)) (node (lf 1417385) (lf 14832771277) (lf 893005) (lf 10469269532))) (node (node (node (lf 5033287691) (lf 14630469699) (lf 5033287691) (lf 5033287691)) (lf 1450033) (lf 118761685926086) (lf 3514795)) (node (lf 12013756563) (lf 31339772715033) (lf 6510321755) (lf 3244363)) (node (lf 12550627475) (lf 6912925767) (lf 1892455) (lf 3539321)) (node (lf 100617059377319) (lf 6510223437) (lf 64329148555347) (lf 11677319203))) (node (node (node (lf 112710479093899) (lf 123159664394326) (lf 112710479093899) (lf 112710479093899)) (lf 32439284441139) (lf 66526426865689) (lf 3490077)) (node (lf 47832447000599) (lf 12416524441) (lf 123709890928797) (lf 3359067)) (node (lf 14832345243) (lf 15638012103) (lf 15503777959) (lf 9663963152)) (node (lf 12416524455) (lf 123159329734800) (lf 1099011914909499570) (lf 1335397)))) (node (node (node (node (lf 1543626759) (lf 128654538260526) (lf 1543626759) (lf 1543626759)) (lf 102816082649227) (lf 8043744303020015894674) (lf 1693419988130267224)) (node (node (lf 26940249612303) (lf 15435874405) (lf 26940249612303) (lf 26940249612303)) (lf 7852171315) (lf 136904298930329) (lf 3522863)) (node (lf 31338296188951) (lf 1417373) (lf 12986944728738600452128) (lf 3506535)) (node (lf 352291) (lf 1053954476615417994) (lf 15906726091) (lf 102264782405656))) (node (node (node (lf 13745036271623) (lf 13087752250) (lf 13745036271623) (lf 13745036271623)) (lf 26941189349391) (lf 16443482325) (lf 208914994790492)) (node (lf 3422740499) (lf 1396146674501730326) (lf 12765570287955624935450) (lf 3506491)) (node (lf 32437539397651) (lf 1745091) (lf 8634112179769926238370) (lf 3391859)) (node (lf 1876141) (lf 14832738445) (lf 1925351) (lf 102265050841116))) (node (node (node (lf 10403029131) (lf 1876035) (lf 10403029131) (lf 10403029131)) (lf 3288719401) (lf 118761685827734) (lf 3227913)) (node (lf 29139004497941) (lf 66524279021593) (lf 6241869853) (lf 3457359)) (node (lf 14698373275) (lf 127008023060679) (lf 56631493189671) (lf 3391869)) (node (lf 127005875298439) (lf 794705) (lf 1666395641519816786) (lf 12482723875))) (node (node (node (lf 918828892453707914) (lf 128657222615126) (lf 918828892453707914) (lf 918828892453707914)) (lf 32439284424723) (lf 66526426767385) (lf 3326241)) (node (lf 10268893331) (lf 9150418326558640242840) (lf 1008927827197264028) (lf 3490139)) (node (lf 10403111055) (lf 14027399305) (lf 7047274569) (lf 102264245534736)) (node (lf 11879653513) (lf 63227757764691) (lf 66528306159669) (lf 15704342563))))) (node (node (node (node (node (lf 1204359) (lf 16644333688) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 63228026183699) (lf 112434528969722038816768052)) (node (node (lf 3154239499) (lf 15369715802) (lf 3154239499) (lf 3154239499)) (lf 100617462112403) (lf 123709622509769) (lf 3326245)) (node (lf 118207768879239) (lf 172627285327898) (lf 794719) (lf 3440993)) (node (lf 1228942) (lf 1663051) (lf 136904835915977) (lf 123154966773776))) (node (node (node (lf 79187223900077411688054791) (lf 13087719478) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 8633913990596238000266) (lf 6241820755) (lf 136904835801273)) (node (node (lf 114908697059465) (lf 16242221170) (lf 114908697059465) (lf 114908697059465)) (lf 16443154611) (lf 9150562459341049888920) (lf 3391797)) (node (lf 84628054252200188107210760) (lf 581699) (lf 123709823844560) (lf 3506539)) (node (lf 1466531) (lf 6241787981) (lf 1062978719843958954) (lf 123155503644696))) (node (node (node (lf 84122371432583) (lf 15369453626) (lf 84122371432583) (lf 84122371432583)) (lf 1360112928808026126) (lf 48934106488855) (lf 3285391)) (node (lf 10134659219) (lf 101167352135846) (lf 990912328639266970) (lf 3195205)) (node (lf 50031738707979) (lf 1876173) (lf 860261) (lf 3252619)) (node (lf 56628003282983) (lf 5436399631) (lf 7315726385) (lf 123155772080156))) (node (node (node (lf 11476885643) (lf 15704342595) (lf 11476885643) (lf 11476885643)) (lf 97318524526737) (lf 53332287348809) (lf 3522833)) (node (lf 954862087250813074) (lf 12416639129) (lf 6241820701) (lf 3342675)) (node (lf 51129505521691) (lf 1035945575395639430) (lf 15638257891) (lf 3408255)) (node (lf 3288670247) (lf 6510223433) (lf 134706483716275) (lf 14362001443)))) (node (node (node (node (lf 1335435) (lf 13087653934) (lf 1335435) (lf 1335435)) (lf 58827831877675) (lf 120410953392339) (lf 1103514964915290292)) (node (node (lf 9731956871) (lf 136354072559706) (lf 9731956871) (lf 9731956871)) (lf 133602945163411) (lf 119311441666201) (lf 3522857)) (node (lf 118209782145171) (lf 12550758555) (lf 1843297) (lf 3162467)) (node (lf 53328528777233) (lf 7181262859) (lf 1925227) (lf 133050571571216))) (node (node (node (lf 13355786375) (lf 12214640694) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 14564368595) (lf 136904768684216)) (node (node (lf 936828446616682632) (lf 133056342933606) (lf 936828446616682632) (lf 936828446616682632)) (lf 2007221) (lf 52233044189267) (lf 3506487)) (node (lf 119309428007049) (lf 1630403) (lf 123709823844560) (lf 3408241)) (node (lf 1384611) (lf 14027432139) (lf 7315742765) (lf 128653061865496))) (node (node (node (lf 900812294652502150) (lf 136351925076026) (lf 900812294652502150) (lf 900812294652502150)) (lf 11745452175) (lf 12617996332616565440534) (lf 3416479)) (node (lf 10403111059) (lf 1515577) (lf 1810525) (lf 3342661)) (node (lf 14698127515) (lf 5839069255) (lf 1908965) (lf 3449251)) (node (lf 56628540137479) (lf 1504253957957533710) (lf 202317387923504) (lf 128653330300956))) (node (node (node (lf 9887797121271134789642) (lf 16643981379) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 11879653521) (lf 66526426882073) (lf 3424537)) (node (lf 47830433718291) (lf 12416622745) (lf 123709890977949) (lf 3473751)) (node (lf 10537361557) (lf 5973352521) (lf 15504007367) (lf 3539327)) (node (lf 7046897705) (lf 123709085524113) (lf 134156727894194) (lf 15033172003)))) (node (node (node (node (lf 873787397950750854) (lf 11677769774) (lf 873787397950750854) (lf 873787397950750854)) (lf 58827831861259) (lf 120410953375891) (lf 66528306077753)) (node (node (lf 11745222791) (lf 128657893703776) (lf 11745222791) (lf 11745222791)) (lf 8929061900174174208146) (lf 136903762026649) (lf 3440943)) (node (lf 118209782145159) (lf 1532077) (lf 53332287299617) (lf 3408231)) (node (lf 1297089471455625232) (lf 129206375243915) (lf 1630362445917274154) (lf 10939990040))) (node (node (node (lf 11208417415) (lf 133053121708086) (lf 11208417415) (lf 11208417415)) (lf 1417357) (lf 14832836821) (lf 25502318700)) (node (node (lf 1204243) (lf 136355683172466) (lf 1204243) (lf 1204243)) (lf 30239992635415) (lf 50033349713947) (lf 3391803)) (node (lf 972878684850667656) (lf 11953940565911115726914) (lf 106994141352965631956762658) (lf 3506545)) (node (lf 1482921) (lf 15906513101) (lf 892973) (lf 10940022812))) (node (node (node (lf 5033385995) (lf 14631329882) (lf 5033385995) (lf 5033385995)) (lf 26941189365777) (lf 972895731106496662) (lf 3547567)) (node (lf 14161240211) (lf 66524279136297) (lf 53332555816989) (lf 3359055)) (node (lf 14698111123) (lf 5839052807) (lf 57731273482311) (lf 3187075)) (node (lf 100616656707719) (lf 663629) (lf 64329148555315) (lf 11678277678))) (node (node (node (lf 112710479126669) (lf 14362124374) (lf 112710479126669) (lf 112710479126669)) (lf 63225610018867) (lf 66526963769417) (lf 3178785)) (node (lf 47832446984211) (lf 16711622825) (lf 123709890863261) (lf 3391835)) (node (lf 14832345237) (lf 13490512009) (lf 1044962122311188646) (lf 10939924496)) (node (lf 11342766217) (lf 123159329702032) (lf 133605831098546) (lf 1876131)))) (node (node (node (node (lf 2617368583) (lf 133052584837166) (lf 2617368583) (lf 2617368583)) (lf 129205167055019) (lf 8929188018558074372242) (lf 1693419988130267192)) (node (node (lf 82209907429036952849072140) (lf 15436914790) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11363716797751741530132) (lf 136903761928345) (lf 3162419)) (node (lf 48930482233367) (lf 102266662387868) (lf 12986944728738332016672) (lf 3309929)) (node (lf 417827) (lf 1679437) (lf 15772442827) (lf 10201096216))) (node (node (node (lf 40133852209159) (lf 117660227125306) (lf 40133852209159) (lf 40133852209159)) (lf 25841409253391) (lf 14832803989) (lf 3129438)) (node (lf 5570224147) (lf 1396146124410372118) (lf 12765570287405265141786) (lf 3522875)) (node (lf 50029725442067) (lf 1679561) (lf 8929260084949279064226) (lf 3424627)) (node (lf 1876149) (lf 15906480269) (lf 1925295) (lf 10469531676))) (node (node (node (lf 11476770955) (lf 1597541) (lf 11476770955) (lf 11476770955)) (lf 3288719377) (lf 118211594469526) (lf 3178765)) (node (lf 46731190542357) (lf 11511025036863824265240) (lf 6510321749) (lf 3490127)) (node (lf 120409073868947) (lf 118210990497927) (lf 1612345848116297798) (lf 3416479)) (node (lf 6715398561535624495238) (lf 6510223377) (lf 1666395641519816754) (lf 12483584058))) (node (node (node (lf 1171471) (lf 133055269191766) (lf 1171471) (lf 1171471)) (lf 63225878470707) (lf 103972048137830297449857048) (lf 3178789)) (node (lf 118207768879251) (lf 1531963) (lf 995415378645057692) (lf 3539291)) (node (lf 10335993998) (lf 15638143177) (lf 7047274537) (lf 9664225296)) (node (lf 15637815465) (lf 63228026200147) (lf 7852679253) (lf 15704809578))))) (node (node (node (node (node (lf 1335431) (lf 100067235512366) (lf 1335431) (lf 1335431)) (lf 32438747504683) (lf 102157552558725185994768402) (lf 136905641320661)) (node (node (lf 3154239495) (lf 126458467762266) (lf 3154239495) (lf 3154239495)) (lf 133602945179827) (lf 136904298930391) (lf 3211559)) (node (lf 118209782161559) (lf 1414162721943142426) (lf 6376087639) (lf 3473761)) (node (lf 10335993998) (lf 6107537483) (lf 136904835915945) (lf 15369109520))) (node (node (node (lf 9597689991) (lf 117659958689846) (lf 9597689991) (lf 9597689991)) (lf 1417261) (lf 7852433491) (lf 136905574121688)) (node (node (lf 114910844559503) (lf 16643981413) (lf 114910844559503) (lf 114910844559503)) (lf 1515701) (lf 9150593986187843141784) (lf 3359031)) (node (lf 119307280507029) (lf 614467) (lf 15101296856) (lf 3539307)) (node (lf 1859747) (lf 7315529805) (lf 1941613) (lf 10201374744))) (node (node (node (lf 92919001325703) (lf 126456320278586) (lf 92919001325703) (lf 92919001325703)) (lf 97318524477583) (lf 12617996333166656897094) (lf 3293443)) (node (lf 10403094675) (lf 101167352135830) (lf 120960977617050) (lf 3227973)) (node (lf 10537361555) (lf 1876181) (lf 893029) (lf 3375481)) (node (lf 56628540153895) (lf 5033746447) (lf 7047094321) (lf 10469810204))) (node (node (node (lf 13624369291) (lf 15705071722) (lf 13624369291) (lf 13624369291)) (lf 11879702697) (lf 66526963769431) (lf 3178773)) (node (lf 954862087519248530) (lf 16711622839) (lf 6241755165) (lf 3359063)) (node (lf 15944730714125) (lf 1646665) (lf 128108608643271) (lf 3441023)) (node (lf 7046766631) (lf 5436416017) (lf 134706483585203) (lf 14362632278)))) (node (node (node (node (lf 1597579) (lf 117659421818926) (lf 1597579) (lf 1597579)) (lf 32438747488267) (lf 133605092925651) (lf 1117027413064843444)) (node (node (lf 96216999387271) (lf 15033213024) (lf 96216999387271) (lf 96216999387271)) (lf 133603213598867) (lf 136903762043033) (lf 3162411)) (node (lf 12282159239) (lf 102816351084699) (lf 53332555800657) (lf 3309923)) (node (lf 53328528744465) (lf 99740291233316286277107722) (lf 59930564976683) (lf 136349106503696))) (node (node (node (lf 10134610055) (lf 15369420854) (lf 10134610055) (lf 10134610055)) (lf 1417387) (lf 14832804051) (lf 1121530463204868280)) (node (node (lf 936845489248256140) (lf 136354877866086) (lf 936845489248256140) (lf 936845489248256140)) (lf 1499191) (lf 51133398278171) (lf 3522871)) (node (lf 828746454143238280) (lf 1663171) (lf 1859683) (lf 3441009)) (node (lf 1417379) (lf 14832738507) (lf 7315742797) (lf 133051108442136))) (node (node (node (lf 1138699) (lf 14362001475) (lf 1138699) (lf 1138699)) (lf 11745419407) (lf 119311441748119) (lf 3449251)) (node (lf 12013723795) (lf 31339772813337) (lf 53332555817045) (lf 3211591)) (node (lf 120407060603027) (lf 6912811079) (lf 1941733) (lf 3473785)) (node (lf 88858040197222780681601030) (lf 1504253957554880526) (lf 202317119488048) (lf 133051376877596))) (node (node (node (lf 86321394720907) (lf 16644595832) (lf 86321394720907) (lf 86321394720907)) (lf 797232803100295312) (lf 66526963769429) (lf 3490073)) (node (lf 30238247673863) (lf 16711622837) (lf 121510733455517) (lf 3490135)) (node (lf 121506572230805) (lf 14027399367) (lf 15504007335) (lf 83572547584016)) (node (lf 89464347826477860678582280) (lf 123159329734856) (lf 134156727763122) (lf 15033720928)))) (node (node (node (node (lf 1105927) (lf 15369355310) (lf 1105927) (lf 1105927)) (lf 90068884478223274941366282) (lf 133605092909203) (lf 66528305946681)) (node (node (lf 783705509597364358) (lf 133055940280416) (lf 783705509597364358) (lf 783705509597364358)) (lf 1482805) (lf 136904298930377) (lf 3457327)) (node (lf 7896026202252887867526) (lf 1532061) (lf 12986944728738600517712) (lf 3424615)) (node (lf 1335331) (lf 129207314768011) (lf 1630361895557480490) (lf 95667712540696))) (node (node (node (lf 13355901063) (lf 136351656640566) (lf 13355901063) (lf 13355901063)) (lf 1941677) (lf 16443449557) (lf 25502318684)) (node (lf 3422724115) (lf 1396146674501828646) (lf 12765570287955625001034) (lf 3440955)) (node (lf 972878684850651272) (lf 1646787) (lf 106994141370980030466244642) (lf 3539313)) (node (lf 1876137) (lf 14027432077) (lf 130307900154029) (lf 95667980976156))) (node (node (node (lf 5033517067) (lf 15033172035) (lf 5033517067) (lf 5033517067)) (lf 3288719405) (lf 118761685926038) (lf 3383707)) (node (lf 14161436819) (lf 66524279136281) (lf 6241869909) (lf 3408207)) (node (lf 12550627467) (lf 6912794631) (lf 57731273482279) (lf 3219847)) (node (lf 127005875314855) (lf 6510223433) (lf 64329148424243) (lf 12214255651))) (node (node (node (lf 112711552868493) (lf 15369683030) (lf 112711552868493) (lf 112711552868493)) (lf 32439150206995) (lf 53332287234073) (lf 3244321)) (node (lf 47832446984199) (lf 16711622809) (lf 1008927827197329612) (lf 3440987)) (node (lf 14832345229) (lf 14564335817) (lf 1908841) (lf 95667175669776)) (node (lf 15637749927) (lf 1728595) (lf 2007157) (lf 15435874339)))) (node (node (node (node (lf 4764852231) (lf 136351119769646) (lf 4764852231) (lf 4764852231)) (lf 129205167022219) (lf 8929206032956583854226) (lf 1693419988130136120)) (node (node (lf 82209907429036952849072136) (lf 15704342629) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12416622771) (lf 9150593986187843240136) (lf 3277107)) (node (lf 48929945346057) (lf 1515697) (lf 12986944727638820388896) (lf 3359083)) (node (lf 811043) (lf 5436448843) (lf 15772442795) (lf 13087473688))) (node (node (node (lf 22541666230281) (lf 119859250413626) (lf 22541666230281) (lf 22541666230281)) (lf 1360113478899417126) (lf 16443416725) (lf 3162371)) (node (lf 3422773267) (lf 101717107957911) (lf 121510733439131) (lf 3350935)) (node (lf 50029725442059) (lf 1745097) (lf 8929278099347788546210) (lf 3178869)) (node (lf 1026919682631073954) (lf 8707854109071898132620) (lf 1892527) (lf 13087506460))) (node (node (node (lf 10403045515) (lf 1876163) (lf 10403045515) (lf 10403045515)) (lf 3288702993) (lf 1777753) (lf 3244301)) (node (lf 10182981059645553156114) (lf 12416639157) (lf 6510321741) (lf 3162451)) (node (lf 120409073868939) (lf 127008023044231) (lf 1612345848116297766) (lf 3441021)) (node (lf 8486285992611741450374) (lf 663569) (lf 1666395641519685682) (lf 1597475))) (node (node (node (lf 1140973579) (lf 136353804124246) (lf 1140973579) (lf 1140973579)) (lf 92487031301390908245950482) (lf 123709622509781) (lf 3227941)) (node (lf 10268893319) (lf 32439015923739) (lf 1008927826794610844) (lf 3318163)) (node (lf 10335993998) (lf 14564270217) (lf 8121032777) (lf 13087408144)) (node (lf 12416524425) (lf 63228026216531) (lf 7852679221) (lf 16241279011))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x204a45bc41308a5 0xf2245cc78504ba 0x157245dc3db0a0a 0x157a45ec3250656) (w 0xd2245fc199033e 0x1d8c38948c186ee 0x23163a686949187 0x231e44985791131)) (q (w 0x22bc44984790f55 0x232e3a6874a9193 0x23363a5874d0e5d 0x1a42467c48d0691) (w 0x15e440c48d18ec6 0x23563a6870491a7 0x186a3a5c51d0e96 0x1d8431e48d78af2))) (q (q (w 0x1d8c3a348d98cae 0x23763b1876091b7 0x147446fc63d0e02 0x238e461874691c3) (w 0x1e22472c7630d65 0x194438c48e787d2 0x1d1a475c56311d3 0x23b631e88dd91ba)) (q (w 0x2302477c8db0d4d 0x1d8c39548f1875a 0x173c47ac76111e7 0x1c2c33148f78c7a) (w 0x23e60e5823e8cc7 0x18f247dc8d10e55 0x19543b648fd8ed6 0x3a416348ff8c7a)))) (q (q (q (w 0xfa40c7851c9203 0x2416082845a9207 0x52483c2110481 0x1a72484c1a5051e) (w 0x9fc33e869d8eaa 0x44c0c3490b8356 0x243e154860e921b 0x172a488c6030c69)) (q (w 0x116a489c25b0b02 0x1c4a48ac36f06ee 0x23342e5471391e6 0x245e2d485790c42) (w 0xa4248cc57308b5 0x10b4478491b853e 0x132426385270a52 0x247e17681be923b))) (q (q (w 0x14aa490c49b026d 0x1d7438149238932 0x40c0c249258eb6 0x24a60818180924f) (w 0x40c413492b901e 0x4da496c1810202 0x1f9c00a492f85e6 0x1264497493190a2)) (q (w 0x52497c349037e 0x20943ec89338126 0x195c3ac4935900e 0x21443f3892e926f) (w 0x1c2c384492f90ee 0x24ee39986da9273 0x24f631e83cd0ed2 0x18ba49fc2ff0579))))) (q (q (q (q (w 0x154445482f70936 0x1c2c36e49418a9a 0x1aaa34cc6990dbb 0x1d8c37949438c9e) (w 0x194e32986ba928b 0x1bea35dc75d0d69 0x1fac00a46538ca6 0x25143ac47eb90aa)) (q (w 0x1fbc42c8014928f 0x20ec3ee80148fdf 0x252e0a381491293 0xc844a6c2310639) (w 0x254632586cc929f 0x18f24a9c685066a 0x23fc35749558ece 0x247e179891e91ff))) (q (q (w 0x21c2467c483119d 0x1a5a4abc5090a16 0x142c43949598ca2 0x23443ac495b8a0a) (w 0x195c348824292bb 0x258616682ba92bf 0xd244b1c7f50029 0x5540ac801492cb)) (q (w 0x21443f3887112cf 0x130a4b4c5090a16 0xc0a4b5c32f0662 0x1d34375496d84e2) (w 0x25c63b186e692df 0x195439b49738e8e 0x1f6400a47378b9e 0x1ccc3b44975904a)))) (q (q (q (w 0x1a5e31e869712ef 0x40409749798486 0x195434d497b85ca 0x1b624bfc24312fb) (w 0x119c41b498192de 0x1d6a4c1c82b104e 0x99c0df49858eba 0x21dc3f3880f0626)) (q (w 0x6fa4c3c231107a 0xc5448f498984c6 0x1f66410882f0fb2 0x1a0414086450d3d) (w 0x21dc3f381be8c8b 0x247e36183348d03 0x192e0d5864b0d09 0x602342c0930305))) (q (q (w 0x26360a9898b81f6 0x17b24c4c2671311 0x61a4c7c54b0aa2 0x694165499182b6) (w 0x54c3f549938342 0x61a4cac15b02ae 0x26660ab89978126 0x266e196833108b9)) (q (w 0x26760ab81530029 0xb1c02f80d30029 0x267e08981850302 0xc0c4d0c6bb0d51) (w 0x249428f49a3857a 0x269649b86d48a3f 0x6040c1810b1265 0x269e0aa81809267)))))) (q (q (q (q (q (w 0x1b524d4c5030a35 0x26b638089ab8ec6 0x1d7437a49af879a 0x248617b89209363) (w 0x6fa462c8c50d55 0x18ac31682ad03fa 0x69416249b38462 0x25044d989b58342)) (q (w 0xb9419086110936 0x10f40ba80e6936f 0xa8416241758556 0x26d64da89890492) (w 0x149c4dcc0c502e9 0x39a4ddc137026a 0x26fe06389bd82da 0x26ec0c084390556))) (q (q (w 0x26ee172810112f6 0x22b44e0c3ff110d 0x27162bc85609387 0x524e3c7130b9d) (w 0x524e4c7d5101a 0x39a4e5c99b1326 0x5be063843d02de 0x39a4e6c5311129)) (q (w 0x15442f549cf8546 0x6840ef49d18a96 0x274e385876a83bf 0x27562a685510c51) (w 0x173c328c6510e61 0x203c233881e93af 0x1f1426d888093b3 0x153c1da85b893b7)))) (q (q (q (w 0x1c7e3b1871e93bb 0x23362e488cd0c41 0xbea4efc2110609 0x1cf24f0c1b30372) (w 0x1424440473d8e9a 0x17403080aa93c7 0x20a40e5888680bb 0x1cec3ae86a893cb)) (q (w 0x18dc49b873893cf 0x24de153831c8e73 0x524f4c8e50e8d 0x23324f5c1110216) (w 0x1d22466c5a90af2 0x1d5431f49ed930a 0x6ac000867d13df 0x27ce105821313e3))) (q (q (w 0x187a4fac5051129 0x1d7439d49f788f2 0x17744f382b893f3 0x27f6108824493f7) (w 0x279e2ee89e70579 0x1c5639d875d0e29 0xc7239dc0a3025d 0x544ffc1af0362)) (q (w 0x280e21c80e69403 0x281609781350626 0x2503c37f0095 0x5231fc6410c7e) (w 0x1cb2320c10f0212 0x17e42ef4a09930a 0x28360aa87ee9417 0x23be15d88ef0c41))))) (q (q (q (q (w 0x283e35a875d0d25 0xc72508c42f09fd 0x207a509c1b3036a 0x225a50ac84d0422) (w 0x14144154a178a0a 0x286e0ad84c69433 0xc1a4f1c50513c5 0x72c1224a1d84fa)) (q (w 0x195632a86bc943f 0x158a35ec2d713ed 0x152c29e49f78396 0x23943ac453d834e) (w 0x18ca511c3031443 0xc444204a2589c6 0x1882513c27104fa 0x17dc2ee4a298af2))) (q (q (w 0x23ce47986d49457 0x1e82516c9a1056d 0x9f42f04a2f85ae 0x28ce03081829463) (w 0x3440c04a3580ca 0x1c8e3998722946f 0x9f41814a398d72 0x28f610885949477)) (q (w 0x28fe2ca8a390609 0x1fba390c75d0e41 0x28e42c94a418a0a 0x9b40554a39860a) (w 0x291632a83009487 0x224a47dc8fb0481 0x72c15b4a478a0a 0xcbc19884ca9493)))) (q (q (q (w 0x1b7e3aa86de9497 0x1d543684a4d8d86 0x293e1bf80b28da3 0x1caa528c5a90c71) (w 0x104c2654a5392e2 0x295e2d485cc94ab 0xd2252cc74d0e2d 0xe422e4a5b89d6)) (q (w 0x10d41a44a5d806a 0x236e46d86d494bf 0x61a530c3af098d 0x12141a44a6382aa) (w 0x125c1a44a6588fe 0x1832534c42d14cf 0xaa6313862d0552 0x1ba2535c4e914b5))) (q (q (w 0x25fc3a94a6d8eba 0x29be06a818092ff 0xc42538c46d0c3d 0x1ce42ef4a7384e2) (w 0x268415c473984fa 0x29d62fb86269343 0x162253bc5770c59 0x29e6313862b0402)) (q (w 0x7e453dc1fd0c59 0x29fe391859494fb 0x17322abc5570b95 0x257431c4a8191f6) (w 0x257610885a90482 0x28a24eec23713b9 0x1a6a4bfc1cb12fe 0x1e5400a469b8e6e))))))) (q (q (q (q (q (q (w 0x94c19047378f3e 0x2a0e28487ea8f2b 0x14244424a858216 0x193435a8304950f) (w 0x2a2610882410d26 0x25fc44385bb1112 0xb5c284808304ba 0x221c46688889517)) (q (w 0x233640885bf0b7a 0x1e0c44682d71516 0x142441487a3107e 0x9f44d04a8b87a2) (w 0xa9c19049a1943a 0x6d40dc826f151b 0x4e44ce8a8a951f 0x18e2548c00f001a))) (q (q (w 0x1732549c6570eb2 0x1a9c2d486570e56 0x2a5618882710572 0x19ac04e81670245) (w 0x90434886570cc2 0x2a54545883f0422 0x25fc44385bb1112 0x20440c482d704ba)) (q (w 0x1e8c3e18783111a 0x3940bc85091052 0x24cc03e8061151e 0xfac54883b70306) (w 0x44c07483d10a42 0x117c006810b0206 0x11fc5438349090e 0x59e2428a85001e)))) (q (q (q (w 0x257444385bb1111 0x1424041825d12fe 0x233628483df119a 0x2bc136804d0159) (w 0x231415d4a8b8112 0x44f786c2918b 0x10401d89ef866a 0x48c09280dd01b2)) (q (w 0x1a9c32b866b0083 0x18418882710572 0x233441f89950306 0x223416b87830312) (w 0x1fa441487a30f86 0x13c28488531106 0x1060c4804081b3 0x13d41dd8a8b01b1))) (q (q (w 0xe740b38529099a 0x121c23f84850692 0x40c08980e908be 0x3665428a87001e) (w 0x20fc16b82111341 0x223444488111116 0x267428488290f46 0x189c04481830272)) (q (w 0x15a421d83f10bd6 0xd242dd85bf0ada 0x114c1b783b306c6 0x3a406c852b0a4e) (w 0x3c00681030226 0xa4206cca85150e 0x16f429d40dd8542 0x9ec4f841678b7e))))) (q (q (q (q (w 0x16b40e486a784e6 0x173415d82b903ce 0x193c39586ab0b9e 0x90434886950cae) (w 0x271c2af45ad8422 0x221c355c5790396 0x9742d688890b76 0x14bc0b388110106)) (q (w 0x214c41f80dd0bda 0x142441487e91106 0x2686156860e919b 0x20a430882d7119a) (w 0x6fa466c5090f46 0x182417a84fd0636 0x271e00686270c5a 0x17b2548c5091119))) (q (q (w 0x2a5654782a102ce 0x59c4ce80dd0bd9 0xc5c27e49339266 0x14244668782933b) (w 0xde44e38a91133a 0xecc20f834907da 0x14ac29383d1085e 0x13c54380d9089e)) (q (w 0x42c542800d001e 0x36607481130206 0x115c466c42f0a4d 0x266c5328349138f) (w 0x2a5e0d68014950b 0x117415382fb01aa 0x16fc12583630642 0xfac29380970912)))) (q (q (q (w 0x24545438a850766 0x24ca542c05f1336 0x243c06a841f035a 0xc8422e82a705f6) (w 0x6042df824b06c6 0x288418041ad9336 0x17e413e82110c6e 0x222c408883f1112)) (q (w 0xd8c2dd85091052 0x34c4d0845d0bde 0x6b454180d502a6 0x17c4cd8a871522) (w 0x12242948435099a 0x604542852b090a 0x77a0d6c0d9030a 0x11741658573049e))) (q (q (w 0x267c06a80d305c6 0x17c4cd89cb1326 0x2a0a127c1850302 0x6b4243845701aa) (w 0x6140c0805f049e 0x27fc4b340d981b2 0x6b6198815b029a 0x17e418887390fb9)) (q (w 0x68c0d28801100a 0xc82127c01512ea 0xc744f087398462 0x2a3c14983110fbb) (w 0x34049808900c2 0xaa2127c183049e 0xd22499c6270aa2 0x93c499854d06f2)))))) (q (q (q (q (q (w 0x149c26684ed09d6 0x44c081844f0a56 0x103420a81ad0302 0x36419883f70826) (w 0x15a42a88626835b 0x13ac19683630692 0x149c229836f09d2 0x60a127c4870a56)) (q (w 0x5641f889938112 0x114c085836f12ca 0x13ac27484570a56 0x60c03189ea93ff) (w 0x1fd44b384cb0302 0x1fd627589ff14ca 0x9f430f89e90605 0xb5c2f7886b0bf2))) (q (q (w 0x1e7c4d0883b01ba 0x117c09c815b104a 0x114c26581130206 0xcbc42f899b10de) (w 0x1fd400987e3065a 0x3640d6824f09d2 0xddc23f8964849f 0x149c1d6806702aa)) (q (w 0x25ac26184c70a52 0x36606c81ad049e 0x2a3c3ee82950595 0x5342098489090e) (w 0x5820d6c18102b6 0xb8c14581bf0636 0x20a2127c2c90596 0x84451c47f58a12)))) (q (q (q (w 0x221c2dd88890b52 0x1e0c41f825d12fe 0x1e8a4f4c5091022 0x14bc2f649ff8a12) (w 0x52c06e860f13d2 0x2a3c5488a870272 0x3ac4f949e98fea 0x18d410986030082)) (q (w 0x1a443ad866d0482 0x1cbc32b864d0c9e 0x16a42e6872b0e5a 0x221c2dd88890f86) (w 0x20443c1825d12fe 0xb5c42988830fd2 0x6fc0f185090427 0xb5c4f48161062a))) (q (q (w 0xf44547824f0fea 0x60400b80030a52 0x121c548845f00fa 0x29941ce842d083e) (w 0x11740d689ff150e 0x2404a8031011a 0x116c2448005000e 0x36408881850066)) (q (w 0x1e0c1ef8212849f 0xc540df81e30a12 0x27fc5488a87151e 0x1fd414582ca8427) (w 0x93c27a81610426 0x2a1c20f8a65073a 0x10b42438489035a 0xcc22e845b08be))))) (q (q (q (q (w 0x1f404a8031011a 0x5c08881850302 0xc00280070012 0xecc29340d981b2) (w 0xd0c25281ad8a56 0x3340c24213867a 0x3644ab424f8306 0xc840dd89368c9f)) (q (w 0x19b61f680a70692 0x25fa397c50b10ed 0x209c3d0887f05ae 0x94c285880f10f2) (w 0x1f740dc807b0166 0x1cbc1a4849706fe 0xc44336852b08be 0x16ec2de85a1012e))) (q (q (w 0xebc27484ed0736 0x33c03e84cb098e 0x60c068810901f6 0x2c00981550302) (w 0x19b632780d9000a 0x1fd629488f10a4d 0x24c24abc33f066e 0x13040c0802f0a16)) (q (w 0x19b4327806312ae 0xc424abc0d90e5e 0x1aac43c497f8516 0x17b443d852f0b76) (w 0xc5441e80dd0b5a 0x21fc307825d059a 0x39c490892f026e 0x14ac1e88a8f06f6)))) (q (q (q (w 0x19b40808499125a 0x604074833f067a 0x193c19b891d09da 0x1f9442787e710ea) (w 0x16b606c8781101e 0x1804355c9530355 0x18dc0e285b30c06 0x1a443ad82430c72)) (q (w 0x1cac39686570c9a 0xc82497c5790b9e 0xcdc53482e71366 0x16ec43c4953867a) (w 0x257449789b390f6 0x213c43a825d07be 0xd9c18e82270fca 0x254c547887f107a))) (q (q (w 0x1e042d6811712fe 0x24c0448061101e 0x142c3f38931009e 0xbc26684ed083a) (w 0x193c0c0891d0996 0x364397807d0cda 0x16b64ab833f066e 0x84412e83df1501)) (q (w 0x16ec43d892f8b52 0x9c4165882692a7 0x1acc12183030396 0x173c39586570d22) (w 0x1ace12e83df0af2 0x209c3ac81cb12bd 0x18b42fb82e70c6e 0x149c1bc84cd0c4e)))))))) (q (q (q (q (q (q (q (w 0x1acc43f84970a56 0x1e044a9887904ba 0x254018808d101e 0x19b406c8931107a) (w 0x5ec0ac813900fa 0x142c32785ad02b6 0x14a41bb85268b5b 0x169439c822092af)) (q (w 0x9ba4aec5e30c46 0x18a44afc73903fa 0xfc35349e98642 0x27404f830300d2) (w 0x195c32686610d6a 0x72c12186910d26 0xb9c0df8827044e 0x6244ae89e905ea))) (q (q (w 0x130c490841d0f42 0xd0c1d6887f01ce 0xfc42e0825d0d66 0xf4429389dd151e) (w 0x1cbc48e81390a52 0x213c3f3887512d6 0x1f0449880170fca 0x203c3c0895310f2)) (q (w 0xc40468027107a 0x1f43368931012a 0x5640a6815b02f6 0x1cbc2d6896b123a) (w 0x1a6285864f01b2 0x13ac1a4850b10a1 0x1cbc2d6806909d2 0x21ea034c64f01b2)))) (q (q (q (w 0x142c3c045ad8a16 0x90c16688c48c9b 0x21e44ae81cb13d2 0x254c41387dd0b82) (w 0x1f9c41e810f01fe 0x97428589690106 0x1986547864d01d2 0x1982359c50b101d)) (q (w 0x262419046618472 0x84c2f686090c46 0x43c07f816701ba 0x61428589690fce) (w 0x1074034818302b6 0x25ac21683490cda 0x14a429383770c9e 0x1aca462c0d90e5e))) (q (q (w 0x130c20e88c50cc2 0xd0c1f583b5075a 0x149c0a6815b0cda 0x193c0ac896b0a52) (w 0x3640348183030a 0x9f40e589a28cc3 0x21e443e810f104e 0x4e42858969107a)) (q (w 0x1acc2f588c581d2 0xe6c2dd85bd0b3a 0xd2421684370986 0x14a429383770cc2) (w 0x56c0ac818512d6 0x1cbc32780690306 0xde4295466181b2 0x14fc2ba837d12bb))))) (q (q (q (q (w 0xd401b85bb0692 0x25a446287e710a2 0x60c0ad81850a16 0x13a406c872f00d2) (w 0x2316327866109d6 0x254c12181cb10f1 0x1a44326825d0106 0x1d64295865707da)) (q (w 0x17dc4d08637092e 0xd2441380dd0bde 0x1f9c428883d021e 0x614336850b12d2) (w 0x133406c872f02b6 0x198425f84eb09d2 0x231403481830c9e 0x59c06e85f48c9b))) (q (q (w 0x25a43f38851021e 0x288a32bc72f0a16 0x16a4413863904fa 0x25a441e887d021e) (w 0x16b432b81390a16 0x12fc32686b30b7a 0x6140ad8661099a 0x193c33680690306)) (q (w 0x141c408406981b2 0x152c29d40d9901e 0x6dc02483488a77 0x16b628288128093) (w 0x13ea326c37106c1 0x147227cc4f90686 0x1c2c39a44fb87d2 0x195e20984568c9f)))) (q (q (q (w 0x2412330c3910991 0x10ec2f5466d919e 0x1f9e20884c70d23 0x34c02f80311391) (w 0x18aa462c181030a 0x6aa4a9c6270402 0x298426546458c8a 0x262614585f492d3)) (q (w 0x14a24f9c285058d 0x237430f49ff87d6 0x288e2fc88dd8c7a 0x1d9251cc8df0a31) (w 0x18f425b8a619362 0xe1c1c589ee94d3 0x2a0e24384569503 0x131c26180670735))) (q (q (w 0x1bce54986f2950b 0x56c26585a30621 0x2a1e2d485908b47 0xdd601683750099) (w 0xfe44f74a9183fe 0x124c1a44a938802 0x12445334a998932 0x11e43a5862094cf)) (q (w 0x10341cc474b8af2 0x13254dc32f0692 0x2a7605980af004e 0x1c2254fc4d30975) (w 0x5340c1464f8c9e 0x2a8e1ed851a9543 0x5f2552c8ff0571 0x26b41e44aa78112)))))) (q (q (q (q (q (w 0x1da431e49ad8a3a 0x2aae36d87331553 0x6fa556c07d02f9 0x235428c4aaf85ea) (w 0xf6c2e448d58dd6 0x62c0a487b69563 0x25fe10f897e9567 0x77a55ac26d0641)) (q (w 0x14dc2ae4ab783e2 0x274c3774ab98e1e 0x1d9431e49d38c7a 0x2af62718a389577) (w 0x1d9255fc4d31471 0x18f4560c75b0eba 0xcd2562c6331587 0x4cc3cb46cd8d9a))) (q (q (w 0x146422582cd0236 0x1d2438186e90c3e 0x134c319875b0eba 0x10fe2fb8437087e) (w 0x3a43ad8a6d0895 0x134c21f86330dd3 0x1d6431a443f8bee 0x18f44bb871894db)) (q (w 0x2b1e2bc89778aba 0x15e42ae88e30c41 0x16642f548e39032 0x114c565c4371593) (w 0x2b3e3038ac8959b 0x1c4e2e487130ab9 0x18e2377c70b0ddd 0x2b22568c63d1582)))) (q (q (q (w 0x169c2848353087e 0x207c40789d915a7 0x2b5e21d852695ab 0x204c5648ad9886e) (w 0xd8c5668acf15aa 0x2b3640c8811101a 0x18f418386550ed9 0x2b561b18452959f)) (q (w 0x2b6e3ea880d12cd 0x207a566cacd0996 0x2b32569c60715a6 0x1b043574acd8b36) (w 0x3cc16b8aa48d5f 0x114c01b845695bb 0x204a565cacb15bf 0x2b2440c8ad315b2))) (q (q (w 0x20445668acb101e 0x2b66046877695a7 0x2764303881714f1 0x2b2e22f8acd1596) (w 0x204c564845f15ad 0x18d2565cad31596 0x2b22560c63d1582 0x166c56584c30876)) (q (w 0x172432785168b37 0xc82565c3db1593 0xf442944acd859a 0x2b5e22f852695a7) (w 0xaf22cdc5bb0b35 0x117c3164ae18d5e 0xf6c2e485170aee 0x2b7c56a4ae385ea))))) (q (q (q (q (w 0xf6c28b845f15ab 0x2bc3bb4ae5901a 0x26e03e809b04a6 0xf6c1e6851b0b9a) (w 0x1cb4572880f06a6 0x1d6c3ae87030dae 0x20642f585f70c66 0x2b9e174862c95cb)) (q (w 0xed42d3859915c9 0xd242698501077a 0x2b9640b880d0b36 0x15dc314829f155d) (w 0x1f5453c845f1592 0x121c53c4aaf902e 0x2bae243852295d3 0xed457285291025))) (q (q (w 0x205c40683490772 0x23b446b4ae58b36 0xb1c01a81de95db 0x15dc3894aef858a) (w 0x2b94261881095e3 0x166c1a483b90762 0x2b2a1d8c817101a 0xec22cdc4d313b2)) (q (w 0x179c55743b18b76 0x1c0c3968ae2955f 0x18cc0df875b0eba 0x205c3ea85f70c12) (w 0x166455785ec8eb7 0xec42d383db0eb6 0x166628085b709a6 0x10b43adc43114f1)))) (q (q (q (w 0x203440b85990692 0x4e449545998762 0x1ccc3cb86f90972 0x2b24220873108f2) (w 0x14041ed859b0b92 0xfdc2d384d3103e 0x166440f85790762 0x111a2ccc8191026)) (q (w 0xf6c1a985c914a6 0x166e40f89d90af2 0xf3237cc353088d 0x1b6428e85cd0136) (w 0x1d8c3a687010e56 0x140c22386e70dd6 0x14dc578409b87b6 0x1bfc17c870f0c5a))) (q (q (w 0xcd430486cb037e 0x11a42308a790f2e 0xd4c04d845f08ca 0x1f543e9880b07b6) (w 0x16342e88817102a 0x20641d883f70b4e 0xed41de839d0b6e 0x205c40684110692)) (q (w 0x16644088413101e 0x140c2cd88130762 0x16644088413101e 0xec41fb85a71026) (w 0xed4294409b9032 0x299c3ad42f98772 0xec404d82f90692 0x18f21dec817101a))))))) (q (q (q (q (q (q (w 0x1d54361459991ea 0x26a2cdc3350e1a 0x10bc29142f985f2 0x205c4068349085a) (w 0x26e1d8809b05f2 0xe1c29b846b0b35 0xd4c1e48713088e 0x1ccc3b186ed0daa)) (q (w 0xf442e487310e56 0x204406c880f0136 0xd242108411081e 0x1f4c405857905f2) (w 0x17444068817102a 0xec41fb85a70b1a 0x26e40c83bd103e 0x112217cc5790ab9))) (q (q (w 0xb121d8c70512de 0x34416343bd85c6 0x16de1ed85168b37 0x1e5a361c6c70669) (w 0x1c1623486c785ee 0x1c4e2e48a090c65 0x1ad635a875d1575 0x16ec04d4731860a)) (q (w 0x10602087768137 0x134c3adc8df0a2d 0x17dc31b48f58a02 0x23d622f88f494a7) (w 0x2abe1ed880d15aa 0x27ae40687d513d5 0x1dac28685ad0c79 0x117c28b87090e16)))) (q (q (q (w 0x13342d68ad507b6 0x2abc40883910986 0x205c40683490a1a 0x204c2438ad48ed7) (w 0x6123b5c80d0ed6 0x2b2e03e8aaf81d2 0x2a4c54080f50899 0x1c3c29b8563039a)) (q (w 0xe2c19a86cb0dfe 0x145c45d846508c2 0x1c0437587170db6 0x1da43b1874d0e66) (w 0xd4c28187610ece 0x1f4c405863d07b6 0xd241ce858d102a 0x201c40c8817101a))) (q (q (w 0x2b8e269880f0a06 0x1ddc4b380450159 0x11a40c6807d0f2e 0x1b6c28b89a9079a) (w 0x1da43b187330e02 0x140c40687d50ec2 0x1edc1a983db0c7a 0x133427883bb0766)) (q (w 0x20444b483910986 0x20341a4850315c6 0x259e40c880f102e 0x2a040c081390975) (w 0x10041fc80e901ee 0x1f4c40584470896 0x1d943ae86f5102a 0x26a63b3874d0dd6))))) (q (q (q (q (w 0x26a4571c45f0a55 0xf641e8881906a6 0xefc03a87b69353 0x1ddc4d484cd09b6) (w 0x112a572c3d107be 0x117c0d64aaf955e 0xd4c1e6807d155e 0x1b6c3b3874d0dd6)) (q (w 0x206431e87690e66 0x2b9426687f48db7 0xd2431e86db1352 0x201c4078817101a) (w 0x17444b388130d66 0x130a36dc09b0ed6 0x2044375c39109d6 0x259c40986db0ed3))) (q (q (w 0x205c40683490ba2 0x1bfc55c46db8ed6 0x454986470af6 0x112c1c584010036) (w 0x1b9c45d83cd088e 0x1c2c3b1871b0daa 0x140c28b87090e02 0x1622373c3db06a6)) (q (w 0x26a6316896783ee 0x1e5c17581010592 0x202c373845f08d2 0x174440b88150fa6) (w 0x203c40c839d0b1a 0x231416442eb89a6 0x190417382c7118b 0xd244b487d502b2)))) (q (q (q (w 0xbac4088817101a 0x1dac40b880d0692 0x2b5c22342eb8db6 0x55c32082c6955f) (w 0x167c2f783110c46 0x17ba55cc9890516 0x253a572c609050e 0x1f542958ab905ce)) (q (w 0x13d41d98ae5101a 0x18dc37482c89573 0x27a413785f703e2 0xfac17383210e72) (w 0x2ae4293852908be 0x52407281788dd3 0x7c416486410212 0xb9c190873904de))) (q (q (w 0x14a424d83eb076e 0x133426d87b70a4e 0x2b941a487d50dd2 0x204c1a986b30db6) (w 0x203c40b880d05d6 0x204c3b488190ed6 0x205c406834905d6 0x14b61e8852c85d7)) (q (w 0xd3c320c6cb0669 0x14bc341855d0dfe 0x180c0f485eb0356 0x18842e785f70c02) (w 0x1d4438d873511ae 0x145c2da87090e16 0x1b6e1ed85791592 0x134c40883910985)))))) (q (q (q (q (q (w 0x2b5422f86db099a 0x1f4c40588130b5a 0xd241ce8819102a 0xbac40f8817101a) (w 0x1c2629785ea8dd3 0xa94307471b8bee 0xb223a8c5eb0bea 0x201c4cf811314ba)) (q (w 0x1f5447182cd05ae 0x1d44297881f101a 0x2544345476b902e 0x23b4310468b866a) (w 0x201c4cfc2d712a3 0x1dac1a5845d0226 0x206440f85790a12 0x117c24487970ed2))) (q (q (w 0x20341a486e915aa 0x25da374c2eb102e 0x207c2bc850706a6 0xbac3a8852f1032) (w 0x1da6374880f102e 0x204c35989d90db5 0xe4426184cd09d6 0x202c37487691022)) (q (w 0xe7440c88150fa6 0x207c40b880d0692 0x293419a42eb85d6 0x20342408ad48dd3) (w 0x1d8c36a88ba8ed3 0x145c3738701070e 0xd4c1ed845f09a6 0x20543e9880b14f2)))) (q (q (q (w 0x20642c685d1102e 0x1c2c37d46d58c0e 0x12ac06c86d48df7 0x29e206cc813101e) (w 0x205c3b480d914ce 0xbac3038343101a 0x29e421a84c281b3 0x57c26546d58b3a)) (q (w 0x36436a88108ed3 0xbac30385eb102e 0x134c2d986e681b3 0x203c4ec8353087e) (w 0x20543e9880b15aa 0x207c2c685d1101a 0xbac21b881901b2 0x1b565638818887f))) (q (q (w 0x235a373caed1031 0x27641a988bb11b6 0x130c1c28ad5101e 0x207c406843f1022) (w 0x10dc2fb881901b2 0x2b5221fc2eb0876 0x149c409476b901a 0xbac21d8437087e)) (q (w 0x10fc3b586b2887f 0x2b2221fc2eb086e 0x204426986db0b66 0x167426183db0af2) (w 0x1b6e40a87d31016 0x36440f847f1026 0x10d422f85eb1032 0x23123b5c43f05d6))))) (q (q (q (q (w 0x1bb4403844b01d2 0x1c643cb873305ae 0x204c2ae82cd0926 0xd4c36d857911c6) (w 0x17ac29785ef1032 0x1dac407843508be 0x10fc06c881f05d6 0x203c1a98ac68db7)) (q (w 0x17ac297881f1032 0x10fc06c880d15aa 0x11fc56a40d98db6 0x20342d686b3087f) (w 0x36617580d90b5b 0xc0a175c0d30301 0xbe440c46b58d6a 0x1dae46f851a8db7))) (q (q (w 0x231631e8a610971 0x10d429548db8282 0x1b52471c52911bf 0xd4c1e4497786a6) (w 0x29761a988ba949b 0x2986184822f0441 0x233206cc5bb01b1 0x29ba466c0d9085a)) (q (w 0x2034537c41b01a2 0x2b1e09c81809573 0x1d943ae86f50972 0x14ac22786f58c7a) (w 0x14241d984cd07ee 0xd2427588111572 0x36440b880d119a 0x60402f81848ecb)))) (q (q (q (w 0x116a572c44f1593 0x1a240e74af18222 0x157c37f82db05ae 0x1d1c38b86cb0c42) (w 0x18043b1874d066a 0x1b9c1a787610ece 0x12243cb86d50c7a 0x5400b852708be)) (q (w 0x20543ea87d31016 0xd241ce88190af2 0x2ae420b85090eca 0x205c40688cd1022) (w 0x149a365c0d90a5e 0x36455c86cb15ca 0x2aba365c765119a 0x1b6c38c87330dda))) (q (q (w 0x104c40786b306a6 0x20641fb87650d96 0x201a365c0d90a5e 0x274c22346db85ce) (w 0x203c35983530ddb 0x207c53c8ae908be 0xfdc40b85e30d96 0x1fd2365c81901b2)) (q (w 0xecc2954717875e 0x20344668a6e8e33 0x25cc223473381b2 0x26c38b85a48ec3) (w 0x1ccc20783490d96 0x26e40b880d01b2 0x2b240c0830f02c1 0x13d420b8719089e))))))))) (q (q (q (q (q (q (q (q (w 0x205c406840f0692 0x1c5e0d68348861f 0x1ccc40b880d081e 0x121c4d0471981b2) (w 0x1b2c18785ed0e32 0x205c06c8733081e 0x2b24530430f8136 0xd240d6844f0faa)) (q (w 0x1c6640b880d081e 0x207a3b1c34b0799 0x149c22f84870dce 0xc3c38c85ed0bee) (w 0x204428487330136 0x149a04dc6cb01b2 0x117c376430f89d6 0x1acc1a48353061e))) (q (q (w 0x26c2098411101e 0x3641fb880d102e 0xb9c315409b9032 0x14f6199853c861f) (w 0x14ea064c0c9139d 0x69414a453b834e 0x7760d081dc852b 0x183220dc3310835)) (q (w 0x69c29f460d8aa2 0xd9619683648a7f 0xa4a1b0c32d06c1 0xcc420f4293834a) (w 0x8860d18220883f 0x88a112c1a30449 0xcbc1cc42238346 0x1076198841c8733)))) (q (q (q (w 0xd8a0f0c1a103c1 0x6941484363865a 0x1b2e2a8890e8523 0xe6a307c5510c1d) (w 0xcbc478439b865e 0x16262a685888ddb 0x16e22c5c54d0b15 0x69448d454f8a9e)) (q (w 0x59e0d381668b73 0x2682326c32d0c99 0x66c10b47198876 0xd661928358842f) (w 0x8621c7c327071d 0x15142c142198336 0x18162a486048b07 0x9fa140c19d0501))) (q (q (w 0x6640e7427f833a 0x102e194840a839f 0x1022203c329080d 0x6640e844098652) (w 0x14d60cf853483a3 0x14da299c19f0a65 0xb943ec4537833e 0x1d962808a9e8e67)) (q (w 0x242a06ec1a501b9 0x13cc2934767833a 0x1f661938a808fab 0x2afa3fac5051359) (w 0xca454948cd8a02 0x242e0d88a9491e3 0x2323c6470001 0x190c00046498c92))))) (q (q (q (q (w 0x9632c80248003 0x6aa321c67d0355 0x1a0c0d546598cfe 0x7be34681ee8357) (w 0xcd214ec6a50539 0x1b2419a467d8d8a 0x18f63b6863c866b 0x9214ec75d0539)) (q (w 0x1c2c33740258e9a 0x19ce38586728cdf 0x19c2332c6c10cc9 0x1b040f746718d82) (w 0x19fe3aa870c83df 0x19f2341c7550d1d 0x1d1432d467d8eae 0x19663a286588cb7))) (q (q (w 0x2346c7450d85 0x1ca419a40018e52 0x19e637f8678866b 0x191a347c6ff0dc5) (w 0x1bfc32046478dfe 0x19ee35f867a8c83 0x1922351c6bf0d45 0x68400a46498d7e)) (q (w 0x6c60d880148343 0x520d3c1a70029 0x68c00a4197832e 0x6960d280148347) (w 0x520d7c1af0029 0x1fcc00a46a58fc2 0x1b063fc80148d7f 0x52361c8010029)))) (q (q (q (w 0x201400a46c58f6a 0x1b8e3fe80148d93 0x6fa00ac7750029 0x340df4007800e) (w 0x4600881be801b 0x14d20dfc7e3037d 0xcac29945358656 0x14de19585368a67)) (q (w 0x14ca29ac5430a69 0x150c29b45338a86 0x1bfe42f89628a6f 0x14fa29dc3330a75) (w 0x152c0b3453f8a96 0x1c2e2a8871882cf 0x65a0d3c333034d 0xc8c35241978fbe))) (q (q (w 0x1a9642e86be8647 0x1b020dfc85f037d 0x21ac36146bf90c6 0x1b0e3df86c48d83) (w 0x1b8a362c86f0d91 0x1dfc00a46c990ce 0x1b8e18f89b4802b 0x1902386c2ad1215)) (q (w 0x235a231c46b08c6 0x1c3c29b47198ec2 0x26e2dd809a8e53 0x149a3a2c3891499) (w 0x26c436b474d885a 0x1d5e0a083028eab 0x17b23aec2bf0b71 0x26c2e0476181ae)))))) (q (q (q (q (q (w 0x3400381a48edb 0x17ac3b0841a8eeb 0x1ed626685288ec3 0x2aea3f0c5091021) (w 0xe2453447e39362 0x60401781168fe7 0x8bc11147f98306 0x354400c3110ffb)) (q (w 0x1d6431b48058016 0x1732487c8d91217 0xeb4294491b8b32 0x1a46217869092c7) (w 0x25ce2f684310be9 0x1f44d0c1390305 0x1bec1e584bb135b 0xe2454387250dba))) (q (q (w 0x133440d852b07a2 0x2044284852f1022 0x26d621a84e90d22 0x34c15f830b01b9) (w 0x94c0c181850642 0x1cb41e585cd00fa 0x2a1c39287210dba 0x206c29483d10b52)) (q (w 0x203440b8349136a 0x10dc29347258136 0xe2439285ef139f 0xd244da8a851022) (w 0x26c40d880d102e 0x1c8c55447258a5e 0x273a526c81b150e 0xd2439285eb136a)))) (q (q (q (w 0x1d3404d880d102e 0x203440b8349136a 0x2a1440847258136 0x20343598509081e) (w 0xd2404d89b50e4a 0x12ea392c80d102e 0x136c0a08639128e 0x60c02c81788e9b)) (q (w 0xc6c00349b58292 0x29862cc85c8939f 0x1c92384c3f70e11 0x34420d4a69835a) (w 0x2a1c38d863294df 0x1c6e2d48721130a 0xf3c1ec835511e1 0x1f438d86d70796))) (q (q (w 0xfdc09c813f0306 0x1f4c40a84b70976 0x19c4020471b8712 0x272439382d71326) (w 0x44c0858a87100e 0x604297802f01d2 0x4e409f87510306 0x205c25b84bb07ee)) (q (w 0xd0c3e9880b102a 0x1e5c379881f073a 0x17d2020c4870912 0x1c6c40d47278a5e) (w 0xe7440786f309b6 0x206c2d484db0e4a 0x117c26d80410136 0x1c941c485a914d2))))) (q (q (q (q (w 0x392020c09b1036 0x6040bc80c50556 0x1c6e55583ca8de7 0x88a540c4f513fd) (w 0x106c3a84a9380c2 0x1294526898d0a5e 0x12ac3928343102e 0x192a54aca690136)) (q (w 0x1724388820d03d6 0x14d42ca89110b9a 0x202439089850e56 0x2a5455d88d9149a) (w 0x17443e98815103e 0x206c2d4876d0aa6 0x282431a4a958136 0x94c2fb85cd153f))) (q (q (w 0x1c17a832113d2 0x51c4e48a8f0636 0x205c24d86f30292 0xf2c3aa84bc93d3) (w 0x61422e807d07ee 0x51c4e4835f0222 0x122437981390292 0x14a41db89e9152a)) (q (w 0x1edc27a8ad31502 0x1c941a1876d0082 0x206c1c485a914d2 0x1c4e440418136) (w 0x17ba4f4c00d0022 0xd344784a6987ee 0x25c01389ba952b 0x2aae08081851592)))) (q (q (q (w 0x582557c2d711b9 0x2b2404b8ab9800a 0x61255fc1850302 0xfdc3934ae580fa) (w 0x16a4568472784e2 0x12ea579c81b15a3 0x4241634af58fc6 0x18d257cc28d15ef)) (q (w 0x15fc32586cd0c02 0x17342e4825f03d6 0x2aec4c285a91222 0x202c40a88d90e56) (w 0xe7404d881b0fa6 0x246a57dc7770e4a 0xfac57d491b8b52 0x2bee40f872507a2))) (q (q (w 0x10440884eb0a51 0xc8257dcafb0e4a 0x11243cb80f30db6 0x94c0d6845f0936) (w 0x23f439586ef0b9a 0x130c1fb85a911b2 0x13ac40d83d1075a 0x130a36dc4eb0a52)) (q (w 0x13ac5758413075a 0x2bac36d880e95d7 0x26c020881115f6 0xd7c22e40418e4a) (w 0x5544e481110137 0x104c4b484c30726 0x1043f084eb0d66 0x4da020c76d0e4a))))))) (q (q (q (q (q (q (w 0x1e5c16683210152 0x1b9c3a3846d0c3a 0x20642bc83f111b2 0x2b5440746db8bf2) (w 0x10bc21e84350db6 0x207440688170692 0xd2421785ad0082 0xf322d6c80d102e)) (q (w 0x1f62040c08106ae 0x16b440f4405880a 0x205c46f83488b5b 0x251c25c46db901a) (w 0x16b62d686da8e4b 0xe243198947096d 0x1b6e2dd881b0b52 0xe2431989a50791))) (q (q (w 0x16ec40d476d8b52 0x114c1a5876d11bf 0x133436d83ff101e 0x2044217843507a2) (w 0x207440f85f909d2 0x203440b83490082 0x3a422645ad8b5a 0x10d42d6852a8db7)) (q (w 0x1f8440688170692 0x203440b834909d2 0x10ec21a8a788b5b 0x16b440688170692) (w 0x12dc37d87348edb 0x206c2d483890b92 0xffc1e884cd0b76 0x203c2b484528e6b)))) (q (q (q (w 0x189c29585770e6a 0x10ec21784350eda 0x205c1a484e91022 0x16b4020881d101a) (w 0x205c1a484e90fc2 0x94c5664569901a 0x50439286368b5b 0x1d5c2eb84b88e6b)) (q (w 0x15a4293476d8c6e 0x26960798448928f 0x177c22482711201 0x27e437782cd100e) (w 0x2aec47e8a23155e 0x234c2e449018bf2 0x117c48048d38b76 0x203c1ff84930f2e))) (q (q (w 0x203440b834908fe 0x251c40f8041103a 0x2abe1a687d89203 0x17dc2ed4acd86aa) (w 0x2bf6320871c95f7 0x61257fc3f10a45 0x56c2644b01811a 0x2b7c06689c89607)) (q (w 0x131c0338b0588ae 0x10362068b078986 0x1b9a560c5a91581 0x2a14373c5f90b76) (w 0x251c216845f101a 0x205c1a489011022 0x207440f8569101a 0x103435949018082))))) (q (q (q (q (w 0x11fc359440d8fc2 0x205c1a48901081a 0x1cd2206c569101a 0x16cc355456989b6) (w 0x94c2e746b38b6a 0x1cd616686150642 0x1f86190823104dd 0x1cac3a387350c41)) (q (w 0x60239ac7470c36 0x2c2609c890181d2 0x172249ec3531279 0x12444a34b0b8b52) (w 0x203440b8349081a 0xfdc1c284c2881b 0x25bc36e844d0792 0x1c4a4a3c95511fa))) (q (q (w 0x5043b64b0d8bee 0x6b4206476d89b6 0x1c661a98718961f 0x1172588c3130525) (w 0x17e44874b138066 0x2c5e2d48634962b 0x2aec4c286e71036 0x10440e85f908be)) (q (w 0x114a373cb0f103e 0x205c4f44b0f87ee 0x1ba6374840893d3 0x1d6a1acc01f06b1) (w 0x40c22b4b1987b6 0x2ab258ec3f71637 0x2c743f94b1f8272 0xf243678358963b)))) (q (q (q (w 0x11d4287867d0796 0x173c0f4861c86b3 0x16a431941e98b02 0x207c2698b148d9f) (w 0x2c3e1a58b0e9643 0x116c22980d1083d 0x2c962fc86369647 0x2c9e09c83f70971)) (q (w 0x206a594c5bb1031 0x2aa458e865111a6 0xb4430e48d387b6 0x7940e781ab0c06) (w 0x15e41ab855f0b9e 0x1f4c40a88190daa 0x19444aa88cb14b2 0x1c3c29b85bb1552))) (q (q (w 0x16cc33e86410d0e 0x2c7440d88d30b6a 0x11d422f880b102a 0x1e5c59089d908de) (w 0x19f61ed881f08f2 0x24121e0c3c10ab9 0x19f458c468786be 0x1b5629c87508cfb)) (q (w 0xd54225801b079d 0x19f6269867c91a7 0xf22482c5f90c69 0x19221d2c3a50742) (w 0xf341e480530036 0x112c05e840a8037 0x6c3724b1d888e 0x111c22580bd0816)))))) (q (q (q (q (q (w 0x2c861eb834d0dcb 0x1b8406c83670669 0x20542238b1d07ee 0x131a58ec81d1016) (w 0x16d431a4b2b829a 0x14cc2ee82990356 0x186c2bf86410e1e 0x1cf42fc8a2303d2)) (q (w 0x2aec4c289551196 0x186a596caa90ca2 0x6aa597c5c90c62 0x14d42c982291222) (w 0x206c2d485cd120a 0x1c843e988151652 0x2aa43288abb130a 0x15fc32085790e1e))) (q (q (w 0x137c26e8b2f0b02 0x2554465880b102a 0x27641ed8aa90ca2 0x30c2034229903e) (w 0x2c12597c5dd0bb6 0x131c1cb8391119e 0x233e40b880d0986 0x132420a81511391)) (q (w 0xc640064b318986 0xf24029838e9667 0x104c595438f879a 0x2cae27187b7099a) (w 0x2cb4482c5a91209 0x20742fc83db11ae 0x205426f84dd1656 0x204440f87d31016)))) (q (q (q (w 0x255446582290cfa 0x26a596cabb130a 0x1a1c598409b822a 0x205440c8359070a) (w 0x1e5c23784411016 0x456266845f08f2 0x233c33684151391 0xe5c1c88817101a)) (q (w 0xd640828b3086b3 0x206c1c7834b08b6 0x1b4c28781150a62 0x11bc40588150d1a) (w 0x117c23c879708ea 0x1edc26f8811099a 0x1cf436e8b2f09c6 0x247c36f895511fa))) (q (q (w 0x202c40a84df0bf2 0x45623784750882 0xd661d483a10b21 0x2cb433e81150451) (w 0x104c5834115903e 0x19b408a881c8cdb 0x13341148b2d08be 0x2c6408ac67d1022)) (q (w 0x29540a884fe8453 0x2c1e1ad8452919f 0xe5c19e833f119d 0x2c6a467c41301b2) (w 0x2c5440f4b2d8826 0x1b3a08ac81d022a 0x2cb408a4b318bf2 0x19f440889d908be))))) (q (q (q (q (w 0x207c11484790f2e 0x8a60ad8180822b 0x272233ec3970991 0x17dc2f649d9805e) (w 0xec61d88518965b 0xa4a59ac35f08b5 0x2c441884b378542 0x132406a841c9673)) (q (w 0x13ac1c886eb1677 0x34c1634b3d8686 0x2d06266890e967f 0x255c08a86e71025) (w 0x17e45a081151026 0x25b2373c81f103a 0x25b626385ef0272 0x45440989570081))) (q (q (w 0x16ec4bb88189683 0x1804320870f0a6e 0x261431c86370b66 0x1334579858d1576) (w 0x207c40588151682 0x1041b385d1101e 0x25de08a88130dce 0x20125a0c4cd12ad)) (q (w 0xd4c225480581ae 0x4d44dc81369687 0xf542d985c89373 0xcfc1b78b22968b) (w 0xcfc1ad8b22968f 0x1cd423987969693 0x20540a1892b0fb2 0x20225a5c1390fa6)))) (q (q (q (w 0x12dc0408b4b133a 0x23644d886dd0972 0x13342bc8abb11fa 0x1fcc40d40819022) (w 0x204404088190b76 0x1ddc22983f70826 0x13341e883ed06de 0x110440f85270a56)) (q (w 0x12141b3833f067a 0x204c4bb86e70082 0xe6c2644081822a 0x1b9e14582c4822b) (w 0x1b6a404c52f1659 0x1b6e263818107ee 0xd4c4a38acb0799 0x2aa449d85bb1032))) (q (q (w 0xd224a3c81307b6 0x2b6a278c4f109de 0x1f40c1818501fe 0x16ec40c8353079a) (w 0x2aa4234893b0f2e 0x251c26683db1632 0x44459a49479026 0x27241ae8af092ef)) (q (w 0x10541c883971536 0x1edc0a684c70992 0x146c28e84e308be 0x205c1ed88fd1272) (w 0x6041cb89ea9537 0x63456c4acb8992 0x53408887b7030a 0x2a6e54d8acb15b6)))))))) (q (q (q (q (q (q (q (w 0x1334565c3db0ed5 0x204c4a3880f1536 0x2240c7877695b3 0x24ac0c189eb0f2e) (w 0x2b6a3bbc80f0302 0x117c3bb84bf15be 0x2a6c2668ad91632 0x24ae4098947101e)) (q (w 0x1b461c786d1123d 0x297423283530742 0x20424a3c42907b6 0x2bf42c1492b9256) (w 0x2a6e0a6818093d7 0x138c28d89250c71 0x2b6621986f2924b 0x60c068806313b1))) (q (q (w 0x53454d84c70992 0x1edc2718af293b3 0x1f41e647b793b2 0x2b6e03e818293b3) (w 0x24ac40987b71021 0xb2414f82948f6f 0x43c0ed8af18596 0x2bce2668af295fb)) (q (w 0x1ddc0c1835313b1 0x1b1e363862c8eef 0x1ede4958af30f6d 0x1d8e22d807d0ec5) (w 0x12041a4492b830e 0x118428b49d98916 0x12541a44af389ba 0xbdc1904495893a)))) (q (q (q (w 0x10d41d988c0965b 0x2d2e306862a9183 0x18b259dcb3b0985 0x1c742c14b4d85ee) (w 0x2d460f589ea969f 0x7720a7c14f098d 0x15d401a81f30582 0x191c3444b5388b6)) (q (w 0x16ec29e41cf839e 0xcfc1bc82a88d13 0x2d5e29387b696ab 0x103440b8b550a55) (w 0x1edc4088b5709d6 0x1cf42ed4b578102 0x1bb42944b5992aa 0x299c27584911676))) (q (q (w 0x121c408880d102e 0x1ede3db808116ae 0x20641a989010899 0x1bec25c81390b76) (w 0x134c1ff88fd0dde 0x2d5e409881d0f6e 0x2c6c5828ab30f2d 0x1ddc09c84b907ee)) (q (w 0x16ec40c83db0a36 0x23f438086dd0df6 0x204c3db84d311b2 0x1832559cb57101e) (w 0xbd43164b05855a 0xcfc1a1840c96af 0x113405d801a881b 0x1c3c3888641069a))))) (q (q (q (q (w 0xad41c581ce96b7 0xf2405d81e50042 0x14cc1a9844d0ac2 0x18c42ed85df16b6) (w 0x135c29685cf0b92 0x1f4c4058815099a 0x14aa010cb4507fe 0x2ab41e641cf87a2)) (q (w 0x11340748139039e 0x12e42dd881906a6 0x1bec52c873d0042 0x255439586dd0dde) (w 0xaa42bb88d911fa 0x1034040858d102e 0x1edc40e83ff1566 0x16240da860c8043))) (q (q (w 0x2c8c1b985bb15d2 0x205c010880f0552 0x103404087b70956 0xe142d240219566) (w 0x16a42e98712955b 0x1fcc1c48a4d07b6 0x206c40e87b709a6 0x17dc36747138aee)) (q (w 0x23643ac8ab38c4e 0x1edc269881b0102 0x1c4e01088130e26 0x18ca296c4cd0a59) (w 0x172429687f30ba6 0x2364526872b0eb2 0x1c4c3db8389103a 0x15dc010881b0b52)))) (q (q (q (w 0x103404088170552 0x133429340218e26 0xff61fe84048553 0x134c010845f1631) (w 0x2c2425e44058f6e 0x1014409440d8892 0x174e2698b18880b 0x1be64e983ff0df1)) (q (w 0x1014243880f1652 0x20743db802108be 0x1bec20647138102 0x206c1c488fd0dde) (w 0x121c40783ff0e26 0x1edc010845f080a 0x1162010c081103a 0x114a202c0d906e6))) (q (q (w 0x36620980d906e6 0x2c32206c2e70c59 0xf6c2b385eb0b52 0x20342bb837315aa) (w 0x1c4e22984cd1036 0x204a3dbc4cd0c71 0x203622f85d38ba6 0x117c4098b2b1631)) (q (w 0x205e010880d1022 0x1b924e9c3db1615 0x2c6436e86ef09ba 0x1b961ed835311fa) (w 0x204c2e887d31016 0x16ec40c880d08be 0x293640b880f0042 0x173426f8b2116a1)))))) (q (q (q (q (q (w 0x274c3728b1915e6 0x1cac38083db0b52 0x23f437786dd11b2 0x203c526881b161b) (w 0x202c40a880d102e 0x842e886110fa6 0x203622f88130102 0x236439589d311bd)) (q (w 0xf2240bc8130aee 0x30437483d706d2 0x1fcc2d787650846 0x18cc2dd881b0712) (w 0x1b7437d86270bee 0x205446c88fd0eb2 0x20401085d11016 0x174c40984d3101a))) (q (q (w 0x2a944034369902e 0x101413880e9057e 0x84166880d0bde 0x12e409c8776880b) (w 0x146c40d840507ee 0x204c26983db13a6 0x23643958701101e 0x206447e86fb0dba)) (q (w 0x2034315857706d2 0x204c2698a530102 0x189a1b4c8d90eb2 0x204406836914a6) (w 0x23643ac881309a6 0x11841c3864086d3 0xfdc22384b708ca 0x163429b85eb0e1e)))) (q (q (q (w 0x27ba202c52f0ba2 0xf5c1e98051003a 0x1d941e783f90802 0x134c1c487f30e8a) (w 0xd4c47e86fb0dba 0x206c52984048b5f 0xd4c2ae85610b5e 0x1d6437786fb14b2)) (q (w 0x236447e89551032 0x202c40a8577102e 0x204c26980210fa6 0x18b43828b18880b) (w 0x134c202880d0102 0x16a440d44059026 0xda620283688b5f 0x104c33680d90e25))) (q (q (w 0x233c08589c881b3 0x104c22b8adf0cda 0x8440683691022 0x189c2fb86330b5e) (w 0x2034409808101b2 0x1d6401083691022 0xd4c59440d991b2 0x1a34369838f080b)) (q (w 0x2c645a28af308ca 0x202c40a858d07b6 0x1cac38083691026 0x203c47e86dd11b2) (w 0x206a2d7c57701b2 0x204c2bb85af13a6 0x1b422d7c8d90e56 0x189c2fb86330b66))))) (q (q (q (q (w 0xf6c58c8af308ca 0x204c040880b102a 0x1d643808369101a 0x163447e86dd11b2) (w 0x36440785af080a 0x2034559808081b3 0x206c2d788d90eb2 0x251c37240d981b2)) (q (w 0x274c40d85bb1032 0x17443e9880b102a 0x1b7446c872b1026 0x1334336880f11fa) (w 0x841b4881101b2 0x1a322d7c577101a 0xe3c58e86d308ca 0x202c40a858d080a))) (q (q (w 0x11a4363438f8ba2 0xf6c1c7881b161a 0x18443e9880b102a 0x23f437786dd0ba2) (w 0x203c40984df09ba 0x20406c84cd0cda 0x203401083691022 0x125c4ae40d98b5e)) (q (w 0x20401080d90082 0xe3e1458aee86d3 0xda431385f7121d 0x3640108041092e) (w 0x10424b82a90102 0x86040802101b2 0x2692040c60b0c55 0xde431340d988d2)))) (q (q (q (w 0xda62fb862e8553 0x1812202c4f10991 0x115a278c6410e82 0x17aa086c417021a) (w 0x57426545af8c0e 0x105c22b45d38832 0x19b603381828c17 0x1472346c2ad0c1d)) (q (w 0x28c02546c788ce 0x53e20c814e8da7 0x772372c42d083d 0x193c2e741dd83e2) (w 0x1122327c3e909f6 0xffc223470587fe 0x1d0608481808e27 0xb12329c6530609))) (q (q (w 0x10ec1a4476584e2 0x18ee4c2863a8eef 0x1f4e315843b1609 0x18a4406c4370c19) (w 0x205615686289023 0xb1416481090529 0x180c30086b2902f 0x7ec05187e0919f)) (q (w 0x12e246fc135030a 0x3440d049478282 0x51c4ba495d806a 0x2726244845a934b) (w 0x25a4d7c9af0a2d 0x40c3cc4a4d8472 0x143441b898308f2 0x10041fc8aae9307))))))) (q (q (q (q (q (w 0x2c161c484ba9567 0x1aca586c3dd0a35 0x20ca58ec57f0b02 0x5244d24b218712) (w 0x2ca610f8310934b 0x42c3cc8469104d 0x13cc1a44b2b81f6 0x56c2654b5189ea)) (q (w 0x44006897496b7 0x91c0ee4b5d905e 0x1c5ae41dd8062 0x10dc21685ea848f) (w 0x2d7e216841a96bb 0x60a52dc43514b5 0x10b45374b618296 0x2d8e1c4859694df))) (q (q (w 0x128e251833f094d 0xc82123c82f048d 0x2d9613684a785e6 0x2b405781fb06e9) (w 0xc6c18c824686eb 0x2da646588d696cf 0xa2614486090bd9 0x2dae0c2803308b5)) (q (w 0x91a384c709150d 0x1e25b6c3150626 0x9025b7c179046a 0x16ec4194b7184ba) (w 0x2dd60a089de96e7 0x2dde17682f3048d 0x2de64ef8a2114a1 0x147e1f4851f14a1)))) (q (q (q (w 0x17325bdc27d0bb9 0x1c542ee4b7d8b4e 0x2dfe4be82408e2b 0x23ea34dc69b0485) (w 0x298a47dca570422 0x1b9422d4a638216 0x2e0e08887ee9703 0xa425c2c0cf0349)) (q (w 0x2e1e2fa85eb054a 0x29025c4c5b10c69 0x6140c1811102b2 0x298e4ad89e314c6) (w 0x29044d3c10b134d 0x278c5318093012a 0xdc41b14b8b92b6 0x2e3e22e8457171b))) (q (q (w 0x17d25c8c4130be9 0x2e4e20985eb054a 0x104c5c982910be9 0x2e5612f81aa9727) (w 0x29025cbc21b1671 0x2e664f1815902aa 0x2e6e088810b0fd5 0x28325cec1110309)) (q (w 0x28b41814a0d82b2 0x2e7e1658a18945b 0x90c0e585bb1125 0x23465c5881311a2) (w 0x14f42d283df16f9 0xee42a74b7d8b76 0x23443958b7c9743 0xc02468c95b14aa))))) (q (q (q (w 0x844507c241141e 0x2e2c40988d113ea 0x256c52a8a17144e 0x27d65c588b891a3) (w 0x298c0888a410112 0x23444ad81810216 0x1e1452a8b391082 0x290403180610112)) (q (w 0x44c50c81110216 0x298c03e895b0302 0x2344fa48d193c6 0x27d653188d11732) (w 0xc1c50e8271173d 0x27d412086930d76 0x1f45c588130422 0xc40ad88410272))) (w 0xcc22e8413142e 0x298c468817b1732 0x183c95b13c6 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,8296332500252484392701897606357010),(16,11677712430),(18,127242025229758921382625287),(32,1094498417932353582),(36,7822338328240803946633),(46,792727552393306248),(52,1843295),(64,1121515068766748853),(77,1040449725516931207),(100,116560246309013),(108,103366736668787293322403865),(110,102266796662930),(134,1094493471136735379),(138,8634067138824306376842),(167,1094495670428213395),(179,15235301551),(183,121508115734677),(186,14832279698),(203,80273610948643),(208,873790146729820294),(209,873792345753075846),(210,873796743799586950),(211,124804368777350),(213,14905419600110310195234),(214,15101264077),(215,873793445264703622),(216,873797843311214726),(223,107214464712872),(231,15101263953),(232,10847144912192706764806),(238,100067437764751),(239,1035923583082487942),(240,1035927981128999046),(244,13873608934620693921833),(247,130870057148278909912268808),(265,1117016417008984216),(267,10994736874783114616842),(268,10994736881380184383498),(272,837765199746654346),(273,1053937981860438154),(274,1053944578930204810),(276,14698373270),(291,819754099772031030),(295,1204366),(319,11289920813158069854226),(320,11289920815357093109778),(324,1121529913046163637),(328,837769598330101906),(329,1089971177462849682),(330,1089973376486105234),(334,15385107005820423782420),(340,1121530462131069129),(373,12013715603),(380,1612355193965133894),(387,123152483745887),(391,136905573990583),(401,80273610948675),(410,14794739153262386675778),(428,1630361895557636173),(432,117661167575174),(433,126457260597382),(434,126458200121478),(436,1121523865061097589),(442,7674741834561635860620),(455,73450729886136926427529384),(460,119860459298954),(461,128656552321162),(466,1504253958830006342),(472,240188780772721991280060792854),(478,100617260703910),(480,13208337187768711651403),(510,284756435538809090376894529542),(514,68916852301775236653883546),(515,12470404365078758055954),(516,12470512451469814947858),(517,12470512453668838203410),(518,136904768684215),(525,981902380739747986),(526,1089988771796639890),(527,1089990970819895442),(543,69521536631065378811347138),(561,122408203798455938494070850),(586,9187505488733100589209),(593,1117015867454570648),(595,11812544665),(632,2434178864865468816033824912195636),(636,123160135155868),(637,12986944728738331623441),(655,3948040131521139703825),(662,123709554401361),(665,194620672491619),(666,194621209362531),(667,194621209395299),(669,15705358563),(670,16242229475),(671,133056612294850),(679,15906472108),(683,13577290083641479004199),(692,4280068013498871275549),(705,13282196222757367775272),(708,128108541313192),(709,136355079848104),(716,3022942),(717,950360688727310483),(721,8670992152169519997106),(726,466993),(727,1121529913046376658),(731,1585320401457348696),(732,837771247731761298),(745,1094495119531794579),(770,13724918087124272185396),(773,1094493471136465043),(774,134706416484532),(775,136355885252788),(797,229255959904348),(798,3539038),(799,14351864145614343323654),(800,14942313105852063088706),(801,14315123789751604543522),(802,2312442300355490579888528234397714),(803,14942159955973048975366),(804,15089733908562725388294),(805,15089887040847405711394),(806,119311374540934),(807,31435650401717404901310481),(808,3481969),(809,190769227186202),(810,3547451),(811,1094495120471548054),(812,14647165183078376472610),(813,3252489),(816,1058466873409642650),(817,3514641),(818,3547409),(822,13624262795),(823,3514649),(824,3547417),(825,3514653),(828,3318049),(829,3350817),(830,1058466873409224843),(831,3187043),(832,963869287847886934),(833,3186987),(834,11745312907),(835,1040450275608043655),(836,16242270435),(837,10884029409635961733186),(838,16645005524),(839,3318099),(840,133605831188693),(843,2482270),(844,2744623),(845,3837283081693209870350),(846,3186995),(849,3350835),(850,80273610948709),(851,16616688732438838669006218255830958086),(853,2028448957264014187371642338213922),(855,3547447),(857,269901154809080565501125787682),(858,51681006338074),(861,3416379),(862,13872496542762679066649),(863,1035908187906162790),(864,1089951383434608754),(865,702641815480746012),(866,1116972981198831736),(867,106389936675054051826204704),(868,1053922586415644778),(869,136355885252793),(870,15052993570294320398402),(871,208914994782300),(872,454634856505791657618867499522093308493890),(873,7379494858986439647366),(874,74962366992199753001500882),(877,103371275130816213738512454),(878,3514703),(879,3187027),(881,125356607938735),(882,1089990971155439762),(883,1094477526137757862),(884,2312442308819152052944432278290450),(885,1058469622188753101),(886,1026940026280878283),(887,3514711),(889,8117522241875204046988),(890,675591627326840914),(892,4243215059397970165847),(893,3514715),(895,125903880405126),(898,103367400751576146292432918),(900,13356541721272637874250),(901,16645005533),(902,1094500066797199504),(905,103367400751576146292432966),(906,1616856045618741298),(907,8412728726289198416066),(908,36574286151890077722796114),(909,51682415820814),(911,3383659),(912,3416427),(913,3481963),(914,14056842373115293614106),(915,133597307232307),(916,222109000089699),(919,15369683039),(920,51681006272538),(921,101715093700662),(922,1855549573910167632),(923,684627416971264024),(924,1507501),(925,55617118538808251510825103),(926,3449203),(928,12282183827),(930,100949254004975754705297488),(933,299612622926008835875686055961),(934,3984920108318981578781),(936,9150679560628882538706),(938,2842959),(939,1414180314733232157),(941,436900847076180048),(942,837771247530205330),(944,9003105606939157643476),(945,100953275899617771468341328),(946,101167352037427),(947,282280554095039643588122443794),(948,986403780672577675),(949,436900847076114464),(950,940939013525358918276846411805),(954,68915929865480813025755282),(955,9039931538342447481026),(970,1507377),(986,15101198429),(987,25503178860),(1001,1121529362955043000),(1002,123709555384477),(1004,247615514018863101733507317766),(1006,9150422830158267515032),(1008,101166748074128),(1009,2842718),(1011,1094498968963555482),(1013,981864992377716826),(1015,1008886590141939808),(1017,481936843349909586),(1018,3579064711052293357600),(1020,963870386151424146),(1022,128654538793098),(1024,8633918497494601515146),(1026,1053958323832209555),(1028,133602609111139),(1030,134706416525492),(1032,9187568547375093317812),(1034,136904768422069),(1035,8929061902373466046630),(1115,1094495120471548102),(1116,1008901983707070513),(1117,183624952004678),(1118,196819561537603),(1119,196819561537571),(1120,1026942225639678146),(1121,3383655),(1122,423388948615282714),(1123,1117019166458323040),(1124,9150621011629736509529),(1125,3449209),(1126,53332421574688),(1127,299616854609126362047215632418),(1128,123155637862495),(1129,103375480425478781741383687),(1130,12654903335411828588576),(1131,1693419988130259032),(1132,3383390),(1133,3468402267056396263453),(1134,544999332895195192),(1135,7969822199492419723414),(1136,436900846807679008),(1137,15101239504),(1138,3383611),(1139,1035907085978312785),(1140,3481959),(1141,1914086473058533414),(1142,3088478),(1143,36573843362457421347078166),(1144,2028466291749516060052333485178886),(1145,3023183),(1146,119303521919056),(1147,57180913532976),(1148,11142297321521979711530),(1149,3947963552182848315406),(1150,3506270),(1151,2547806),(1152,1261591),(1153,12986944728738331566097),(1154,208915330392171),(1155,11142315338119512449038),(1156,8965991420966902775942),(1157,27649802332),(1158,118209782169742),(1159,7785398364),(1160,208915330334773),(1161,1657391190573965353),(1162,118211527385238),(1163,4464594007628595003440),(1164,1040450275608158358),(1165,58830180974640),(1166,8412728728488691384474),(1167,14315123807345938333762),(1168,1121520012542247048),(1169,123709018415257),(1170,3984933620767533563933),(1171,14429659278),(1172,14429667481),(1173,100953275899619970961358928),(1174,84672663699510),(1175,481917598875918350),(1176,963850593868234838),(1177,1121529363693240532),(1178,6715272446999947296814),(1179,102266997932188),(1180,3514721),(1181,3481935),(1182,463922444504793102),(1183,93693927983656080322551830),(1184,125909182128248),(1185,3449143),(1186,3383643),(1187,104575551798932480008347677),(1188,837749804301860922),(1189,837755852756664378),(1190,102266662428828),(1191,102266930888860),(1192,544992735825428536),(1193,136905573990569),(1194,3440734),(1195,15101296841),(1196,3481903),(1197,15034138719),(1198,950366185211486346),(1199,1049439880126775440),(1200,1396217593001721878),(1201,123709823754443),(1202,64080595611984007657504902),(1203,1049465172316979367),(1204,120410617782426),(1205,14765744323),(1206,94909679945352030904270907),(1207,3449175),(1208,3383639),(1209,133605831123122),(1210,819735405792378934),(1211,127008090284167),(1212,423364756406321166),(1213,100615582810248),(1214,3547439),(1215,8966176068551893532811),(1216,2810191),(1217,9150404798711757217846),(1218,3416445),(1219,963867632808181806),(1220,1094498968359362743),(1221,10336018579),(1222,12550611091),(1223,16309330098),(1224,120409073827982),(1225,10335953035),(1226,102814740168794),(1227,96217603424395),(1228,102816082477195),(1229,14430003350),(1230,995415378645057723),(1231,4464580491881910558745),(1232,1163291),(1233,2176963526167573512214),(1234,819741454247182390),(1235,14698602643),(1236,75264118800224048238756007),(1237,3383631),(1238,221199),(1239,29319919527920164481318926),(1240,3416411),(1241,117654858547286),(1242,120956816359563),(1243,136904298651801),(1244,995414277253963912),(1245,123707340300424),(1246,954862087452139666),(1247,116560313409685),(1248,8486484121853924925523),(1249,8929260079443331440723),(1250,1612355193964904486),(1251,1013428677844312214),(1252,1013428126947156118),(1253,7932924192900087103622),(1254,8634085096041432768608),(1255,1026919682362548359),(1256,16309330130),(1257,202317321011297),(1258,16711983288),(1259,233653200879664),(1260,9187505488733838868674),(1261,1008926173768187997),(1262,1941713),(1263,1414189110826229786),(1264,1116994424628682904),(1265,15034171487),(1266,8486484158686758821927),(1267,35063091961344202671177750),(1268,810743601982406702),(1269,2434149150677748508063339809095720),(1270,3121529),(1271,2028448957264014187361744988487686),(1272,2028404384168011861222355525255174),(1273,828762948898046099),(1275,13208332681418425950255),(1276,3416435),(1277,35063091961344752762634262),(1278,11142315338119445266446),(1279,123709823754385),(1280,7158174455901702930566),(1281,977380085656101010),(1282,56524071171448703609356424),(1283,977373487780929670),(1284,3121521),(1285,1666398390298755122),(1286,1008926723457204320),(1287,2176941007070529142798),(1288,1008927826727501980),(1289,12483633308),(1290,9150422825756194070571),(1291,133055940280415),(1292,123157516902454),(1293,120960977617083),(1295,11142297321521912561678),(1296,3121467),(1297,544998783139381304),(1298,1711431637323751453),(1300,1693419987257720888),(1301,1666466560019808306),(1302,2176968032516785356826),(1303,7895891077217273716791),(1304,13651108582383788974135),(1305,11476877451),(1306,1400971),(1307,14161232019),(1308,436900847076180000),(1309,1414193508872806426),(1310,13355929156954310008879),(1311,3984978645767281786906),(1313,761188061149233288),(1314,238048227246122),(1315,126458870415455),(1316,11437445227251558137903),(1317,14698438810),(1318,648596970684858415),(1319,8006823787225169404044),(1320,25502244956),(1321,25503375452),(1322,1094495120404332698),(1323,202317320814640),(1324,3449191),(1325,68917073748282960992862402),(1326,1504258906900848714),(1327,8412710712439907877058),(1328,59380607991888),(1329,15033548895),(1330,8412728726839155589314),(1331,9187505493132019597506),(1332,134156727500883),(1333,8412728729038447247554),(1334,27649802348),(1335,981904030141407383),(1336,13872496542762007986201),(1337,102815746965555),(1338,136904768684149),(1339,136903694680169),(1340,9187577553475574890696),(1341,1121515066820534441),(1342,136903694622889),(1343,1914089222441615402),(1344,123708816728209),(1345,1121520016703504534),(1346,8634067138824709439682),(1347,199018786078794),(1348,3947868970543292301326),(1349,62871522002217068255076486),(1350,1482928),(1351,12148129936),(1352,109413823348873),(1353,1053937981860438159),(1354,2028466291749516060051783729364998),(1355,873791246241448070),(1356,8412728726838417309849),(1357,14698127510),(1358,62871522110316104501043340),(1359,24764121196),(1360,14698127502),(1361,1585320401457348640),(1362,423369154989801494),(1363,84672462856331),(1364,3473502),(1365,1013410533150498960),(1366,1062978719843696715),(1367,2028466291749552949036331521163270),(1368,202317388120161),(1369,247615514129579596624534192134),(1370,12349415569),(1371,1035925232752582790),(1372,8043618171440365387911),(1373,3407966),(1374,436900846807285789),(1375,8043618181336037245072),(1376,7785504862),(1377,3121246),(1378,63778922938460),(1379,1228827),(1380,1228939),(1381,53332622934048),(1382,247615514129584100224161562642),(1383,423370803921633306),(1384,7181418588),(1385,15101296721),(1386,8486475169637500256450),(1387,15101296729),(1388,66498705311953524133896332),(1389,1261583),(1390,4464535452035131523097),(1391,118761685926023),(1392,1950088878576943126),(1393,15101198425),(1394,1228815),(1395,1121523865061089449),(1396,75264635318071910108684488),(1397,9187573047126564462797),(1398,544999333499224152),(1399,8486331036855090659496),(1400,8929061901822569136274),(1401,12986944728738264948816),(1402,423388948615217178),(1403,101167352135827),(1404,133603012305043),(1405,1666466560019808338),(1406,8929264565456209068167),(1407,8302025743848267382928),(1408,10067517575),(1409,120960977551547),(1410,12765628835850359627802),(1411,1040450275608510665),(1412,221207),(1413,202317321011280),(1414,12986944728738600058897),(1415,118761684885575),(1416,1089973926376136850),(1417,968389378673074311),(1418,66528171769948),(1419,25502318699),(1420,53332622934104),(1421,118761685926041),(1422,299614436609913186796259672098),(1423,10066550799),(1424,1053942374470344758),(1425,8929206035155875692742),(1426,208915330392156),(1427,12766097243746845032539),(1428,1058448728715903115),(1429,6715294967194624663606),(1430,16711549081),(1431,916177787583101432530488442964),(1432,1711434386572664924),(1433,1026915284316037259),(1434,1040450275608019079),(1435,133053122240658),(1436,8929066404872709161106),(1437,8929215044004330766538),(1438,8929282601297611768013),(1439,828762947153215635),(1440,15101141085),(1441,12618036868861905264662),(1442,24696913997),(1443,8929206035155875668169),(1444,8929264583050610270409),(1445,9187568538578664751284),(1446,136904768684185),(1447,14905509701243808317480),(1448,8412728729037172129949),(1449,574474002033400409435051335854),(1450,9187568545176003158217),(1451,136904768684201),(1452,522480785271013458),(1453,120410617757883),(1454,133605831155925),(1455,981904030141407378),(1456,12550643854),(1457,1630361895557619754),(1458,11342651537),(1459,100066833702966),(1460,1896081971361931352),(1461,118761685434503),(1462,102816552386614),(1463,66498447057536491931697290),(1464,1360112928807854094),(1465,127005807689782),(1466,11585037213481465929757),(1467,833265998165647414),(1468,481935741623328794),(1469,13651113095330338922551),(1471,1950085030084952078),(1472,73148055835491134084399250),(1473,8265109701964690702432),(1474,873796744135131270),(1475,8966135548799832473746),(1476,208914994782253),(1477,15033819231),(1478,126458401448070),(1479,1035946125889290374),(1480,1094498968963571890),(1481,73450582456316567458594962),(1482,122105197364106409898426385),(1483,73146911988719982226849931),(1484,123155705282655),(1485,981902926401323098),(1486,14429569159),(1488,15906611372)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576113,get4 s2576113 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576113 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22e44fac1cb0485 0x2e2c40985bb148e 0x9f418186b912b2 0xc1c44a8af11432) (w 0xcc22e8413142e 0x5ec420808d0062 0x4e40ad81551732 0x256c531807d11a2)) (q (w 0x42c0c0430793c6 0xc1e28283069027 0x23463d0810b0e6d 0xb1a4adc35b0691) (w 0x6d40f989e3852a 0x1dea50bcaf103be 0x9f42ef4a1984ba 0x289e4ea88a8943b))) (q (q (w 0x177a520c6830c85 0x25f411f4a4793f2 0x2df613e82b694c7 0x2e2e195854313e1) (w 0x2e325ccc0830485 0x2e3622e84570066 0xe4426483b90b49 0x285c0188af0973f)) (q (w 0x2bc620e84ca942f 0x2e8e0aa80d1030d 0x2e9608781091261 0x1da420e842f0991) (w 0xc0058116974f 0x2eae5d281869753 0x8fc18081c10ec9 0x2e123b2c97d0caa)))) (q (q (q (w 0x2eb616482c5021e 0x224a5d7c42f0839 0x6cc18e4bb18396 0x43c50981de9767) (w 0xc02509c2c7058a 0x3fc3f54bb584e6 0xd4c1e64bb781f6 0x2eee1ef85ce9773)) (q (w 0x25e25dec6970489 0x2ec441549798396 0x2efe1ef87849763 0x16240fe86250641) (w 0x19845334bc186fa 0x1d84397815b14b6 0xcc41838497090e 0x82330cb5d0bd6))) (q (q (w 0x1dd2397c8ff1492 0x23fe14f831505ea 0x23fa524c5b9105e 0x16f4524872f113a) (w 0x18a416685b90cc2 0x35c19882711782 0x1462330c5ed0bd6 0x16ec330472f89c6)) (q (w 0x1dd418a85b88cc3 0x35c4a9862b053e 0x15342f685eb0662 0xf2a14fc6610c4e) (w 0x291431e466187b6 0x3400386c091ff 0x98c0034953914a 0x8bc1124a4584ce))))) (q (q (q (q (w 0x3400389489493 0x56c1884bc1908a 0x2f1604a81849787 0x5544c54bc781fe) (w 0x9442df81e09793 0x2f060088bc083c3 0x2f2e25f842f083d 0x2f362f689730d95)) (q (w 0x6c25e7c3090bd9 0xb2a5e8c093012a 0xffc2b44bd381a6 0x2f5e217841a97ab) (w 0x2f6626589690735 0x7e60fc81f304a1 0x21040ab81530fdd 0x2f7604d8b8c97b7))) (q (q (w 0x2f7e0a988450021 0x17b25f0c41302c1 0x11e43c84be382ce 0x11e43d14be58fa2) (w 0xd044e74be7911a 0x13543dd49cf8952 0x19045ca4be99082 0x192c3888534972b)) (q (w 0x2fb61c483c897d7 0x204a5f7c3890795 0x1941124bf1828e 0x2e3a5f9c18303f2) (w 0x7e40f04bf5882e 0x204e0a9881297ef 0x25404880930029 0x44404a818697f3)))) (q (q (q (w 0x68c20a8bd897f7 0x86c0ad8a4b17f6 0x44c4e5421d843a 0xbbc17a800697fb) (w 0xc36186818297ff 0x44c044808d1395 0xcc5c08bdc9803 0x300e0ab815b1396)) (q (w 0x301626984e30f85 0x1e32603c5f91161 0x17e44454c098bf2 0x30360d684fc9817) (w 0x23543824c0f8a4e 0x2c41db807a91ab 0x18459c4c118156 0x2e7c2a785a49827))) (q (q (w 0x2a525cfc06300c2 0x20c3bc4c1586aa 0x4d4501812e982f 0x23c2501c0ff008e) (w 0x4ba60cc38b070e 0x99c0df4c1b83f6 0x307e0d28310983b 0x2f62534c5f714d1)) (q (w 0x13f251bc00b146e 0x276a610c33d067e 0x30844ab49db980a 0x309617a83209847) (w 0x2b8a613c4cd15ad 0x23c1284c2987a2 0xfac1f68348811f 0x18ac1be89669857)))))) (q (q (q (q (q (w 0xcfc4d44c2d8c52 0x1836616860d086e 0xfce1f9833d07e9 0x14f21fac5790b95) (w 0xe2438d49a98bca 0x1cf42f0471b8a12 0x2aec4d88b04985f 0x29862d48a609863)) (q (w 0x804619c37d0b15 0x8442c942018c4a 0x1a6634c82428c4b 0xd2261ac72b1775) (w 0xb9c1624c378b0a 0x14c44758aa89873 0x2bd60a08af491d7 0x30ee426846d0f35))) (q (q (w 0x30f641b846d0f31 0x162a61fc231048d 0x11b4362458b86f2 0x6845d64c418e6e) (w 0x119c23687a49887 0x1ec42348898988b 0x11e43d04c47988a 0xb8c1904c4990e6)) (q (w 0x1d02626c2671897 0x1dda5e9c10917a6 0x14ac0d6852706f2 0x179c06b82948eef) (w 0xd4c2b04c4f854a 0x314e3288bba98a3 0x315619f834307e1 0x311e6238c4910fd)))) (q (q (q (w 0x24c262bc2a50589 0x1cac2e44c599396 0x317606a845698b7 0xdce229837315a9) (w 0x317e44a84690f59 0x31863d78469112d 0x12a631c36308b5 0xd8c22c4c6586f6)) (q (w 0x117c3168c4688b3 0x133426389da98cf 0xc941a689ea98d3 0x9b412349eb8a8a) (w 0x13b448e4c6b84d6 0x31be532852a98db 0x296a638cc2b04dd 0x3fc4ba4a5b890a))) (q (q (w 0xccc29f4c7381f6 0x59e19981668a7f 0x2572034c069060d 0x113c537495d8662) (w 0x2f2e06a8bca94df 0x2e924b3c54d12cd 0xb945bb4ba58226 0x31166228c4896ef)) (q (w 0x2caa624c10118e5 0x443ba4b2b8212 0x1c1628387048eeb 0x1d12639c0ff1601) (w 0x140c57947458a12 0x2d1e1bb8b4695e7 0x2eaa63ac3070041 0x67c5c54bab921a))))) (q (q (q (q (w 0x25ae4b58a849717 0x1ba23a8c9d10ea1 0x1457e46e98652 0x13c62a484f095fb) (w 0x1dda37cc5090df1 0x275461647778a9a 0x2f760178bdc985b 0x28da501c1b51405)) (q (w 0x16f45424a3782aa 0x27ae1a989ea950b 0x2a2a386c1bd0e19 0x142c4694a8b8006) (w 0x1ace2a386b291a7 0x233a58ec5451639 0x17c5cf48cf8a8e 0x1dd60df8774973f))) (q (q (w 0x1c4a06cc50301b1 0x141433045038a0e 0x19862828aa28a0f 0x280a389c00b172d) (w 0x141458c4a03800a 0x1fce28487f29547 0x2c662df8b431061 0x17b25a1c8451781)) (q (w 0x2c4a5cbc9730c1e 0x15e439a4b13805e 0x31de2df88309783 0x94263cc4db1649) (w 0xbbc40a4c7b9492 0x31fe26684c698fb 0x2ae2640c5310abd 0xf743b84ab98006)))) (q (q (q (w 0x3216533830e9907 0xb1a4f9c10913e5 0xb7c4f44c878542 0x140ef49e985c6) (w 0xbc1644c89852a 0x32360a387409917 0x17d2647c1d91859 0x6fc0d04c9181aa)) (q (w 0x4240d14c93801a 0x325e2668ad2992b 0x1d024f9c9f30021 0x60a59fc109167e) (w 0x326e0498c998292 0x271264ec0910309 0x10bc57f4c9f86a6 0x60257fc33f0686))) (q (q (w 0x15bc2f64ca18202 0x32960f888169947 0x284a653c05b1515 0x314c3a74ca98542) (w 0x1408789e298a7 0x278e40b81f103be 0x32ae45685791169 0x32b645585791165)) (q (w 0x291400680110d7d 0x1b12657c26704c6 0x22a4003800d0022 0x32ce0ac81829963) (w 0x2e944cd4cb58126 0x18e265bc0091262 0x32ee31b8cb9919e 0x22b265ec5f910f9))))))) (q (q (q (q (q (q (w 0xe040264cbf86a6 0x330608382c68703 0x330e5cb81d70a75 0x29922edc3ff0bb5) (w 0x15e45dd4cc589ea 0x33261f386b2998f 0x332e1c781f10dcd 0x333645485f91149)) (q (w 0x4436285f912a5 0x333e6668007001a 0x1c0068011034d 0xa0c3ba4cd18a96) (w 0x335600881a099a7 0x223266bc3df0f19 0x222a66cc7d109b6 0x20da66dc7cf09b6))) (q (q (w 0x30f44134cdd8bf2 0x337e2bc861c987b 0x2b7a670c4130bd5 0xe5c3b44ce38826) (w 0x29445048a568ed3 0x1a2634485a49413 0xd41634ce5870a 0x297a673c28b0dce)) (q (w 0x115c22e899b06e2 0x322e0188c8a94bf 0x33a61bc83770c59 0x282238ac7150abd) (w 0xfdc63f4ceb87be 0xb240eb8cd298ff 0x11b45764ced858e 0x12e4534863699df)))) (q (q (q (w 0x236437d875914d3 0x33ce2848cf191fa 0x158a408c8110819 0x1d6465d4cf586a6) (w 0x18a4406862c99ef 0x26e2406c2f50b0e 0x33e6190852703f6 0xb5c23680f311dd)) (q (w 0x33ee13e82b891df 0x2346220811111a1 0x33f6084810f0e6d 0x1ea400680110e6d) (w 0x1b2267fc7a9000e 0x2284008800d000e 0x4400381a29a03 0xb8c6688b969a07))) (q (q (w 0x25f44834d0585ce 0x28fe1088a3e9a0f 0x1faa684c3891101 0x342e36187ef09aa) (w 0x3400880070fdd 0x1b0c0c680149a1b 0x6340c5876e9a1f 0x2fb62848bec9a23)) (q (w 0x525f7cbef1065 0x11e428b4d13801a 0x34364488d0c9a2b 0x3400880070d7d) (w 0x254a68cc89d1a2f 0x298c31e49538022 0x20dc0e588ae94c7 0x25a452f84c69a37))))) (q (q (q (q (w 0xddc45b4a5f8826 0x2e1422b4d1d86de 0x348621b86ca9a3f 0xaf2691c02f0301) (w 0x349e05c8d2584f6 0x28725abc58716ad 0x1a8c3a14a1d87fe 0x1a8e14d827f0c0a)) (q (w 0x126c31587770c59 0xdec052804a8e87 0x15442a68626814b 0x34a60e588aa8eef) (w 0x1d42695c5a90c49 0x34b619983310676 0x12ea697c3df1235 0x3fc0be46538ca6))) (q (q (w 0x23b430e4d31812a 0x34ce26e864091db 0x34d60c181491261 0x1496266845f0a49) (w 0x34de26f84dd0d99 0x2faa699c4df1a65 0x1b3269cc5f90c06 0x740e84d3b8afe)) (q (w 0x192a0e8c23f0482 0x18d269ec2d505a2 0x262a69fc5cb0c2a 0x72c2af4d41828e) (w 0x32f45bd4d438af2 0x15e443c4b7b90fa 0x351e04881829a8b 0x164a6a4c8cf0b91)))) (q (q (q (w 0x134c28d4d4b8e46 0x353e69e86cc9a9b 0xc5c52884e30f81 0x354e0a489929aa3) (w 0x18aa6aac4190bdd 0xf6c4704d578936 0x16a46a58aa89ab3 0x149c2798c2a9a97)) (q (w 0x2a646aec52b1ab7 0x51c0be4d5f9502 0x25cc20d417d81f6 0xf743b54d618bea) (w 0x1f046b2c4e31ac7 0x3a40e082bc9acf 0x18e42c784ba9ad3 0x35b62698cf09ad7))) (q (q (w 0x29a64c289b114d1 0x1a026b7c31b0d01 0xc8418d8d7185e6 0x34cc0d54d738632) (w 0x99c13186809aeb 0x35ba6b9cd730632 0x35944394d6f8632 0xbbc3154d65860e)) (q (w 0xfa46a64d778c12 0x21ec2fb8ac09a9b 0x214403485bd17c6 0x1ad45848aa49583) (w 0x9f419082cd00d2 0x1c32560cac110fa 0x98c340826910a2 0x268435a470d84ce)))))) (q (q (q (q (q (w 0x21f413e80690496 0x2b0441e88270e1a 0x14aa386c83d104e 0x25408b4ac19856) (w 0xa4406782ea9af3 0x281a386c70d0542 0xaac099812f0056 0x311c46e402b854e)) (q (w 0x35f626a89469af7 0x30aa6bdc3071af5 0x35fe29385290926 0x1daa6c0c27d0d69) (w 0x349c35a4d8389aa 0x349e31e86af04f6 0x2e4388820f0c91 0x28ec29983010392))) (q (q (w 0x2dec13e8b7d19f6 0x2e63f2884f10fa 0x361616a81c3056d 0x202631288090c69) (w 0x157a6c3c2590f01 0x362e3878d898a6e 0x83c0e481c30d4d 0x11d428b4d8d840e)) (q (w 0x3a40e582bc9b1f 0x36462dd818110f2 0x5c0468d870d4d 0x61402f81551262) (w 0x1f9443a884f0302 0xaec0748d6d10e2 0x90c1298321059a 0x213c35a82711b1a)))) (q (q (q (w 0x1abc4be87e510ea 0x83c43983070c7a 0x203c41e8827040e 0x287c43c4d6d8e1a) (w 0x209c0c185bb00fa 0x287e09c863d12fa 0x287c43d85a91011 0x1c8435d830104e2)) (q (w 0x21ea404cabb130a 0x202410882ff1b22 0x18f435788270272 0xa6c31b4809860e) (w 0x1a9c0f685ce943f 0x3a404383db0576 0x21d442786b5030a 0x1cac31e86af0fca))) (q (q (w 0x8ec11e807d11b2 0x1cc410782071ada 0xc1c41e88271012 0x8ee386880f10e6) (w 0x23fa404c4d30c6d 0x2b8431e48ff8422 0x16ec07488790396 0x23fc43d81390302)) (q (w 0x1ad4183887d04fa 0x8ec43e827d060e 0x1c344078827107a 0x90c2d682ba8477) (w 0x60c0c0807d01d2 0xae616682b8860f 0x233a6b6c07d0485 0x3a44b04d8784b6))))) (q (q (q (q (w 0x1f412981850642 0x362a4b0c245047e 0x362e35386470afa 0x90c1e685c70ac1) (w 0x1ad46c5808706ae 0xc1c10782070272 0x24ec47486af12c2 0x2aa431e8d2712b2)) (q (w 0x21d4427858d00d2 0x15860e585d10fca 0x60c35d81390609 0x9144b0807d0d52) (w 0x1a434b49618422 0x158443d89611a4f 0x15435345618396 0x95c47f87230b2a))) (q (q (w 0x1f41208aa90b52 0x21d442781390306 0x25840e181c90fca 0x16ec43d82110d2e) (w 0x844398856110f2 0x158443c85bb10f6 0x1a5e533852a8ac3 0x295a2b0c0690ac1)) (q (w 0xf441f5878104ba 0x1334293852914ce 0x2394328875914a2 0x203c42888770d72) (w 0x14ac27a8a669b17 0x15844134d918a52 0x158641e870d101e 0x1ad43578139060d)))) (q (q (q (w 0x1a40e58d938c7a 0x28ec58482bc9b2b 0x1a4c34a86bb1286 0x9f40e58d950d2b) (w 0x14ca584c82710fa 0x364a6cac6430cfe 0x101a6c9c87d04fa 0x12cc06084250d1e)) (q (w 0x14cc2ef8b250e1e 0x1aa44f389f9130a 0x4e40c0830701d2 0x6141298d6c860f) (w 0x268c16680e90642 0x364c4b08307145a 0xc1e65e887d04fa 0x81c16880c11715))) (q (q (w 0x2e45bd85df041e 0x1aec4fc86af0602 0x23fc55d863d0d6a 0x72465e887d04fa) (w 0xae419040b98386 0x283c35b82531286 0x31b443840c18602 0x21dc09d81430f82)) (q (w 0x27ea15cc13910a2 0x190c38782d10a66 0x81c15c863f0c8e 0x1f407480c1041e) (w 0x213c09c81830302 0x30613e87e510ea 0x117c54c8a2f0c3d 0x13344388527167a)))))))) (q (q (q (q (q (q (q (w 0x1d642ef8b25095a 0x1adc47288cb0e7a 0x21dc43d80c11476 0x30643e827d10a2) (w 0xc044728759162d 0xc1a15cc27d0422 0xc1e43e827d0d2a 0x7240e180c10171)) (q (w 0x21f458482b9060e 0x2e643f8cbd104e 0x20f440785611611 0xc02060c9b30e1a) (w 0x9f406082111b16 0x158405c882710fa 0x20f4386880f0476 0x14cc2fd85dc8173))) (q (q (w 0xa42060c70f0356 0x1a446c423b81ae 0xc1e034863c8573 0x8fa203c0691551) (w 0xbdc6ab44ad9a4e 0x16ec29f85748967 0x177e10883008ac3 0x352a2fdc28715dd)) (q (w 0x134c330468f8a62 0x30b4152860c8d2b 0x1c3629885e08d53 0x23da4b0c0830f01) (w 0xa9c16248f78af2 0x309c57649a38542 0xe2451e49b3962a 0x27ee0e9881693cf)))) (q (q (q (w 0x2a046c88a671ab5 0xfac5338526941f 0xfb44914a2d8a52 0x6d401582c2945f) (w 0xb8c6b7402b8542 0x9b46b742c38172 0x1f3a161c2c30642 0x23344144a3b8bf2)) (q (w 0x2c26269888c947b 0x2c5e19283290899 0xa7a5bdc35313ed 0x1e3a6a5c5e70bd2) (w 0x2c36586851908ce 0x138c3e88c830d8d 0x134c48746c7961a 0x6fc0068d02921f))) (q (q (w 0x340e4e888a4961b 0x1e324a9c8a512a5 0x6841624d578106 0x1e0a6b6c007001a) (w 0x1fcc4324d8b89a6 0x2ee26c9c32910a6 0x1ad234cc1cb0d32 0x75c40b4d9784e2)) (q (w 0x15242a2861a9b33 0x196e32d865e9b37 0x344a32fc3890f15 0x5e2689c0070022) (w 0x35b2277c4ef01c6 0x7d41644d6d8eea 0x285650a88b283eb 0xbe26cecb1d0b9d))))) (q (q (q (q (w 0xf5c6c74d9f86a6 0x12ec1fe84b89b1f 0x31460e58c5087fb 0x368621a843d0261) (w 0x1b0a6d1c8c102f1 0x369600680070022 0x1782553c149154d 0x22226d3c27d07fe)) (q (w 0x5143234da989a6 0x27ce4f98d6c9b57 0x36aa0fac1f50269 0x18243144d6d8286) (w 0x27be1fd89ee9b57 0x1e026d6c1cb1901 0x15e46284d679ace 0x36c63ba8d609b5f))) (q (q (w 0x22cc3e88b751119 0x2af46414b75909a 0x23ec3c54db391c2 0x20c47d4db58ef6) (w 0x27ca6dbc785177e 0x6e413749f3837e 0xb941904db9836a 0x36f627186609b77)) (q (w 0x36fe3e08d650f01 0x21cc4498bbf1279 0x37062988624927b 0x36c60088cd11b61) (w 0x4400680070fd5 0x11e44264dc3910a 0x1e3c23c876e9b8b 0x371e28c851b07ba)))) (q (q (q (w 0x37263d0818f0f01 0x1dc2689c7871a25 0x34466888791031e 0x372e67f818b1b49) (w 0x1f426e2cdc50f35 0x134c6e34dcd89c6 0x36f66de87909b9f 0x20426e8c26d1849)) (q (w 0x6d40f881fd0dce 0x147c4594dd385c6 0x11a43d5451f8f1e 0x375e04187829bab) (w 0x1e0c6eb825d0485 0x376e6e98c249bb3 0x63c6eec4d30f45 0xf6c3ad8ddf9b16))) (q (q (w 0x254a3adc50d188e 0x62c3e44de19446 0x205a6e5cdcb19fe 0x32f431b4de39346) (w 0x289c3ba4de590fe 0x37a618d8d009bcf 0x170c30d4deb8f9a 0x37b64aa88cb158a)) (q (w 0x37be18d83191b85 0x2e3a6f8c0cd0995 0x37ce164845d0072 0x11726fac56f0be9) (w 0x37d416245738ae6 0x37de1cc85a49beb 0x373c6c58be709f5 0x1dd468244fb9b8e)))))) (q (q (q (q (q (w 0x10dc2f84dcf85be 0x7dc62786289bf3 0x7de16382c91be6 0x147428c83e91b15) (w 0xc6c18c8c929bf7 0x2a441bf845a9927 0x330c1de4a91809a 0xb7c6824cc3836a)) (q (w 0x37866f08cb09a0b 0x1312599c31b1665 0xf743c6415182a2 0x22cc50a868e9bfb) (w 0x3662347c8b5115e 0x16a46e04a15836a 0x36663c5878d0ef6 0x162419f837d1695))) (q (q (w 0xb9c57782831022 0x239c60488d69697 0x1c66a48e78f1e 0x12a266ac00d037e) (w 0xdc622b845d06e2 0x20fa6e0c57912a1 0x18c462d4be997d2 0x15e45768aa311b2)) (q (w 0x37b428b4c5b87b6 0x37a26f6c8fd1272 0x68461c4dff8632 0x1dd40038e018022) (w 0xc6418d800d037e 0xdc228864c9c07 0x18a42f28575006f 0x2d5c2c382c91872)))) (q (q (q (w 0x2c543e7445183ae 0x373451c464d8fa2 0x380e4ea8e029c0b 0x244413c85a90181) (w 0x34cc35882dd0352 0x27e430d857f0b02 0x2aec6f687470eb2 0x1ec42fc8a2311b2)) (q (w 0x1e4c3ce879b0f5e 0x36742e641a98f4e 0x37346b1878e84f3 0x4cc21980c885bb) (w 0x3260838cc108ae 0x10ce12e85991775 0x204470181fd1659 0x183440b45998632))) (q (q (w 0x9742e746b193aa 0xc826b1c57907d2 0xc726cec7e1194a 0xc8439c826d0bf6) (w 0x2bbc64488168bf7 0x1dec47f878a9913 0x340447f8b429bdb 0x8e45778271050e)) (q (w 0x213447f88b29c0f 0x301e2d48c069c13 0x241645689051155 0x3692327c25d0c9d) (w 0x344ae4e0b84da 0x289c18a83131bea 0x1b9c0eb828b058e 0x37d62d48ac492bb))))) (q (q (q (q (w 0x2e5a706cdcd0cc1 0xa2c37383130ade 0x2e5c18a8cd08adf 0xa2c2dd8cc30626) (w 0x1b242718b308dcf 0x359a598c6c10d86 0x1b1e46c87010d8e 0x239a6d2c7c91b49)) (q (w 0x23643a388e107d2 0x239c2338dbe91cf 0x382a6dfc6110a1a 0x1f241908313062a) (w 0x322c0b08baa9c17 0xb2420981df0006 0x2be422081131be6 0x320e2718c829757))) (q (q (w 0x36cc6e384e317c9 0x37ce46c87011a22 0x63c3cd88fb0f59 0x94c2dd8db51ab2) (w 0x14341648113188e 0x5240c1807d07b6 0x11441908d2d175a 0x36d611c87e103ae)) (q (w 0x114611c84510fc1 0xb2262fcc5f10f5 0x117c62381131232 0x14342288db31233) (w 0x13da228cdb51a22 0x5244da8183173e 0x39419b833d175a 0x103430389a90942)))) (q (q (q (w 0xc6c18c8af90c52 0x2382206c2c90226 0x1014250c3db0eb6 0x2eb40a4818300c6) (w 0x10342518d2d0706 0x7ec22883f306ca 0x319c08783bd036e 0x14340f882c90226)) (q (w 0x8e43f0832103fa 0xd9611c84510b82 0xd941c1cd111ab1 0x44c0fb8baa87e7) (w 0x1c042348dbc83ef 0x103668888d91ace 0x128e3cd84691079 0xd940fb840d07e5))) (q (q (w 0x2eaa0fbc23908a2 0xfce50982871766 0x7de1b281f71be5 0xd963c884690f81) (w 0x3672110ca350441 0x10360fb82390632 0x1dba228cca90d61 0x232432884791ac6)) (q (w 0x11444738aa905ba 0x7dc28682390b76 0x204216ec40d1a22 0x193c3b8475b902a) (w 0x15ac40b464f957a 0x193c22f862b055a 0x1034688875b0aee 0x24641c1464f83ee))))))) (q (q (q (q (q (q (w 0x193e206850d0c9e 0x19443918d631b31 0x239c3478aa91192 0x344416e864f08a2) (w 0x143411c81f7081a 0x5246458c4283ef 0x266c16ec181030a 0x310a206cc8d0226)) (q (w 0xb7657c82dd021e 0xc64228c26d037d 0xc6c6a982dd0642 0x20564ed8aa28c9f) (w 0x1434473cc470a1a 0xab46518a129233 0x9ac18e82871346 0x7dc32782390642))) (q (q (w 0x28d60448cb29353 0x2eae62181db1759 0x2c02336c0890cd9 0xc640df4bb3821e) (w 0x15d2654c31b1ba2 0x1afc2bb8a151926 0x1b142fc8aed0c36 0x11a44aa88cb1952)) (q (w 0x103462182c3065a 0x354c37f81a70d82 0x2bb2654cc8d1766 0x32a439b4d678bf2) (w 0x7dc5d98c8d1aa6 0x15ac3144ca99352 0xa844d182ad1426 0x3666190826b063a)))) (q (q (q (w 0x1b0c36284e31629 0x62c3264d9d8d82 0x276c62381a91472 0x154c6ce8a350a1a) (w 0xa846438a130226 0xabc190826b063a 0x32a46cc8b3f1766 0x6a611c81f71352)) (q (w 0x7de60081130309 0x193670181f11659 0x7d609a81f50095 0x127c596864d1299) (w 0x272c19b833b03ea 0xb246458c43050e 0x61402f8af9058e 0x4ca0fac1010302))) (q (q (w 0xa8c19b833b093e 0x322c621840d052a 0x6040c2805f058e 0x16662cc8c8d0202) (w 0xcdc50a804b12f5 0x310c50b82950546 0x17c59f82c71916 0xa560808181030a)) (q (w 0x1664190802b1299 0x25220fac10103ea 0x4e459f82c71b2e 0x31cc0c0818500be) (w 0x14340d4810103ea 0x69c15f8bcc8353 0x53446687ea8547 0x11e40c782a30302))))) (q (q (q (q (w 0xb9439b86c5002a 0xa8e64681a905ce 0x60415f831b1a09 0x311c25045998292) (w 0x53417382e50a1a 0x1664151810f0302 0x103c4e744a18352 0x1434250845b1626)) (q (w 0xb8c17382e505be 0xa8c08781850066 0xe0c151c1a90b32 0xb9c172850d188e) (w 0x15c46fc44a18352 0x297a1b8c45d06e2 0x1666209815913a2 0x1434326cc471b65))) (q (q (w 0x17a42ba49a99a22 0x284e02f8096939f 0x284c0028be10135 0x44c0c0818500be) (w 0x26e15182390942 0x128600281df17a5 0x6040c2805f02c1 0x321e2098b12979b)) (q (w 0x61402f81611396 0x12844d481130302 0xb9411c82a30136 0x26e0d482e305ce) (w 0xb9c69681af1b9d 0x354c151c6ff05c6 0x1d02654cbb3191a 0x28d41518d9982aa)))) (q (q (q (w 0x32a448c82a39766 0x6a417382e50136 0x2bc1bd804c9233 0xdc45e9404d8156) (w 0x7dc1468417021a 0xb9428689190226 0xdc604d81a905ce 0x246635f8dc10d89)) (q (w 0x9ac6e588cd1b85 0x354c0c1805b009a 0x7dc62389190112 0x2ecc15183710942) (w 0xb3428682390136 0xb8c17382e505be 0x288c362409b8352 0x284c0c243718d82))) (q (q (w 0x36d60898ca98302 0xe0c6dec31b1bc1 0x8e457e8db5188e 0xb9416f82cd0a1a) (w 0x26c0d482e305ce 0x333c23c88dc8707 0xb3418d8cff1962 0x26c17182e505be)) (q (w 0xb9c4d481a905ce 0x6126fcc1a905ca 0x380e08984a1142e 0xb8c11c83831bf2) (w 0x311a1c1c09b0352 0x37e66468dbd03ee 0x37e43a081551029 0xb3416f82e30706)))))) (q (q (q (q (q (w 0xb9c172850d188e 0x3782707c09b0352 0x60c02d804d04d6 0x311c7078d9d0112) (w 0xb8c1c18df91766 0xb9c04d850d05be 0x36760d482cd05ca 0xd2c22f83db135d)) (q (w 0x276c06a845d08ae 0x6040c289a700fa 0x37e46ce811303ee 0xb9c171809b0706) (w 0x6a416682df05ca 0x23543f5409b8a1a 0x42407486c1174a 0xe0e041878e8353))) (q (q (w 0x292101c2030701 0x40c46840a5804e 0x23460808cfc8703 0x32ba46ac00f196d) (w 0x142c5dc49af913a 0x2ee62808d7c8a17 0x33e2406c1b51019 0x14046a64caf85e6)) (q (w 0x2d561a08b54996f 0x34e257fc42d15fd 0xa9c0154cf9833e 0x33f60ce8d8c8057) (w 0x1a9a202ca4b0809 0xb9c40846a7833a 0x2fce0d98bf29023 0x1aa2306c9d50c19)))) (q (q (q (w 0x4c46a46a993aa 0x14162828d8e91ab 0x2d52582c5091609 0x152467c4b5586ee) (w 0x1406280890e99f3 0xf2a1fec50907f9 0x18c5d3450987ba 0x36946e5872e921f)) (q (w 0x60460181848e5f 0x16a45124ba79026 0x28966808ccf1b4a 0x18e2601c10f1929) (w 0x147e28f8637180e 0x107421783430229 0x3256487811597b2 0x147e38189850a3d))) (q (q (w 0x14344ed8c470a32 0xfa42d4878a9a73 0x19326a6c5cf0b96 0x193628681810202) (w 0x14344ed851f1bf5 0x1b1423389308a3f 0x147c22f8135004e 0x54c69c8101030a)) (q (w 0x147e04d864d02ae 0x56c0c187411929 0x343c0138a048c9b 0x26340c0818502ae) (w 0x193428f8d110202 0xc8228fc09b062e 0x147c3adc75b12be 0x311c0d4451f8472))))) (q (q (q (q (w 0x60c0c080890202 0x2b120d4cbb30a1a 0x1b2436085a90bf2 0x6a40ab81530d8a) (w 0x62c361495f9766 0x6043a0808911a2 0x1c9264acbb30306 0x24c43608b3107fe)) (q (w 0x55c0a989950d8a 0x276c4af8c950272 0x2ecc28683170c9a 0x6fc0068baa8c9b) (w 0xc841898dd31696 0xc5432689d5167e 0x147e04d82390a3e 0x307a326ca030fc1))) (q (q (w 0x1d04017890f1806 0x56c52581830302 0x55c3268d0e8e4b 0x3444080898d0302) (w 0x19343ad86c68c9b 0x193604d83170472 0x1b1449884671471 0x2ecc0d4815702a6)) (q (w 0x232c46b86be8353 0x12e446886f719da 0x119c2fc83ff0316 0x24c436086c30dfe) (w 0x55c0a989950d8a 0x276c0d48c950272 0x2d2a363cbb30a1a 0x1b1c2dd83211ba6)))) (q (q (q (w 0xc5c392864d062a 0x147e04d82390a3e 0xe3c0ab897f1985 0xa2c69686e71886) (w 0xc82326caf919ce 0x1934308895d1996 0x147e04d82390a3e 0xb9417383171351)) (q (w 0x1cda363c09b0a3e 0x372a37bc6c30316 0x14344ed81a9062a 0xb9417382df05c6) (w 0x1b1c04d87250a3e 0x34120d4c09b062e 0x1bfe14586c7862a 0x6a604d851f0352))) (q (q (w 0x147e58980331701 0x6a40898ba70135 0xa2c36382c68eb7 0x26c0d481130eb6) (w 0x6a66dc8ca48137 0x117c623810111bd 0x63c3cd46c78642 0x2b6c483475b8ef6)) (q (w 0x8e42e048d18272 0x257612e890691bf 0x1b1e62382e50d8d 0x2cfa4afc26d1895) (w 0x6147018a1705c6 0x322c4e5497f8226 0x6040c2805f167e 0x16a444a49a98226))))))))) (q (q (q (q (q (q (q (q (w 0x285e58e86349397 0x232c4c284e50c36 0x255455d8b1505b2 0x186a598c5f91446) (w 0x2d2e44c88c718a6 0x8e445c8d2f0f09 0x1e145a585bb112a 0x22642fc82391172)) (q (w 0x180416d8cc89697 0x18842e585cf0c06 0x36dc44a42db8c36 0x243e005890e9703) (w 0x173c5d3c8f30a15 0x2f565ea87a29807 0x24f25d3cba71775 0x24f63c285bb0106))) (q (q (w 0x1e2a60fc3310bd5 0x1c62625c21104ba 0x225c439888107fe 0x1b1e44c87250d8e) (w 0x2bb462382e503e9 0x226444b85f90d8e 0x1b1e04d8b4a83eb 0x1b1a38ccb3f1755)) (q (w 0x55c38c46c7988e 0x1b1c08082e50302 0x7d4449889710b2 0x1f82363c09b0472) (w 0x35ec1668a15942a 0x224c44c88970bf2 0x26c363823903ea 0x7d4172829483eb)))) (q (q (q (w 0x1fba0fac2390d8e 0x2ecc0c187410112 0x1b1e6a987ee852b 0xffc2b487c5191a) (w 0xa545ed8a0d1102 0x225c2fc81f51766 0x7d604d889910e6 0x33fc658846d1445)) (q (w 0x12922b4c315052b 0xfc4506c52b11c6 0x1c9418b8c231697 0x7d411c8aab0426) (w 0x2d2e1098b4a9757 0x2eac19081a90fc1 0x308c5a541a98472 0x2c546138a2298a7))) (q (q (w 0x314e5558c52992b 0x314c18d82951add 0xb3411c81f51556 0xa560d482df05c6) (w 0x1a3e11c8c950d1d 0x20f2629c02f035d 0x314c0c04c959876 0x13041cb84a10306)) (q (w 0x24dc11782370b4a 0x2d2c19b895709da 0x7d455582950d1e 0xb3429e8bab0472) (w 0x254214ac1a905c6 0x21f445a846d1956 0x6a416682950f5e 0x6a611c81f51556))))) (q (q (q (q (w 0x25c19f806315e1 0xa5655581831696 0x5641b8cc4106e1 0xb3457e8aab052a) (w 0x24c2260c239142a 0x366414a84c102b2 0x68214ac23915fa 0xde42ba82c11592)) (q (w 0x36f422f852b06de 0x2d2c19b8c23191a 0x2bf4555853f052a 0x285416f82e3059a) (w 0x2f543c841a18472 0x231214ac46d1876 0xb064468cd907fe 0xa5651185f90529))) (q (q (w 0xb02260c4db1629 0x13043e04295852a 0xb0643f88711ade 0x2eac0d485bb0341) (w 0x13046e141a183ea 0xc4c70589531962 0x1a020d4c315062e 0xb7c4a983150ad2)) (q (w 0x1c944af81a9059a 0xc820d4c1a1062a 0xb944dd81850146 0x268c64444c18202) (w 0x257c5d9823903be 0x7d40d084c10352 0x6fc6a987188ad3 0x136c3dd468f863a)))) (q (q (q (w 0x219413c4725907e 0x2856554891b0ca2 0x2c5439287310336 0x336450488b295e3) (w 0xffc46d4af195e2 0x236e4468cd9109a 0x9e2578c5bb15e1 0x1ffc45a8aa90ca2)) (q (w 0xd242108af110d2 0x60c09c8161001e 0x308c50683d1014e 0x1a3c0de82970632) (w 0x84c4af8569167e 0x94c0d084c10352 0x15a60fa83210462 0x1b0c35f83190d1d))) (q (q (w 0xc8c2fc8b3115da 0x1cdc3628c41032e 0x28d46cc86c11262 0x2ecc19082310ad2) (w 0x68426081a912be 0x11b446e432383ea 0x33fc6678cb10d02 0x1a3e62089188ad3)) (q (w 0xdc43a081390529 0xc6c11a804d0112 0xb0418f8bb30ad2 0x257c19182cd05be) (w 0x7d40d084c10352 0xa5611a804c8353 0x28d46cc83711261 0x2c7431c42c19766)))))) (q (q (q (q (q (w 0x25441b8c7590c06 0x136c21088d911ba 0x222c3e7834908da 0x1ffc3d7887d116a) (w 0x308c0d4886910d6 0x15a40dd831b0582 0x84c19182cd05be 0x7d40d0895f0982)) (q (w 0x6a646d87d08343 0x7d60878c8b0309 0x15d2160c6891161 0xb8c2b443238696) (w 0xc4c65844c1859a 0xc4c4a94741862a 0x1bb459d48db862a 0x2eae18c8cb095e3))) (q (q (w 0x2a642954bd58636 0x1c0068e0098a7 0xc4c6e981bf1bce 0x8c417389d50c22) (w 0x6d40fe88109913 0x1c0088c929023 0x268a40bc31d102e 0x2bbc15686290ad6)) (q (w 0x8c464488170542 0xb9c190881113aa 0x173a0d0c1a10472 0x1afc1e88aed0c2a) (w 0x21bc5068c411232 0xcdc007801310a2 0x221a19bc8d90e56 0x15ae225870506a6)))) (q (q (q (w 0xcda30ac3d10a15 0xcac34543378012 0x34ac2ca81d1073e 0x7462d4821114ae) (w 0x34042dd889d1b9d 0x15e42bf860103a2 0x256439185450b02 0x2aa44a888dd0ca2)) (q (w 0x1a0467f8b4308da 0xb340d082af1962 0x1aaa1cfc2e505be 0x18042c0857f07c6) (w 0x29c416d891b0c06 0x1f6c61d877b1092 0x1e6c42688431072 0x23643a3872b107a))) (q (q (w 0x15fc30081d08d17 0x23746cd85810af2 0x23643a3872b12a2 0x2aa44ac8abb0e42) (w 0x14ac1e8891a83a3 0x34aa40bc1d108be 0x205c45785a90aae 0x2364395821114c6)) (q (w 0x37022abcabb0e42 0x22cc3d688ab08da 0x16a41fa45578aae 0x21fc43c887b102f) (w 0x155e46c872b0aae 0x244c488854317d5 0x1cac652c5a91a56 0x2aec39088d90eb2))))) (q (q (q (q (w 0x84453181990aa6 0x2aa44ac89070706 0x9e41f1864094c7 0x18042c0857f0356) (w 0x11b453889510c06 0x1fec43287ad113e 0x298c459887b0f16 0x1d1c39582af0aae)) (q (w 0x9e2345c68b11b2 0x21843c487f707be 0x23742bc86030c02 0x298e46c872b12a2) (w 0x330e3b78cc70f55 0x11b43c08cc710f1 0x23643958cc314c6 0x330e1ef850a94c7))) (q (q (w 0x21fc3c788af0706 0x2aa449d8a630707 0x331e652889494c7 0x21022b7c56f1995) (w 0x2122664c89511fe 0x219467b4ccb99d6 0x332c47f88d90ff6 0x2d2c1b38957099a)) (q (w 0x37b470481e304a6 0xef41388cc912be 0x68418f856f03e2 0x3324555809b0472) (w 0x257c0f883bd04e2 0x68418f856f0136 0xf4450643bd8472 0x28263928c231412)))) (q (q (q (w 0xab44d18ca315dd 0x15bc1188b43050e 0x332611c81a1063e 0xa1c1568ca31345) (w 0x381c3b282111a02 0xef41298cc90c7a 0x8c411c831f0ade 0xf7c5d343bd8342)) (q (w 0x1dec42385790106 0x213a5d3c83d109a 0x133465d4b17962e 0xe0c651c36712ae) (w 0x66c58b8aab1696 0x24ec3ac896f0eca 0x2aa446c89550c7a 0x257c0f185bb0472))) (q (q (w 0xb24074809b127a 0x16ec4af8ba703e2 0x68418f856f077a 0x17ea1c1c2530472) (w 0x16ec1c187e10c9e 0x8e418f856f077a 0x2d0466543838342 0x2824151877b1696)) (q (w 0xb94424809b1082 0x2a341718b430636 0x6841c183210dfe 0x26143928a50877b) (w 0xb3431087490546 0x6ac1ac86408adf 0x180c3008cf914a2 0x2aec46e87590e42))))))) (q (q (q (q (q (q (w 0x15bc2bc857f11b2 0xc6c1de8a1904b6 0x2d0c4248c3b044e 0x213442188390fb6) (w 0xb8c1668a8d107a 0xe0c19086ff05ca 0x31140e843bd8342 0xabc3458899112a)) (q (w 0x2254622891683a3 0x155e2ab88931132 0x15be44c87ed198d 0x193e47f819d1949) (w 0x16041e88ca31539 0x180c3008951142a 0x21943d68a7108da 0x1cac327887b0ff6))) (q (q (w 0x1c8446c87590e8e 0xa8c5ba464f9576 0x154c327856e8547 0x23643ac872b0aae) (w 0x7441518abb0e42 0xb342e8809b055e 0xe7c18d8235044e 0xef455d86bb05c6)) (q (w 0xc8417281a10dfe 0x150c3b341d18706 0xc146958911017e 0x2fe2d488ff0422) (w 0x2c7432084e70c71 0x18044a881ab0afe 0x1eb4538846d0c06 0x1fec432889f1bd6)))) (q (q (q (w 0x1d643a380bf10f6 0x2aec39086bb11b2 0x1e3c18d82a2817f 0x2fc37f82e31962) (w 0xabc12e825b04ae 0xb8c1668a8d0ba2 0xc8455d86bb05ca 0xe0c1de81d10342)) (q (w 0x1d445ae852a817f 0x173c1fb852f07a2 0x230c328844705f2 0x18843a3874f12e2) (w 0x30ec423857906a6 0x74641e8841109a 0xa8e62288c712a1 0x21843fb88cf14e1))) (q (q (w 0x16042bc857f0f56 0x2a721dec5cd0b9e 0x35122abc52b149e 0x155c1e885cf077a) (w 0x236432887470546 0x9dc3ec43bd9552 0x21c36886b30eae 0xf242d9857d0af6)) (q (w 0x108435d85cf0a16 0x2aec328893b0b9a 0x2aa41a983d11856 0x229c3e888af0aae) (w 0x2264436887f1006 0x8d40e88a63077a 0x26c1cf81bb0636 0x1bfc17282e3059a))))) (q (q (q (q (w 0x34b42c683830642 0x7460d080bf0b76 0x1df43b98ca31695 0x11b46e0889c84ef) (w 0xb8c1668cff1b9e 0x139c320439f85ca 0x15be31c83bd8356 0x21843fb87cb1222)) (q (w 0x15142bc857f0b8a 0x1e743c986b28c9f 0x1724235846d0c06 0x108432786210c3a) (w 0x8d42ab83d11856 0x2a341cf81bb0636 0xc8417282e3059a 0x1d643a38aa90ca2))) (q (q (w 0x11ec6a4439f91b2 0x2834310861d07a2 0x213c43c8ca30af2 0x9dc1cf87a10fca) (w 0xa8c32887470eb2 0xb941668aa911b2 0x13213bcd2d0642 0xf441e6807d1766)) (q (w 0x8d41a9893b0aae 0x32c4457878f1552 0x95c13b889910fe 0x26c0e8825d04b6) (w 0xc8417282e3151a 0x68405f85bb0706 0x21ec23687ac817f 0x34008868e8343)))) (q (q (q (w 0x14aa0e8c681000e 0x359c44942778c2a 0x119c4204383912e 0x205c4d7439f907a) (w 0x25445118caa88d7 0x21e423687aa8c2b 0x236461a8c088c9f 0x1eba345c57915da)) (q (w 0x11b46f2468f964a 0x148c266868f8d1e 0x1cac3ac85cf07a2 0x1c9622f857911b2) (w 0x1d2646c87011c19 0x1d7c46588d71a31 0x33fc2d4846d0c6a 0xc546808681199e))) (q (q (w 0x11ec359474f8626 0x18d426d8a3a8ecf 0x1df631a8c0b0c72 0x99c2de874f0e81) (w 0xb341718de0902f 0x205c5468321062a 0x119c5b44817988e 0x32c466789af0ebe)) (q (w 0x16f44c38d0d144a 0xc8418a82670626 0xbf463a881705ca 0x2fc63a85bf062e) (w 0xb3416f85688ebf 0x36fa2b4c26304ce 0x1d2240bc3831a22 0x9a440b88991a22)))))) (q (q (q (q (q (w 0x4040154749988e 0x1d2440bc31d0057 0x1d2613482630b7e 0x22644598dcd14a1) (w 0x16f446c87590c2a 0xb3417285bf188e 0x26ba3a4c7490642 0xc646588ccf15da)) (q (w 0x98c1338749188e 0x119c57648c38b7e 0x34346588ccf135e 0x16fc4618d730632) (w 0x230e3a4826704c6 0xc6c260c2e50981 0x1d244618a8d0642 0x1d2605f8c750ebe))) (q (q (w 0xfd23afc0bf0041 0x16f468085a9153e 0xc4c1338253135e 0x1d0466785bf0462) (w 0x8c4189875f04ce 0x16fc2de874e8ebf 0xb9417189e91962 0x1d7c5468321062a)) (q (w 0x9a4345474f817e 0x1a2e05f802104a6 0x22b43d58b310f95 0x16fc34587f710c2) (w 0x193a345c0bf0042 0x94c3a4868b0e4a 0x1a2e05f80210b7e 0x7d43628bd11965)))) (q (q (q (w 0x21fc43781a91b32 0x98c18e868b116a 0x2fc3a780210ad2 0x32c46678cee8ad3) (w 0xc646b789af19fe 0x16fc13182670ad2 0x4da2b4c0bf0042 0x205a345c52b18ca)) (q (w 0x254a392c26304d2 0xc644d78ccf1366 0x98c13387490e4a 0x2fc3a780210b7e) (w 0xac65847258ad2 0x9a413185690e4a 0xae05f802104ce 0x149c2668ac30d1d))) (q (q (w 0x2a122b4c61508be 0x149c4ab84a5085a 0x22cc52884cd0426 0x6a446c87590b7a) (w 0x15a445a887f10de 0x843a484c10636 0xb3454680bf0e9e 0x16fc015832105ca)) (q (w 0x1932015c0bf0042 0xc4c5cb41a98dfe 0xa2c0d481670983 0x99c6d98d0c8ad3) (w 0x1936010826304d2 0x193414382490589 0x2fc0158c470042 0x29842968a50858b))))) (q (q (q (q (w 0x37042bc81a108be 0x19361f386408a5b 0xc82347c31b1685 0x2af43e542c5858a) (w 0xb141668dc10546 0x381444c42c5988e 0x3532162cc47058a 0xc6468689af0af2)) (q (w 0x94c133826904c6 0x89c0d546ff8642 0x227451c8d3303a2 0x16042bf87f710c2) (w 0x18846e082a30c06 0xb3416f82e31af6 0x1d1c3958d9b0dfe 0x2262392cc4711b2))) (q (q (w 0x16f416287251ab2 0xb1662380bf0042 0x2ecc54682950e5d 0x3444134895f0122) (w 0x226416682a2852b 0x16a42e582530642 0x23643958895118e 0x1c9618d81d08547)) (q (w 0xb8c6e0872f913a 0x1cac37f82cd05be 0x2f5237fcc4711b2 0x1ec4481878f12be) (w 0x8415182950dfe 0x311c46c8701017e 0xb1405f80210b7a 0x56457f841a852b)))) (q (q (q (w 0x2f440d885f10306 0x2cfc0fa82ad050e 0x9a41318337063a 0x16f429d832104a6) (w 0xac05f85690042 0x89c1de41f5852a 0x1f2c46781d10c72 0x18043fb8861113a)) (q (w 0x37042c0857f0c06 0xb7c17186210c3e 0x1d1c6cd81f5059a 0x12920e8c8d90eb2) (w 0x149c4ab896d085a 0x18d42668cd90bee 0x213445985a90c72 0xb34296864e8547))) (q (q (w 0x16f415181f503a2 0x2aec35d88d90eb2 0xac05f85690042 0x11ac68041d1852a) (w 0x94c13382630632 0xb3439741f58642 0x2982151c2e305be 0x117c0d0852b07a2)) (q (w 0xb3415185791b82 0x1cac05f802103ea 0x98c5d542a391b2 0x1c92162c32104ce) (w 0xb1416682df05c6 0x16f40e882a31152 0x74614a80bf0042 0xb9419081bd0dc5)))))))) (q (q (q (q (q (q (q (w 0x2aa432881f4852b 0x98c14a8cb1063a 0x744172832104ce 0x15a401085bd0b7e) (w 0x2b52015c02b017e 0x2a7c2e540bf885e 0x206c2bc85a90bf2 0x74640f8819103a)) (q (w 0x23b20fac9a90055 0x225c44c85f9118e 0x56c57f841e852b 0x6044098c01171a) (w 0xac0898295030a 0x26c0fa82a3859a 0x143415189a8866f 0xcde015833718ea))) (q (q (w 0xcda1dec25d0f11 0x37cc15141a98352 0x204c0c081f70296 0xa8e01581131352) (w 0x333c30e85791a31 0xa8c14584c0866f 0x6a60d485bd0a76 0x94c0e8809b0705)) (q (w 0x117c24487410516 0xc5c19081f10192 0xb9466081070592 0x1c52064c02b0352) (w 0x334c44e85790a62 0x32c46808953199e 0x9c4064831503a6 0x41c16481c10506)))) (q (q (q (w 0x6a41728cc10516 0xc449340c98056 0x41c16481f103be 0x3242de832105ca) (w 0x32601581a905ca 0x11e41e8852b0529 0x17e460387af0b92 0x187430a845f0e56)) (q (w 0xb942bc88d90e8e 0x2412083c1f5059a 0x41e08388d90eb2 0xd6421585ff0d55) (w 0x15ec0d4c6390c6a 0x229c43688030afa 0x1d6411385310b52 0x746554872311b2))) (q (q (w 0x16440e883c114c1 0x16a429888e90e46 0x22bc4598cb11552 0xb7c1718107116a) (w 0x17dc670410783ea 0x136c31a888703a3 0x8443b241df8c72 0x1394319428b8042)) (q (w 0xf8c32642a38c02 0xc6c68643838356 0x14ac52889db0a1e 0xf4430e85f719c2) (w 0x29843a3875908be 0x14ec01588d91b82 0xb8c16f82cd020e 0x17c21e0c57903ea))))) (q (q (q (q (w 0x1f34207875704e2 0x6b4293831b09fa 0x22542fb8ce11112 0x1d1c22f84790c3a) (w 0x18f446c8dc10caa 0xf0442487ad1a02 0x41c064853b0056 0xb8c17282df059a)) (q (w 0x345a1e0c57903ea 0x1d640ef87cb0636 0x227445585a911b2 0x41c29d802b0782) (w 0x77e0fa82e305be 0x18e431a81d119b1 0xb14129828a83a3 0x7d6426863d0642))) (q (q (w 0xb7c171831b1961 0x23643ac81d103ea 0x77c45985a90056 0x41e064853b020e) (w 0xc7415085bd15dd 0xc846f1823103e2 0xc720e8c0c9020e 0x16f42fd8739151e)) (q (w 0x7442de83f283bf 0x74608380c90056 0x18742e78d870b91 0x7d62bc88bd117e) (w 0x32401585bd1c05 0xa2e0e882e3020e 0x192c38781c51b11 0xb1630186cd0c82)))) (q (q (q (w 0xf0629583d103e9 0x11ec395874714b2 0x370446c895508be 0x2d14162861c87c7) (w 0x11cc32888e90e8e 0x89c55488d908f6 0x231c42b87ed1b82 0x224c4478d0d0f4a)) (q (w 0x2b542078348858b 0x6b41e881f506ce 0xf8c22f87a90a56 0xf8e46c87471b82) (w 0x180430188cf0add 0x254446e85810afe 0x9e21f9c8d90eb2 0x18e430188cf04b6))) (q (q (w 0x149c1e884cd0c6e 0x117c23d84730a56 0x34643d5822707e6 0x1fdc430889b0f96) (w 0x1944474875907c6 0x14aa1f9caa911b2 0x11ae2428c231a3a 0x104c3758a6515a9)) (q (w 0x16341f982c48983 0xb8c17282df059a 0xac69681d10ba2 0xa2c2de80210136) (w 0x6d44fd41d1820e 0xc642de89e28517 0x32408381d10642 0x11e418d8cfe87e7)))))) (q (q (q (q (q (w 0xcb41a4450f8c2a 0x13cc0dd8b471646 0x14ac293833709da 0xa5422f8747035a) (w 0x744287861511b2 0xb9416f82cd0056 0xf8a14ac3f305c6 0xcde554865111d2)) (q (w 0xcdc1f1c31b1a31 0xb7c16680211a5a 0xac2de82e305ca 0xb7c17282e3058a) (w 0x7442c689a9059a 0x8404d802b0ba2 0x74608382950b7a 0x26a4171831b1b9d))) (q (q (w 0xac2de897e852b 0x2f32162c0c9020e 0xb8c26081130942 0x21bc45481df08d6) (w 0x8404d88990056 0x32408382c50b7a 0x22a4162829503a2 0x2102064c02b03a2)) (q (w 0x104c26141079702 0x2f743728b3483a3 0x6140fb815b1426 0x32408988130302) (w 0x3542b941df8056 0x6046da81f717a6 0x271a14acafd0226 0xfac4cd8c2b14ca)))) (q (q (q (w 0xac14a80c8858b 0x2f8458941df83be 0x17c214ac05f000a 0xa3422e85711a42) (w 0x316420b8bd3021a 0x6040c2805f052a 0x1b9c4d484410226 0x16fc064802b03be)) (q (w 0x273c165410d8192 0x2cd40ed835f0402 0x5240c28c591626 0x44c4d48c8d0302) (w 0x2c1c1a442958882 0xac14a81de8597 0x3242df810d0192 0x32634887508057))) (q (q (w 0x367a086c2e30515 0x119c68641df8a62 0x2132145c6811962 0x99c1904295873e) (w 0xcde26a888c85bf 0x1aca1cfc3db0a15 0x1a121f9c7fb10ca 0x52c36144a182ae)) (q (w 0xec2287c15702a6 0x132c26483f7099a 0x4cc503812e8763 0xa3420c85f48a5b) (w 0x54c0ab86c48ad3 0x15c66a986c48adf 0x107c19f842d18c5 0x6740cf85e08ae7))))) (q (q (q (q (w 0x15f61ff870c833b 0x17c63828cbf0895 0xe622b9c573171d 0x35c2cd4399875e) (w 0x17ee0698c908b37 0x2b522ffc0d5171d 0x100c4f74633886a 0x147e002851e8807)) (q (w 0x121c23f8a6f0ea1 0x19363038ae88c97 0x130a355c4870eed 0xcb422943938726) (w 0x2d541f8432d8662 0xe4e1c9896a8dc7 0x1214454886f0691 0x121c19646e7890e))) (q (q (w 0x1c36041892e8dff 0x1bca38ac1111601 0x29443fd4725828e 0x874188472f963a) (w 0x1d060818c9c843b 0x1d261a1841112d5 0x19f2305c10b0c15 0x8cc03d467d82b2)) (q (w 0x1d3e05680b10467 0x1d7e45b832d12b5 0x1d9641989df1041 0x149a40bc5a90b29) (w 0x45c0c2481996a2 0x4445b5481b849e 0x21b61b78452903f 0x22f619089e1126d)))) (q (q (q (w 0x1d22461c0ff0309 0x4c5c348ed94d6 0x2e1a482c3330662 0xa7248bcad50a72) (w 0x22a206dc0db04e6 0x2de4419429d8eee 0x24f65288888925f 0x24f24adc2d70f59)) (q (w 0x1a44c289b10972 0xcc017845a92db 0x243422d836312ff 0x1a43f1490d8226) (w 0x50432947e3960a 0x267c3dc465380d2 0x267e03487d10f22 0x2b424d4c3890ca5))) (q (q (w 0x4445c249af80d2 0x1a46cb8cf09367 0x26a610889a8938f 0x273e19e833f09ed) (w 0x177c2cb8727096d 0x251447283890422 0x245a38fc0690e3e 0x72c5de47278c16)) (q (w 0x30c444a48e580d2 0x33c22c491780d2 0xc3c31585b9000a 0x1166217843b0bde) (w 0x22824f1c9af0f99 0xb2a4f4cc2b135e 0x5044e342cb93a2 0x1f417f8b7093df))))))) (q (q (q (q (q (w 0x1a1464c8aa50042 0x1eb4364813905ae 0x12e4459878b1066 0x44422983f70fe6) (w 0x24541b780e90206 0x6b429589e907e2 0x18f44be802b0c16 0x13cc0348abb1362)) (q (w 0x27a626689ef13c6 0x1eb449381030ec5 0x225445983db1a2a 0x23f449c86dd135e) (w 0x1d8e26689e900d2 0x22244f4c4cd135d 0x37d43098a6093f7 0x281e03483db1546))) (q (q (w 0x1aca3b1c76313f5 0x21843fb8b5106ce 0xfb42954a09913a 0x1fdc28288ce9427) (w 0x7344e24a159126 0x14141a78d6d1056 0x15e445f88cf0356 0xfdc25b8327142a)) (q (w 0x151c09c890d15aa 0xd3e03485b50c06 0x16ec56a842f1819 0x2e5a486c7631842) (w 0x22fa50ac1bd0a96 0x190450481ab0af2 0x16d4301860103c6 0x334419383a30a8e)))) (q (q (q (w 0xc6c25b86390c6e 0x2a3c2298b9707ee 0x2d44615836706de 0x182c06e85bd142a) (w 0x14ac279802b099a 0x105c14843a380d2 0x2d4456a81bd142a 0x261452c83a2917f)) (q (w 0x16ec55d89551362 0x1a43b182fd121a 0x8412e89788747 0x4e40c1807d0b7a) (w 0x1e3c22983f70972 0x20dc29583ed06de 0xe8c4d888bf115e 0xac2dd8abb121a))) (q (q (w 0x1a43b182fd099a 0x224c4648aa28747 0xb540e382ba917f 0x20ac4c18c5a9193) (w 0x18dc1a788bf1192 0x26c431e86af0c72 0x23f449c8abb130a 0x40c074895514b2)) (q (w 0x4e4015818100d2 0x26c456a83f70972 0x273c26680691576 0xd3e3b183a30b76) (w 0x11c423b83570fb1 0x40c03e87b1079a 0x4e40a1892b0306 0x2b541fb84b9096e))))) (q (q (q (w 0x1a445788a71006 0xd3c44c83db1546 0x2aec47e89b10dba 0xe8c2dd89cf099a) (w 0x30aa1a7c0690ec6 0x72c6ec83ed017e 0x221429585bd0042 0xac4148069110e)) (q (w 0x1a431e897d0b76 0x7944678636817f 0x247c33f85370abe 0x2ac428285cf08de) (w 0x2fc44083db18b6 0x24e43958a59168a 0x23f446c8955130a 0x16342e884cd1576))) (w 0x15e43f4888310a6 0x22343b185bb110e 0x5fc069069e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,8296332500252484392701897606357010),(16,11677712430),(18,127242025229758921382625287),(21,16644497502),(27,14564253847),(32,1094498417932353582),(36,7822338328240803946633),(38,53198934853679317580349574),(46,792727552393306248),(52,95),(64,1121515068766748853),(71,6494042137350181625991),(77,100611824271407),(82,114910240563337),(92,117660227911766),(95,614091709883532989132403392571),(96,549957784193497929607120731413282958934050),(100,1117026313419071698),(108,12618009843415447429145),(109,1032477053789744006028922691609),(110,102266796662930),(131,70730425426549530570391599),(134,1089973376687399081),(138,73148646149317537614151818),(167,1094495670428213395),(168,8117553796212875042955),(179,1859759),(183,121508115734677),(186,14832279698),(190,86321931640974),(203,80273610948643),(206,203417369329699),(208,8634040080387332194393),(209,873792345753075846),(210,873796743799586950),(211,124804368777350),(212,4237634335697963120381636660080641146035175458),(213,14905419600110310195234),(214,15101264077),(215,873793445264703622),(216,873797843311214726),(223,107214464712872),(231,15101263953),(232,1094495670428688586),(238,100067437764751),(239,13208413755560050876503),(240,55012618834602977764950150),(244,13873608934620693921833),(247,130870057148278909912268808),(250,7627097243045267550776388003233839),(251,118209782104209),(252,833262149740863630),(256,15638143161),(257,128103306305670),(265,1117016417008984216),(267,10994736874783114616842),(268,10994736881380184383498),(270,8080642281020952273050),(272,102266259734699),(273,1053937981860438154),(274,1053944578930204810),(276,14698373270),(281,918831641232777354),(285,950361788171845811),(291,819754099772031030),(295,1204366),(315,12323438469908307566606),(316,911160442019496553499058372642),(319,11289920813158069854226),(320,11289920815357093109778),(324,1121529913046163637),(325,74961665921321318558793817),(328,837769598330101906),(329,1089971177462849682),(330,9150593984536695742522),(334,15369699448),(335,9187577560622870315190),(337,1711434386102722589),(340,1121530462131069129),(348,413),(352,8929287092249566265450),(353,963872585375948886),(354,8412728725739240865937),(357,601708682528739388760551686338),(365,62481180028238114666491172244628381713),(366,8965991419317903925386),(367,12349464745),(373,12013715603),(380,1612355193965133894),(387,432),(390,12550758542),(391,136905573990583),(401,1044962122310926407),(406,14497276099),(410,14794739153262386675778),(411,9150566911255912357917),(428,1630361895557636173),(432,117661167575174),(433,126457260597382),(434,7895909108658951888924),(436,1121523865061097589),(440,1020099166694207730841494765602),(441,8597218685024632193218),(442,7674741834561635860620),(448,118207634554904),(449,2028448958774950037906251193794577),(455,73450729886136926427529384),(457,1053963273782313099),(460,121510666264714),(461,128656552321162),(463,1504258906900848654),(466,1504253958830006342),(472,4442347877522810263375779480207382),(478,1035907085977919535),(480,62481180615058268016418976167618871343),(497,1035926881617289318),(505,70726182315091620224466984),(506,1657391190574424112),(510,7017998479299053705291418459914246),(513,19109680895795185690677187267669344262),(514,8412701696994047139994),(515,424),(516,12470512451469814947858),(517,12470512453668838203410),(518,118209849516189),(525,981902380739747986),(526,1089988771796639890),(527,1089990970819895442),(537,57180913262609),(543,69521536631065378811347138),(552,878300895263424657),(556,5050921699689747691993955019849914),(561,122408203798455938494070850),(565,1094498418939207836),(586,9187505488733100589209),(592,12550791307),(593,7896044216647773003834),(595,11812544665),(598,26391433527334),(601,136905574064281),(608,4929207435027467398317500863676610),(631,8080633257327412322444),(632,297140974714950986839901093940),(636,123160135155868),(637,871584749101188862989887586336),(640,7785422939),(641,12618090910408166268998),(642,1585333595798208585),(643,183624952004622),(644,12322861942083848118286),(645,1504258906229702670),(647,102814740168732),(655,8929206034601757237383),(658,123709017530457),(662,55616786497414924738887814),(665,194620672491619),(666,194621209362531),(667,194621209395299),(669,15705358563),(670,16242229475),(671,16242262243),(679,15906472108),(683,68009751991583457846370444),(688,1089998668676251814),(692,1094498968963309715),(693,846820508149126330986011484182),(695,1116995522328051832),(696,9150292205975515480184),(697,73148498570861897797746822),(702,111829881547431942942285874),(705,13282196222757367775272),(708,128108541313192),(709,136355079921832),(716,1094495120403906699),(717,116010826260627),(721,8670992152169519997106),(726,466993),(727,1121529913046376658),(731,1585320401457348696),(732,837771247731761298),(745,1094495119531794579),(749,13651113095330339184727),(751,1414189110826254383),(760,846824135369212455401122619414),(765,133605830647955),(767,8486470633048497086598),(770,13724918087124272185396),(773,133605160050835),(774,9187568546273367064743),(775,136355885252788),(778,74962330076133125312413752),(786,13355929156955920621615),(793,69521389057112789134934210),(797,229255959904348),(798,3539038),(799,14351864145614343323654),(800,14942313105852063088706),(801,14315123789751604543522),(802,2312442300355490579888528234397714),(803,14942159955973048975366),(804,15089733908562725388294),(805,73450582483339816570904727),(806,616567590294190183953049755848),(807,8486466127797655748697),(808,3481969),(809,3394610777814538207261),(810,3547451),(811,1094495120471548054),(812,14647165183078376472610),(813,2203913),(815,1053921483749416976),(816,193520556802080),(817,3514641),(818,3547409),(822,13624287371),(823,3514649),(824,3547417),(825,3514653),(828,3318049),(829,3350817),(830,129207382007947),(832,963869287847886934),(833,3186987),(834,11745312907),(835,1040450275608043655),(836,1090000867967975594),(837,557138306461838821665126088838),(838,16645005524),(839,837768498012987450),(840,133605831188693),(842,193520556793888),(843,9187505493131415617730),(844,255044061059643067450268180494),(845,3837283081693209870350),(846,3186995),(849,36272091640008663909163026),(850,80273610948709),(851,2028404386284037923462673126735878),(852,9187568546273367056551),(853,136904567431383),(855,3547447),(856,75264561531072522774569140),(857,32946327961798488759795746),(858,51681006338074),(861,3416379),(862,13872496542762679066649),(863,1035908187906162790),(864,1089951383434608754),(865,702641815480746012),(866,1116972981198831736),(867,8264848490437457002592),(868,1053922586415644778),(869,136355885252793),(870,15052993570294320398402),(871,208914994782300),(872,454634856505791657618867499522093308493890),(873,7379494858986439647366),(874,74962366992199753001500882),(877,103371275130816213738512454),(878,3514703),(879,3187027),(881,1121529362149638288),(882,1089990971155439762),(883,8302012232500166361208),(884,282280555275775397087943393298),(885,1058469622188753101),(886,1026940026280878283),(887,3514711),(889,8117522241875204046988),(890,675591627326840914),(891,47153715432770366409023521),(892,517970588104065111),(893,3514715),(895,136904298913987),(898,12618090910408166268950),(900,13356541721272637874250),(901,16645005533),(902,58827831894033),(905,8929066404873044705419),(906,14429593735),(907,8412728726289198416066),(908,1040438178900009098),(909,58829979648014),(911,124830556474766028901408815),(912,3416427),(913,3481963),(914,8117522241875069788300),(915,4929207430795747346755941123440822),(916,222109000089699),(919,7707895041900048225547753542402100),(920,51681006272538),(921,101715093700662),(922,1855549573910167632),(923,684627416971264024),(924,1507501),(925,55617118538808251510825103),(926,3449203),(928,118209245290641),(929,1121520015294005401),(930,12322906983029065572432),(932,1094503367077224661),(933,299612622926008835875686055961),(934,3984920108318981578781),(935,62871669594184056575180936),(936,1117026313418997970),(938,2842959),(939,1414180314733232157),(941,6862873421734660751393),(942,837771247530205330),(943,601708682971479263127449272524),(944,9003105606939157643476),(946,94909310753744476157894682),(947,2454441459872115170893593149980697),(948,1058466323049701515),(949,436900847076114464),(950,940939013525358918276846411805),(954,1026919683100868776),(955,16711983320),(958,14020615486986320289900),(970,1507377),(986,15101198429),(987,25503178860),(1001,1121529362955043000),(1002,123709555384477),(1004,247615514018863101733507317766),(1006,9150422830158267515032),(1008,101166748074128),(1009,58830046847002),(1011,1094498968963555482),(1013,981864992377716826),(1015,1008886590141939808),(1017,58830046847058),(1018,3579064711052293357600),(1020,963870386151424146),(1022,128654538793098),(1024,8633918497494601515146),(1026,1053958323832209555),(1028,208914994700379),(1030,136905439895721),(1032,1121529360404586665),(1033,14429937811),(1034,1008926173768196184),(1035,199018785882154),(1036,8412728726288393060509),(1037,963870386017124486),(1039,14497276039),(1078,972895731106586825),(1115,1094495120471548102),(1116,1008901983707070513),(1117,183624952004678),(1118,9150422830157999079576),(1120,1026942225639678146),(1121,10268819591),(1122,423388948615282714),(1123,1117019166458323040),(1124,11437526317883373985814),(1125,3449209),(1126,53332421574688),(1127,36574323072387726801436706),(1128,11142315338119512449051),(1129,12619077197077225750535),(1130,13087727702),(1131,1693419988130259032),(1132,3383390),(1133,133053457694834),(1134,544999332895195192),(1135,15705358383),(1136,436900846807679008),(1137,15101239504),(1138,463901001343385614),(1139,74961665939354407692075105),(1140,3481959),(1141,4243233078744483151910),(1142,601709589665870997346227650754),(1143,4464580488031405129753),(1144,2028466291749516060052333485178886),(1145,3023183),(1146,119303521919056),(1147,544992186069549104),(1148,11142297321521979711530),(1149,3947963552182848315406),(1150,3506270),(1151,481936841134981167),(1152,1261591),(1153,12986944728738331566097),(1154,133603750527158),(1155,11142315338119512449038),(1156,8965991420966902775942),(1157,27649802332),(1159,73148092724462484783751307),(1160,208915330334773),(1161,1657391190573965353),(1162,118211527385238),(1163,8634085085595334041626),(1164,614087778107247297472865435704),(1165,58830180974640),(1166,8412728728488691384474),(1167,14315123807345938333762),(1168,1121520012542247048),(1169,123709018415257),(1170,3984933620767533563933),(1171,14429659278),(1172,14429667481),(1173,100953275899619970961358928),(1174,84672663699510),(1175,70728875476662241932468250),(1176,963850593868234838),(1177,1121529363693240532),(1178,6715272446999947296814),(1179,102266997932188),(1180,3514721),(1181,3481935),(1182,1711496515891724378),(1183,93693927983656080322551830),(1184,125909182128248),(1185,3449143),(1186,3383643),(1187,104575551798932480008347677),(1188,837749804301860922),(1189,837755852756664378),(1190,102266662428828),(1191,102266930888860),(1192,544992735825428536),(1193,1089970077414260850),(1194,3440734),(1195,15101296841),(1196,3481903),(1197,8633760840166997958711),(1198,11142315338119445094414),(1199,12282306705),(1200,963849490866233359),(1201,123709823754443),(1202,64080595611984007657504902),(1203,128108541313191),(1204,120410617782426),(1205,1053963273782313164),(1206,15385638519639512858650),(1207,3449175),(1208,3383639),(1209,133605831123122),(1210,819735405792378934),(1211,127008090284167),(1212,3800452647788931833870),(1213,100615582810248),(1214,3547439),(1215,118761685377159),(1216,2810191),(1217,9150404798711757217846),(1218,3416445),(1219,963867632808181806),(1220,1094498968359362743),(1221,10336018579),(1222,12550611091),(1223,16309330098),(1224,120409073827982),(1225,10335953035),(1226,102814740168794),(1227,96217603424395),(1228,102816082477195),(1229,14430003350),(1230,995415378645057723),(1231,74960116133594950842122268),(1232,1163291),(1233,12282405030),(1234,819741454247182390),(1235,14698602643),(1236,3948017612971301003293),(1237,3383631),(1238,221199),(1239,876636),(1240,3416411),(1241,968380584526274698),(1242,120956816359563),(1243,136904298651801),(1244,995414277253963912),(1245,123707340300424),(1246,954862087452139666),(1247,116560313409685),(1248,8486484121853924925523),(1249,8929260079443331440723),(1250,1612355193964904486),(1251,1094425293093298202),(1252,1013428126947156118),(1253,128657893728352),(1254,8634085096041432768608),(1255,123160135155913),(1256,16309330130),(1257,202317321011297),(1258,16711983288),(1259,233653200879664),(1260,9187505488733838868674),(1261,123159933321309),(1262,1941713),(1263,1414189110826229786),(1264,1116994424628682904),(1265,128653330186268),(1266,8486484158686758821927),(1267,13355929156955450859567),(1268,1810539),(1269,36271648796553706417479720),(1270,3121529),(1271,1094425293093298205),(1272,2028404384168011861222355525255174),(1273,8412544060560386654376),(1274,11142297321521979711502),(1275,13208332681418425950255),(1276,3416435),(1277,128657693294682),(1278,11142315338119445266446),(1279,123709823754385),(1280,7158174455901702930566),(1281,828755250638954631),(1282,56524071171448703609356424),(1283,66527634923612),(1285,1666398390298755122),(1286,9150598488137800417432),(1287,9187505493130475708561),(1288,1008927826727501980),(1289,123709555286161),(1290,136355751174322),(1291,940871004143049900701277126690),(1292,837748699420827695),(1293,120960977617083),(1294,111829918476942290041921591),(1295,208913383727155),(1296,3121467),(1297,544998783139381304),(1299,15369437304),(1300,1693419987257720888),(1301,1666466560019808306),(1302,9187505493132220842129),(1303,123708548259985),(1304,13651108582383788974135),(1305,11476877451),(1306,14698029195),(1307,15705268371),(1308,436900847076180000),(1310,8043600124601765904416),(1311,3984978645767281827866),(1312,11031603344631304355874),(1313,761188061149233288),(1314,1026919682966675591),(1315,1878064824006098994),(1316,128655344099466),(1317,14698438810),(1318,648596970684858415),(1320,25502244956),(1321,25503375452),(1322,1094495120404332698),(1323,202317320814640),(1324,3449191),(1325,68917073748282960992985282),(1326,1504258906900848714),(1327,8966144560948835467414),(1328,58830852178000),(1330,8412728726839155589314),(1331,9187505493132019597506),(1332,126039482614137331198418970),(1333,8412728729038447247554),(1334,27649802348),(1335,119861331779735),(1336,13872496542762007986201),(1337,102815746965555),(1338,136904768684149),(1339,136903694680169),(1340,9187577553475574890696),(1341,1121515066820534441),(1342,136903694622889),(1343,1914089222441615402),(1344,123708816728209),(1345,1121520016703504534),(1346,8117553796213009563823),(1347,199018786078794),(1348,3947868970543292301326),(1349,7674746338161263214731),(1350,1482928),(1351,12148129936),(1352,64986588856281901023961222),(1353,1053937981860438159),(1354,2028466291749516060051783729364998),(1355,873791246241448070),(1356,8412728726838417309849),(1357,14698127510),(1360,14698127502),(1361,6510313560),(1362,423369154989801494),(1363,86321730297995),(1366,1062978719843696715),(1367,2028466291749552949036331521163270),(1368,202317388120161),(1369,247615514129579596624534192134),(1370,12349415569),(1371,1035925232752582790),(1372,981886983818403975),(1373,3407966),(1374,436900846807285789),(1375,8043618181336037245072),(1376,8412728726289198366865),(1378,63778922938460),(1379,1228827),(1380,1228939),(1381,53332622934048),(1382,247615514129584100224161562642),(1383,423370803921633306),(1385,15101296721),(1386,8486475169637500256450),(1387,15101296729),(1388,66498705311953524133896332),(1389,1261583),(1390,4464535452035131523097),(1391,118761685926023),(1392,1950088878576943126),(1393,15101198425),(1394,1228815),(1395,1121523865061089449),(1396,75264635318071910108684488),(1397,9187573047126564462797),(1398,544999333499224152),(1399,8486331036855090659496),(1400,599231895903395886976105873617),(1401,1585320400987529296),(1402,3468402267055859392541),(1403,101167352135827),(1404,133603012305043),(1405,1666466560019808338),(1408,10067517575),(1409,120960977551547),(1410,1558304301117038618),(1412,1117012562409168989),(1413,202317321011280),(1414,1026919682631098536),(1415,118761684885575),(1416,1089973926376136850),(1417,118211594018951),(1418,66528171769948),(1420,846805999452776386206116528150),(1421,118761685926041),(1422,36574027906474746008993826),(1423,10066550799),(1424,1053942374470344758),(1426,208915330392156),(1427,12766097243746845032539),(1428,1058448728715903115),(1429,680124364347875382),(1430,16711549081),(1431,916177787583101432530488442964),(1433,125355601141899),(1435,133053122240658),(1436,8929066404872709161106),(1437,8929215044004330766538),(1438,8929282601297611768013),(1439,12349530259),(1441,837768498281513018),(1442,24696913997),(1443,1089990971021205705),(1444,8929264583050610270409),(1445,9150598488137263153296),(1446,136904768684185),(1447,14905509701243808317480),(1448,8412728729037172129949),(1449,574474002033400409435051335854),(1450,136905439715529),(1451,136904701575337),(1452,522480785271013458),(1453,120410617757883),(1454,133605831155925),(1455,981904030141407378),(1456,12550643854),(1457,1630361895557619754),(1458,11342651537),(1459,100066833702966),(1462,102816552386614),(1463,66498447057536491931697290),(1465,127005807689782),(1466,777501306706093033125370069039),(1467,101716369547318),(1469,13208332681419566800943),(1470,11437499272096421175334),(1471,1950085030084952078),(1473,8265109701964690702432),(1474,873796744135131270),(1475,8966135548799832473746),(1476,208914994782253),(1477,29922832695026112912244742),(1478,1035946125889290383),(1479,1035946125889290374),(1480,1094498968963571890),(1481,73450582456316567458594962),(1482,16617053857906804222948496783427518481),(1483,1117026313418735794),(1484,1360113478899384337),(1485,981902926401323098),(1486,14429569159),(1487,8670987648567342129291),(1488,15906611372),(1489,120410684416142),(1490,100615448510550),(1492,963870386017198219),(1494,873799495061913738),(1495,1089992620221554834),(1496,8486511180284925698087),(1497,12282110087),(1498,1414162722278776874),(1499,981868841540862042),(1500,12765583798204147130397),(1501,202317119225873),(1503,123154966773841),(1504,1855549573843058768),(1505,120409074057386),(1506,11745280135),(1507,11745304711),(1508,14698094739),(1509,133055739748507),(1511,1099011914909311147),(1512,873797845257437327),(1515,995415378779332754),(1516,1053962723422060682),(1517,1008891537675518010),(1519,6641602578040726118458),(1521,1099011912761753775),(1522,9150287705671201398812),(1523,9150566928848098377817),(1524,8265123232005697019962),(1525,282281160255261575416230772770),(1526,1504261105521393734),(1527,827014675118119710667733123086),(1528,14429692051),(1529,8633913997743332073614),(1530,8966153565944704819334),(1531,55919534564749182701256838),(1532,96217066496016),(1533,118209245298823),(1534,968374534997622918),(1535,1121521663957368967),(1537,3837386685927330807822),(1538,119857237205085),(1540,1089950282781990928),(1543,1013429777423040668),(1544,53199082445646305766228104),(1545,73146911988708436817862795),(1546,247615514129579597174290006026),(1547,819734300642893839),(1548,247615514129579596624601300998),(1549,6789199049178161004692),(1550,878300895263449260),(1551,134156727894211),(1552,121510666248348),(1553,123709689503900),(1554,16711549097),(1555,15100256345),(1556,15100223569),(1557,8412728724089973784721),(1558,1121530463070388391),(1559,1896078671618916402),(1561,136355079987368),(1563,75264229494205887253414082),(1564,136901480038566),(1566,9150548930945954291766),(1567,819754100107575350),(1568,74959009283906837427200087),(1569,7158165463545855164550),(1570,1008923974476701785),(1571,1117015867252736089),(1572,84122774093878),(1573,8633724777281293246507),(1574,12282355881),(1575,134704335896755),(1576,13208337187767973240879),(1577,8412728721890614984857),(1578,14295900304),(1579,1103483076057931942),(1581,544992186270990424),(1582,972895727415115923),(1583,8634085150470546735193),(1584,8929233021562488823895),(1587,8560298174177856389209),(1588,1008921775722152029),(1589,819754100107386934),(1590,8412728727937257545882),(1591,8412728725739174199490),(1592,4624946526731039330177480918401192),(1593,10268844167),(1594,15033810990),(1595,100067303014454),(1596,1711434386572533789),(1597,70729023428980979499384970),(1598,16712007861),(1599,120406858768467),(1600,13208386729564038815782),(1601,702640713217318993),(1602,75264635309063060177043639),(1603,1094495120403849351),(1604,136901748514993),(1605,101167351849095),(1606,12282208403),(1607,9187577528183787217063),(1609,8412471994168711987334),(1610,9150548933144977547322),(1611,15100256337),(1612,10537255051),(1613,11745337483),(1614,11745280145),(1615,1612355193965043750),(1616,12282183833),(1618,517290349550164463064228655564797193322530),(1619,7674746339811000459403),(1620,95667579125894),(1621,1117025763930816617),(1622,1117021365884239977),(1623,123709555024025),(1624,1116991675178483832),(1626,14698274955),(1627,1585320401255530513),(1628,940871004179884835456470548514),(1629,114852417389826361874776098),(1630,1089988765688963158),(1633,1504258906229186574),(1634,68917073748281861346967709),(1638,136355684065397),(1639,9150675030637351862389),(1640,124806650757288),(1642,1026919682631073959),(1643,133050571571281),(1645,1089990967061004381),(1646,1116992770998689846),(1647,1693419988130259000),(1648,1099011914909573335),(1649,1094495120471548039),(1650,1090000867967713355),(1652,136903225057464),(1657,1094472572160663578),(1658,1612345298024849446),(1660,4464639043075850993704),(1661,11437499272096421175318),(1662,247607957310063223079140941863),(1663,810742502202212376),(1664,1053941280395296874),(1665,15369650290),(1667,15975362285431414972430),(1668,1008926170479853643),(1669,67707889381477186628796509),(1670,1008905284121591904),(1671,47153494062834282639663137),(1672,702645114417979425),(1673,810742502202146832),(1676,1035926881885814886),(1677,9150620988537844391975),(1678,1094495120404390089),(1679,65289927305004256930644102),(1681,10335936647),(1682,11437247068317056942099),(1683,303),(1684,8634112112688173015079),(1685,1630361895557357615),(1686,16644989123),(1687,58830180712465),(1688,96217603448967),(1689,14942313113000029519938),(1690,7895913608963064643670),(1691,15052993577442286829634),(1693,123314898185690955624579138),(1694,123617129618052973334986786),(1695,14021182887209833275440),(1696,10537345171),(1697,13208413748962376736815),(1699,11745312913),(1701,9187573052623585460403),(1703,20106601885204116591857456178595725346),(1704,14020489369151035154518),(1705,10537279627),(1706,1099011914439475347),(1707,1089950282311655439),(1708,53332622901280),(1709,68917073725759463754014865),(1710,8412728726287990104209),(1711,8412728714190879137937),(1712,8966135553199758000274),(1713,13577348630436500594705),(1714,8265105162623284125713),(1716,1396207703839662130),(1717,940939005888312295069405503514),(1718,122407096840672632358789126),(1719,117659019747414),(1720,7896039728446342111318),(1722,2028481148842970340620963707944994),(1723,136905506881717),(1724,64684246752438998931751055),(1727,8412728728487013326993),(1728,517965638153986074),(1729,3579091738697773875229),(1730,11437526291494759424041),(1731,299616854609000257957973581858),(1733,981863890114289680),(1736,9187505493131415535773),(1737,128657490935875),(1738,262474119626695491017844785186),(1741,206716307021912),(1744,995412625906122888),(1745,564566249851460306447029665932),(1746,810742502202245148),(1747,111829881506892948957519927),(1748,1053962166686457949),(1749,1121529913448792245),(1750,108203104088588605979025455),(1751,13208413748961638539311),(1752,73450656238788712510881960),(1756,99517682008208),(1757,12282364057),(1760,544992186069614648),(1761,981883686357368922),(1762,9150422813660022513722),(1763,871584746666182590624483213344),(1764,7895891089862395871265),(1765,54408008319310178454085665),(1766,1116978477548707933),(1768,16711491729),(1770,8486186877131357364311),(1771,981863889644150799),(1772,11142815284410213326886),(1773,136901748514985),(1774,981868288160800792),(1775,8043465042452072341537),(1777,1089973376754573478),(1778,14020642521782116122710),(1779,6789212565475876470904),(1780,1053941280126771306),(1783,119858043002970),(1784,986403780672282771),(1786,63778855829596),(1787,71335294344911141041684618),(1790,1089950282312065105),(1791,128654136025194)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576113 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13d43bb8c370c4d 0x22436441e589e6 0x2ba41548d90869f 0x294438f87588553) (w 0x18b42df8b5286af 0x157e067875c8747 0x29e233fc22f0441 0x1594313475d8eee)) (q (w 0x2d4a3b1c43b0d22 0x16141ad8ce90bc6 0x13f41a482cb03ca 0x1d8e3bb85bf0ec6) (w 0x11666108459181d 0x17dc401c2b91215 0x1d8c22c82a9117f 0xbf426681ad0a56))) (q (q (w 0x17b222cc0bf0eee 0xc3c31380dd0aca 0x1d6438f8de88acb 0x842b285f70c6e) (w 0x13345ab85bf0b76 0x13e418c860b05fa 0x22fc3ae456580d2 0x133422c89cf0aca)) (q (w 0x159c2f54565817e 0xde46c8471f8c4e 0x1ddc57486271842 0xbd453d8c248ec7) (w 0x10ec38f8452917f 0x22fc6f7490b885e 0x116405f856509f2 0x2b542178716817f)))) (q (q (q (w 0x1596034876a88b3 0x222238bc9ef13c5 0x13342dd8717135e 0x105c01582908e2f) (w 0x1a40de89d1142a 0x1f2c2bc899e8ed7 0x1a401589ef0fa2 0x20a416b8dc0921b)) (q (w 0x22343d188870056 0x1dac6628717121a 0xbf426684870912 0x1c5e03480bf08be) (w 0x2c121abc3571129 0x60455d81391362 0x1dae03484a90206 0x3434486c2671849))) (q (q (w 0xc641ab80210636 0x133403488950ed6 0x273c27c8881086a 0x1b241fb8b1286af) (w 0x1dae0348b050972 0x10324cfc5a913cd 0x1334551440d85ce 0x1c5c1ab845f13a3)) (q (w 0x2c9c0c04357817e 0x249c0818b8d13c7 0x220455d89b100d2 0x117c2548aa300d2) (w 0x42c06e85ee8953 0x17dc09c818114de 0x261417e8637138e 0x103444080691576))))) (q (q (q (q (w 0x271e0418978881b 0xd5c2dd840d0951 0x10d438b84f9139e 0xf8a1abc4cd017e) (w 0x2a8a1f1c3191ba2 0x2fc1ab840d88be 0xbcc16f40bf899a 0xd5e1c48a8685bf)) (q (w 0x1a44408be71471 0x1c5e03e89268953 0x14622dbc0690b6d 0x1bfc27b451980d2) (w 0x1bfe19c833b1a5a 0xbf405f88d51209 0x4e43b540bf8882 0x26640c081851362))) (q (q (w 0x105c607864b1576 0x1c223b5c0690ea2 0x37d43f987210bee 0x10fa384c3891576) (w 0x1a4384443f885e 0x20fc46ac8490e13 0x1bd2504c0bf099a 0x15b406446f580d2)) (q (w 0xf6439a40c988a6 0x18042d4872f07e6 0x1d6431c86370c06 0x22ca1f9c06911b2) (w 0x78c6c983f30e12 0x2a2c547831519a2 0x15b422e8111034e 0x16fc61084cd0ea2)))) (q (q (q (w 0x13f41dd83b31026 0x13e4607848908be 0xfdc53786f487e7 0x13e42668c0f07e6) (w 0x10bc23f80c887e7 0x1702064c4f907e6 0x32429d843f0ed6 0x13e45048c21099a)) (q (w 0xb5c3cd40c993f6 0x6b422f84891b82 0x2134423882100d2 0x32e21f9c0690056) (w 0x1fdc37ac57f0b02 0x37044a888dd10c2 0x1c2603488d90eb2 0x1cbe16b8d430f55))) (q (q (w 0x20c43bc83df11ed 0x14bc668872f04da 0x1a4129895514b2 0x1cbc5e785a48e5f) (w 0xc8439c870b0626 0x1c262668709059a 0x44415e856f14e5 0x278c22e472f81d2)) (q (w 0x167c2b1834b0e5e 0x278a2b1c0690a5e 0x167e03487510c96 0x20dc68d8563115d) (w 0x158c22f87088ac7 0x26c43578a590b3e 0x133455d863d12aa 0xebc1dc85bd0082)))))) (q (q (q (q (q (w 0x12240158c2109fa 0xfcc607806909f2 0x16ec21f84fd017e 0xebe61084f90192) (w 0x2a2c0748b010fd5 0x25f43578dd90576 0x1e8c16b86210ea6 0x204c607845f0912)) (q (w 0x10444381cb0af2 0x20fc44688290b7a 0xac1d983bb075e 0x3242dd843f09fa) (w 0x1a427c8c21017e 0x1ddc485864c8193 0x121c6108c0f090e 0x1de2064c4f90192))) (q (q (w 0x20021d7c7890396 0xc5c41f43b99212 0x16141ad83a287e7 0xb2c3bb85e316a2) (w 0x13cc27a848703ca 0x133418b88d483cb 0x2fc1f980c9017e 0x86c0d142cb8192)) (q (w 0xfce2de82ca8747 0x1dec50c89c7108d 0xac50985bb1042 0xb2c0648cc516a2) (w 0x1a401080bf108a 0x10bc21a8726887f 0x11bc12b8d4e8ac7 0xf6c55188f703ea)))) (q (q (q (w 0x14142b184f7073a 0x24e4395874714b2 0x208447e88d912aa 0x16ec42088470136) (w 0xfcc010843f139e 0x1f6c4218839109a 0x1a416580bf099a 0x13de2178632887f)) (q (w 0x10fe0648317087d 0x33a430482f50d1d 0x79405f8d910ec6 0x324243877716a2) (w 0x87c2f383108ac7 0xbc1b7809708a6 0xaa46c88a130302 0x2d440f2814b16c2))) (q (q (w 0x158c1f984870eee 0x79606482cb087e 0x117c4c28a530eb9 0x13344208aa31576) (w 0x7944e785bb017e 0xc5c03482cb087e 0x10ec3ae40bf8192 0x79603489548193)) (q (w 0x1a6a154c45f1635 0x2b2a165c3df0106 0xae438043f380d2 0x158e03488c4887f) (w 0x1d5a05fc6ff017d 0x2d222cfcc791442 0x111a2f1cb51198a 0x1a428e444780d2))))) (q (q (q (q (w 0x182603489028a3b 0x12e225dc0690975 0x1a425b44b980d2 0x146e034851a896f) (w 0x112a28bc0690a2d 0x1a4226444b80d2 0x11260348448889b 0xf2a25ec0690979)) (q (w 0x1a41e643cb80d2 0xf2603483c8879b 0x28e21e7c069079d 0x1a4511462180d2) (w 0x18f6034874a8c67 0x2b72325c0691549 0x1a446e464d80d2 0x1a6e0348aba8d1f))) (q (q (w 0x6a37fc06911f9 0x1a4567401b80d2 0x1c9e034876c8e13 0xe92397c0690e99) (w 0x1a449543a580d2 0x1d3603489248e97 0x1b4236dc0690db5 0x1a401046d180d2)) (q (w 0x1d4e03488e08043 0x251a3b1c06915e9 0x1a4530476b80d2 0x231603488ea8edb) (w 0x2c6246ac06916b1 0x1a457648d980d2 0x23860348bee91bb 0x2c52475c0691589)))) (q (q (q (w 0x1a435a48fd80d2 0x240e0348d2e8d6b 0x23fa485c0691ad5 0x1a448d48ff80d2) (w 0x24960348a689237 0x25e2495c0691b05 0x1a434c494780d2 0x1cc603487308d33)) (q (w 0x36024aac0691b8d 0x1a404d497980d2 0x185603486148137 0x37d24e3c0691b81) (w 0x1a462d49e380d2 0x10ce034843293f7 0x14222b5c0690ad5 0x1a448c450980d2))) (q (q (w 0x13ee03484fa9233 0x2af24a8c06912a1 0x1a40154a0980d2 0x17c603485f08057) (w 0x23da50ac0691ab1 0x1a41d848f780d2 0xec618c895280d3 0xbbc0404a218636)) (q (w 0x288e1998c1e8103 0x379a512c6ef0895 0x136c3294a39850e 0x148e3e985228ca7) (w 0x2cb251dc02f0a3d 0x249c09a87e10146 0x28e17b848f0206 0x21ac45284ed0bc5))))))) (q (q (q (q (q (q (w 0x11c423b86cc8bc7 0x294e1a583cc949f 0x614088810b0d81 0x315c3154a619932) (w 0x8c44a942e185c2 0x298e173895f0642 0x308c64283eb1515 0x146c1d485cc94d3)) (q (w 0xea61f087010e56 0xf861e984d10a35 0x1472268c4cd14a1 0x51c3604a7387b6) (w 0x2a9c6398a798302 0x23404486c094f7 0x10fe21f8516953b 0x10fa277c4ef0839))) (q (q (w 0x20344564a9f88ce 0x94c1188953128e 0x2a7c45a8b2d0632 0x134c0a8888a954b) (w 0x13344da80e3083a 0x40c41a887d154a 0x20746fe87af0202 0x1f40498063031e)) (q (w 0x2c6a98c990f1a 0x3fc07d86c081c7 0x5c45218952954b 0x290e014831b0632) (w 0x1e3454e86c10306 0x38c55287af031e 0x134c263888a9553 0x21f46308aa3099a)))) (q (q (q (w 0x2aa408580d1019a 0x38e28680e3154a 0x2cb41e88a9f1169 0x119427840af815e) (w 0x18dc55186170b66 0x1cc467e82bb0c72 0xa5c43488a30d6a 0xae43ac83070d5e)) (q (w 0x20744a9856307f2 0x2bc134826b04da 0x55c02d84d51096 0x28d40c1888b0272) (w 0x2a94044883510fa 0x1ebc3c681010206 0x38c3e7818b031a 0xbb44a940af81d2))) (q (q (w 0x2ad44a940e385e6 0x2aa605781808c2f 0x2aae09888c10165 0x22c209ac8f50269) (w 0x38a47ac8ad0b76 0x9c6fe81350636 0x53453d86c11116 0x4d60c2805f028e)) (q (w 0x141431c8d870485 0x24e44be875919fa 0x20d439886b50a02 0xac37f83070572) (w 0x228c1358b2d116a 0x135440e87ff10d2 0x38c20681328a0b 0x212c44584d50a0a))))) (q (q (q (q (w 0x2a740a980c702aa 0x1f3c0c6878d193a 0x4e40c2807d026a 0x61209ac0af1552) (w 0x10360c08147153a 0x63c0c5878d0f9e 0x2be05781350f5e 0x4d618d83190c2d)) (q (w 0x196467e82570481 0x256435782730576 0x141620383070c96 0x212a0bbc1770165) (w 0x254c0f183170a0a 0x42441a831f151a 0x1f40488a9d103a 0xc6c3ff88691146))) (q (q (w 0x42609a82cd01d2 0x60c1278a430d81 0x354c33b840d0212 0x2640b180af0326) (w 0x1a3c3ac8cb88213 0x254c0f181358572 0x1ffc43483190636 0xd9c015883505ae)) (q (w 0x21ac6c888b516a2 0x1ebc29484cd114a 0x64e22f80af112e 0xc6c18c890d12a5) (w 0x185e1bb8b4a8a0b 0x2541db87250d81 0x2984532847f0126 0x2bc44b85050c2e)))) (q (q (q (w 0x21ac0c988c10212 0x147c3604617914a 0x51c0a4814d02f6 0x299423f83b70de6) (w 0x2304057889714c2 0x147e452886b0326 0xddc0578b4b112d 0x147e28f81090326)) (q (w 0xc6c54482210581 0x1bcc09c814b1096 0xeb41da83b71aae 0x2bc44b8a670922) (w 0x229443581931182 0x1e3430b881d04ba 0x22b20c9c51f0212 0x2eec1e685590b76))) (q (q (w 0x1e3412e8d570486 0x178c538887c8443 0x2eec2c08cab119e 0xd9c3ff88690b9a) (w 0x22d443588a516a2 0xb041308cba8583 0x22d4015883505ae 0x22c411080210a0a)) (q (w 0x1cac3a3875914a2 0xc1c15c86dd12fa 0x1e343ff88690dfe 0x22945a88367099a) (w 0xf44057889710d6 0x4240c985270a56 0x4263d780af112e 0x21c01e83510049)))))) (q (q (q (q (q (w 0x85c20480f70392 0x1cfc34186df0c7e 0x16d430284f10716 0x1cc4061829b0b66) (w 0x1d5c31c86370976 0x1d72012c1410ed6 0x2944458803d8b76 0x13341f682b90eb2)) (q (w 0x21ac61585270876 0x4243e781890f1a 0x2bc44b88a50f5e 0x11ec46488ce8327) (w 0x185430e85c9023a 0x1ffc43488ad1956 0xc1c35788b505ae 0x16ec15c87470e56))) (q (q (w 0xae43ac8a511162 0x13340c9802b106a 0x225c3d783d10a4e 0x286c3be4193815e) (w 0x1acc2e68253117a 0x1d642c0857f0c06 0xae44a8868f0e56 0xb5c08487ff10d2)) (q (w 0x22d43d7802b106a 0x117c4608491085a 0xf4461584210326 0x2bc44b886b114a) (w 0x4243e781890f1a 0x1d6437a41938f5e 0xb5c15c89510d1e 0x21a445a802b106a)))) (q (q (q (w 0x9435142178ffe 0x1d641fc80c30c6e 0x1ad42b186fb0caa 0x1bfc18382b903ca) (w 0xc4c42589af0282 0x9630887ff10d2 0x3064478813f0975 0x112c224834d06aa)) (q (w 0x3cc37f86ef0df6 0x222c0128a63106a 0x299c43e839d09d6 0x117c2668217090e) (w 0x22940c9852b0a52 0x225c3ff88a310d6 0x1f3c0c4878d015e 0x90a012c1090f5e))) (q (q (w 0x1ad4398897d19fa 0x228c6ab8109860e 0x3fc345413f90d2 0x2c744a841938266) (w 0x12e422f8637084e 0x222c607877d09b6 0x2bc44b87ff10d2 0x1bfc37d87cf059a)) (q (w 0xbdc45a82b90eb2 0x98409f4217804a 0x5c5e386a7103a 0x15c10b8bc90d82) (w 0x1cc436e82730796 0x228c62a86ff0d6a 0x94172883510d2 0x60402f813900fa))))) (q (q (q (q (w 0x89c1e8878d030a 0x6cc46d884b0636 0x1ad41398216827f 0x29ac01282e5106a) (w 0x229447189230a52 0x94057889710d6 0x30ac21e8aaa842f 0x85c052813f1afe)) (q (w 0x8c446d82351096 0x9443588a50636 0x2bc44b81850366 0x4c209fc1810272) (w 0x212a0b7c52702de 0x7240e186a7062a 0x294445885bd103a 0xae435787590576))) (q (q (w 0x149c266864b060e 0x3a4552812b009e 0xb341728835027e 0x2bc44b88691146) (w 0x4ae39c8227004a 0x26d209fc1571651 0xc7454c812709ea 0x1a141378db9195e)) (q (w 0x19e40d541279326 0x26415d819505aa 0x2074137820719fa 0x9cc3ff88691146) (w 0x195418283030b7a 0x3a408c80af0d5e 0xc1c0128101106a 0x4e40a4894f036a)))) (q (q (q (w 0x229409f884b024e 0x3ec59b832110d6 0x2bc44b812b01c6 0x4060128aa50202) (w 0xf443ac87b70a51 0x49e48d85a90572 0xc8412981011162 0x2bc44b812b01c6)) (q (w 0x64a080c8b5004a 0x32bc4dc81750152 0x40424d85270a56 0x4ac071832101f6) (w 0x4060578897004a 0x14ac65780a51371 0x9c36941758a4e 0x64e4a982ab025e))) (q (q (w 0x6d40fd89bf025d 0x5d424c84930326 0xc8408081850302 0x2bc44b812b01c6) (w 0xed43444025804a 0x4060e486a6815f 0x1152095c2110e11 0x26dc015417594a6)) (q (w 0x85e3aa83ca8327 0x88652b88f30795 0x12f2130c3ff0ac5 0x8d405942c187fe) (w 0x85447842e58462 0xbc6178862e86a3 0x14a2282c22b0609 0x39c098451f9856)))))))) (q (q (q (q (q (q (q (w 0x178e19688508ab3 0x52028c0510c7d 0x12e230bc00f0026 0xffc226467987fe) (w 0x1a2632884068d07 0x2492345c4db13dd 0x1bbc22646f589b6 0x1d56523869a8e4b)) (q (w 0x8821fec47b07f9 0x24ec20342218712 0x16ec47b88788efb 0x173c2bb862710fe) (w 0x1ede1e884070ca2 0x21e4467847b138d 0x1d642dd86390c6e 0xbd43d0887f0572))) (q (q (w 0x1a0416681e305e6 0x1edc1298a8d0642 0xc5421d89af10f6 0x133442787e51856) (w 0x1ede43b88511182 0x1e841348dbb0171 0x2e404d818b0042 0x29a2464c2c30f82)) (q (w 0xab44c9805b146a 0xb9c59f894f1262 0x21cc01581931766 0x214405c82c31192) (w 0x232618982c390ee 0x10dc31985ef10f9 0x30ac3db852708be 0x1ec49880b301a2)))) (q (q (q (w 0x6044c9808d170a 0xb3443b88510306 0x3094109887f03fe 0xc5c3e0818b10e6) (w 0x9b419082f30f42 0xb0c18a88c90d02 0x24c404680aa8f6f 0x1edc0ab815300f6)) (q (w 0x1e840c588730426 0xc5c17981ff0f82 0x1a041368c250642 0xb0e16183151192) (w 0x34d23dbca7f080d 0x1e040c687c102fa 0x232616188731b92 0x17c65083170171))) (q (q (w 0x1f046a088c91262 0x21cc6e48781031a 0x5b44bd48c98586 0x6140a580270172) (w 0x1f0446480ff0302 0x1e04439818d1b92 0x26ec05c48c98586 0x6140c080270296)) (q (w 0x21ea478c8c901fe 0x9042e683cb0b1e 0x25f4328893b0b76 0x251c183840710f2) (w 0x1a041798a0291e7 0x26ec05c8313062a 0x23c407f8185004e 0x348c5b048f19192))))) (q (q (q (q (w 0xb8c64549238296 0x2e45d281851ade 0x1e840c487c11246 0xb0c3c0800311e2) (w 0x248e62a86f291e3 0xac6c8862d0a42 0x24c464c805f00b2 0x1e840c487c1191a)) (q (w 0x1e0443b88511376 0x7ec47888c90586 0xb8e171832103fa 0x1f040c481930f41) (w 0xb0c3c082e31ade 0xf7c47941939192 0x261c0ab818300fa 0x2634253893104a6))) (q (q (w 0x1f0434081890f42 0xbf418b8313062a 0x1e040c988270172 0x368a0c9c8f10586) (w 0x10f407342c38142 0xcfc1bb855885c7 0x23261778daa8ab3 0x23c618983150d01)) (q (w 0x101a479c4db0fc5 0xae453649258e46 0x25ee2fb89318b52 0x29424ddc3db1235) (w 0xf444dd88730f6a 0x21ec15c87591236 0x97428f87808f6b 0x21c43a485bf101e)))) (q (q (q (w 0x214418b87c109b6 0x1d6452884cd10ee 0x2e43da887b0572 0x1ed46a888728f6b) (w 0x21ec05c82b90eb2 0x2ad447847b58b76 0x2e44078961137f 0x27be4df80b892c3)) (q (w 0x27bc3c0825d128d 0x2586407882712c2 0x27be15c87591bc9 0x27bc40689bf0fc1) (w 0x27be05c8529099a 0x21ec521c20519c9 0x246c12083cb0b4e 0x25f412e80830b9a))) (q (q (w 0x101c49d8651060e 0x291c4df8780948f 0x1ed405c89ef07a2 0x2586407896110f2) (w 0x1e046b283170f81 0x64c05c8961137e 0x26fe06b829292c3 0xf024f7c2ed1ae1)) (q (w 0x271c22f8c4508f6 0x19440f28a591196 0x10a43b343c1880e 0x379431982750c6a) (w 0x21e43da887d197a 0x1abc3ac82b70782 0x213c3f283070572 0x78c166880f104e)))))) (q (q (q (q (q (w 0xc7c4788c2510fe 0x2e418a89ef0f42 0x149c622427592c2 0x23f431984cd08be) (w 0x72c43c87b510fa 0x30944f7887f04ea 0x2e418f831511e2 0x2584166880f104e)) (q (w 0xf0626a84ba84eb 0x27fc3a489570691 0x1d9e2de82748e93 0x9d411c89871849) (w 0x9d605c88f105fa 0xfd43b6825f0705 0x1d2443c87810af2 0x32f430188710f6a))) (q (q (w 0xa8c43984cd09b6 0x1d646a88a510c6a 0x21fc20382b90ca2 0x1f040f185a904ea) (w 0x1d9c43d831711e2 0x213c42887e510ea 0x1a3a05cc0b910ee 0xe243db427585ae)) (q (w 0x12fc06a841a8547 0x134c2b24383885e 0x106e535852687eb 0x90c1228c4b1431) (w 0x118423286cc885f 0x20dc5148830897f 0x1d163be87448ecf 0x1e061ec83d50d99)))) (q (q (q (w 0xf023d0c4e30ac9 0x289437f43c18282 0x2e723dbc3530f6b 0x17e447547e5812a) (w 0x209e26d87cc901f 0x90a478c9250b2d 0x2c4409f49259a4e 0x261e570830692c3)) (q (w 0x23a462849ef8396 0x1c2613e8708944b 0x28a63b782d70f1d 0x291e1738c890641) (w 0xc9c195859110c9 0x294e1be85888b23 0x2c4059805900f5 0x5744028bd88163))) (q (q (w 0xf6c31e415d8016 0x132450884ca8c7b 0x298618a87749423 0x240a531cb7f060d) (w 0x29a64558789077a 0x1dba4e6c9cd1125 0x31fc2244a6d88d2 0x29ee0f2896f0c42)) (q (w 0x2ba341c3530d05 0x1a242e740af875a 0x1edc4e1844894ff 0x1c6038804c9513) (w 0xa0e6ed828314c1 0xa0a530c6ef0ad5 0xfba141c2bf13aa 0xf6c5df40af815e))))) (q (q (q (q (w 0x1c60018070857f 0x27ca1f7c2690641 0x27ce30882e7144e 0x220444a89a90f89) (w 0x2b024d4c9db1082 0xf7c1e64aa98eee 0x2aee079844a9557 0x28e46f14abd88d2)) (q (w 0x1844190826d04d6 0x2942560cc3905ce 0xdf44b34ac393b6 0xa1c6bb88c91872) (w 0x30e414182c8850f 0x56c10e428385ce 0x259e07f8a96843b 0x31cc562ca350d91))) (q (q (w 0x11fc3734acb9792 0x1c60d980708dcf 0x2b52560ca471581 0xcb41b94acf865a) (w 0x2a460ff8a9086e7 0x156227bc33f09ed 0xca4201455986f6 0x258600589608807)) (q (w 0x2b9a22cc32d08b1 0xba41648575006e 0x36a01bc58703ae 0xcec27b40db859e) (w 0x13de0af890e85d3 0x1a2c3c6110c29 0x69a30ac2f305da 0x297c22e815506be)))) (q (q (q (w 0x1f122ccc4130b32 0x56c48e490f8282 0x85e10b84ba95a3 0x112a4f9c9f30055) (w 0x27ca4c0ccc31302 0xf144eb4ad58e72 0x329a4ebc7b5080e 0x21440c1871918e2)) (q (w 0x1844513807d13ae 0xdf42bb8253136e 0x117c15082c701d2 0x323c3f08491090e) (w 0xc3c63e89a3185a 0xc8411889f3055a 0x84492802b05ce 0x268c0e082ad191e))) (q (q (w 0xc84129823113e6 0x1122187c02b05ce 0x24ec37783cb096a 0xdf620386ff0d6a) (w 0xac17389b505b9 0x1bac1be888685bb 0x1c341ef8a671156 0x1edc3c488630106)) (q (w 0x117c1738611144e 0x2d4416e437d8056 0x1844513837d10a2 0x3134010894f12be) (w 0x3946278271092e 0x26dc24881b5019e 0x7f431485e5006e 0xb2407488111872))))))) (q (q (q (q (q (q (w 0x121c173832103e2 0xac523830f117e 0x20c1a9898081cb 0x3943bd8847107a) (w 0x18a407485e5006e 0x117c2438c390592 0x7c440881fd0042 0xc3c4af8c4d117e)) (q (w 0xac1738a470642 0x396523802a806f 0x7c63c288b91731 0x2104345831b0f89) (w 0x6e40d9860d071e 0xb9c01b8c750136 0x28e435442dd8056 0xac173861115de))) (q (q (w 0x183457c87ee861f 0xb7418781b503aa 0x31d404d802b05ce 0x16746f842dd806e) (w 0x166c2b482c70a76 0x75430687ef051a 0xdc01582e7036a 0x75439c830e83ab)) (q (w 0xac17382dd1102 0x2eb401b8c750136 0x26c42c802b05ce 0x2eb20eac03718ea) (w 0x26c42c802b05ce 0x42146c03718ea 0x184451382850e72 0x1fbc57b802b05ce)))) (q (q (q (w 0x75414681d703b6 0xac1738c750136 0x76e2de81d5806e 0xa941708a530c51) (w 0x16fc17386b1021a 0xac1418c3903aa 0x76c5228c7a821b 0xb9c3088a271916)) (q (w 0x16fc08682870506 0x30720edc02b03aa 0x76c621832104c6 0xb24067810d050e) (w 0x16fc01582e71872 0x16a43a6410d83aa 0xa1c56a41db87b6 0x4340e9802b05ce))) (q (q (w 0x18320e9c1d50b7e 0xb9c61681d3055a 0x754086802b0b7e 0x2e3c6278c2c821b) (w 0xb9c08982c70592 0x74e08680030056 0x224c4398c670f6d 0x1f84074809b03fa)) (q (w 0x1a14650818118ea 0xac17381490642 0x74e0e9810d006e 0x2104440868b0f89) (w 0x1d4c3d0836483ab 0xa1e3be8cc2850b 0x9260018249156d 0x2b044d181d30639))))) (q (q (q (q (w 0x291c19082310492 0x74e086802b05ce 0x41a124cac10055 0x26c12488b90b76) (w 0xa0c0e9803718ea 0x9260e985bf0056 0x1a8a141c5bb03a5 0x18d409d84e50baa)) (q (w 0x277c2ef8d2b14a2 0x4ee35d8721130a 0x4ec3498795047d 0xa0c4e588950422) (w 0xabc4208c930f8a 0xac1738611144e 0x704086800b0006 0x76463a809b03ae))) (q (q (w 0x39401b81d30492 0x1d4c64186208057 0x26e2af85ee806f 0x147428d84691bb9) (w 0x436303871e81cb 0x220444a89cb0545 0x74e21186e88277 0x183a0ebca151131)) (q (w 0x141c5df41d9886e 0xb5c31e423f8796 0xa0e1478d548493 0x132a146c353088d) (w 0xf22152c4c9175e 0x2d32163c7011356 0xac05c42c9892a 0x20c407987aa85bb)))) (q (q (q (w 0x1122170c28d0892 0x10d406442e787ee 0x3fc01381848193 0x3340d385f4861f) (w 0xe5c22b84c7170a 0xd960e8841315be 0xdf61d083270da1 0x3a4325438f8792)) (q (w 0x31bc5328d5a8847 0x9f42cf44359502 0x12562bc8c02886f 0xac5bb8c3d0ecd) (w 0x97434c44b5859a 0xac41a451d8106 0x166e2dd88e08ad3 0x12ea2cfc3890795))) (q (q (w 0x12405845d59566 0xdec09b404984da 0x183610882a28163 0x1582307c2110e61) (w 0x14cc46a463d8382 0x21c40ef88868d27 0x14aa34cc88d1112 0x1ee22c5cc330b16)) (q (w 0x2fa351c2d70056 0x145fa46a994aa 0x1c6607987b68d63 0x2392351c6a30f21) (w 0x349238fc20f010a 0x120c22b473981ea 0x2d7468f4483881e 0x1d36207833b12e6)))))) (q (q (q (q (q (w 0x20464248531108d 0x14a241ec4670ea5 0x2c59c487396a2 0x257e5178a6a924b) (w 0x25ce35a8cfd0e61 0x2a7a036c65b00d9 0x348c550465b89a6 0x176c43a4981829a)) (q (w 0x15242a188831146 0x21d637784488bb7 0x106a0e2c1c5119d 0x28d4361441b945e) (w 0x13742378aa29107 0x1d641688a171347 0x26de15c87470c36 0x16d458e82990181))) (q (q (w 0x15fc69986350b52 0x1f1c46e861b03da 0x13742fc87bd0f66 0x1cf415c87590e8e) (w 0x34f43dc40c183ca 0x34dc31a85b50056 0xae43ac80c108ea 0x17e43de87b30f8e)) (q (w 0xa6631987d08183 0x1cf459789310a65 0xae43a38cdf03ca 0x34cc48f870f0dbe) (w 0x30414c846708ea 0x1f1c26984dd09be 0x1f143e885f90f7a 0xa6647e87d08183)))) (q (q (q (w 0x2cf43e140c18182 0x16a458e87cd09ae 0xb4431a87bd0f66 0x2a6424486330c36) (w 0x1efc3e4852708be 0x1d643a384cd0ba2 0xac3dc85f90572 0x13763e882990182)) (q (w 0x13743518ad70c65 0xa6426680c10fa2 0x44408586c48183 0x5540ad8b928533) (w 0x338226eca5f0b32 0x1a8e20984c70e16 0x1ef61ef80830b3d 0x4441c0818f0029))) (q (q (w 0x121c29549d78216 0x115c04d862a93e7 0x2b3a04dc40f0c0e 0x20c3c5440f90da) (w 0x285e2698a5090db 0x4440858159034d 0x152c20984dd12d2 0x1c6044807089bb)) (q (w 0x27641a4810d08a5 0x1c3c2fe8692821b 0xe2c1c486470fb2 0x17f66ea88928717) (w 0x60c34280951291 0x1e9447788988d27 0xc5407148ef9056 0x4440ab86c081c7))))) (q (q (q (q (w 0x1b0251cc1850306 0x56c0ab8a459476 0x291e4098a390302 0x5ec0178c130d81) (w 0xac4098a39148e 0x24960158924948f 0x294e4458cdb0fc5 0x298a344c68904f1)) (q (w 0x15fc5ca4ab39aae 0x354c5f886c0956f 0x109c3744ac18e2a 0x294c3f989e3027a) (w 0x110456087cf19b6 0x1fca09ec4ab1146 0x2c12374c4d707f2 0x4e454485258a4a))) (q (q (w 0x1f40c2818301d2 0x14d42a98353079e 0x21f437486410e1e 0xf541ec8cd7027a) (w 0x228c434838906ae 0x1bbc36e84ab07a2 0x101c39186ff0df6 0x2a940308924827b)) (q (w 0x28121eac1810306 0x614013814b01c6 0xf540ab86c1154a 0x82400040e3931a) (w 0xa0412b869f0482 0xaec05b80190c8a 0xa6c2c08123024a 0x25444be86710d5e)))) (q (q (q (w 0x11b4183864d04ea 0x21a43ff8a4710fa 0xb5c40e82fd1146 0x1ebc0158835116a) (w 0x2a7451c400181c6 0x318450a40b79026 0x2de28680b710fa 0x173c320803f169d)) (q (w 0x10a41d4809f128e 0x182412e83e908ee 0xfc05b878c807f 0x199449c865107e6) (w 0xc1c37f84070572 0xac41a88a310d2 0x23d201fc6110f5e 0x14ac1e8850b14a2))) (q (q (w 0x28b42668a4710fa 0x167a05bc8a510d6 0x17c42dd88b1027a 0x117c53384eb1116) (w 0x25bc36e8985016e 0x21f40f286ff0d36 0x22944358a2d148e 0x22b45ab88da816f)) (q (w 0x20740158835128e 0x203410087e0827b 0xd2c12181c10ac2 0x251c3da897d115a) (w 0x9740158835060e 0x4f422f881d0f1a 0x21f405b878d04ba 0x401f8897148e))))))))) (q (q (q (q (q (q (q (q (w 0x21f2000c81d01c6 0x20d400080f3148e 0x9407187af0056 0xfe50f82808003) (w 0x193416786050c6d 0x1cfc350803f0c96 0x1004029863f0c8e 0x261425c84bb07f2)) (q (w 0x1ffc37f869b0df6 0x222c00b8cdb10d2 0x55c36080e910fa 0x2d84523813902b6) (w 0x20d40c1824f030a 0x38c3d782fd0056 0x32ba000c00100fa 0x233c30f403f8936))) (q (q (w 0x70c159834d116a 0x2aac2e6845f0936 0x97466b816f0486 0x52418c86c1004e) (w 0x6040c287af028e 0x21a43ff80e901e6 0x14e3c6802b106a 0xc8416689730575)) (q (w 0x1abc0848253016f 0x52452240e3860e 0x6040c2887d028e 0x21a407180e900a6) (w 0x1b7401588351146 0x232c183897d0dfe 0x355c203865103ca 0xb3c0d540539096)))) (q (q (q (w 0x7240e1864b1ada 0x904121820705fe 0x18f2084c30712fa 0x90c1a588ad0aee) (w 0x335c5558cc30b9e 0xaea09ec78d04ba 0xc84166864b0202 0x424129825904aa)) (q (w 0x4f443e81030f5e 0x26840c0807d01d2 0x19440298139028a 0x101c36e897d0d5e) (w 0x21a43ff86ff060e 0x222c01588351146 0x2074000884b0f1a 0x38c0748abe80a7))) (q (q (w 0x14c3e781411aae 0xac41a88a310d2 0x2074000888b1096 0x70c14b89f080a7) (w 0x254c10782070392 0x9b413582410486 0x228c43487ff04a6 0x1022080c02b106a)) (q (w 0x197436f863f01ee 0x18dc213838700d6 0x336c2b1876302d6 0x2d4398820f040e) (w 0x6040c2805f02c2 0x20d443487ff01d2 0x1bfc33980990056 0x1f3c0a0869b130a))))) (q (q (q (q (w 0x1ae012888b1096 0x2de18386af016d 0xb543d787431169 0x1a9c15d82cd05a6) (w 0x1cc435a8973040e 0x20d418386af10d6 0x21443488a30056 0x21a403580e3010e)) (q (w 0x50401588351146 0x1ae445884b0f9e 0xec2084c0e90819 0x228c43480b704da) (w 0x42418d802b106a 0x7fc0bb85288213 0x2a3419082fb0586 0x4046a08a0f018a))) (q (q (w 0x1f454e8d5d0302 0x42409c81431342 0x2294183897d00d6 0x222c425802b10d6) (w 0x14e000881d00a6 0x13c40fe829712a5 0x18e42fb83a70c5e 0x2cb417b82311012)) (q (w 0x31842338461116a 0x15944c2845f08ca 0x134c434869b119a 0xf5c0e9406b912e) (w 0x13544958bb90c42 0x24e41f086fb1146 0x37f41fa41018dfe 0x38a084c0251582)))) (q (q (q (w 0x2ee408083c3017a 0x50426a87631256 0x21a401281090f9e 0x1bec01588351146) (w 0x1aa05ec87d0dfe 0x14c44b80bd004a 0x4425881d1116 0x164277815080a7)) (q (w 0x2a7404b892900c6 0x1f3c550814d1302 0x13340298bc909c6 0x28843d087ce80d7) (w 0x1ebc23c88b5117e 0x15943a9845f00d6 0x2bc2035c3db004a 0x35fc2938c550912))) (q (q (w 0x2f6452886b0a52 0x22c45598a430795 0x1c344ee825d1276 0x1e346ab8cd7080e) (w 0x29ac54c8a2f0a56 0x229443580bd09d6 0xd842b040bd9096 0xbec0f98981086a)) (q (w 0x1e5454688bd0f1a 0x1804344825304ba 0x9d42c385770c06 0x255c1e8845f0e6a) (w 0x21a43ff85290a4e 0xb5c452886b0572 0x1ebc0158835116a 0x14c0358897017a)))))) (q (q (q (q (q (w 0xaea080c81d0002 0x70c4a881ef023e 0x180c30088cf163a 0x22f431c82530c6e) (w 0x133453584ed06ce 0x1abc43487ff0202 0x21ac34d8985060e 0x20d445a82d7114a)) (q (w 0x225c05e87af0056 0x2074000805300d6 0x299c5aa852a817b 0x229443584eb14d6) (w 0x2cf438688b08203 0x28b42438a670f1a 0x229405e81010a4e 0x1ac44b884b10d6))) (q (q (w 0x640e800100a6 0x1d4c26783d70d99 0x24e41f08a4f0c42 0x2a9453c40538dfe) (w 0x2f62de800080d7 0x45e38c9b00d5 0x406015871280d7 0x1e82084c2d70575)) (q (w 0x11b455d411f87b6 0x1ae03587ae827b 0x2a120a1c02507e9 0x189c49983430862) (w 0x133422f800110d6 0x1d4c2bb81431116 0x94458876d0aca 0x22d423c806a8287)))) (q (q (q (w 0x1d4c3d087cf0286 0x961ed80bd004a 0x246a000c5bf0001 0x1ae1e888b104a6) (w 0x121c3d7871910f9 0x117c2c388b5165a 0xc841668001115a 0x149a000c025112e)) (q (w 0xae43ac800109a2 0x1ac4588025112e 0x14a44f488b08003 0x60008025112e) (w 0x2012cae3138d 0x1322000c569017a 0x1ae543838509a2 0x23a464085c50959))) (q (q (w 0x97416540bd880e 0x1e64020876f0396 0x2fc01585bd13fe 0x1e7c53284850982) (w 0x121c3d885790f52 0x17e446e40418f56 0x1043d880010287 0x16ec24387ab08be)) (q (w 0x135c69e8d3a8083 0x33e44f1868f0c36 0x1d1c1ab82a30416 0xae439585a91226) (w 0x240a0b5c4070e46 0x27fc3b7817784ba 0x1e4c0b587a314d6 0x1e7c3d487a70f3a))))) (q (q (q (q (w 0x1eb40158799073a 0x117c2df87b10f2e 0x1e7c5328487090a 0x5ae2a980410f52) (w 0x820e9c8fd0001 0x7ce38681ef8b7e 0x27fa100c5f91261 0x17dc3b78ce1017e)) (q (w 0x117c3b688dd07be 0x1eb43d4879f14ca 0x1ec42bc80410a76 0x1060b587ab090e) (w 0x121c3d8845f0285 0x5ac3d580410002 0x2fb20a1c5270083 0x16ec3d6416b8efa))) (q (q (w 0x2fc68e8a6a8413 0x966298835684ab 0x29ac26680bf03a5 0x1e7c3d48a130a4e) (w 0x97447b41d38082 0x1eac2de87970503 0x17e44f187ad0b76 0x1e7c3d482550002)) (q (w 0x14ac1e88527099a 0x1043d881d30ede 0xbbc18a8cfe83a7 0x14ac45f82550fa6) (w 0x74c020879f0f52 0x149a0e9c0410a4e 0x1e7c3d482cb84aa 0xecc37142ef8082)))) (q (q (q (w 0x1e8c0a08978870f 0x284c21a8a6b0f22 0xbbc0008143070e 0x1e64020879f0f52) (w 0x14ac0e9879b0056 0x10dc3d141438082 0x1f543c8852714d6 0x1043cf87a9067e)) (q (w 0x74c3cd802b0f32 0x15821d3c1430f62 0xdbc1bc89151ad2 0xea40d683f08753) (w 0xc1c35783a71856 0x1e7c3d4800104fa 0x1e640e9879b0082 0x1e7c3d482cb0056))) (q (q (w 0xfdc50542cb8082 0x1e6c000827d081e 0x74c17781e50e7a 0x50c3d8802b0f32) (w 0x10429580410596 0x25e425787548083 0x50e2fc827d11fa 0x119428a8c190791)) (q (w 0x1b741a987b7089a 0x1cda0e9c6ff0dde 0xb2e38a8d5317e2 0x2177cba9154d) (w 0x282c3d843a79722 0x132c20283f70b0a 0x72c1a587ab0ac2 0x1cf415e83cd0382))))))) (q (q (q (q (q (q (w 0x79413e86af0dba 0x2ce43cd83070dfe 0x1e5c52a83dd0002 0x604342806301d2) (w 0x53439b807d00c2 0x1dbc4c089a71542 0x1e643d287a90596 0x269c39b43a98056)) (q (w 0xea46888a350e2a 0x94c53f43a98f4a 0x80c05680ab07a2 0x5ac3d642038aee) (w 0xd6c1ba83d1015e 0x822057c5610696 0xaf435686fb160a 0x1e9426a80af0382))) (q (q (w 0xac3cc800104fa 0x16f44f78796815f 0x1d5a104c02b0f32 0x1eb458286fd0caa) (w 0x1e6413e84d50412 0x4e405787ab0056 0x1e6c0c280e900ca 0x16c000820302ae)) (q (w 0x1e9438a80890306 0x55c345879a815f 0x1e8c05787370306 0x2be38a87370112) (w 0x2a8c36e845f02e9 0x1f406a83db0dfe 0x2bc08581850302 0x1e8c3d2879109aa)))) (q (q (q (w 0x3fc2ac40af8752 0x224c15f851c82eb 0x23ba101c82b0f0a 0x22645d888930af2) (w 0x2ea401780968413 0xd6e01581810306 0x16e21bacb8d030d 0xbae015855f05d6)) (q (w 0x2aa4615849b0aad 0x23e42d68b7c8763 0x1ae435b89591286 0xf560e5827d0602) (w 0x60a1ebc5f50001 0x23b400043d982c2 0x1026353830087c3 0xfdc29785d907ad))) (q (q (w 0x10c645f87e0881b 0x2b3a127c24f07b1 0xfdc43a43d9890e 0x12be2de8020886f) (w 0x85610a838d0b2d 0x2267cb970001 0x73435344ef8bda 0x49c68041cd838e)) (q (w 0x99c12983130b7a 0x16ec590412784c6 0xf7c1438831042e 0xac6358c16842f) (w 0x16ec4a3889c89e3 0x1f408b815d0022 0x60c635826d011a 0x94c0ad835b0302))))) (q (q (q (q (w 0x422b4c02b0042 0x238c08b899d068a 0x9b4053808d0a52 0xac1ad81810306) (w 0x18a42524585862a 0x15441a3854d181e 0x221a252cc230232 0x22cbc9c30dea)) (q (w 0x2e438285ad8dea 0x240c3c145b98056 0x16e46e1888904da 0x11243db85970b76) (w 0x94c37f869b0dde 0x14722cbc02b0172 0x3cc2cb451d87be 0x85a2cbc02b0172))) (q (q (w 0x31ac3bc84f109b6 0x303c22f85971052 0xc2c09c80210172 0xc4c18a85690b0a) (w 0xac0b18119024e 0x9b4003881a842f 0x85c4718c55014e 0xc7c18a8569094a)) (q (w 0xc4c08c81270056 0x1c6c446412782c6 0x2540c142179166 0x21bc18886851212) (w 0x2540878186894b 0x61e00284a5166e 0x2e142be837510fd 0x61c36280d710de)))) (q (q (q (w 0x1cf42528001115e 0x22321bac27103ca 0x35c459837517b2 0x4042de81870d8a) (w 0x85a06bc311094a 0x1b143c783df146e 0x1f404a80930122 0x1ac400041018b7a)) (q (w 0x106c05f8d7e830f 0x63c39b43758912 0x12961348b2c8837 0x23aa2b4c9bb1091) (w 0xf2a2c2c4d90b66 0x226c3ec4597959a 0x278425a45b98fee 0x9ac6eb45c58056))) (q (q (w 0x26843f145d99b86 0x1f418b8da509b6 0x9b42ec826b1a02 0x17b43068b428bdb) (w 0x9b468085a90bb2 0xf0c52b45d984d6 0x277c35c8a3f0ca2 0x60c09c815b1686)) (q (w 0x94c68085a90bb2 0xf0e135826d00fa 0x1c2413e823d130d 0x176604183ae847b) (w 0x61409c80e90479 0x2a8a11ec07d0306 0x17b63dc882b09c6 0x121c04085e31551)))))) (q (q (q (q (q (w 0x104c00040818882 0x17ae2f580008827 0x22f7c5ef0001 0x14e400045f18be6) (w 0x17ce48480008a73 0x229fc5d10a7d 0x17a400045e58bca 0xa4e2e882928bd3)) (q (w 0x220fc5d1083d 0x174420e44118822 0x106620c8000883b 0x220bc4170001) (w 0x181c00045e78bce 0xa3e14780008beb 0x14f2302ca550001 0x2624000453d8ba2))) (q (q (w 0x18263f380008c0f 0x2306c7510001 0x1b54000463d95d6 0x199634880008cbb) (w 0x2cea338c8b70001 0x17445aa46738ba2 0x1a7e2e88b468d23 0x2350c7610001)) (q (w 0x174459e45d38ba6 0x53e0a780008d5b 0x2358cb930001 0xa24000429f853e) (w 0x1ade2e88b388513 0x2f2a35cc5d10e25 0x2f8c00046c18ba2 0x1ba62e88c088dab)))) (q (q (q (w 0x237acce30001 0x174466646fd99c2 0x1c4e2e88cce8e13 0x203238dcd2d0001) (w 0x2e1c000473f8ba2 0x1d4667980008e87 0x23b0cd1d0001 0x3584000476394be)) (q (w 0x161e2e885868f1b 0x2260c4c10001 0x174427b446b88d6 0x1b8e2e886e289ef) (w 0x15ca3c9c5d11475 0x17ec00045738ba2 0x2fe05f80008bf7 0x20e8c1d10001))) (q (q (w 0x2414000475f8ebe 0x182e30580008f2f 0x2345c68b0001 0xee4000479d9a96) (w 0x15862e885608773 0x208ac5d10229 0x1744291479f9b62 0x1e9e51180008a47)) (q (w 0x23d7cd770001 0x232400047498e92 0x1f3e2e889608f6b 0x2372c5d10dc9) (w 0x75400045998b32 0x1f4e4c7800083ab 0xa922d7c5af0001 0xd9400042a58ba2))))) (q (q (q (q (w 0x1aa6354800086cb 0x2141c2830001 0x17442ed410d821a 0x26e04d80008bb7) (w 0x23a6c74d0001 0x120c00046578cae 0x1f562e889be8907 0x226ec4dd0001)) (q (w 0x321c00046a38d46 0x95612a80008fcf 0x21c3c5d1070d 0x257c6bf400186ea) (w 0x58c39381d486eb 0x26144d886bb1082 0x17463e288810d36 0x245a35dc94303c9))) (q (q (w 0xcdc44c47ff93b6 0x167c10e87ea866f 0x192c1ef86dd04e2 0xb5c00a86c90dfe) (w 0x204c074838112ea 0x60403e80930202 0xac3f281831a8e 0x1b8c12a421d8b7a)) (q (w 0x1ddc19685270a56 0x1b8e6a38487035a 0xafc18b87a10d85 0x6046a387ef13ae) (w 0x1b8c3f286851026 0x4e4479421d843a 0x16f436489950a1e 0x8740a987e502ae)))) (q (q (q (w 0x1b8e5fe8974843b 0x50426d890b0609 0x1e861ed8a7e860b 0x2232406c27d0c95) (w 0x20fa40ec88108ce 0x15e464042a38546 0x211c6d68820906b 0x1c54363484b9092)) (q (w 0x21a650a88408d8f 0x1a3a095c27d0255 0x20da435c5ef0bee 0x133447e487d91fa) (w 0x2822445c83710ff 0x117c50a48978316 0x6244ff87789147 0x4443c98184914b))) (q (q (w 0x22c627188fc915b 0xb6458e48b58f72 0x18cc31a861b09ca 0x208c3eb8cdd11fa) (w 0x1d1c41b87b908be 0x104272c2b90eb2 0x228a45bc4870912 0x1ee445b882b0316)) (q (w 0x123c45888369147 0x22dc41588a30f32 0x28d44ba48a38f72 0x1de463988b79792) (w 0x62c464c18d0f32 0x130c2168672919b 0x299c27589630ce7 0x1c14414882f104a)))))))) (q (q (q (q (q (q (w 0x2e422f86ff0dde 0x232450448db9146 0x20a446d882b112e 0x1bbc3dc845f0e0a) (w 0x232645180b90dfe 0x8246dc45f0bd9 0x1d944ba88ed812a 0x2b4402f813902aa)) (q (w 0x209441781850302 0xc1c32a84eb0d5a 0x23be56382608ecb 0x299c3b2882909b6) (w 0x20bc46480e911b6 0x228c05c87b9104a 0x1ab410088328ecb 0x232659284db1052))) (q (q (w 0x22d63b288b5106d 0x209441788c91531 0x1ee445182b90eb2 0x1d9441b88b51056) (w 0x228c27287989147 0x135c19a44e58eca 0x3e41c58669096e 0x140c50580230176)) (q (w 0x1f5c41683ff0e0a 0x122405c81191046 0x1bec3778a99073a 0x23740f2873d0dfe) (w 0x1d1c66e861b0afe 0x20bc412845f0572 0x107207cc49b106e 0x53426281790196)))) (q (q (q (w 0xeb41db80f91052 0x2a642498b5110e6 0x209441784890932 0xedc37940cb89ca) (w 0xb0c5b740f98692 0xd0c23f84391752 0x14a40c1818101f2 0xe2e0a684ed12ae)) (q (w 0x8d402c80a100f1 0xb0203cc17902fe 0x3b403c8139155e 0x111c224802301d2) (w 0x1bfc1ff86ef0df6 0x108423f84390172 0x117c3eb882d0686 0x32c1c588290f32))) (q (q (w 0x1394294882f104a 0x1e64b781e48047 0x44405c80a18e0a 0x15dc2b040ed81d2) (w 0x2e437c8a7f1062 0xcc010825d0f26 0xf440c280950062 0x14a4011851f0ef2)) (q (w 0xe2c41489a501da 0x139441788250196 0x14a401180f908be 0x1394412882f12ae) (w 0x364443e40238196 0x20bc01184cd1182 0x2d9a011c4e5104a 0xdbc22d40319ba2))))) (q (q (q (q (w 0x40c41788251182 0x2fc46a989748197 0x31cc4d240ed8e2a 0xb0629785f082ff) (w 0x8220ec08311c1 0x1db412e857918ee 0x16ec41984b79236 0xae439a85791062)) (q (w 0x1e641e8849b106e 0x2294294877908be 0x2094417851f035a 0x1a2a281c7b90686) (w 0x2ad45b688210e4e 0x1e640c6877916ee 0xae43ac882b0316 0xc1c32a86ff0df6))) (q (q (w 0xefc1c283c08cd3 0x1dc18a82371042 0x1de437f86fb0cd2 0x22dc414882b031a) (w 0x1e640c6877918e6 0x1ee4281882b0316 0x1ccc458868a80ef 0x20a45968321106e)) (q (w 0x6343bc8c73116e 0xefe415818b0f32 0x2a45bb82ab026d 0x117c1df826b18d6) (w 0x1e643bc80770bda 0x140c415818b031a 0x9ac33440778f72 0x140e38085168783)))) (q (q (q (w 0x1ee41e083bf0f71 0x35fc63988b71052 0x25421dfc825105e 0x136c34782b906e2) (w 0x22f41668a1b1052 0x108441187d70642 0x147c41b845f085a 0x20944178a2d0a4e)) (q (w 0xefc3cc818b1056 0xa5c34443718f72 0x20dc1b8825318d6 0x14a4516842107a2) (w 0x1e640c5882b0a3e 0x20bc41187d7077e 0x149a1b8c7b9104a 0x6343cc882b1532))) (q (q (w 0x20bc1b887790312 0x1de03b87b9104a 0x1dc41588cd09f1 0x2a449043718f72) (w 0x2ddc09b43bf965a 0x9fa054c26b0152 0x1ad43b586030186 0x1ccc31b88fd0282)) (q (w 0xefc41b80a90642 0xae437f87590df6 0x314c54c8349087a 0xdd44148a2f099a) (w 0x19d434e882f104a 0x143404c8119032a 0xc8409680b28153 0x18043c086888187)))))) (q (q (q (q (q (w 0x94c63582970c6e 0xae441b87590186 0xecc1dd81ad0936 0x4640ca867b0152) (w 0x133441187d7105a 0xdc428687b900ee 0x16ec49740a98132 0x201c41085890282)) (q (w 0x31ac13481270f6a 0xcf43cc84cd04da 0x8c05f82131052 0x2a403b84eb035a) (w 0xec2093c7b906e2 0x2fc1098127184a 0x13ac1dd81ad0046 0x1dc412882f0686))) (q (q (w 0x20ca093c0a906e2 0x20a40a087e3007a 0x2db4535843b1042 0x299c61283ed1856) (w 0x1334412882f0d2e 0x1ee4093837100ee 0x1d642bf8cb8807b 0x30f415c87350d1e)) (q (w 0x238c1e888fd04aa 0x20bc41187d709fa 0xdc403b84cd104a 0x78c41b82cd024e) (w 0x2a4546803d05f6 0xfb4024412d8642 0xbec0968a6b09d2 0xc84546803d13c2)))) (q (q (q (w 0xdc403b8825105e 0x1a2201ec1270152 0x13f421088e307a2 0xdc403b88230fae) (w 0x31ac14b8253024e 0x20c2024c837007a 0x90c31c8637038a 0x28dc4ac87590cba)) (q (w 0x208c3eb84070572 0x23f420c8253105e 0x1f40468975106e 0xfb4119837f015a) (w 0x13a451a83671426 0x2094417804914d6 0x49c1b88077099a 0x12601e8269100e))) (q (q (w 0x206c5358003049d 0x20418983ed014e 0xf463580490d2e 0x209441780a9024e) (w 0x230a01ec37100ee 0x26e41bd804b014a 0xfc24d82f70a56 0x30841d983f0807f)) (q (w 0x1e640c28c4902b2 0x60c01e87790312 0x20c2024c7b900ee 0x1edc479804b96e6) (w 0x20a4024852b08be 0x3a4624813902b2 0x249c0c281830172 0xf43bc81890f32))))) (q (q (w 0x112a024c7b906e2 0x32a40748449182a 0x20b4001804f0126 0xa1c418404f8fae) (w 0x2c1441980818b76 0x31240c08139099a 0x1bfc37786fb009e 0x117c24488290172)) (w 0x314c295839d09d6 0x6243cc8825105e 0x1dc1b8803d0ef2 0x13e024807d0f72))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,68917073721247615037874290),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,1012735900393173226457181380626),(16,1425454),(17,1013429225384730678),(18,1013424273488666680),(21,183),(24,1121496373310660662),(27,702640713217277984),(30,819740903819624481),(31,1121520017105690768),(32,123709487775768),(36,819740903618297889),(37,100062672502838),(38,53198934853679317580349574),(39,936848788520615969),(40,117570471080877648846643206),(41,123314123386406113793802265),(46,792727552393306248),(52,542278793642921171429886263318),(53,14021155919491226230882),(54,9777116656828877479946),(56,792728652374745227),(59,990891984049061921),(60,343),(64,8670789417608050515982),(71,6494042137350181625991),(77,9187451444438664429682),(80,517963990832963606),(81,1121514516393558169),(82,114910240563337),(87,67707778701016043375304728),(88,7969934802677914607764),(91,435785119409180182841259147286),(92,14362787926),(94,34760639186070445586989094),(95,121510666362994),(96,136349911769116),(97,8006823773479730552972),(100,1121522765885251784),(101,66801084575022792263802934),(107,74961887160650264221007992),(108,12618009843415447429145),(109,126034796605192810220724249),(110,102266796662930),(113,247607957310063220878708228110),(114,106393515591103980252037152),(118,968373985980063798),(124,4624934147330646503405674399219864),(128,136351187067000),(131,70730425426549530570391599),(132,11437526291493953937430),(134,5050891988524120545103512388255858),(138,70730241085215083955568755),(143,6509821981),(149,4243233054552609906714),(154,299609298047864415430300205090),(157,1053965472737525802),(158,12618117929805699014681),(159,129205167079563),(161,544998782937817143),(167,990912325082046578),(168,8117553796212875042955),(174,1053962721878720659),(179,1859759),(181,58829979648070),(183,68010047157495888950247560),(186,63173790476715710720655495),(187,7181033489),(190,86321931640974),(191,6715321993194193952822),(195,1035946121862733938),(201,14362001441),(203,80273610948643),(206,203417369329699),(208,8634040080387332194393),(209,873792345753075846),(210,873796743799586950),(211,124804368777350),(212,4237634335697963120381636660080641146035175458),(213,14905419600110310195234),(214,15101264077),(215,873793445264703622),(216,873797843311214726),(223,107214464712872),(230,2089335797133432116889645822042122),(231,15101263953),(232,990912328974811250),(233,2089335806503787954629580826001414),(234,8265123232005697192032),(235,1117015860943978528),(236,136355885293748),(237,58830381907997),(238,100067437764751),(239,13208413755560050876503),(240,55012618834602977764950150),(242,420),(244,13873608934620693921833),(247,1892398),(248,91282164305955031011942438),(249,127000774139921),(250,7627097243045267550776388003233839),(251,118209782104209),(252,833262149740863630),(256,8121114731),(257,69521499588920502886522927),(260,614087780985137541250898649135),(265,1117016417008984216),(266,1630361895557357579),(267,9150639022727563444238),(268,10994736881380184383498),(270,14429937839),(272,481935193276809230),(273,1053937981860438154),(274,1053944578930204810),(276,14698373270),(285,950361788171845811),(286,517946396431998991),(287,1504325430508339214),(291,819754099772031030),(292,4464575989929335848985),(295,981886983818297482),(298,68917073748280761432686706),(300,1630366294208208987),(304,517964540790104090),(314,544999332492271641),(315,12323438469908307566606),(316,911160442019496553499058372642),(319,11289920813158069854226),(320,544992185129754641),(321,1098998718152204402),(322,7895909108658951815200),(323,56630687440910),(324,1121520564580032626),(325,74961665921321318558793817),(326,1540287703315832914),(327,102816350888050),(328,837769598330101906),(329,819754100241612915),(330,9150593984536695742522),(332,1117010915222438008),(334,15369699448),(335,9187577556224219463794),(337,8043618145048864440362),(338,8080637785666051260531),(340,118211594100825),(348,413),(351,15033565265),(352,1098993769745629283),(353,4624926718783162830414067023356047),(354,8412728725739240865937),(355,194069171617862),(356,9187523509178924023961),(357,968360241749172248),(365,62481180028238114666491172244628381713),(366,1753174),(367,11745435801),(368,103371643899063401802555474),(369,995394484165582994),(370,114360820310152),(371,1540347076943732758),(372,126458670014677),(373,12483764403),(375,7896026205001734037643),(376,9187577554574280925337),(380,1612355193965133894),(386,114860719424477891580616733),(387,432),(390,12550758542),(391,10268778631),(401,1044962122310926407),(406,14497276099),(410,14794739153262386675778),(411,9150593986731289845789),(423,8633733831765856927850),(424,145657470238023674397888280710453490106374),(427,199018786078811),(428,1630361895557636173),(429,963865988104913040),(432,117661167575174),(433,126457260597382),(434,71032509456158976296632434),(436,1121523865061097589),(440,1008906382558543905),(441,1049465171511795922),(442,8412728727937257513105),(446,55497419007054343473973257905394745414),(448,118207634554904),(449,121510397894811),(451,1121517817277055091),(453,564568668072138020313843867800),(455,6774587281134563412350251209130054),(457,1053963273782313099),(460,121510666264714),(461,128656552321162),(463,1504258906900848654),(465,7158178969948368552070),(466,183624683593798),(467,1017933926738837618),(468,8265127751547974066200),(471,8486322008206566809616),(476,579414578187675272741955616882),(478,1035907085977919535),(481,8633886971745507074063),(484,183623811153990),(485,183623811153934),(486,183623811121166),(487,183623408467982),(490,4243215040154100424746),(491,124258908258418),(492,9187514500331140169928),(496,579424855459297241114852474994),(497,1121522761589727334),(503,12349464721),(505,6510313504),(506,53332421509152),(510,470970902724739800522338860973214102921222),(513,2332724718724998253256490438705158),(514,8412701696994047139994),(515,424),(516,52174227238944232049366363492227039238),(517,12470512453668838203410),(518,97863179329587),(519,1035946675981140177),(520,120410819158130),(521,120410953375858),(523,118211661160562),(524,120410684416114),(525,45944568216195854193926161),(526,827014675118106193819792171025),(527,981901281160478835),(529,83016886444082),(535,91282533294879697443012622),(536,1121515066820509840),(537,6979706897),(538,8412728725738234290321),(539,1932160244524965910),(543,53332488683600),(547,1540279456911474758),(548,1540279456911474710),(549,1540279456911376406),(550,1540278906820018198),(552,878300895263424657),(556,69521647356570215791648968),(561,122408203798455938494070850),(565,1013428127148507250),(577,968391028141899890),(586,4464575984433455562766),(592,12550791307),(593,7896044216647773003834),(594,136900942962833),(595,11812544665),(596,74961665939320318536138784),(598,26391433527334),(599,1925166),(601,136905574064281),(602,113648177664781276815917110),(603,6715159837214429855761),(604,1558296054712647706),(605,1558296054712582170),(606,1558295504352788506),(607,123314123386405015691821122),(608,4766935778193287563827619223322738),(615,1117016964482875506),(616,25503178859),(622,69823841890960828628648050),(626,977381185167450166),(631,134155586650226),(632,810745243330011151),(635,8080637777418975797363),(637,106394622693016218626695200),(640,7785422939),(641,1855536378965327952),(642,1414190210337841178),(643,183624952004622),(644,1504255606821888014),(645,1504258906229702670),(647,102814740168732),(651,1585320401323098192),(652,1585320401323098144),(653,1585320401323032608),(654,463918594066341905),(657,9187491977384731017331),(658,104580385368306145383096346),(662,55616786497414924738887814),(665,194620672491619),(666,194621209362531),(667,194621209395299),(668,129208120270962),(669,15705358563),(670,15436898419),(671,15705333875),(679,15906472108),(683,68009751991583457846370444),(684,63173790476715710720688274),(687,102266997989527),(688,1044962120431878259),(689,50583642456090),(690,53332488618016),(692,1053944573896114224),(693,103371644061172647422779414),(695,1116995522328051832),(696,9150292205975515480184),(697,69521278376613707965841523),(702,111829881547431942942285874),(705,13282196222757367775272),(706,7785373773),(707,1035894442466934840),(708,128108541313192),(709,136355080052904),(712,199027308986435),(715,55497297290311987246705499096362401806),(716,69823878820479972760797298),(717,100953829153288755230457870),(719,1504261105521393678),(721,8670992152169519997106),(726,15385386260885707923482),(727,1121520566325100658),(731,193520556802136),(732,569483249037360864517907693574),(738,113648177664781276815753270),(744,1008926175781945440),(745,986399381619105906),(746,57491139286466450171145560106895360006),(748,8486322008206566809615),(749,1666451723256750181),(751,1414189110826254383),(753,14497112150),(754,134705409581170),(755,134704335839346),(756,124808731189362),(757,134155586912370),(759,134154512908402),(760,1099002567986659442),(761,7158178972145177116786),(762,136905641074802),(765,124255217016946),(766,8486511163792654278743),(767,8486470633048497086598),(770,986406529451376754),(771,1017928977057505394),(772,1017933926604423282),(773,118761685409906),(774,1117016966630621298),(775,58827831894042),(778,1026922431410020487),(779,107212048482320),(784,53332488683552),(786,13355929156955920621615),(793,66528171720760),(797,229255959904348),(798,9187491979034468393074),(799,14351864145614343323654),(800,14942313105852063088706),(801,14315123789751604543522),(802,2312442300355490579888528234397714),(803,14942159955973048975366),(804,15089733908562725388294),(805,30790016974870),(806,544983387359035417),(807,8486466127797655748697),(808,3481969),(809,409868251980709917),(810,3547451),(811,986407080079573106),(812,14647165183078376472610),(813,544988887333396560),(814,74962071826278524797993074),(815,1053921483749416976),(816,193520556802080),(817,3514641),(818,124259646742642),(822,13624287371),(823,3514649),(824,986407080079966322),(825,8117553800061971415155),(828,12765664863547799822362),(830,129207382007947),(831,12483674283),(832,963869287847886934),(833,12618090917005437362198),(834,11745312907),(835,1040450275608043655),(836,36573105456671173302943778),(837,62678270173213),(838,16645005524),(839,66528238829624),(840,136903225057395),(841,837765748294303802),(842,193520556793888),(843,9187505493131415617730),(844,886440030163260558108099764314),(845,416),(846,3186995),(847,981902930294153331),(848,9003029041347177382002),(849,9150602994486676242546),(850,80273610948709),(851,2028404386284037923462673126735878),(852,995413728706117746),(853,136904567431383),(854,8670983144970533838963),(855,3547447),(856,68312389450507019835555954),(857,32946327961798488759795746),(858,3959832602),(859,6899902032168378056819),(860,6899902034917157068915),(861,311),(862,13872496542762679066649),(863,1035908187906162790),(864,121510196109427),(865,702641815480746012),(866,1116972981198831736),(867,8265109705263225643104),(868,1053922586415644778),(869,136355885252793),(870,15052993570294320398402),(871,208914994782300),(872,55497419007053436558229601451265015874),(873,7379494858986439647366),(874,1098984973653106802),(877,12618563858742213533766),(878,3514703),(879,3187027),(881,968354193495605302),(882,981904029939548275),(883,1013429227600052344),(884,648584874647511056),(885,1058469622188753101),(886,1026940026280878283),(887,3514711),(889,8117522241875204046988),(890,986407080079450226),(891,47153715432770366409023521),(892,517970588104065111),(893,3514715),(894,1099002568590942322),(895,428),(900,136354810732659),(901,16645005533),(902,58827831894033),(905,9150395803062139527283),(906,14429593735),(907,14429659151),(908,463919145969704985),(909,16644595826),(911,463903200903553035),(912,3416427),(913,3481963),(914,1932092074401251350),(915,114860719424482289627127837),(916,222109000089699),(919,486438792501616669),(920,3959767066),(922,1855549573910167632),(923,684627416971264024),(924,11437373171306787553299),(925,55617118538808251510825103),(926,3449203),(927,136904701190259),(928,118209245290641),(929,8338874179505261527154),(930,481941791085092944),(932,579424855459301748012611674226),(933,12323397936965328486480),(934,8338896712343852466290),(935,62871669594184056575180936),(936,801703412009492506),(937,53332220182560),(938,63779392602162),(939,1414180314733232157),(941,6862873421734660751393),(942,1121530463070650568),(943,571997215002210520882378014834),(944,986406529921523826),(945,8412701704137785655410),(947,113648177664763678119362614),(948,1058466323049701515),(950,7181500496),(954,1026919683100868776),(955,16711983320),(958,335),(966,8338910223695174844530),(969,981902925864427635),(970,1507377),(971,107214867447922),(974,9187537010630480781426),(975,68916815462319288170643570),(976,6980116528),(979,16376160370),(983,136903694655602),(986,136904768397426),(987,56630755123222),(990,1504261105521123345),(999,1058448728984215667),(1001,15369388146),(1002,950359589014364275),(1004,247615514018863101733507317766),(1006,9150422830158267515032),(1008,101166748074128),(1010,14429839495),(1011,986406525491798130),(1013,981864992377716826),(1015,1008886590141939808),(1017,58830046847058),(1018,3579064711052293357600),(1020,963870386151424146),(1022,128654538793098),(1023,70730425570671315716366362),(1024,8633918497494601515146),(1025,950364),(1026,1053958323832209555),(1028,208914994700379),(1030,517946396499173398),(1031,66528171884636),(1032,8634112156672665083962),(1033,14429937811),(1034,1008926173768196184),(1035,199018785882154),(1036,8412728726288393060509),(1037,963870386017124486),(1038,9150593986729276547159),(1039,14497276039),(1043,1053928081825964123),(1050,13208413755560050876454),(1054,544988887064903712),(1061,7261682063565781206096727329161263),(1076,1008908577018429472),(1077,7748434218219788238904),(1078,1053921484755820559),(1081,8412728721890346549405),(1082,1932092624492707862),(1087,14832050291),(1089,8080376546100734115868),(1093,1117014215837507638),(1099,53332219764761),(1110,119861196939379),(1116,1008901983707070513),(1117,183624952004678),(1118,9150422830157999079576),(1119,16711876777),(1120,1026942225639678146),(1122,517972787932479526),(1123,1117019166458323040),(1125,3449209),(1127,36574323072387726801436706),(1128,11142315338119512449051),(1129,12619077197077225750535),(1130,63779392733266),(1131,1693419988130259032),(1132,103369872980071943854538774),(1134,66528238952536),(1135,15705358383),(1136,100953939833753197487767566),(1138,463901001343385614),(1139,74961665939354407692075105),(1140,3481959),(1141,7785513052),(1142,9597673518),(1143,675603172198932567),(1144,58830449360938),(1145,58829979230234),(1147,66527366348848),(1149,3947963552182848315406),(1150,8121114716),(1151,58827831918639),(1152,1261591),(1153,7181041681),(1155,11142315338119512449038),(1158,16711540905),(1159,8264843959346414444571),(1160,208915330334773),(1161,1657391190573965353),(1163,8634085085595334041626),(1164,74961886975982336117243960),(1165,7181303856),(1166,8412728728488691384474),(1167,14315123807345938333762),(1169,66498631524977229295648908),(1171,14429659278),(1172,14429667481),(1173,436899197002973213),(1174,84672663699510),(1176,950379),(1178,6715272446999947296814),(1179,102266997932188),(1180,3514721),(1181,3481935),(1182,1711496515891724378),(1183,93693927983656080322551830),(1184,125909182128248),(1185,3449143),(1186,3383643),(1187,463901001410535438),(1188,837749804301860922),(1189,837755852756664378),(1190,102266662428828),(1191,102266930888860),(1192,66527433523256),(1194,106394622395774242019573792),(1195,15101296841),(1196,3481903),(1197,8633760840166997958711),(1198,11142315338119445094414),(1202,64080595611984007657504902),(1203,7158097893059105800330),(1204,120410617782426),(1205,1053963273782313164),(1206,15385638519639512858650),(1207,3449175),(1208,3383639),(1209,30225580726326076767526938),(1210,819735405792378934),(1211,127008090284167),(1212,63225878470682),(1213,2007147),(1214,3547439),(1215,118761685377159),(1216,14698127495),(1217,9150404798711757217846),(1218,3416445),(1221,10336018579),(1222,12550611091),(1224,120409073827982),(1225,10335953035),(1226,102814740168794),(1227,96217603424395),(1228,102816082477195),(1229,14430003350),(1231,1630361895087595567),(1233,8120967253),(1234,819741454247182390),(1235,14698602643),(1236,70730425570687812417355823),(1237,3383631),(1238,221199),(1239,876636),(1240,3416411),(1241,968380584526274698),(1242,120956816359563),(1243,299616551934895554126225530914),(1244,995414277253963912),(1245,7181443120),(1246,954862087452139666),(1248,8486484121853924925523),(1250,1612355193964904486),(1251,66527366414392),(1252,1013428126947156118),(1253,128657893728352),(1254,8634112177563386011744),(1255,123160135155913),(1256,14831853656),(1257,202317321011297),(1258,16711983288),(1259,7932780074412939157537),(1260,9187505488733838868674),(1261,123159933321309),(1262,1941713),(1266,8486484158686758821927),(1267,13355929156955450859567),(1268,1810539),(1269,36271648796553706417479720),(1270,3121529),(1273,136904298914000),(1274,11142297321521979711502),(1275,13208332681418425950255),(1276,3416435),(1277,66527366488152),(1278,11142315338119445266446),(1279,123709823754385),(1280,7158174455901702930566),(1281,828755250638954631),(1283,66527634923612),(1284,53332219789341),(1285,1666398390298755122),(1286,9150598488137800417432),(1287,9187505493130475708561),(1288,8265127745504016564378),(1289,123709555286161),(1290,6510280736),(1291,208914390720603),(1292,837748699420827695),(1293,120960977617083),(1294,111829918476942290041921591),(1298,15680200893645053157423),(1299,15369437304),(1300,9150269686871960772624),(1301,1666466560019808306),(1302,9187505493132220842129),(1304,13651108582383788974135),(1305,11476877451),(1306,14698029195),(1307,15705268371),(1310,8043600124601765904416),(1312,11031603344631304355874),(1316,128655344099466),(1317,14698438810),(1318,648596970684858415),(1320,25502244956),(1323,202317320814640),(1324,3449191),(1325,68917073748282960992985282),(1326,1504258906900848714),(1328,129665780637790831972638742),(1329,26391433527310),(1330,8412728726839155589314),(1331,9187505493132019597506),(1332,1053968766306402351),(1333,8412728729038447247554),(1334,5608458770086332391440),(1335,119861331779735),(1336,13872496542762007986201),(1337,193520556769312),(1338,136904768684149),(1339,136903694680169),(1341,66194370657973198062354454),(1342,136903694622889),(1343,6979977264),(1344,123708816728209),(1345,1121520016703504534),(1347,199018786078794),(1349,7674746338161263214731),(1350,1482928),(1351,12148129936),(1352,7932933201199121899654),(1353,1053937981860438159),(1354,2028466291749516060051783729364998),(1355,873791246241448070),(1356,8412728726838417309849),(1357,14698127510),(1359,544988887400505424),(1360,14698127502),(1361,6510313560),(1365,183623139598350),(1366,1062978719843696715),(1368,202317388120161),(1371,164714113735627850600897935855355498348561),(1372,981886983818403975),(1374,12618009843414642122777),(1377,1711491018334109803),(1378,8634062595088545005674),(1380,1228939),(1381,1053962719596781674),(1383,1035946675981140168),(1384,8412728728488691384507),(1385,15101296721),(1388,66498705311953524133896332),(1389,1261583),(1392,1950088878576943126),(1394,1228815),(1401,1585320400987529296),(1405,1666466560019808338),(1409,120960977551547),(1410,1558304301117038618),(1412,1117012562409168989),(1413,202317321011280),(1414,1026919682631098536),(1415,118761684885575),(1421,118761685926041),(1422,36574027906474746008993826),(1423,10066550799),(1429,680124364347875382),(1430,16711549081),(1431,916177787583101432530488442964),(1433,125355601141899),(1441,837768498281513018),(1442,24696913997),(1445,9150598488137263153296),(1446,136904768684185),(1448,8412728729037172129949),(1451,136904701575337),(1453,120410617757883),(1455,981904030141407378),(1456,12550643854),(1457,1630361895557619754),(1458,11342651537),(1459,100066833702966),(1465,127005807689782),(1466,777501306706093033125370069039),(1467,101716369547318),(1469,13208332681419566800943),(1470,11437499272096421175334),(1471,1950085030084952078),(1473,8265109701964690702432),(1474,873796744135131270),(1476,208914994782253),(1477,29922832695026112912244742),(1478,1035946125889290383),(1479,1035946125889290374),(1485,981902926401323098),(1486,14429569159),(1487,8670987648567342129291),(1488,15906611372),(1489,120410684416142),(1490,100615448510550),(1492,963870386017198219),(1496,8486511180284925698087),(1498,1414162722278776874),(1499,981868841540862042),(1501,202317119225873),(1504,1855549573843058768),(1505,120409074057386),(1506,11745280135),(1507,11745304711),(1508,14698094739),(1512,873797845257437327),(1515,995415378779332754),(1516,1053962723422060682),(1517,1008891537675518010),(1519,6641602578040726118458),(1522,9150287705671201398812),(1524,8265123232005697019962),(1525,282281160255261575416230772770),(1526,1504261105521393734),(1528,14429692051),(1529,8633913997743332073614),(1531,55919534564749182701256838),(1532,96217066496016),(1533,118209245298823),(1535,1121521663957368967),(1538,119857237205085),(1543,1013429777423040668),(1544,53199082445646305766228104),(1548,247615514129579596624601300998),(1549,6789199049178161004692),(1552,121510666248348),(1553,123709689503900),(1554,16711549097),(1555,15100256345),(1556,15100223569),(1557,8412728724089973784721),(1559,1896078671618916402),(1566,9150548930945954291766),(1567,819754100107575350),(1568,74959009283906837427200087),(1571,1117015867252736089),(1572,84122774093878),(1576,13208337187767973240879),(1577,8412728721890614984857),(1578,14295900304),(1582,972895727415115923),(1583,8634085150470546735193),(1588,1008921775722152029),(1589,819754100107386934),(1590,8412728727937257545882),(1591,8412728725739174199490),(1593,10268844167),(1598,16712007861),(1610,9150548933144977547322),(1611,15100256337),(1612,10537255051),(1613,11745337483),(1614,11745280145),(1615,1612355193965043750),(1618,517290349550164463064228655564797193322530),(1622,1117021365884239977),(1623,123709555024025),(1624,1116991675178483832),(1626,14698274955),(1627,1585320401255530513),(1633,1504258906229186574),(1634,68917073748281861346967709),(1640,124806650757288),(1642,1026919682631073959),(1647,1693419988130259000),(1652,136903225057464),(1658,1612345298024849446),(1660,4464639043075850993704),(1661,11437499272096421175318),(1662,247607957310063223079140941863),(1664,1053941280395296874),(1665,15369650290),(1667,15975362285431414972430),(1668,1008926170479853643),(1669,67707889381477186628796509),(1671,47153494062834282639663137),(1672,702645114417979425),(1673,810742502202146832),(1676,1035926881885814886),(1677,9150620988537844391975),(1684,8634112112688173015079),(1685,1630361895557357615),(1688,96217603448967),(1689,14942313113000029519938),(1694,123617129618052973334986786),(1695,14021182887209833275440),(1696,10537345171),(1699,11745312913),(1705,10537279627),(1710,8412728726287990104209),(1711,8412728714190879137937),(1713,13577348630436500594705),(1718,122407096840672632358789126),(1722,2028481148842970340620963707944994),(1724,64684246752438998931751055),(1727,8412728728487013326993),(1730,11437526291494759424041),(1733,981863890114289680),(1736,9187505493131415535773),(1738,262474119626695491017844785186),(1741,206716307021912),(1744,995412625906122888),(1746,810742502202245148),(1747,111829881506892948957519927),(1748,1053962166686457949),(1751,13208413748961638539311),(1756,99517682008208),(1761,981883686357368922),(1762,9150422813660022513722),(1765,54408008319310178454085665),(1766,1116978477548707933),(1768,16711491729),(1771,981863889644150799),(1772,11142815284410213326886),(1775,8043465042452072341537),(1780,1053941280126771306),(1787,71335294344911141041684618),(1791,128654136025194)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576113 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23042558c55181d 0xf44178825009e 0x12a054c07706e2 0x24d412e84b7092a) (w 0x29ac5e4855901fe 0x20dc05c80a91052 0xbb41e8807d007e 0xdc465780a51372)) (q (w 0x1dc02788c10092 0x6243cc882f104a 0x2a63dc803d0ef2 0x1104081816f1259) (w 0x2944dc82ed0152 0x12402788c1195e 0xf43bc81890f32 0x1ee403b8825105e))) (q (q (w 0x3124097403d86e2 0xf40bf81828093 0x2240468974809f 0x122052c0e100ef) (w 0x13c052804f0112 0xbcc5b34089807a 0x34c2f740a5807a 0x22605280888153)) (q (w 0xf403b89a51315 0x1160278089008a 0x129c4da81fb0091 0x2dda024c03d16ce) (w 0xf4024804f8636 0xdec02781368093 0x2304022803d07e2 0x1241d9882f104a)))) (q (q (q (w 0x1de27a8c52809f 0x12e143870d0095 0x24b403e83171042 0x326c0a48c99100e) (w 0x1143bc803d0113 0x222c05f849e814b 0x4bc0988da105ee 0x61454d8027139e)) (q (w 0x35040528c4912ea 0x20bc024804f00ee 0x6040b6803d104a 0xf4044803d1892) (w 0x21ca022c0450ef2 0x17ba024c825105e 0x267c403404f84e2 0x12d42dd85bf1066))) (q (q (w 0xc8418d88291042 0x1d1c022838b062e 0x283c20387230572 0xf44178825086a) (w 0xd9c09a407798d6 0x208c3eb84cd16a2 0x117c01e8825105e 0x1d9a044c83703c6)) (q (w 0x1d643a38a5116e6 0x2ada056c45f014b 0x16a45858a571222 0x135c3b385bb1066) (w 0x1d1c3ac80ad09b2 0x208c3eb882d0e56 0xf41c5882908be 0x20dc0f1882f104a))))) (q (q (q (q (w 0xae4022852907a2 0x2d9c1668c250112 0x22601e87790642 0xf9c39588cf0b95) (w 0x237447b85790572 0x1c3441985bb1062 0x78c1338821100e 0x1f5c41b8b67062e)) (q (w 0x94c01e845f1046 0x2b603b87790112 0x208440384f10095 0x3e4123814b04ce) (w 0x12445a880b90462 0x2b424b8d91090e 0x20bc03b87790112 0x12e022803d104a))) (q (q (w 0x30fa03bc6911031 0x29d2044c04b14fa 0x2d444c286cf06f2 0x295c293872d099a) (w 0x2fc1ad40ad87a2 0x2d9c0b988fd04ce 0x149c41b84cd09da 0x209441780891aba)) (q (w 0x2260258045007a 0x2fc61e82b90149 0x13b419088fd059a 0x11401e8527099a) (w 0x12e044804b106e 0x12c01e8c2516cd 0x95c52b404b8112 0x20cc31c8ca50a26)))) (q (q (q (w 0x1c8c2dd857f119e 0x2544347872b0eb2 0x201c15c84070c66 0x1f5c4e388310b7e) (w 0x20dc0768c471046 0x2d9c0f18321059a 0x31ac01883171042 0x12c415818f0ef2)) (q (w 0xc601e80450f32 0xc601883190079 0xb0a01ec14d18d9 0x30ac21c8b610296) (w 0x11641788251aba 0xae441b8bc11061 0x2264cf81ee8097 0x20cc04483e11051))) (q (q (w 0x101c391804b0b76 0x20840118825105e 0xf441bb8c2b008a 0x10d45078d5f187a) (w 0x11641788251aba 0x1f641e78b1f0975 0xfe420080e901e2 0x20b417083530f6e)) (q (w 0x1bbc36e87990fae 0x16ec41886ff0df6 0x20ca044c0b9187a 0x13b44148089135e) (w 0x14a42668a0d06ce 0x357c21a8a0f008a 0x1ad2022c82f104a 0x1a7431f827f028a)))))) (q (q (q (q (q (w 0x180c01d80df0cce 0x1f5c34781250246 0xae433580311046 0xb6c2e18d3e8077) (w 0xb64190825304f2 0x208c3eb803b059a 0x1d643a3872b02c6 0x11241fc84010572)) (q (w 0xee37f86ef0142 0x201c29483d10501 0x20dc02287790b7a 0x30641e740899062) (w 0x1bbc0c2828d00fa 0x1bfc07480f10dba 0xd9c05c83530f6e 0x1f5c4168b51198a))) (q (q (w 0x117c3cc8825105e 0x16ec41880891052 0x20c2de88068113 0x1b741ef88e0814b) (w 0x1de441480890dfe 0x2094417838b008a 0x2e437788d88113 0x3a44d281110dfe)) (q (w 0x20c40381850306 0x1de422f808900fa 0x30f401d4089808a 0x3a44d281110172) (w 0x2d8441081850306 0x20dc022877900fa 0x1e6429384ed1052 0x30f42dd804a8077)))) (q (q (q (w 0x12c34f80be8097 0xf4437f86dd11c2 0x149c5a884ed1052 0xec295882f104a) (w 0x12e04088e08077 0x2f1c64d817d12e9 0x20603e8083100e 0x1b7406580b90096)) (q (w 0xf4441486ff0076 0x149c2958b5109da 0x1143bc8825105e 0x1b742cd88308077) (w 0xf441486ff050e 0x12405c83d10102 0xec04484990912 0x1143bc8825105e))) (q (q (w 0x112454a844a8077 0x1f403f818501d2 0x1bfc36e86ef0096 0x269400b87d7105a) (w 0xe741db86f30172 0x121c53384911182 0x1143bc845f0936 0x20a401d8d9107a2)) (q (w 0x1264178825007a 0x2b412e85bf100d 0x1143bc85bb1066 0x12441788251b22) (w 0x294419404b8076 0x20c2040c745050e 0x2fc05c80810096 0xf441480490a4e))))) (q (q (q (q (w 0x209401d8d9107a2 0x1160228779105e 0x3644022802300ed 0xee412882f0076) (w 0x2fa022ca770b9d 0x2fa42b2404989da 0xf4428b404b9082 0x206041894680ef)) (q (w 0x2232044c90f1101 0x1912052c7d10282 0xadc15d80bb0536 0xbb4179800c815b) (w 0x32e3ad88408177 0x2e740c289d70fdd 0x3b60858b8281c3 0x1e0c3e181890f45))) (q (q (w 0x9f409c86b481e3 0x1fba093c181024b 0x4b638a8a35134e 0x3692098c5bb171d) (w 0x2c6a09acd13031a 0x14fc2ba41378912 0x17ec067876282e7 0x1c2a067c6b1074e)) (q (w 0x20bc37e882513b2 0x104c26389690a76 0xf6c163851a82fb 0x1a5c306417f8062) (w 0x19c41a5817f1056 0x13341c2876102fa 0x131c30289690692 0x14ec20988250c12)))) (q (q (q (w 0x104c50d417d905e 0x5f20bfc82f019e 0x1bd43af89750ed2 0x104c412896913b2) (w 0x20bc06783a7051e 0x20bc0ad80ce82fb 0x19940be86a2832b 0x1fd20bec17f032a)) (q (w 0x14ec260882b07b6 0x11741a5835d06be 0x104c41788250062 0x117c0e8838502fa) (w 0x25d20bfc1110dea 0x131c033817f02aa 0x13a033c41303a2 0xc41f9404f8bee))) (q (q (w 0x209452d882b099a 0x25d20bfc82f00ce 0x167435480cd02b2 0x19c432b856d0a76) (w 0x5f4033817f0dea 0x5f60188a1480cf 0x8e011882b08be 0x5fe1fd842b11a9)) (q (w 0x1d4a0bec17d1055 0xf44281419587ba 0x31f42bb87a0838b 0x18ca0e8ca8d04a6) (w 0x28444681fb85ae 0xac43aa423381e6 0xffc05085f90c66 0x2863cc87a30f62))))))) (q (q (q (q (q (q (w 0x792133c4cd12a9 0x55c35c427f8e7a 0x11e023812e8503 0xa3642084a310d1) (w 0x226214dca6d0f09 0xac35b42b19612 0x5540ac8948856f 0xb1e156894e8587)) (q (w 0x1cd216cc4db0cf1 0xae439a42db87a2 0x86611582188687 0xa4432580e90451) (w 0x1f4c681841904e2 0x340a114c82f037a 0x8ee0de87d30476 0x6dc0de83171b95))) (q (q (w 0x55c4c942918376 0xd04639898d12ca 0xd7642f8347068a 0x188422f84790539) (w 0x134c1ae87a90522 0xa7418b8134853b 0x6ec0db84d307e6 0x34f40fa429d837a)) (q (w 0x16d40108d190d9a 0x203c2de85bb0b66 0x11d452886fd1142 0x152c28a828b08de) (w 0x216c3f885410aa2 0x6dc286802b105e 0x2a8c45481bd0376 0xae43ac87470e56)))) (q (q (q (w 0xa7444281e514b2 0xa2e17b89d483eb 0xa7627183170f91 0x7d6148828b03ea) (w 0x7d60fa829d07e5 0x35d2148c4d3135d 0x281c488857f1712 0x1fc42a088a90e12)) (q (w 0x26ec0f5875910b6 0x8ec15c872b1562 0xa762d4802b03ea 0x29cc0748a9b1b95) (w 0x1ddc166845f19f6 0x221414e89d50516 0xc1c49c86af0522 0x6ec422882f0dfe))) (q (q (w 0x7d411d81b7037a 0x2a6c44242918056 0x192c2698dcb01d2 0x6f40dd8aa3142a) (w 0x20bc11d827d036e 0xb340fa88450056 0x1ddc22f828b13aa 0x1fc44db86328517)) (q (w 0x1c24454882f10b6 0xac0fa823b0516 0x18643598ab0853b 0x20bc42d87f105a2) (w 0x1cac3a381e91346 0x7d411d87090572 0xa7423a83db0056 0x22720f4c28b1152))))) (q (q (q (q (w 0x1d1c0f48cdf0b76 0xa2c45487090572 0x7d411d82911142 0x3cc34041e98056) (w 0xb3417d82bb0d56 0x20bc0dd81b7037a 0x1ea401581e91122 0x29fc1e2894683eb)) (q (w 0x289c3ca8579138a 0x20bc0f28a590396 0x21da145c02b0042 0x2714628834b1392) (w 0xaec4a080e90af2 0x296414582cd03ea 0x72c18381e50d5e 0x7a44488021105e))) (q (q (w 0xc8c225428b8056 0x1a0422f80f30382 0x1aac3bb87a903ea 0x6f44548a271282) (w 0x15340dd81b70a96 0x7a4448802b105e 0x9c438987d283eb 0x6ec0db81bd0c96)) (q (w 0x2592148c02b105e 0x60456488ff17be 0xd040de80e9056a 0xd1c1a281bb036e) (w 0xa76015882f10be 0xd7c14e82911261 0x1ea416b813d10ee 0x25bc0fa8611105e)))) (q (q (q (w 0xac18386af03ca 0x15340e085750696 0x5dc3c342918a96 0x9f447f417786ba) (w 0xac41788450476 0xc841e182428477 0xbec14887950fc2 0x7d4308823b02ee)) (q (w 0x7944be86af12de 0x228401081bd060e 0xac145889d0b76 0x7d62df8177836e) (w 0x94460883170449 0x8960bb81bb04d2 0x14ac4d5845f0e69 0x1e1c1f883df1556))) (q (q (w 0xe4019802d044a 0xd041a583630006 0x22a42bc858d068a 0x34640f488910d56) (w 0x6f40db81bb03ea 0x14ac22f8342805b 0xd043c383f107be 0x224435588a9068a)) (q (w 0x1740f0403383d2 0x41409489650116 0x9a417d89c901fa 0x15e4016803307de) (w 0x217c1a383450682 0x1aac45481770056 0x7d468c81e91122 0xb60de81b70376)))))) (q (q (q (q (q (w 0x5dc01685bd1141 0x340a019c717005b 0x211409c844f12f2 0x14ac10e8183030a) (w 0xcc17d83ef07e2 0xd140db8341037a 0x1aac0bb802b105e 0xb403e81e91122)) (q (w 0x112c0748c9c805b 0x330c689852b08be 0xd4c0f2896f02ee 0x7d468c850b07a2) (w 0x6dc0de81bb0d02 0x7a444884071276 0x8a43504033805a 0x15442a583ef059a))) (q (q (w 0xb40bb802b068e 0x14a41c18d028073 0xd0401c83f10306 0xb40f48891068a) (w 0x1eda01cc03300fa 0x61429580e908be 0x22441a2834107e2 0x3464016868103d2)) (q (w 0x6f40db81bb03ea 0x2212019c03300fa 0x25e4341884502b6 0x351c64e813901d2) (w 0x7944b78681105e 0x7d468c802b005a 0xe40de81b70376 0x1bfa016c1770066)))) (q (q (q (w 0xb5c68d40338e4a 0x79413e8c2e8073 0x1b2435f89490a62 0x22e13e8a0a80bb) (w 0x2fa07ec02d1665 0xb421a4177883e 0xc1c2ec8b7e836f 0x28f441541bb895a)) (q (w 0x28605082330062 0x1bb20dec02d0691 0xb448e41e1805a 0x7d60168a6483d3) (w 0x2a62112c02d14cd 0xb432e4229805a 0x4601680108477 0x1a006c02d0019))) (q (q (w 0xb44ec4007805a 0xa2e016877484a3 0x2ffa148c02d1855 0xb43b1429d805a) (w 0xd060168d7e8647 0x357a1a1c02d1b21 0xb45864345805a 0xb1601682c4868f)) (q (w 0x10121a4c02d0981 0xb43af435d805a 0xdc60168a6a86c7 0x2d421bbc02d1989) (w 0xb43cf4379805a 0xec60168d5c86f7 0x31ba1d9c02d08b1 0xb43a443bf805a))))) (q (q (q (q (w 0xf0e0168cd48783 0x16621f0c02d15a1 0xb430a43e7805a 0xb2601682c887f7) (w 0x432202c02d141d 0xb4439410d805a 0x10b60168a2c883f 0x21bac02d06e9)) (q (w 0xb434b4001805a 0x9560168254886b 0x3e221cc02d18a5 0xb41c540f9805a) (w 0xf6016803c8717 0x33a05dc02d0175 0xb452d40cf805a 0x4260798108805b))) (q (q (w 0x60c21ec1390c1d 0x3422237c07d08b3 0x24411f87ef146e 0x1b7403e8093012a) (w 0x1b5211fc8950dfe 0x3a42af8cfb12f6 0x20ac42c81850642 0x21040f289430056)) (q (w 0x240c3c24475912a 0x225423a825304d2 0x56c3ff888088eb 0x11d224ac1390296) (w 0x60a23ac495047e 0x34fa11fc475047e 0x11d6166832104a6 0x94c13482bf1235)))) (q (q (q (w 0x225411f82cd0642 0x12562cb83cc847f 0xc9c010821111e1 0x28c224cc8390656) (w 0x9fe13f83290656 0x127e195832513ed 0x2a1c43285bb10c2 0x1b5c36c872114b2)) (q (w 0x214a256c32b064e 0x4e40ad84cd0ac6 0x215c1e881830a52 0xf3c45d83c900fa) (w 0xca41938325095a 0x26b425e44ad9016 0x1bfc49d86fb079e 0xc9c1928853080e))) (q (q (w 0x23a420344b58652 0x33c29c8861093e 0x219440582af096a 0x20e413f84ad0932) (w 0x73c42b427f895a 0x111c45d83c908be 0x794203896f1276 0x213c1948327064a)) (q (w 0x16f42c841cf84fe 0x1c8c2ae83c90b86 0x7942038a591276 0x73c1958327064a) (w 0x73e0e785bf10c2 0x73e0e7802b1045 0x25aa13fc07d1541 0x994047432589fe)))))))) (q (q (q (q (q (q (q (w 0x9961bf874e811f 0xc9e5f887150ae1 0xd1a0fbcbf103ed 0x27fc0fa4329845e) (w 0xd9437581f48657 0x1d3411d437f8826 0x8ee29c800b082e 0x73c04380850c7d)) (q (w 0x111e1fb85ee810b 0xf3c25e80510de1 0x1460e787d908fa 0x6640cf8cf50fed) (w 0x12662fe887888fb 0xa1401b83dd0535 0x231415a844c893f 0x12b604b8182856b))) (q (q (w 0x149a25ac1cb0211 0xa441f844b784aa 0x14ac0d68ce90bea 0x12ce24d82f70966) (w 0x191a231c1cf08c5 0x73c32444bb839e 0xcd60e78334897b 0x247a260c1cf0c81)) (q (w 0x73c31f44f1839e 0x6e0e7801a89eb 0x1aca27cc1cf0da1 0x73c58e4503839e) (w 0x14e60e788ce8a3f 0x1a9a29fc1cf1a65 0x73c67e4541839e 0x15360e78d6c8a97)))) (q (q (q (w 0x9e20d4c1cf0351 0x73c25f4279839e 0x2de0e780b6897f 0x1a222a8c1cf12e5) (w 0x73c0294559839e 0x38e0e780e280a7 0x732204c1cf0811 0x12dc29541cd839e)) (q (w 0x4440c041cf8912 0x15b605f85268abf 0x13e347804f0c95 0x15c6074845f089e) (w 0x31aa2c8c02b16cd 0xac06e45978056 0x5de0bb8bd68b33 0x1f722cdc02b1035))) (q (q (w 0xac45e45c38056 0x17664e586388b97 0x12fa2f6c413098d 0x3d4222801b074a) (w 0x160c260871c8037 0x173c2e681ed0b56 0x1bfc2eb887483db 0xb5c07982750c96)) (q (w 0x12fe03c8448888b 0x160e3c4818f0f55 0x2a8a20dc41b0029 0x344a2d5c7a309a6) (w 0x21522ebc31b0632 0x16fc3fe45f596b6 0xc241eb45fb8b76 0xc260d181a70662))))) (q (q (q (q (w 0x814472807d0619 0xc3601085fb0d7e 0x20922fac3890be9 0xc360d1830d0056) (w 0x1b2429885f511e1 0x814184830d0b7a 0x1afc0d1832f0662 0x16f452443098bf6)) (q (w 0xac3cb430d8612 0xac1ea89748beb 0x252418680210bea 0x1afc0d182050612) (w 0x4e439843098bf6 0x25241028a4b061b 0x68c197833116b6 0x14345f28814840b))) (q (q (w 0x1c5426987ea87ab 0x17d65f88d8b1aa6 0x16dc23c83270f1d 0x62c0c783d50bea) (w 0x69a1eac2b90e02 0xc5c26580cf00c6 0xac0a68aa11302 0x220a2dbc9a70826)) (q (w 0x269c2db8d110e2a 0x220a1eac18b07aa 0x9d22fdc715134e 0x18563c786e908f2) (w 0x1854193847903f5 0xf540c7802b0062 0x49e0748126864f 0xc9c5f281fb0fa1)))) (q (q (q (w 0xac018818b07aa 0x26e240809a864f 0x9f45be811b0579 0xf561f780208237) (w 0x1eec18a83131b95 0xc5c5a144819ba2 0x62c24083190636 0x1b22240c3271ba2)) (q (w 0xf6c1f188fb0b76 0x846a98253128e 0x70c11685408c2b 0x18e415d82410392) (w 0x25f4357814505fe 0xc1c32580e30eb2 0x1fac2fa82ff8572 0xc84166880d0b6e))) (q (q (w 0x3a403e80210c2a 0x1a940c081831a8e 0x185638a8bf11aa6 0x158c1fb897907ad) (w 0x1fac2fa802b0062 0x334430a8139029a 0x2fc418d8d530516 0x63c01580310632)) (q (w 0xc9c2408dd10e2a 0x47403b82e48517 0x8408582ff1522 0xb3403e80910d86) (w 0xc84026807113b6 0x1c046d2823504d6 0xac01882b903a2 0x12046e887150a1a)))))) (q (q (q (q (q (w 0x17ec3e187c7064e 0x275a026c28b0316 0x2a8a038c1851932 0x175c45f845f1b16) (w 0x63c193804d1a22 0x9f41d78ae080ef 0x175c065873f060e 0x16dc0c080e9062e)) (q (w 0x2fe40108077029a 0x1346888bf100e2 0x63c286802b0062 0x72c08d404d864e) (w 0xfdc2b140778d5e 0x14340578d108197 0x1ec46ef88fc815f 0x22fc22f85168237))) (q (q (w 0x106c1ee80fd1bbe 0xae4380811b0f26 0x1dbc5f8850d0752 0x13405782cb00e2) (w 0x26d456c84528237 0x106c1a5805900be 0x117c36e897f079a 0x2fc1ee85ab0dfe)) (q (w 0x1dbc038807d0236 0xea40578bf10596 0x1e92026c50d009a 0x2fc436340718082) (w 0x21043868894815f 0x224c45c89468237 0x8408d85bb023b 0x1fbc070809500fa)))) (q (q (q (w 0xac018814b0292 0x134057878517e2 0xac08e8030812b 0x1e1408d85bb0042) (w 0x840c1807d015e 0x2540c080ed1936 0x1fba04ac317009a 0xbf44098bdb1326)) (q (w 0x25e43a840e18e2a 0x22444087c509b6 0xc400580dd1082 0x1e14070812d0056) (w 0x1c404a87c50312 0x16ec4d440dd809a 0x4c444a411d830e 0x354010811d0256))) (q (q (w 0x1fbc0c281810122 0x210404480dd01da 0x1e1438a812d01c2 0xc404a87c50312) (w 0x22602680710056 0x177427a85490c85 0x66c13e8207041e 0x3760fd884c812b)) (q (w 0x81c1078b8b0129 0x90c0e481c301ba 0x117c4be873d0482 0xc1c0f28297017e) (w 0x29c00885290a56 0x172c129826d04d6 0x5ec05a80d51506 0x256127816100fa))))) (q (q (q (q (w 0x16ec35f8077060d 0x69c067812b0d92 0x4e401889a70586 0x117c13a86e680ef) (w 0x1242f885270bee 0x69c2cc833112f2 0x2fc40db8a811296 0xc409c8077012a)) (q (w 0x22402680710056 0x113c1eb40778e2a 0x114204ac0bf0a4e 0xc6419081b70636) (w 0x192c0a082cd0d86 0x2e6c04a827d12f2 0x1c544a481a701d2 0x148a04ac10b0b32))) (q (q (w 0xc8436280a7090e 0x9f432582cd05ae 0x69c4a48095019e 0x6040c180e90216) (w 0x1c4015803100ee 0x1de38a8089009a 0x60404aca4b1365 0x1c6a053c15b1786)) (q (w 0xc5c35b8c0f090e 0x204c4d9833b0056 0xc241888181014e 0xf62076c7151026) (w 0x1b1436483f70b76 0x136c47e88f30ac6 0x133c198842c823b 0xc4c08e80bf07ae)))) (q (q (q (w 0x29c3f581a71846 0x52c09c88130612 0xc2c38a80ed0a1e 0x1de044807701da) (w 0x374426808707f9 0x159c1a58627079a 0x21242d2845305d2 0x1d6436e86fb14a2)) (q (w 0x1bfc41f88430fb6 0x1b0421d89790572 0x7d429384cd017e 0xf441f589dd0522) (w 0x19402d8c231516 0x28d44c9813902ae 0x1dc007866d1aa6 0x134038802b0062))) (q (q (w 0x6243dd40658112 0x20c07140778ef6 0x3a43e3877101bb 0x28a402740ed830a) (w 0x117c22784870f1e 0x47607489790a4e 0x25e40768189017e 0x17c0ac818500ee)) (q (w 0xac01881390292 0x224032804d00e2 0x3c40a0811c81db 0xac01886050d52) (w 0x60c03180890302 0x58c03b818901da 0x476026807100ca 0x28a4095c4870861))))))) (q (q (q (q (q (q (w 0x47413e864b059a 0xc40b1818900ee 0x8e402680710056 0x3b40c080e900ca) (w 0xb5c2b8411d8112 0x11fc24380f90fa2 0x1aa429389570a52 0x604007804d00e2)) (q (w 0x3b40c18063023a 0x4c601580310112 0xb3416b812b0fa1 0x8e403b827d0c96) (w 0x1bca095c02b0062 0xde20b1c47f06ee 0x14ac0bdc4ed0d3e 0x4c409581630a4e))) (q (q (w 0x1940268071023a 0x2240c080e9001e 0x166076818300b2 0x1f32076c2d7138d) (w 0x251c38687cb0b76 0xc43b8808304ba 0x1c403280770056 0x23f43c7411d809a)) (q (w 0x14ac2668255070e 0x36e44a6412b8a4e 0x62409584870b96 0x1940448239023a) (w 0x1efa08ec04d00e2 0x474095c77f0312 0x476032804d00e2 0x1b9c16b86330e85)))) (q (q (q (w 0xcc419c832d08be 0x1c401580310666 0x4c60448bf1009a 0x746301860104f1) (w 0x2e7403e82430332 0xc843f08253152e 0x25f415c872b0472 0x83c2a041fb860e)) (q (w 0x19541818731040e 0x28640e8428b860e 0x2a5c00b828b0fb6 0x9d40fd82fb03c6) (w 0x1d1c395802b1b36 0x78c14541d18572 0x229c65881fb802e 0xc6c0e886c5109a))) (q (q (w 0xf4407c81390632 0x12142438377083e 0x3e65f8845f08fe 0xe1c22a88fd0531) (w 0x124276817706de 0x14ac26684f306f2 0x2fc409880f90a4e 0xac0188059023a)) (q (w 0x194044804d00e2 0x23f426d80c080b3 0x180c2ac40f98c22 0x1dc422f825d04ea) (w 0x135c26d85270f66 0x97413c411d899a 0x2b20bbc7b30ee2 0x1e2c0f185bb075e))))) (q (q (q (q (w 0x5dc0c487731a26 0x151c2da86030c02 0x47431c89af0c6e 0xae43ac872b05ae) (w 0xac01883070d5e 0x2fc29440ad81f2 0x3c407c80ad07a2 0xc5c189831505fa)) (q (w 0x1c403280590112 0xc2405340ad809a 0x1aa2053c15b0abe 0x29c0308063056e) (w 0x56c0c18a4b03d2 0x157c25640a79026 0x47622f863281e3 0x22402c80a70159))) (q (q (w 0x1f440c4878e815b 0x14ac61083f082ef 0x5dc2438527035a 0x29c032804d00e2) (w 0xc5c056808900b2 0x1b9c2f1405980b2 0x4aa032c3390882 0x2445fb40a78262)) (q (w 0xc2401583ef04d2 0x2b600780130012 0x8740268071014e 0x240a053c0590042) (w 0xbec680832104a6 0x6c454b80150b4a 0xeb43f281a70612 0x121c0fa841f076a)))) (q (q (q (w 0x326c5f8802b090a 0x5ec024412b8636 0x4ae09585270a56 0x9541c388fd02ed) (w 0x16401080a70256 0x1334295804d00e2 0x15c2098c0890a4e 0x60c0c2813912f2)) (q (w 0x5dc16b821d00ee 0x134038812b090e 0x164010802b0062 0x13604480a70262) (w 0x121c026824b0b95 0x874044812b0262 0x13605380590042 0x6dc49b822f17ed))) (q (q (w 0x1c541f782690122 0x8410e80a7009a 0x136015808900b2 0x10b450985bf0765) (w 0x6dc13485cb090e 0x149c50983b280b3 0x226195852680ef 0x1261bc869f0091)) (q (w 0x29e6c28d950bb9 0x4141fd8047000d 0x41629f81aa808f 0x22544208d07060d) (w 0x129c1798c1a8263 0xf5a063c0c70022 0x5de0d3856307ee 0x1fbc1d38dc309a6)))))) (q (q (q (q (q (w 0x31c0d381a5152e 0x1c54494813900be 0x40c493899b0002 0x30c0e289a882f7) (w 0x8ec4ed82b908be 0x2cb44d3860b030e 0xc5411a831b035e 0x17c000817b04d6)) (q (w 0x249c38a899b1252 0x5ee0818c9d0042 0x133a054c4170151 0x37620c3c1a7034a) (w 0xc540b0418993ca 0x17c3f380050636 0x11a0e2c9271252 0x24a400281c5137a))) (q (q (w 0x14b2002c1030906 0x32c2f8404782da 0x134c02382f70d96 0x1fbc1d38dc3026a) (w 0x31c0d381a5152e 0x24a409c892700be 0x266c0bd81cf0906 0x32e02680050206)) (q (w 0x182c24781d90bdd 0x32c0d7841701a6 0x24a4493805f000a 0x1602681031336) (w 0x4bc246830f0da5 0x249c54682ab0266 0x13417681b50206 0xc72002c0050197)))) (q (q (q (w 0x6cc54b88131a82 0x34e494892700be 0x136c47e80a30add 0x1b0c18e821d132a) (w 0x5b439d40a39252 0x266c06980a3008e 0x8c4063892700be 0x11e49481030642)) (q (w 0x30c1e8843f0ba1 0x16fc22f89db012e 0x17c18f8235171a 0xbcc0088813124e) (w 0x115c00280cb008e 0x24a406a81370206 0x25e4d3804d1a82 0x117c40489ed0c3d))) (q (q (w 0x40c09b84570fde 0x149c28087ee8147 0x1fac05186e50d82 0x24da051c5f900be) (w 0x6bc051815b029a 0xbdc4cd80970d8a 0x17c0818047059a 0x140268929124e)) (q (w 0x4744bf40478196 0x25e44264097859a 0x25e4a78139012e 0x25a051c793124d) (w 0x56c0a6894f05ee 0x11c05189271252 0xc402680050196 0x1b9422e40058056))))) (q (q (q (q (w 0xe2c293404788b6 0x7d40248526809b 0x52403981628093 0x24a449140738912) (w 0x2aac32f83ce812f 0x7d408987968147 0x14a429383eb058a 0x12602483be8187)) (q (w 0x5da04ac0951785 0x5343f581390b32 0x17d438a8d5317e2 0x32e0d88186818f) (w 0x1b1416b880d0f2e 0x31a069c94912ea 0x185409c814d12f2 0xe04074809901a6))) (q (q (w 0x2fc44a481f712ea 0x1cc204ccd530e2a 0x3bc07584bd041e 0x25e40bd405380a6) (w 0x38c02982cb0632 0x1a940fb8975000a 0x1c545f88d53032e 0x1f404887eb0042)) (q (w 0x6040c28139029a 0x2fc46a989490132 0x144c31c40538e2a 0x172204cc5390b92) (w 0x2641f28a9f0c62 0x1cac3a382d50c36 0x1a6c15c8951130a 0x2d94680409988ce)))) (q (q (q (w 0x34e4c08ac4818f 0x31a075c02f069d 0x5e2063c31b0632 0x51c0c080c513a2) (w 0x31c002850d18be 0x6040758182818b 0x34c6d48aa281d7 0x31c2868c5f018a)) (q (w 0x5c407540c5800a 0x13146d440d3818a 0x51c1cd8aa3099a 0x314037807501a6) (w 0x1bfc37780d907ee 0x143406387ad18be 0x1401588330326 0x18c173815080df))) (q (q (w 0x260454d86c901d2 0x145c2668da91542 0x24e4377819307d2 0x1eb46a080050dfe) (w 0x1d6037878b031e 0x37fc0fe83690c6d 0x119c28888b3165a 0x1eb40c9807508be)) (q (w 0x1434d8985031e 0x41203ac06f0f16 0xbb46f440c58c06 0x63c3d6807505e6) (w 0x2a8a037c06f0f16 0x1eb4565888909aa 0x1f340c6878b0316 0xab4178407580de))))))))) (q (q (q (q (q (q (q (q (w 0x9ac53f8d010aee 0x22cc5968dd104a6 0x1d422f851508ce 0x6340c5878b0f5a) (w 0x140c9806f0f9a 0x222426a856500df 0x31c3e68acb07b6 0x1e2c037819480eb)) (q (w 0x94c022407580ea 0x3402022c2f7165a 0x34e31588bf055a 0x17e02f80d50d91) (w 0xbdc596823101a5 0x24a44bf805e81a7 0x119c43d89271636 0x1d422f80d31166))) (q (q (w 0x1d6252802080bf 0x22ea069c21d019d 0x17841c282bd0ab6 0x265c1fb84c901d2) (w 0x13e206ac39302b2 0x116c3e6834b09c2 0x227c5fd8111029a 0x42c22b40d98956)) (q (w 0x36436480eb882a 0x874424827d01aa 0x1a6c4fc86ff0dba 0x159426683070d5e) (w 0x22ac06983db00de 0xac41985bf02ce 0x317c23b847108be 0x34e02f87ad0a1a)))) (q (q (q (w 0x34e069806f1429 0x1bc06ac3db07e9 0x34c077c88901b3 0x143462f8a1481a7) (w 0xd8a082c05f00de 0x44e128810d067e 0x1bc18b811f0f99 0xaf40908a14823b)) (q (w 0x33c0e5827d16fa 0x20cc037853b1156 0x41402f87ad0056 0xc1c357811d1092) (w 0x2ac2069c0d30042 0xb3c31685770a06 0x3a467d82cd05a6 0x1b240ac874b0bda))) (q (q (w 0x11dc26680eb12ee 0xf6c330845f08e2 0x1b7435780d314e6 0x1bfc18387010e56) (w 0x20cc03787fb0572 0x41402f87ad0056 0x34e077811d1092 0x17e42f6814f022d)) (q (w 0x1d1c28c86bd099a 0x26040c082b90e02 0x1bc06c8889029a 0x22cc23c802b1066) (w 0x1f3402f87ad01a6 0x11e40378a0881b3 0x1eb406c80d31166 0x7c462405f80be))))) (q (q (q (q (w 0xd4c24c401d803a 0x34e22f87ae803f 0x2dec15e82710819 0x1be441840d98396) (w 0x10dc02740eb9052 0x3be16b80f30dfe 0x15aa082c4110b5d 0x3ac0f280f312de)) (q (w 0x1184232837c81d7 0x29741a9866107b6 0x476423884310d2 0x1b1410d815f01ad) (w 0x66c0cc824481af 0x4ce14a88688243 0x26209bc4030065 0x276c31040998af2))) (q (q (w 0x22cc1ed874482a3 0x20ca0afc88d115e 0x1c420b1c7b903b6 0x229a0b3c537097a) (w 0x2c3c5f6416d9b36 0xf4c26f851a82e3 0x15142a38ab082ef 0x164c29784ee82f3)) (q (w 0x8345c485b10bee 0x13ac016836282f7 0x804424418f89d2 0x245c4404195909a) (w 0x8342d88592832f 0x83411685928337 0x6ce65685ce8363 0xd920dac45f138d)))) (q (q (q (w 0x29cc330845f099a 0x7462338a72838b 0x370a0edc4630e51 0x20fa0f4cd0102d6) (w 0x122c1b141f781aa 0x189a106c33d067e 0xfdc57d421b86e6 0xdc2116cacf0eba)) (q (w 0x44a11ac5271426 0x82089c4130c7a 0x256c459423b847e 0x17742fc888c848b) (w 0x241c037813084a3 0x15dc1a585608263 0x90c5dd8aab0382 0xdc212aca190ef6))) (q (q (w 0xa2e11a842d092e 0xa5e294895707e1 0x13a037c06f1129 0x17c44a404f87ee) (w 0xc6c16f8d1880bf 0x67c0b342ab8632 0x72c49f88e482cf 0x1404c8192833f)) (q (w 0x117c11a877a8133 0x211c341883e855b 0x1dea03cc079058b 0xdc2165c8470a3a) (w 0x2132132c4eb04ca 0x3b6423879b01da 0x205a153c2a705f5 0x2ed40d584bb00aa)))))) (q (q (q (q (q (w 0x6ae266856480ab 0x27945db81090f45 0x9f42ef42cf911a 0xb5662e818085a7) (w 0xaf216fccb7075d 0x27f2093c27d024e 0xb96183897d08de 0x1412173cbc90d89)) (q (w 0x1b120d8c1b111a2 0xe3a14cc299178a 0xf6c330835302f2 0x49a174c46508c2) (w 0x1afc4a482ed8396 0xdc22f897e85e3 0x26040888715030a 0x19f415f81aa806f))) (q (q (w 0xdc17841ab946a 0x6ac18386af134e 0xbc2179c5bd0042 0x47c5e487cb1302) (w 0x49c0e58a150932 0x8417982dd023a 0x1b74255858d0b7a 0xc1c35786ff1272)) (q (w 0x2ec4257411d8356 0xc1c357802b024e 0x47608e82f39082 0xbc408585ff0301) (w 0xbfe18386af115a 0x1faa181cdc510d1 0x17d45f883dd07ea 0xbfc010430f980a)))) (q (q (q (w 0x20fc4f2812685ff 0xc7e18386af0056 0x12bc37f89390d2a 0xb0a08ec2f3023a) (w 0xb9a179c181178a 0xa92173cc4708ce 0x2e0058159072e 0x285208ec5bb0239)) (q (w 0x198415882a588ce 0x9f46d38250864f 0x72c179802084a3 0x213418188350206) (w 0xaa439b42f3908e 0x1afc1fb8249142a 0x32d414c87e500ba 0x195417982d30042))) (q (q (w 0x17c0f28a59060e 0x49408a42a9823a 0xaa409985c1196a 0x167a154c11d146e) (w 0x20fc1ed83030e2e 0x1b14124838085e7 0xb52124c5730d7e 0x285422f82490216)) (q (w 0x49434242498fca 0xbcc16980210492 0xc1c32a86ff0dba 0xa940af424980be) (w 0x474154824905ba 0xaa616980208493 0xb5631385770ed9 0x17dc46a8171165d))))) (q (q (q (q (w 0xd9c27886df05aa 0x117c2148359045a 0x204443483db0cc2 0x1bfc49c86dd1086) (w 0x1a6c39081e50e7a 0x28ac10d41718882 0x17435f83f70a62 0x1763f289a7196a)) (q (w 0x1746028c9b061d 0x24e450a866108be 0x1f940f2873d0dfe 0x5c413e82d30042) (w 0x17c12483070caa 0x7409b405d823a 0x119400d83a5071a 0xd4c52e839f0cc2))) (q (q (w 0x210c423886907b6 0x11f437f89390dba 0x7b200ec1e514b2 0x60c129807d0a16) (w 0x25e416681390642 0x10a4232801b19f6 0x28541ed81790cc2 0x1abc37f89390dba)) (q (w 0x7415c872b060e 0x184402e82dd08fa 0x79452c805f0492 0x2f4312401d823a) (w 0x27340108bb10422 0xac420823f1126 0x7434d872100be 0x1a1c161401d823a)))) (q (q (q (w 0x4cc179845f1252 0x7ba02ec8690606 0xc1c32a80bd85a6 0x1b7400e805d0267) (w 0x17608e805f0dfe 0x28d403e82550041 0xb0c4a481830d26 0x252c56d4137934e)) (q (w 0x4dc41f804b0b3e 0x25f437f86dd12ee 0x12e15c872b060e 0x117c02580450519) (w 0x1cac02f886907b6 0x2f402f40458572 0x17402283070caa 0xaa200ec01d023a))) (q (q (w 0x195400e8841047e 0x7608e805f060e 0x269c34987e50585 0x71417482dc808b) (w 0x1bfc49c81c48097 0x358c2fa89da80bb 0xfd444340bd8cc2 0xb7402e83db017a)) (q (w 0x742de8021054a 0xae439586ff1272 0x24ac0258336817b 0xae439586dd0b1a) (w 0x1bfc49c866107b6 0x53c4c086c48097 0x12c3e882b10356 0x75c4578661099a))))))) (q (q (q (q (q (q (w 0x1bfc49c801d017a 0xafc45c8a7e8097 0x47609680bd8b7a 0x4de16e8c51095d) (w 0x2f208ec893023a 0x47409b81d5015e 0x29640258893118e 0x69a025c01d03ca)) (q (w 0xde06789a7006e 0x1f43da8aa1129d 0xbdc62889470aee 0x1f2a05ecb2d04a6) (w 0x2f435f811f1302 0xba450a40bd9792 0x1cac37f89390dba 0x126450a411d8572))) (q (q (w 0x17416e80bd023a 0x29642c684ab0356 0x12c2de802103ca 0xb7c443404b803a) (w 0x97404189470486 0x19844ed85f500a6 0x25f437f89390056 0x364019405d860e)) (q (w 0x1c7c39c816701ee 0x16340e5835316f6 0x79452c83070d5e 0x2f406a8886817b) (w 0x12c0fb805d05ba 0x12e00e85bd0042 0xb74057812d03a9 0x224c5d880bd03e2)))) (q (q (q (w 0x25f4010804b1082 0x7401583070b7a 0x22e4083404b8b76 0x40c133405d8042) (w 0x14ec1f38393146a 0x24e40678413006e 0x27ac36d40378dfe 0x26ec0bb814d03d6)) (q (w 0x20f42308dcd13a6 0x1bfc49c86ef0ea6 0xf6c26682b90e56 0x24e401b82dd0cc2) (w 0x12c02f802b0dfe 0x13741924037803a 0x16dc06784130a76 0x8204dc02b0136))) (q (q (w 0x94c1258569120e 0x1f40c08117165a 0xac5508981029a 0x1d4a057c30712fa) (w 0xbdc1ed894f01a6 0x3561ed828481a7 0x28dc02f80af01a6 0x12c00e80370136)) (q (w 0x5244bf830e803b 0x14c27d8929124e 0x2854330845f13b6 0xc9c16e86ff1272) (w 0xc3a01bc6ff1272 0x117c45f80fd103e 0x14c15f87530aca 0x24e4602866080a7))))) (q (q (q (q (w 0x94c4dd409b8dfe 0xf6c07240d3965a 0x14c16e80d3020f 0x17c37f89390136) (w 0x12c00e8037806e 0x14e0468458803b 0x210451b8a350fde 0x8443c2813b0137)) (q (w 0x210411f80210236 0x76025805f003a 0x84025c1cb05c9 0x46e05e82dc81a7) (w 0x5344ba8b2b0301 0x47c0d587b91302 0x476015882b02fa 0x474096c3f51051))) (q (q (w 0x74015882b07b6 0x60417a8982823b 0x20a4190814d0b22 0x26ec0be83f504a6) (w 0x58c015882b07b6 0x7408e805f1056 0x1c343bc401d8056 0x33ec00d82dc823b)) (q (w 0x94c19082cd065a 0x1b74357872b0b9a 0xc1c15c856508be 0x21743ef8a150dfe) (w 0x169c1eb83db1076 0xcc419985a50b32 0x3c1848859065e 0x6e00e80130012)))) (q (q (q (w 0xda09bc30d0995 0x24e433084cd0986 0xcbc198801b0dfe 0x27d200dc01d10b2) (w 0x1dc43e5808304ba 0xfdc0798448806f 0x1dc418287828293 0x58e2368444829f)) (q (w 0x3cc0b3808701c5 0x1ec4052871f0e72 0x2dec2a289c5109a 0x16f401081cb18a2) (w 0x7943578a5906a6 0x29616e858d060e 0x1abc1698d29024d 0x212a0b8c3070caa))) (q (q (w 0x5c4423884d0af2 0x5de0f28a590056 0x10ba0bcc3df0e89 0xc1c4be82e510da) (w 0x6ae64a80ec82fb 0x716459813d0f59 0xfe24d803f0a4d 0x12ba0eac13904c1)) (q (w 0x3cc16241eb85e2 0x13b423541ed8f36 0x235a0fbc37f0692 0x15e42fc8433055a) (w 0x114423884d0042 0x7d420783be808b 0x346c50583f70dd6 0x9f409385bd0042)))))) (q (q (q (q (q (w 0xc1c357802b008a 0x79439e82b90e8e 0x211c6d7884c808b 0xfc44c0817483eb) (w 0xdd421c82f1151e 0x346c32687ab1792 0x7d413e81270396 0x2c35685bd0042)) (q (w 0x1abc015804505ba 0x2e0f28a59060e 0x24007801303d5 0x2e18386af0016) (w 0xb74022c1f5095d 0x1dba0bac1e514b2 0xd4c2bc8bbb027a 0x79452c8dae83d7))) (q (q (w 0x86c28e878e8437 0x1edc07b81668437 0x117c116c71f16f6 0x72c39c821b046a) (w 0xb742c685bd0042 0x79452c83070d5e 0x8fe00581f702ea 0x15440b485390c6d)) (q (w 0x2aac04e81e706d6 0x20c2e785cd0486 0x198c3c483bd07be 0xc1c4be86ff0dba) (w 0x1fdc15c87590e56 0xf1413c41699136 0x9cc2a586010482 0x193409e810904ea)))) (q (q (q (w 0x172c3d5864f04a6 0x16f4010816906ea 0x1fdc44d88af0f96 0x1abc3958175047e) (w 0xc1c15c86ef12fa 0x7dc16e803d0dfe 0x13ba0b4c01b0016 0xcec009868d0b32)) (q (w 0x6c00581690666 0x9262fc8a1c82d3 0xfc2125c74100b1 0x6b4295845b06de) (w 0x254212ac1030912 0x15e416b85cf1852 0x2232133c2b90e56 0x213213cc84d0e4e))) (q (q (w 0xa1609382bb05ae 0x72c68d8143108d 0x3a40818071050a 0x8417f831f1592) (w 0x1abc286802b0b7a 0x1f41434103860e 0x22bc4e0808a850b 0xbb40fa408b908e)) (q (w 0xb7404585bd0042 0x296418386af0206 0x69a081c1e50e7a 0x1cc09c8cd103f6) (w 0x1bcc2d280a90636 0x7642e180ed02da 0x11fc4ee83b7075a 0x19fc0e7829708be))))) (q (q (q (q (w 0x149c2948a8f0042 0x1d1c05f85bd0186 0x327a054c1030572 0x1f42061c1e514b2) (w 0xd14061888d0d16 0x7d4081821b0396 0xb740f28a590042 0x1a2c3e540c38152)) (q (w 0xa36443834503f7 0x10c1d5875700d9 0x83c0f3836b0032 0x2742e682070a96) (w 0x2eec04f82431556 0xef404183df0376 0x226c443828d0f12 0x198c01581190186))) (q (q (w 0x19544be86ff0dba 0x40c15c872b060e 0x29642de802103ea 0x5a405482dd03ca) (w 0x153c6fb40198036 0x2dec18d82ef0a5e 0x2964015821b014a 0x10e16e821303ca)) (q (w 0x13d4042814501c5 0x16e432980df0cce 0x152c09181c9069a 0x4f420083f90c06) (w 0x3cc32682d70212 0x193c3d582e104ea 0x10c44d88af110e 0x19fc0fa801908fa)))) (q (q (q (w 0x2a416e85bd0042 0x1bbc3578a590206 0x1bfc18381e50cde 0x660b4801b0056) (w 0xc242d282370a9d 0x3c009832f0672 0x64021c3330012 0x22cc13387ac8033)) (q (w 0x1db2036c1cb05ca 0x2762bc808587be 0x2f1c00a86c90d8a 0x72c0be409f996a) (w 0x27c01081f5014b 0x27e5e481e514b2 0x32d45e386131231 0xf7c01084750eda))) (q (q (w 0x1e2453485a90c6a 0xb7404f88af1156 0x1cac5e4837504aa 0x1b22054c2b90eb2) (w 0x1f942bc8015010a 0x8465a824b0532 0x14ec06789a702ee 0x240c3c740158056)) (q (w 0x9a401040df83d6 0x94c06f806d0213 0xd4c0e2803d0b96 0x1bbc00a82dd0356) (w 0x2a415c872b0dfe 0x21ac1fb82e0802b 0x28dc16e864f0b32 0x1eac16b8201019e)))))))) (q (q (q (q (q (w 0x2a400a88af1156 0xac37f86ef0a76 0x43608b1a802b 0x95424489290112) (w 0x58402d80aa80db 0xd1413480fb0252 0x32741f78d470122 0x22cc124888880b7)) (q (w 0x94442640a99092 0xb74054853103be 0x1cd40ed82f88153 0x1e2c5a283df06a6) (w 0x1cac44f88b3195a 0x216042877a8157 0x1db423a83d10049 0x1cac012c5790b52))) (q (q (w 0x1e3a091c2b90eb2 0x2ac091888d02f2 0x79452c82b900b6 0x314202dc06d05ba) (w 0x7d40e582e5195a 0x2964054805b0042 0xb7400a81e50e7a 0xaac010405b80da)) (q (w 0x22ac182899f0f96 0x1bec02d8847110e 0x1d6418386550dfe 0x5434d87210572) (w 0x6b41f8852a80b7 0xb5c2c3845f0157 0x4ac61180c104f2 0x1bec28680710496)))) (q (q (q (w 0x1d6418386550dfe 0x2a404541238572 0x5dc010812305ba 0x540f2873d14b2) (w 0x295c0d940a980b6 0x1cac09585cb04a6 0xf44044805b0572 0x5405480bf0a52)) (q (w 0x48c05280208247 0x149c22f80ed0112 0x16c00a80a9017e 0x160412f8cf881db) (w 0x1cd413a83571236 0x22bc44388ab0f12 0x14a422f83d101da 0x1c405f85270112))) (q (q (w 0x1a6c39082b90a1a 0x1c6054805b002a 0xfbc0488bf3054d 0xbac36a40ed8056) (w 0x37c12983210e16 0x2a439580ed052e 0xae41a981c50426 0x1bbc03882dd00b6)) (q (w 0xd4c0e280d30dfe 0xb740d586ff0dde 0xd42054c05b00e2 0x13642ca88d3069a) (w 0xe242d4813d05c2 0x22ac3d5864f135e 0x2a444d88af110e 0x1c416e81ab08fa))))) (q (q (q (q (w 0x1bbc36e801500b6 0x1c840f28a590dfe 0x219a00ac02b0d36 0x544378863004a) (w 0x6415c872b0eb2 0x286404040198036 0x72c09380258ef6 0x1abc2de802100b7)) (q (w 0xb2a038c28b060e 0x16f416e8021017a 0x1c6145807103ee 0x17341e585a71559) (w 0x8433f83bd047a 0x1bfc36e853d0b7a 0xf7c42382b90e56 0x206038828b0f12))) (q (q (w 0x3cc054c13901b9 0xb741ad80d38042 0x1e2404081f70b7a 0x1c4423889b0f56) (w 0x93a038c28b007e 0x149a040c4050122 0x37624389f3070e 0x126c17b82c70c5d)) (q (w 0xb74243807681bf 0x308c2c480df03da 0x1bfc37784051ba2 0x37416582dc80ef) (w 0x840e5812700ee 0x1c418386af0b7a 0xdec135855680ef 0xa4427e87b50776)))) (q (q (q (w 0x308c05f80c90b12 0x12cc202842d1ba2 0x3b6243856c8193 0x8406480250236) (w 0x9603880770b7a 0xfc06e812506b5 0x16f439387cb080a 0xc1c32a86ff0df6)) (q (w 0x221c42382b90eb2 0x1e2203bc02500e2 0x1eac16e835b01a6 0x12cc07680c90b7a) (w 0x94423889b00ee 0x132012c04300e2 0x19ca021c02b09da 0x149c294849103c2))) (q (w 0x13ac3488434809b 0xa2c06e804d06e2 0x6046bc8182809b 0xb1c31185270706) (w 0x28dc2cc874309de 0x14ec01580cf0b82 0xfc021804d00e3 0x26c0250516)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8302003213752079622258),(2,1761313),(3,98967590600839),(5,614089292363966680045538140215),(6,98967590600843),(8,98967590600851),(10,74962034928285127275921463),(12,1117019163907776544),(13,123157785010208),(14,123158322954272),(15,69521499733040088539127879),(16,1425454),(17,119309226369078),(18,9187537021078726983735),(21,183),(22,8302030249098034733250),(24,12214255649),(25,47834259308566),(27,91282385585819119482429468),(28,614087779435048035776272326681),(29,123707273224246),(30,123709756555421),(31,136904298406032),(32,123709487775768),(33,1013430325702008984),(34,886440030200154028654809530423),(35,8043748798918967836787),(36,8302016736099256778909),(37,481941788937347119),(38,75264118786714898221449271),(39,36574212297353739012333590),(40,2121223767992764310939437550431490912765405526086788464646),(41,653096170184728623),(42,33069975907265317421098917578214007950440069742598),(44,68010010327075180220973201),(45,93698613857510756165541935),(46,8634085135078860652640),(47,15705309290),(50,123709488128120),(51,986406528108871734),(52,542278793642921171429886263318),(53,14021155919491226230882),(54,123709488119961),(55,128657893703713),(56,5050899416769188142596448649937010),(57,68010084208637513869533323),(58,136899466502190),(60,69521278245990073358565398),(64,616562149685126916522242089098),(66,837748702709612602),(68,1013430876867412113),(69,7505105641131881851466907306876983),(71,6457139642003507781767),(74,66196621566119241565003914),(75,66498853120094943835193484),(76,4464575989929335865377),(77,579423646311968041423822651439),(78,66527634972689),(79,41210814522698260173673975261094928439),(80,614085967375047190423897047127),(81,12323478962721729855502),(82,70729023284826201823567919),(83,276895188119542529707702894009510433681369394770706466),(84,46849565124624240169107473),(85,123709555277968),(86,13087662225),(87,5050899413444236161651865516073057),(88,7969934802677914607764),(91,53196425677601043336347670),(92,14362787926),(93,101716369547403),(94,71028598223926864126599215),(95,121510666362994),(96,136349911769116),(97,337599158723458485410612121999370001113143),(98,2454461270237769477872323538518050),(99,1053928634736320618),(100,75264118786714348465299570),(101,9150458839161258426482),(106,963856092365594656),(107,614087780800692631159679533176),(108,886458763679773548573985464342),(109,126034796605192810220724249),(110,1121520016702963827),(111,9187523507528448311449),(112,1008924526581522528),(113,30225322453890246868385806),(114,106393515591103980252037152),(117,69521278227975674916429849),(118,1121520016904872050),(119,4464625524579582271513),(120,968369587732217994),(124,85770028081243),(126,11275575435),(128,136351187067000),(129,614089292363966679495782326327),(130,1121520566727778418),(131,12987489696179685089312),(132,11879456814),(134,616563962963247941515067539570),(137,75264155680203047049904242),(138,70730241085215083955568755),(142,6715263420004450091055),(143,6509821981),(144,166029410197518),(147,1396179110363324454),(150,8043600124601229033504),(152,6125867123947898378954145863573518),(153,1040394743022313527),(154,54408008319310177917214753),(155,986403780671529002),(157,1053965472737525802),(158,12618117929805699014681),(159,129205167079563),(161,544998782937817143),(164,12618523254323059023897),(167,7708172398803540567055427149717520),(168,8265123215509063139360),(174,1053962721878720659),(175,74962034928281274018439255),(177,544998782669348889),(179,4206335084793312657414),(181,58829979648070),(182,206724829847640),(183,68010047157495888950247560),(184,8634112117636243841071),(185,8634121188616502034547),(186,74962071821767226843152439),(189,114861309107802550328320045),(190,8633913975195558076454),(191,517967839459205205),(195,74960558963535814675447922),(196,91282385865063193073369135),(199,69823768112993932739625074),(201,14362001441),(202,1117021362931523642),(203,8634085152665811779610),(205,1630361895557357613),(206,203417369329699),(207,767553956373754371656273543182),(208,8634040080387332194393),(209,873792345753075846),(210,873796743799586950),(211,124804368777350),(212,517289347619380263718461506357498663469090),(214,15101264077),(215,873793445264703622),(216,7343009794144497165333153146331181),(218,119305132630072),(219,1013428126678753425),(221,8486322008206633984042),(222,116561924391106),(223,107214464712872),(230,255045873415242229076319330314),(231,1013428126678720626),(232,1585333595798167584),(233,2089335806503787954629580826001414),(234,698121170335785047),(235,1117015860943978528),(236,136355885293748),(238,100067437764751),(242,420),(244,70730204038614446286438470),(247,1892398),(248,91282164305955031011942438),(249,127000774139921),(250,886440030015488375106337955887),(251,71032878418063697519329394),(252,833262149740863630),(253,8486204898127272173627),(257,69521499588920502886522927),(258,986382336437338246),(260,614087780985137541250898649135),(262,9187519000632232583282),(265,1117016417008984216),(266,1630361895557357579),(267,9150639022727563444238),(268,10994750418568285085706),(269,9150233635536966705199),(270,14429937839),(272,481935193276809230),(273,1053937981860438154),(274,1121520016837673154),(276,1013429226861772953),(278,59485265268544223018248193493801754642),(281,74961444114485487694438425),(282,1013430327178707089),(285,128657893621806),(286,517946396431998991),(287,5030619483045615042937451256274999),(290,9150638986442740015159),(291,819754099772031030),(300,1630366294208208987),(304,517964540790104090),(306,37389020336256495052013238713985384586),(314,544999332492271641),(315,12323438469908307566606),(319,14698127375),(320,842273197621600371),(321,1098998718152204402),(322,78621994311697),(323,56630687440910),(324,1121520564580032626),(325,1121520016971808913),(326,4665511347751177813459926961143867),(327,102816350888050),(328,1013426478418247825),(329,819754100241612915),(330,9150593984536695742522),(331,123709823746192),(333,8264825971336050040848),(334,136901614207111),(335,9187577556224219463794),(337,8043618145048864440362),(346,6936868843000473018281953585455155),(347,842266599142604915),(348,413),(351,15033565265),(352,1098993769745629283),(353,986390583378493498),(355,134702658158748),(356,1121523864255873177),(359,421991345715327032795353485264105259851823),(361,11585073251074577981487),(364,12765664862997775097882),(365,1855597953562771544),(366,1753174),(367,7139977687914897155813936638255136),(368,103371643899063401802555474),(369,995394484165582994),(370,58827831894054),(371,5030592245039798567436990496317527),(380,1612355193965133894),(386,114860719424477891580616733),(387,432),(390,10402357290),(399,69521278245990073559867439),(401,986406526230118514),(403,106394622720074097120436256),(404,12080996520),(410,1805998431794724936),(416,1013430875457790097),(417,1121520016233611421),(418,1013416579323601041),(419,98967590625448),(427,199018786078811),(429,963865988104913040),(430,986399382491603098),(432,117661167575174),(440,1013431426891710658),(442,1013430325701976209),(445,8043744285425212391538),(451,1121517817277055091),(460,121510666264714),(463,1504258906900848654),(465,7158178969948368552070),(471,8486322008206566809616),(472,1013428676434567313),(476,579414578187675272741955616882),(478,1035907085977919535),(480,70730462473201303583596658),(481,98967590600871),(484,183623811153990),(485,183623811153934),(486,183623811121166),(490,12349218862),(491,124258908258418),(496,1013430877135847611),(497,1121522761589727334),(505,6510313504),(509,101716369547399),(514,1121520015293784209),(515,424),(516,6368924221388166768519781139169286),(517,12470512453668838203410),(521,120410953375858),(524,120410684416114),(526,827014675118106193819792171025),(529,83016886444082),(534,1121520017038917777),(537,6979706897),(540,1013424279059447961),(542,85219332284463),(547,134152364900435),(548,1540279456911474710),(549,1540279456911376406),(550,1540278906820018198),(567,58827831894031),(570,1711570176661356601),(586,6774572423133787505701352387002382),(591,554661820887268523127742324768),(592,12550791307),(593,7896044216647773003834),(595,11812544665),(596,74961665939320318536138784),(599,1925166),(601,1121520015293751410),(602,93696215596118192817561625),(603,8302007728900337582194),(604,1558296054712647706),(607,48384350765078),(608,1824012830304206920),(615,1117016964482875506),(616,25503178859),(626,977381185167450166),(631,134155586650226),(634,1751918947952836614),(635,8080637777418975797363),(641,4021768550023289962530),(643,183624952004622),(644,1504255606821888014),(645,1504258906229702670),(647,102814740168732),(651,1585320401323098192),(652,1585320401323098144),(653,1585320401323032608),(654,463918594066341905),(655,4464603015927092903970),(658,104580385368306145383096346),(665,194620672491619),(666,194621209362531),(668,4464639046922329718818),(669,15705358563),(670,15436898419),(672,247605841542286926641138581510),(677,30225322453892447301099559),(678,14942272559708702466054),(680,3689614557359649382426),(690,53332488618016),(692,1053944573896114224),(695,1116995522328051832),(702,111829881547431942942285874),(705,8486186900221437157409),(706,7785373773),(708,128108541313192),(709,136355080052904),(715,98967925956662),(716,12483715218),(717,117657945882758),(719,1504261105521393678),(721,8670992152169519997106),(725,981868288160759832),(726,15385386260885707923482),(737,1116994974250139800),(738,113648177664781276815753270),(741,1116994973981704344),(745,986399381619105906),(746,57491139286466450171145560106895360006),(748,1711496516294410332),(749,1666451723256750181),(754,134705409581170),(755,134704335839346),(756,124808731189362),(757,134155586912370),(758,990912328974418034),(759,134154512908402),(761,7158178972145177116786),(766,8486511163792654278743),(771,1017928977057505394),(772,1017933926604423282),(774,1117016966630621298),(775,58827831894042),(779,107212048482320),(786,13355929156955920621615),(793,66528171720760),(797,229255959904348),(805,30790016974870),(806,544983387359035417),(807,8486466127797655748697),(808,3481969),(810,3547451),(812,14647165183078376472610),(813,544988887333396560),(816,193520556802080),(828,12765664863547799822362),(830,129207382007947),(833,12618090917005437362198),(834,11745312907),(837,62678270173213),(838,16645005524),(839,66528238829624),(842,193520556793888),(844,886440030163260558108099764314),(845,416),(855,3547447),(859,6899902032168378056819),(860,6899902034917157068915),(861,311),(863,1035908187906162790),(866,1116972981198831736),(868,1053922586415644778),(871,208914994782300),(878,3514703),(881,968354193495605302),(887,3514711),(891,47153715432770366409023521),(892,517970588104065111),(893,3514715),(895,428),(901,16645005533),(902,58827831894033),(906,14429593735),(908,463919145969704985),(911,463903200903553035),(912,3416427),(913,3481963),(915,114860719424482289627127837),(919,486438792501616669),(922,1855549573910167632),(923,684627416971264024),(924,11437373171306787553299),(926,3449203),(927,136904701190259),(930,481941791085092944),(936,801703412009492506),(939,1414180314733232157),(948,1058466323049701515),(950,7181500496),(958,335),(966,8338910223695174844530),(971,107214867447922),(974,9187537010630480781426),(979,16376160370),(986,136904768397426),(987,56630755123222),(990,1504261105521123345),(999,1058448728984215667),(1002,950359589014364275),(1008,101166748074128),(1013,981864992377716826),(1015,1008886590141939808),(1017,58830046847058),(1020,963870386151424146),(1024,8633918497494601515146),(1025,950364),(1026,1053958323832209555),(1031,66528171884636),(1033,14429937811),(1038,9150593986729276547159),(1043,1053928081825964123),(1077,7748434218219788238904),(1087,14832050291),(1099,53332219764761),(1110,119861196939379),(1116,1008901983707070513),(1119,16711876777),(1125,3449209),(1135,15705358383),(1139,74961665939354407692075105),(1140,3481959),(1141,7785513052),(1142,9597673518),(1143,675603172198932567),(1144,58830449360938),(1145,58829979230234),(1147,66527366348848),(1150,8121114716),(1151,58827831918639),(1152,1261591),(1153,7181041681),(1155,11142315338119512449038),(1158,16711540905),(1161,1657391190573965353),(1165,7181303856),(1172,14429667481),(1176,950379),(1179,102266997932188),(1180,3514721),(1181,3481935),(1182,1711496515891724378),(1185,3449143),(1186,3383643),(1187,463901001410535438),(1191,102266930888860),(1192,66527433523256),(1196,3481903),(1198,11142315338119445094414),(1203,7158097893059105800330),(1204,120410617782426),(1206,15385638519639512858650),(1207,3449175),(1208,3383639),(1211,127008090284167),(1212,63225878470682),(1214,3547439),(1216,14698127495),(1218,3416445),(1222,12550611091),(1224,120409073827982),(1225,10335953035),(1226,102814740168794),(1228,102816082477195),(1231,1630361895087595567),(1239,876636),(1240,3416411),(1250,1612355193964904486),(1253,128657893728352),(1254,8634112177563386011744),(1257,202317321011297),(1261,123159933321309),(1266,8486484158686758821927),(1267,13355929156955450859567),(1268,1810539),(1269,36271648796553706417479720),(1273,136904298914000),(1277,66527366488152),(1280,7158174455901702930566),(1281,828755250638954631),(1284,53332219789341),(1285,1666398390298755122),(1286,9150598488137800417432),(1288,8265127745504016564378),(1291,208914390720603),(1292,837748699420827695),(1293,120960977617083),(1298,15680200893645053157423),(1305,11476877451),(1306,14698029195),(1307,15705268371),(1312,11031603344631304355874),(1318,648596970684858415),(1320,25502244956),(1323,202317320814640),(1324,3449191),(1326,1504258906900848714),(1328,129665780637790831972638742),(1329,26391433527310),(1335,119861331779735),(1336,13872496542762007986201),(1341,66194370657973198062354454),(1343,6979977264),(1350,1482928),(1351,12148129936),(1353,1053937981860438159),(1355,873791246241448070),(1359,544988887400505424),(1360,14698127502),(1361,6510313560),(1365,183623139598350),(1372,981886983818403975),(1374,12618009843414642122777),(1377,1711491018334109803),(1385,15101296721),(1394,1228815),(1401,1585320400987529296),(1409,120960977551547),(1410,1558304301117038618),(1430,16711549081),(1445,9150598488137263153296),(1446,136904768684185),(1451,136904701575337),(1453,120410617757883),(1455,981904030141407378),(1457,1630361895557619754),(1458,11342651537),(1466,777501306706093033125370069039),(1469,13208332681419566800943),(1474,873796744135131270),(1487,8670987648567342129291),(1488,15906611372),(1489,120410684416142),(1490,100615448510550),(1492,963870386017198219),(1496,8486511180284925698087),(1498,1414162722278776874),(1501,202317119225873),(1505,120409074057386),(1506,11745280135),(1507,11745304711),(1508,14698094739),(1512,873797845257437327),(1516,1053962723422060682),(1517,1008891537675518010),(1525,282281160255261575416230772770),(1529,8633913997743332073614),(1531,55919534564749182701256838),(1532,96217066496016),(1543,1013429777423040668),(1544,53199082445646305766228104),(1548,247615514129579596624601300998),(1553,123709689503900),(1554,16711549097),(1555,15100256345),(1566,9150548930945954291766),(1568,74959009283906837427200087),(1571,1117015867252736089),(1576,13208337187767973240879),(1588,1008921775722152029),(1593,10268844167),(1611,15100256337),(1614,11745280145),(1615,1612355193965043750),(1618,517290349550164463064228655564797193322530),(1626,14698274955),(1633,1504258906229186574),(1640,124806650757288),(1660,4464639043075850993704),(1664,1053941280395296874),(1669,67707889381477186628796509),(1671,47153494062834282639663137),(1672,702645114417979425),(1676,1035926881885814886),(1685,1630361895557357615),(1688,96217603448967),(1696,10537345171),(1699,11745312913),(1705,10537279627),(1747,111829881506892948957519927),(1748,1053962166686457949),(1751,13208413748961638539311),(1761,981883686357368922),(1768,16711491729),(1771,981863889644150799),(1775,8043465042452072341537)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576113 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xae43ac8a511091 0x1de21684cd004a 0x20464e80591751 0x3cc05b40598056) (w 0x222416e814104d6 0x227c3d687cd1a02 0x5c417280ed0f6a 0x1dc02c80210396)) (q (w 0x3744611858901be 0x1de0268025080a 0xd5c2aa83df0791 0x2124042877b0712) (w 0xf440f44081907e 0x243418c83430636 0x1f343ab8888810b 0x16a42bd81a8816f))) (q (q (w 0x2dc298819b0aba 0x6640e38353010a 0x49c16e85db0042 0x1abc06e817104fa) (w 0xae43ac83070caa 0x2040f2873d14b2 0x1a6c390804d00ee 0x33e01286ff0dba)) (q (w 0xaea042c3530109 0x1fc0798227039a 0x1eb405b8d01050e 0x166a03fc89f0f16) (w 0x330a069c1831572 0x1fc0a780d300fa 0x16243da894f059a 0x8448680851846)))) (q (q (q (w 0x33c07682dd014a 0x1b7403b803f0102 0x195435786ff0df6 0x1c8415c8759060e) (w 0x1de02680250d36 0xc6418d890d1a31 0xc144cf87cb0042 0x1dc42388871156)) (q (w 0x195437f86fb009a 0x1c8415c8759060e 0xa5a026c0250d36 0x84056807789a2) (w 0x20ec43188670096 0xae43ac804d0672 0x6600d8019004a 0x8203fc2390445))) (q (q (w 0x24401040818126 0x2461268020810b 0x9ba049c2630041 0x8e454740a58472) (w 0x37e11c8804819f 0x8208dc2390fc1 0x2f1c01041238d72 0x4a65f98020824b)) (q (w 0x82095cbf70041 0x2fe4010414583f2 0x5c65e8802082d3 0x2a4a0bbcc9d0041) (w 0x1a1401041798472 0x6a64cc80208337 0xee20d5c2391001 0x351c01041b38472))))) (q (q (q (q (w 0x57611c815c838b 0x820e3c23903e1 0x40401041cd9a62 0x76e11c835a8203) (w 0x820efc3a30041 0x128401041e1843a 0x7ae140802083d3 0x22e2047c08f0041)) (q (w 0x2f1401041ed8472 0x3c611c80f083e3 0x8206bc0d70041 0x8e402e40ad815a) (w 0x7e665a802080bb 0x82061c2390185 0x2434010405980b2 0x64e00281928043))) (q (q (w 0x22e09381cb0115 0x1f6c42080991099 0x31cc6d786c48403 0x8b210eca351792) (w 0x49c39c821d188e 0x7943578a5903ea 0x6c0c98005060e 0x6c0c9821b0396)) (q (w 0x1afa0fac4af0b1a 0x86e51a8bc918e6 0x1fbc36282e713f5 0x64c0028bc918e6) (w 0x34435f421d946a 0x5344c08181098e 0x1334271867d0f96 0x224c45784671546)))) (q (q (q (w 0x7d600d819303ea 0x3dc043819f01c5 0x1c7c5bd854302ce 0x72c39c81e514b2) (w 0x22c0b3c3070d5e 0x79439e83070d5e 0x163410084af0117 0x67e00d819303ea)) (q (w 0x22bc44383db0cb5 0x64c0fa819f1126 0x196c3f5419f8036 0x7d654f89db1a82) (w 0x6c0c981671081 0x1f2c0c587aa8403 0x88e44983e30436 0x16e18386af00b5))) (q (q (w 0x6143cd80ff0585 0xd4c03e8abd0306 0x59a116c841073e 0xc1c357822d024e) (w 0x1bfc36e81e512de 0x16340e5801b0326 0x6c0cf84af0446 0x8b402d81668447)) (q (w 0x1b740f2896f0b1a 0x6c0c984af0dfe 0x127445f405b8446 0x53418d835d1a32) (w 0x14243e58319070a 0x1e242c18083031a 0x1b74111805b1126 0x67c00d84af0dfe)))))) (q (q (q (q (q (w 0x1c3c2a6897880b7 0x369c0e581c90a66 0x134c4774223824e 0x674111807901d2) (w 0xc1c357831f07fe 0x128a03cc1e50e7a 0x145c2bb845f169a 0x20fc1ed84d318a2)) (q (w 0x296415c8701108e 0xf8c0fd419d83ca 0x1e40ce80bd110e 0x49c10040bd8b1a) (w 0xac42088931762 0x12bc18386af0b1a 0x79c2d989ea83f7 0x29fc2e683cd0486))) (q (q (w 0x1e241de8af30106 0x2f415f819d02ce 0x25f436e81fb00f2 0xc1c37f87010e56) (w 0x184402d84af0572 0x64c002858d033e 0x3fc17d405b8036 0xf540958185028a)) (q (w 0x1e60158109010a 0x4a417d821d0435 0x42404283d5151a 0x9fc68840bd8056) (w 0x1bfc36e809f0a16 0x49435f409f8326 0x2f415f809f0b06 0x7e402d823b146e)))) (q (q (q (w 0x494687409f8036 0xd404740bd9a22 0x61449b86f7045e 0x2141ea8155029a) (w 0xd60fc8075038a 0xd451b80af0179 0x17c00281f9013e 0xd602d801b0476)) (q (w 0x2a34094832900f1 0x1e6084808507aa 0x196c3f48099110d 0x8ec0af8079057e) (w 0x6c02d8193006a 0x58418d829c80f3 0x6140668ba9022e 0x1d40e2808507aa))) (q (q (w 0x295a03ac0050056 0x2942047cb2d04a6 0x1d415f808f1bbe 0x1cac11d805f00f2) (w 0x16c01a82b90eb2 0xd602d88df0036 0x7bc01a405b8b76 0x29c103830080eb)) (q (w 0x1abc32a873d05a2 0x9f418381e50c66 0x5ec13888fe80f3 0x26626a8b04811f) (w 0x65204fc4690465 0x17c183865505a6 0x259a053c07500b6 0x60c0c280a502b2))))) (q (q (q (q (w 0x94c483807d0462 0x11d4062868e814b 0x16a412b825b0afe 0xf6c2b48a9f0e6a) (w 0x210c14a8841109a 0x1d6439580050fb6 0x1d402d805f0572 0x3f2057c01b0326)) (q (w 0xc641298187094e 0x1f40c081170262 0x14550814d1302 0x28dc03a830712fa) (w 0xac3cb805b0036 0x32a05ec0af014e 0x1e5c03a8a3500a6 0x29c51b80af0056))) (q (q (w 0x1022029c05b00be 0x189410a82270a8e 0x133c253852f19a2 0x14c68880cf014a) (w 0x1c84183865512fa 0x166401587970d36 0x72410880a7146e 0x17c05782e50386)) (q (w 0x2f403a801b00b6 0x22640478ca480a7 0x2bc172819900a6 0x1cac01a80a70aa6) (w 0x1a6c39082b90eb2 0xd603a805b00be 0x3504639899f0fd5 0x143fc40539aa6)))) (q (q (q (w 0xac05ec43d011f 0x38c12b8054818b 0x51c0c1807d0262 0x5b407980c5016a) (w 0x140298c470b56 0x19544be82b90e8e 0xd434d8721060e 0x70c0e481990422)) (q (w 0x17c0c980af05ca 0x14e03a801b00b6 0x151c0d8854111fd 0x19544be8625042a) (w 0x15634d8721060e 0x3166a085990f19 0x3146238ddf0a2d 0x14c15f80550a5e))) (q (q (w 0xae438080a7000a 0xb940e181c9006a 0x6c02d805f015e 0x84401a813b00ea) (w 0x1d402d805f015e 0x17641ed8a9e80a7 0x19545ba82b90eb2 0x6c0c9805b060e)) (q (w 0xd402989db00ea 0x96c1d089ea806b 0x141c5798a51079a 0x21041ed856913a6) (w 0x1cac380861100be 0x1bfc36e82b90eb2 0x1d402d8193006a 0x2cb404740538036))))))) (q (q (q (q (q (q (w 0x14c0988253146e 0xac550814d00fa 0x16c01a830712fa 0x2942029c01b00ea) (w 0x15642087bb09c6 0x28d405e8c731401 0x29459640a78056 0xc1c4be80a71a22)) (q (w 0x29404d805c814b 0x1541698797146e 0x1d6402f802b00a6 0xd418386550572) (w 0x14e00d807500b6 0x1564208a17107d 0x1766e8831b06f5 0x2cb4129846f120d))) (q (q (w 0xa6a04dc30712fa 0x26c6ef85170e1a 0xb4c09d805d057e 0x1418c80550422) (w 0xae43ac870100be 0x16c01a83070caa 0x14c00d819300ea 0xae43ac80531586)) (q (w 0x2a8a00dc05b00be 0xc400e4035988e 0x6e015801b104a 0x14e42a881650c6d) (w 0x15fc2c085cd0486 0x1e245dd83df0106 0x1cac10d84af077a 0xc1c4be82b90eb2)))) (q (q (q (w 0xcd200ec89b0fee 0x140c370863909ce 0x109c1a685810816 0x4f413d827312a2) (w 0xb8432682d704ea 0x1f2c00e864f0f56 0xf43fb889b115e 0x12ac005823f02ea)) (q (w 0x64c002801b0056 0x1bbc15c87590032 0x1140c9400b8dfe 0xb44325401d8032) (w 0x19dc27a865901ea 0x15043ab81910cea 0x83c103858106aa 0x6ec5dd80831556))) (q (q (w 0x221c14683bd0f12 0x30c3fb889b115e 0x14340158119095e 0xae439580190326) (w 0xc1c32a86ff0dba 0x2c00e801b0206 0x13a022c1e514b2 0x1eac17082d701e6)) (q (w 0x12bc04588af0c9e 0x2c081801d008a 0x1bfc0f286ef14b2 0x1400d858d0056) (w 0x2e2dd80190326 0x16ec00ec0250035 0x2894257400b8016 0x218c4378579080e))))) (q (q (q (q (w 0x16ec00c81930016 0x38a005c5bb003a 0x2c00a401980fa 0x27430b40158036) (w 0x21bc431804b015a 0x54004883b10ce 0x760f780158016 0x2eec1a5857702e5)) (q (w 0x963c580a304ba 0x1166eb895d0f05 0x12e4078c270c65 0x13e3bd8a191205) (w 0x1e6c43581490171 0xdd41e0845f005a 0x28dc2cc804f046a 0x12c37f86ef03de))) (q (q (w 0xae4395875908ea 0x213442485a90056 0xb600d800b002a 0xd0467c84cd11d5) (w 0x7bc489804f0416 0x213415c872b0aa6 0x20fc1ab85a90546 0x212400d869b0e42)) (q (w 0x11cc23d84c080a7 0x82c67c82750b0a 0x14c3cd801d1226 0xa8c1ab85350e1e) (w 0x11d4025802d107e 0x210c424884d0b52 0x1c8415c87590e56 0x2c00a85530d36)))) (q (q (q (w 0x110c03c402d8036 0x1e2c5558a0b0bf2 0xb4c11e889f1166 0x1b41ba80b903de) (w 0x195437f86dd0056 0x9f42a981e50e7a 0xc1c35781270332 0x187406d851e80a7)) (q (w 0x91447e804b084a 0x14c02180c10f5a 0x66415c87470d36 0x79439e827d1416) (w 0x7bc16988b30bf2 0xc1c3578655024e 0x10c0a188888087 0x19540f782d31166))) (q (q (w 0x6c0058015060e 0x152c2114043805a 0x4e412082cd0302 0x154412e8083129e) (w 0x25f40be878b019e 0x14e005889f060e 0x18e41b385810a71 0x13341b889510d1e)) (q (w 0xdd41e0845f048a 0x1fec4598053046a 0xf401682b90eb2 0x6c00a81ef0016) (w 0xe342a040538086 0x23c447f82270a8e 0x133c297831d0c4a 0x1a6c3908375019e)))))) (q (q (q (q (q (w 0x84451b8599007a 0x14c17281c30392 0x540f7802d0016 0x99202ac0430036) (w 0xf0451a807d0a42 0x94c0678241046a 0x84402a85cb0b86 0x25f401e81ef00a6)) (q (w 0x6c0058015060e 0x154201ec043005a 0x15fc29c88030962 0xf7c53f83cb0b9a) (w 0x1e2c0e1825d0106 0x1b7415c872b02fa 0x2c3fd889f0dfe 0x31c34587cc80a7))) (q (q (w 0x74021802d00a6 0x2c01e88891166 0x17dc223844880a7 0x193453880f304e2) (w 0xae43a380b90342 0x1563d686ff0dde 0x5f404b81390aa1 0xb402481b7076e)) (q (w 0x2fc294889f003a 0x22cc029824500aa 0x2c01e80430056 0x14e431c405b8036) (w 0x16c2bf8581104e 0x149c22f895104ea 0x1eb41228055017e 0x1fec459888900a6)))) (q (q (q (w 0x6c01582b90eb2 0x14e01e80430016 0x314022852f16c5 0x6c0368211068a) (w 0x15d42978d2a80ab 0x31cc5b283610b16 0x70402a8c2300da 0x10c00e805305ca)) (q (w 0x25f43908015005a 0xf400d869b060e 0x1143de814e80b7 0xae43ac805500b6) (w 0x25f437f86fb0dba 0x1a6c39083070caa 0x74029803d0086 0xf1c4834045805a))) (q (q (w 0x329409e859504ae 0x84444687a30b52 0x2d8c2d88bea80ab 0x5b45da805513ce) (w 0x6dc1d880b908be 0xae43ac87470e56 0x19544be86ff0dde 0x84434d8721060e)) (q (w 0x124039852680ab 0x4e40ed80f1017e 0x66401580550c1e 0x222024c2e50386) (w 0x20c069814f017e 0x172c129890700fa 0x7402980450092 0x1d640168043007a))))) (q (q (q (q (w 0x25f437f86fb0572 0x154c00d83070caa 0x12c3064015802a 0xcc419985a908ea) (w 0x219c00ec86f0676 0xae43958759002a 0x7ba00ac01b0016 0x27a4216402d809e)) (q (w 0x2124016801b007b 0x6c00a804d0016 0x4e40ed81ee805b 0x10e01f80dd12f2) (w 0x76c09c855102f9 0x227c02181ef0226 0xfc016804d0016 0x10e00d80150516))) (q (q (w 0x116108830d03b5 0x10c09981ef0226 0x54026828b007e 0x92021c02d0036) (w 0x49c05b81c1080a 0x1b743578655047a 0x1bfc18381ef0e56 0x5402682b904fa)) (q (w 0x2c444802d0036 0x50400c40258086 0x16420287cd01a6 0x3cc444889f005a) (w 0x2e400584b30f5a 0x10c00a802501da 0x76a00cc02b0036 0x643c581ef0152)))) (q (q (q (w 0x3b43d680b901e6 0x2c44f80250966 0x6c00a804d0056 0x5200cc043005a) (w 0x9600c801b007a 0x4cc076804503dd 0x10c00c8025007e 0x5400d804d005a)) (q (w 0x6619c8076802b 0x8444cf813710a9 0xcbc1988019015a 0xae43ac88671076) (w 0x2c00a869b0e42 0x21fc293400b8036 0x56015803b09ca 0xbe41fb82a10581))) (q (q (w 0xd4c1708597058e 0x2e422f85cb0b8a 0x20940fb823506ea 0x1bbc20388e90076) (w 0x1de415c87470dfe 0x6c00a84af0866 0x2c41888370af2 0x1a2c41440198056)) (q (w 0x208400a8019004b 0x20dc00d803b0f72 0x294200cc02b0016 0x6c2bc876d192e) (w 0x1d6441988371062 0x2c01580190572 0xb604182868033 0xe1a01ec7790172)))))))) (q (q (q (q (q (q (q (w 0x195439388290516 0x1bfc18387590df6 0x139415c85270a56 0xec3dc88251042) (w 0xac00580190036 0xa2c0fb803c8087 0x940158831104a 0x1ee44108043095e)) (q (w 0x6c015800b0076 0x27a429340258032 0xf6015803b09ca 0x10e414814111e5) (w 0x208401e84b300e2 0x94419803b0f72 0x64015800b104a 0x962dd80198036))) (q (q (w 0x26bc3bc84cd0781 0xac419882503e6 0x1ee441080150086 0x20dc00c801b0076) (w 0xac00580251066 0xa2c08e81ee802b 0x1cba01ec02b104a 0x16a401e88290712)) (q (w 0x6400a80251066 0x2c410803b0f72 0x752005c02b0036 0xffc3f94015899a) (w 0x6e41388888033 0x1e9c0d381a509dd 0xee34187ea804b 0x1eaa01ec90114f5)))) (q (q (q (w 0x1bfa021c7a30d06 0xbf4005404594c2 0x12e18b800a8093 0xc4409187d517b1) (w 0x2a026c00b0626 0x87c005404f8626 0x1562f9800a80a7 0x2a02cc15b0015)) (q (w 0xc2c005405b82ae 0x1b60a5800a80bb 0x2a038c1530015 0xc5400540738622) (w 0x1de147800a80eb 0x2a03cc98d0015 0x181c005408b932a 0x26e2d1800a812f))) (q (q (w 0x2a04ec0df0015 0xa2400540a38ba6 0x29e15b800a814b 0x2a054c04917b5) (w 0x1da400540ad9026 0x2de27b800a815f 0x2a05ec1a90015 0x143c00540c38ade)) (q (w 0x31e0d5800a818b 0x2a066c1b30015 0x286c00540cf827e 0x36e581800a81a7) (w 0x2a06fc15d0015 0x2d6c00540e38f9e 0x40e35b800a81fb 0x2a089c3e10015))))) (q (q (q (q (w 0x2f0c00541198506 0x48e0ef800a823b 0x2a024c0490431 0x7a4005412783c2) (w 0x4ae0f5800a8253 0x2a098c9910015 0x25400540d781ae 0x2e070800a812b)) (q (w 0x1982070c3db0259 0x2445d1412d9b52 0x2f6402681150123 0x49c257812b00b2) (w 0x1c0419380b88267 0x4ee09381378572 0xd4c2be83ff0569 0x224c4408895027f))) (q (q (w 0x25bc39e813b1056 0x4cc25780b903ca 0x1b4687413b824e 0x49403c80bd0302) (w 0x1142d580e902ee 0x49c05c8031013e 0x20742888018808b 0x4ec03780b9008a)) (q (w 0x660998127095e 0x64449813f1101 0xc40f2896f0e7a 0x4cc257813b00de) (w 0x35a00cc1270172 0x49c2338c47039a 0x23b4065404580b2 0x29ec0748131017a)))) (q (q (q (w 0x18243068419008a 0x12bc29d81270172 0x8ea00cc01900b2 0x6600c8045895e) (w 0x2a5c0d7804b0269 0x28dc47681710fde 0x7e40e28183013f 0x6602c84af0032)) (q (w 0x4da06bc0fb0245 0x12bc11d81270032 0xafc0fa8d10826f 0x66c08088ed0096) (w 0x49c05c81c50306 0x22a080c1370032 0x4ee09c80c511e6 0x49c09d81250069))) (q (q (w 0x12bc037806d13b6 0x6609b80190202 0x494054819b0fdd 0x1bbc09e87a500f2) (w 0x224c44c86ff06a6 0x2e409b80310032 0x1f0200cc02b024e 0xd643d88710132)) (q (w 0x4ac091809117b1 0x1362578059009a 0x472037c0590305 0x2f6402a84190246) (w 0x164026806f0102 0x7c53d404d895e 0xfdc07480b90066 0x23b40e68bd90262)))))) (q (q (q (q (q (w 0x49c257804d0006 0x3aa00fc04500b2 0x35c039404d88d2 0x6040748b850086) (w 0x13437f86ef0256 0x1be09380b9003e 0x4b201dc03b0d7d 0x15427785f71262)) (q (w 0x4a402a4081817a 0x24609380fb0f1a 0x45c03b80d107ad 0x1c0403780810122) (w 0x12bc29d81270572 0x134021406f803e 0x3940e282be8087 0xae40378701039a))) (q (q (w 0x1be00f81270172 0x4e40458d0b0cf1 0x206038805b00da 0x7c407480ff0085) (w 0x1e8c63987828123 0x276c1f9409987ba 0x7e037806d003e 0x3d41b6817f00a1)) (q (w 0x1b7437d80f701e6 0x2734019816b0fe6 0xffc37c88950dfe 0x1fb4447882b095e) (w 0x14644983531102 0x27a00fc01f0089 0x7e40e28183095e 0x4d2022c01f00b2)))) (q (q (q (w 0x13c010804b0126 0x7140748043165a 0x184405c80510302 0x10e09386ff0dde) (w 0x1bec02180910101 0x184402886ff0dde 0xdea021c1270172 0x14ec03a80a50042)) (q (w 0x1140218127095e 0x660158019003e 0x7141f8804b1845 0x149c00a852b035a) (w 0x4ec03886c8802b 0x1124074818103e2 0x1a641ff801508be 0x1bfc37780b90252))) (q (q (w 0x49c257840711d2 0x1afa00ac1330032 0x1f44768169050e 0x1640fc8183146e) (w 0x7e09380b9095e 0x6040c188ed022d 0x48c0394043824e 0x23b45a5805500f2)) (q (w 0x4a40c1804b1846 0x1afa022c1c5024e 0x66c0c18169050a 0x62028c079024a) (w 0x5600f8015008a 0x1afc5828c970e89 0x64092808b0d92 0x16c09c81270172))))) (q (q (q (q (w 0xa42cd404580e2 0x5dc03a81091822 0x49c6118b4b010a 0x310438c86be80df) (w 0x11403740738e6e 0x7c00c86ff0df6 0x5402d806d095e 0x6603a8010802b)) (q (w 0x14402780210086 0x7e09380b9002a 0x370c68c82591a01 0x1743c6404380ea) (w 0x101c3918043008b 0x1c4093804f0042 0x54257853b00b2 0xec5d24015803e))) (q (q (w 0x5200fc0e9021e 0x1d41e140158056 0xdc42634021809e 0x560f780148077) (w 0x10e4f282df1761 0x122028cac300bd 0x1132024c22b1482 0x68c081406f81b2)) (q (w 0x6040178a4c8103 0xd7c02340858306 0xa4c0dc807e808f 0x60a03fc0c70206) (w 0x1a543f74091811a 0x24e408340938fd6 0x47c062409f8172 0x28cc04040a58152)))) (q (q (q (w 0x20607180808153 0x28605c8c470141 0x4440388059008d 0x9842348098808f) (w 0x65c28d8519006a 0xd637f89390df6 0x26606f80b70229 0x20205bc0610205)) (q (w 0x82205ec02b015a 0x31a40088dd107e6 0xac0c080d1009e 0x80a062c0150096) (w 0x2e402580c5093e 0x2f42dd80150056 0xac040807500f2 0x3160f68a56817b))) (q (q (w 0x29e01580a9014d 0x276c2b28043038d 0xc1c4be86ff1272 0x2b40534043857e) (w 0x12c04e8c688153 0x17c44083ff0fe6 0x5406f802b0172 0x29c03c80df013e)) (q (w 0x5405e80a90dfe 0x244042409d8056 0x27600a809d0006 0x1b4021409f814a) (w 0x2740238059002a 0x11e04f87150056 0xafc13085651101 0x29e0278006814b))))))) (q (q (q (q (q (q (w 0x1e8a052cc730149 0x1361308881009a 0x29402685bb0069 0x27c02380b913b6) (w 0x27409c805900da 0x225c3d840358056 0x311c47e88990fa2 0x13c63480111ba2)) (q (w 0x12c042807901a2 0x5407180750102 0x60c01780050056 0x62023c0350302) (w 0x284042804f1ba2 0x14015808f1752 0x2dc03f40198302 0x840ee84a6809b))) (q (q (w 0x132010c1830056 0x11c04c801901f6 0x60c002802b002a 0x1e0a00cc0350302) (w 0x64c13087c3031a 0x62c63987a2808f 0x22c44087c3008e 0x16403689db04c2)) (q (w 0xd40c980190272 0x1e8c0b1888c8033 0x176c24a80359052 0x1b744be873d0242) (w 0x108437f830703ca 0xf441f682910076 0x84c0ff807b0166 0x541368dd10642)))) (q (q (q (w 0x2d402580e300fa 0x1d4027801101a2 0xbc04080ad0172 0xac00c81810306) (w 0x5404080ad03b6 0x6040c1802f0056 0x264c5c280c68023 0x6040c1802f002a)) (q (w 0x42c026403b8022 0x5401581830302 0x5401d81db0022 0x204015804c8023) (w 0x60c017801100f2 0x4600a802b0302 0x1c402d813b0d91 0xe645d085a48077))) (q (q (w 0x1d46e8842d068e 0x13c008805900b6 0x11e2dd853d0032 0x3ac01b82d90f45) (w 0x2ac05c845f0046 0x1bec611802b01ba 0x8e183897d0dfe 0x8a026c075000d)) (q (w 0x4e400a85bb008e 0x64008806d00b2 0x1d46e8800680f7 0x1cfc026407f809e) (w 0x1b409c80150046 0x1ec01d807f009e 0x8e00c801100b2 0x1b404580f90185))))) (q (q (q (q (w 0x1ee011804d8022 0x1bfc01a86fb05b1 0x1ec38a80b90182 0x1b402c802b0272) (w 0x2d2a01ac0230022 0xd403d8059115a 0x1b402c80191846 0xfa011c0230022)) (q (w 0x1340118019008e 0x4bc03a83fa806b 0x9c0b7849301ce 0xd4013c0ff030a) (w 0x13c008807100da 0xea01ac0190046 0x8c0278035004e 0x44038806d0032))) (q (q (w 0x44410280948023 0x104c0568323015e 0x14743b7401980b2 0x602011c0f30f56) (w 0x17b2013c091022e 0x3b201ac011031e 0x5e40c140478022 0x13602c811d045e)) (q (w 0x23a036c6bb0969 0x5402c804d00ee 0x1ee14580c8809b 0x83420989690219) (w 0x179c06940818022 0x41414f84ff023a 0x2162ce83910b42 0x1a422683530bf9)))) (q (q (q (w 0x146c38089710046 0x68c04882bf0406 0xfdc3ce80cf023a 0x36c07e80a3099a) (w 0x12c00a8059010a 0x8e01580b90022 0x9a034c01901d9 0x44c0ed870b0232)) (q (w 0x44015801500b2 0x1c04330800a810b 0x276c01582b90086 0x16ec02580150032) (w 0x37441bd408b8022 0x10c048c075009e 0x542dd808b0046 0x8e008804b0056))) (q (q (w 0x1e94449806d1131 0xac01e80b880db 0x16ec036815100b2 0x8c04580b9188e) (w 0x8e025802b002a 0x17a01ec0590101 0x1d4006406d935e 0x545ab8977019a)) (q (w 0x142040c011009e 0x117c28c8703130a 0x12c01e89db0102 0x97425c878280a3) (w 0xafc22e8a5707ee 0x9438a811106be 0x19444c286cf0bee 0x1c043838703128a)))))) (q (q (q (q (q (w 0x4e402d80710cc2 0x276c02f801500a2 0x96008804b007a 0x1e14028c0830441) (w 0x220400582bf03da 0x17c00a803d004a 0x13041a68032804b 0x10ac63484e707ee)) (q (w 0x14d438786350c72 0x1f144e580f300d6 0x16406a87a5111e 0x1d6400885530096) (w 0x2e434d87210572 0x8c02f802b004a 0xce4ed806c804b 0x237c011804b004a))) (q (q (w 0x2942012c023002a 0x17c02c841318d2 0x2c3de878480d7 0x1ac4ed84a90cc2) (w 0xae43ac87010096 0x5402f84071276 0x2e01180250022 0x75c0e880ef0f49)) (q (w 0x2e400882b90e02 0x940058c470056 0x136c02e87508017 0x4e402c80370312) (w 0x1ec20381db12b2 0xac00a85bb00d2 0x3b2011c0110096 0x76a012c011007a)))) (q (q (q (w 0x9400a80590516 0x2ea401780cc807b 0x4400a81810306 0x175425f402f8056) (w 0x3cc41380831556 0x1fec44f88890f16 0x24ec34d89b10f5a 0x27ac2e74069880e)) (q (w 0x1c0f18c2504a6 0x112c25f842500ea 0xae4395804f0c22 0x1e8a003c1e512de) (w 0x1a035c79111e6 0x1e266852907a2 0x17400387511279 0xe74034806b01e6))) (q (q (w 0x1fc055845f044a 0xbc09c803b002e 0xae43ac803d1846 0xac00a80250172) (w 0x1e01180110096 0x4424384b713e5 0x1640388044802f 0x1c29d8017005e)) (q (w 0xd2003c0110046 0xb5c10b401780b2 0x1f42f782710c96 0x6040c180e914de) (w 0x14a41e885270082 0x97448d4023817e 0x25b400d859f0f06 0x17bc0c283f700fa))))) (q (q (q (q (w 0x4e401d805d0222 0x11fc1e8868d0046 0x2fc29380890a52 0x12c00a85bb002e) (w 0x44203893b0d36 0xe43254017800e 0x3a40678271057a 0x250c015818101e2)) (q (w 0x1742d6401b83ca 0xdc0c4801b0272 0x5400c80bf0112 0x1a6c020804b0056) (w 0x1c008840712b2 0x237c00a4019802e 0x304200bc0170032 0x13c014837b04da))) (q (q (w 0x2d2c03a808d030a 0x16c02c803b1846 0x4402585bb005e 0x1254285889a8033) (w 0x1f40138121016a 0x60c0ed8ba9059e 0xf4401580b90302 0x304413680a68037)) (q (w 0x1d404681850052 0x1c00b804b1696 0x6c02d807100e6 0x101c4a189591276) (w 0xac05c801503ca 0x6f42108a0d0032 0x84c02580851846 0x2c003c007002e)))) (q (q (q (w 0x2c03380e08017 0x91a00bc0110056 0x6601580751ba2 0x2c01580171055) (w 0x2e42348a08802f 0x1ee43cc882b002e 0x5e015804b0016 0x1de41e8825d00a1)) (q (w 0x20a405f80890a52 0x16ec419801500ce 0x2c0158011002e 0x16447988288037) (w 0x20cc00d802f0272 0x12c00587b90b76 0x117c16d401b8056 0x149c29482b90af2))) (q (q (w 0x11c41b8831017e 0x5c008800b00ce 0x1de2011c02b0036 0x540278019005a) (w 0x8c05c801b1062 0xf3200cc00b0056 0xf4449d80e915ca 0x308c50684070f6e)) (q (w 0xac61e80b906a6 0x5c0258019010a 0xac011800b1062 0x26c1eb400b8036) (w 0x23c0c0807701a2 0x3444101401780b2 0x64c00280150122 0xac00580170096))))))))) (q (q (q (q (q (q (w 0x239a00cc5bb0022 0x64c00a8209000a 0xac00580170096 0x1c00c85bb0022) (w 0x5e015800b0062 0x2c01580110099 0x12c0194019802e 0xc400380170032)) (q (w 0x1e32003c02b0016 0x16c02c8055034e 0x1474457400b8022 0xebc64f8788802f) (w 0x36027800c8033 0x10a00dc6510189 0x472011c0150056 0x1e400881a300aa))) (q (q (w 0x1c02c818101fe 0x840fe8574804b 0x80a010c0070642 0x13341b080210aca) (w 0x3f4264833d0bd2 0x18c15f811d1422 0x28d400680bb00c2 0x1d407f80b9004a)) (q (w 0x1640c089290306 0x1c008804b0056 0x440484029802a 0x24c02d8992805b) (w 0x1e463986ff1272 0x6a017c029000e 0x17c00a84070aca 0xafc025802913b6)))) (q (q (q (w 0x16ec011401b805e 0x12c014802f0036 0xd8401088de8037 0x3f42f4833d173e) (w 0x184031811d1422 0x1d4001800d0176 0x12c02c80250306 0x1400a80070022)) (q (w 0x264c06540038036 0x44639802d0016 0x16002800700f2 0x12c4ed85bb00d9) (w 0x169c31d400b8006 0x179428b85a50e06 0x33c22f83950bee 0x22fc164862900a6))) (q (q (w 0x46c0fe8a03152e 0x5417b8b2d11be 0x1c03c80110096 0x2a7c00b878e801b) (w 0xafc0058203001a 0xc400189db000a 0xac00a801b0326 0x8a405840038096)) (q (w 0xb8c03a80bb0872 0x44c01284eb06e2 0xc03c804b009e 0x41bd4005800e) (w 0xc0278b6500ea 0x60028011000e 0x1c843c183570f15 0x17ac29785bb0d36))))) (q (q (q (q (w 0x2d7c01f804f03b2 0x140258c230156 0xc00081cf00f2 0x1072005c0070022) (w 0x1b74002882907be 0xac2dd80150dfe 0xb44347400d8016 0x163c02b85390092)) (q (w 0x484531834d0b02 0x2eec2e683cb042e 0x141ef80831556 0x25f437f86dd0172) (w 0x5b42038651060e 0x440e781e51196 0xc000803f0056 0x117c00a825d000e))) (q (q (w 0x12c61180ab0b76 0x2c0018001000a 0x643c7400b801a 0x540f28a590172) (w 0xfc0158011039e 0x2c00380030002 0x1a3c15984be801b 0xf2c1a685391832)) (q (w 0x7241ef8aab0b9a 0x1b7412e82430386 0x5b420386510dfe 0x12c61180ab08be) (w 0x140c481e51196 0x2c05c800d002e 0x73c183897d0242 0x1c000803f0056)))) (q (q (q (w 0x60088003002a 0x1600680830029 0x140008cc31061 0x1b7405c800b001a) (w 0xac00881cf0dfe 0xccc000c0070006 0x1600480008007 0x2003c3310001)) (q (w 0x3c00040098676 0x3600980008017 0x2007c32f0001 0x217400040118fbe) (w 0xe243be85068027 0x5600085bb10ce 0x101c4c286510039 0x214403286110d36))) (q (q (w 0x5e00085bb10ce 0x13c5b28075037d 0x1104157803b004e 0x1bfc36e87bd0c2e) (w 0x21542dd8867002e 0x14006800101fa 0x5442c800f000e 0x1c00080fd10aa)) (q (w 0x2b4c42c4015801e 0x1b7426685070b3e 0x25c1ff86ff0fe6 0x54371882510a2) (w 0x21542dd88670712 0xc002800101fa 0x3c005800d000e 0x1bfc49c8092802b)))))) (q (q (q (q (w 0x34002800b01fa 0x60a00bc00f000e 0x5403e85bb0076 0x74a00ac1ef000a) (w 0x1f4043818501d2 0x1b7400b8193073e 0x5443188590dfe 0x4c00880fd10aa)) (q (w 0x4600780070002 0x12c16681b5181d 0x1c00480fd0642 0xf1447b4009801e) (w 0x27140048253128e 0x2964008885100ca 0x5443181cb03ca 0x171c4a340098002))) (q (q (w 0x3a403740138a16 0xd4c009807d030a 0x1bbc36e800918a2 0x296418386af0dfe) (w 0x400a886303ca 0x117c57282768013 0x214404b801f0df2 0x1bbc00486e3104a)) (q (w 0x218c00886ff0dba 0x2c07e8855002a 0x1c001800d000a 0x1eda001c00f0002) (w 0x71407481390a4a 0xf7c42c861702ee 0x1b7437d8a5d07a2 0x214437f83890e8a)))) (q (w 0xc257812710ce 0x5443180fd10aa 0x1c0078001000a 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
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
  intro h31 h39 h55 h56 h59 h61 h62 h79 h80 h94 h95 h96 h111 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u64 := (R u63 (R u62 (R u56 Z3266 56) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576113 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4012,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1011 82),Z2077,(R u62 Z2977 62)⟩,⟨⟨(R u39 Z307 39),Z4124,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1260,Z2252,Z3493⟩,⟨(R u79 Z544 79),(R (R (R Z1469 u30 30) u31 31) u61 61),(R u63 Z2385 63),Z3758⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u98 Z1841 98),(R u56 Z2665 56),Z3907⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4034,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1070,Z2117,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z383,Z4144,Z383,Z383⟩,(R u94 (R u82 Z1319 82) 94),Z2271,Z3560⟩,⟨Z575,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2472,Z3803⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1910 34),(R u119 Z2742 119),Z3929⟩⟩,⟨⟨⟨Z159,Z4056,Z159,Z159⟩,(R (R Z1153 u31 31) u55 55),Z2170,Z3318⟩,⟨(R u1 Z424 1),Z1375,Z2311,Z3620⟩,⟨Z628,(R u98 Z1737 98),Z2541,Z3848⟩,⟨Z917,(R u39 Z1959 39),(R (R u119 (R Z2855 u103 103) 119) u120 120),Z3950⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4091,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u56 Z1201 56),Z2224,Z3392⟩,⟨Z486,Z1424,Z2344,Z3703⟩,⟨Z669,(R Z1794 u103 103),(R (R Z2619 u55 55) u59 59),Z3880⟩,⟨Z967,(R u56 Z2025 56),(R (R Z2938 u59 59) u61 61),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4018,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1026,Z2088,Z2995⟩,⟨⟨(R u79 Z328 79),Z4128,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1268,Z2256,Z3505⟩,⟨(R u79 Z550 79),(R u94 Z1478 94),(R u63 (R u39 Z2396 39) 63),Z3762⟩,⟨Z788,(R u39 Z1866 39),(R Z2696 u120 120),Z3912⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4040,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1077 18),(R u34 Z2128 34),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z398,Z4150,Z398,Z398⟩,(R u82 Z1329 82),Z2275,Z3574⟩,⟨Z599,(R u34 (R u1 Z1668 1) 34),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3823⟩,⟨(R u18 Z894 18),(R u34 Z1922 34),(R u62 (R u56 Z2755 56) 62),Z3933⟩⟩,⟨⟨⟨Z186,Z4060,Z186,Z186⟩,(R u119 Z1162 119),(R Z2193 u59 59),Z3327⟩,⟨(R u65 Z440 65),(R (R Z1392 u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3637⟩,⟨(R u79 Z646 79),(R u98 (R Z1745 u66 66) 98),(R u34 (R u18 Z2561 18) 34),Z3859⟩,⟨Z934,(R (R u39 Z1979 39) u55 55),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3954⟩⟩,⟨⟨⟨Z249,Z4097,Z249,Z249⟩,(R u96 Z1216 96),Z2230,Z3427⟩,⟨Z512,Z1429,Z2356,Z3718⟩,⟨Z680,(R u34 Z1801 34),(R u119 Z2626 119),Z3884⟩,⟨(R u18 Z981 18),(R u56 Z2031 56),Z2958,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4024,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1038,Z2096,Z3071⟩,⟨⟨(R u79 Z334 79),Z4134,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1282,Z2261,Z3536⟩,⟨(R u79 Z556 79),(R (R Z1499 u95 95) u125 125),Z2448,Z3774⟩,⟨(R (R Z800 u15 15) u32 32),Z1886,(R (R Z2721 u55 55) u61 61),Z3918⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4044,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u94 (R u82 Z1113 82) 94),(R u98 Z2151 98),(R u62 Z3194 62)⟩,⟨⟨(R Z404 u80 80),Z4159,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1344,Z2285,Z3586⟩,⟨(R Z613 u80 80),(R u98 (R u65 Z1694 65) 98),Z2499,Z3829⟩,⟨(R u82 Z903 82),(R u98 Z1937 98),(R u62 Z2762 62),Z3938⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4082,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1176 u95 95),Z2205,Z3335⟩,⟨(R u65 Z447 65),Z1398,Z2331,Z3661⟩,⟨Z653,(R u39 Z1753 39),(R u98 (R u82 Z2587 82) 98),Z3863⟩,⟨Z941,Z2011,Z2912,Z3959⟩⟩,⟨⟨⟨Z276,Z4114,Z276,Z276⟩,Z1235,Z2236,Z3439⟩,⟨Z521,Z1436,Z2364,Z3725⟩,⟨(R u94 Z705 94),(R u98 Z1827 98),Z2636,Z3896⟩,⟨(R u82 Z997 82),(R (R Z2060 u103 103) u120 120),(R Z2962 u123 123),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4028,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1048,Z2109,Z3091⟩,⟨⟨Z353,Z4139,Z353,Z353⟩,(R u18 Z1290 18),Z2267,Z3542⟩,⟨Z565,(R u96 (R u94 Z1538 94) 96),(R Z2458 u64 64),Z3789⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1900 u103 103),(R u119 Z2727 119),Z3923⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4051,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,(R u98 Z2158 98),(R (R u62 (R (R Z3201 u30 30) u61 61) 62) u64 64)⟩,⟨(R u1 Z417 1),(R (R Z1364 u31 31) u59 59),(R Z2299 u61 61),Z3594⟩,⟨Z618,(R u98 Z1731 98),Z2525,Z3833⟩,⟨(R u82 Z910 82),(R u98 Z1948 98),(R (R Z2805 u120 120) u126 126),Z3944⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4086,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1188,(R Z2220 u123 123),Z3343⟩,⟨Z460,Z1410,(R u62 Z2337 62),Z3683⟩,⟨(R u79 Z659 79),Z1770,Z2604,Z3873⟩,⟨Z961,(R u56 (R u39 Z2017 39) 56),Z2932,Z3984⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4118,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1242,Z2242,Z3473⟩,⟨(R Z533 u15 15),Z1440,(R Z2378 u126 126),Z3738⟩,⟨(R Z719 u80 80),(R u98 Z1837 98),(R u56 Z2652 56),Z3901⟩,⟨(R u82 Z1007 82),Z2065,(R u62 Z2966 62),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4013,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1012 82),Z2080,(R u62 Z2978 62)⟩,⟨⟨(R u39 Z310 39),Z4125,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1262,Z2253,Z3495⟩,⟨(R u79 Z545 79),(R (R (R Z1470 u30 30) u31 31) u61 61),(R u63 Z2388 63),Z3759⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1850,Z2671,Z3908⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4036,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1072,(R u34 Z2119 34),Z3113⟩,⟨⟨Z385,Z4147,Z385,Z385⟩,(R u82 Z1322 82),Z2272,Z3561⟩,⟨Z588,Z1659,(R (R Z2482 u111 111) u128 128),Z3806⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1911 34),Z2745,Z3930⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4057,(R Z165 u2 2),(R Z165 u2 2)⟩,(R (R Z1154 u31 31) u55 55),Z2172,Z3323⟩,⟨(R u1 Z426 1),(R Z1388 u95 95),(R (R Z2323 u111 111) u125 125),Z3632⟩,⟨Z637,(R u98 Z1739 98),(R u34 (R u18 Z2551 18) 34),Z3849⟩,⟨Z922,(R u39 Z1962 39),(R u56 Z2871 56),Z3951⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4092,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u96 Z1210 96),Z2226,Z3397⟩,⟨Z498,(R u96 Z1425 96),(R u62 Z2345 62),Z3704⟩,⟨Z671,(R Z1795 u103 103),(R (R Z2620 u55 55) u59 59),Z3881⟩,⟨Z970,(R u56 Z2027 56),Z2946,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4020,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1027,Z2089,Z3007⟩,⟨⟨Z329,Z4130,Z329,Z329⟩,Z1274,Z2257,Z3506⟩,⟨(R u79 Z551 79),(R u94 Z1479 94),(R u63 (R u39 Z2399 39) 63),Z3763⟩,⟨Z790,(R u39 Z1867 39),(R Z2699 u120 120),Z3913⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4041,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1083 18),(R u34 Z2134 34),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R Z400 u80 80),Z4153,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u94 (R u82 Z1331 82) 94),Z2276,Z3575⟩,⟨Z601,(R u34 (R u1 Z1669 1) 34),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3826⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1924 34),(R u56 Z2756 56),Z3934⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4062,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u119 Z1165 119),(R Z2195 u59 59),Z3328⟩,⟨(R u65 Z441 65),(R (R Z1393 u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3639⟩,⟨(R u79 Z647 79),Z1746,(R u98 (R u82 Z2577 82) 98),Z3860⟩,⟨Z935,(R (R u39 Z1982 39) u55 55),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3955⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4098,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u96 Z1222 96),Z2231,Z3432⟩,⟨Z515,Z1430,Z2357,Z3719⟩,⟨(R Z695 u30 30),(R u34 Z1802 34),(R u119 Z2627 119),Z3885⟩,⟨(R u18 Z983 18),Z2052,(R (R Z2959 u123 123) u125 125),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4025,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1039,Z2102,Z3085⟩,⟨⟨(R u79 Z340 79),Z4135,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1285,Z2262,Z3538⟩,⟨(R u79 Z557 79),(R u96 (R u94 Z1527 94) 96),Z2450,Z3784⟩,⟨(R (R Z801 u15 15) u32 32),Z1887,(R (R Z2722 u55 55) u61 61),Z3920⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4045,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1114 82),(R u98 Z2152 98),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨(R Z405 u80 80),Z4160,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1349,Z2289,Z3589⟩,⟨(R Z614 u80 80),(R u98 (R u65 Z1695 65) 98),Z2511,Z3830⟩,⟨(R u82 Z906 82),(R u98 Z1942 98),(R u62 (R u56 Z2767 56) 62),Z3941⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4083,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1182,(R (R Z2217 u111 111) u123 123),Z3337⟩,⟨(R u65 Z449 65),Z1402,(R u62 Z2332 62),Z3665⟩,⟨(R u79 Z656 79),(R u39 Z1763 39),Z2594,Z3864⟩,⟨Z948,(R u39 Z2013 39),Z2920,Z3981⟩⟩,⟨⟨⟨Z282,Z4115,Z282,Z282⟩,Z1236,Z2239,Z3456⟩,⟨Z522,(R u96 Z1437 96),Z2368,Z3733⟩,⟨(R u94 Z707 94),(R u98 Z1828 98),(R u119 Z2639 119),Z3898⟩,⟨(R u82 Z998 82),(R (R Z2061 u103 103) u120 120),(R Z2963 u125 125),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4029,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1063,Z2112,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z361,Z4141,Z361,Z361⟩,(R u18 Z1297 18),Z2268,Z3543⟩,⟨Z571,(R u96 (R u94 Z1540 94) 96),(R Z2459 u64 64),Z3791⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1901 u103 103),(R u119 Z2729 119),Z3924⟩⟩,⟨⟨⟨Z146,Z4052,Z146,Z146⟩,Z1132,(R u98 Z2160 98),(R u62 (R (R Z3202 u30 30) u61 61) 62)⟩,⟨(R u1 Z420 1),(R (R Z1366 u31 31) u59 59),(R Z2300 u61 61),Z3595⟩,⟨Z624,(R u98 Z1732 98),Z2537,Z3835⟩,⟨(R u82 Z912 82),(R u98 Z1949 98),(R u127 (R u119 Z2843 119) 127),Z3945⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4088,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u56 Z1189 56),(R (R Z2221 u111 111) u123 123),Z3353⟩,⟨Z471,Z1414,(R u62 Z2339 62),Z3684⟩,⟨(R u79 Z660 79),Z1780,Z2610,Z3874⟩,⟨Z963,(R u56 (R u39 Z2019 39) 56),(R (R Z2933 u59 59) u61 61),Z3985⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4119,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1247,Z2243,Z3475⟩,⟨(R u79 Z539 79),Z1444,(R Z2379 u126 126),Z3739⟩,⟨(R u79 Z761 79),(R u98 Z1838 98),(R u56 Z2653 56),Z3902⟩,⟨(R u82 Z1008 82),Z2067,Z2969,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4014,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,Z2083,Z2989⟩,⟨⟨(R u39 Z316 39),Z4126,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1264,Z2254,Z3496⟩,⟨Z547,(R (R (R Z1471 u30 30) u31 31) u61 61),(R u63 (R u39 Z2390 39) 63),Z3760⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1852,Z2681,Z3909⟩⟩,⟨⟨⟨Z113,Z4037,Z113,Z113⟩,Z1074,(R u34 Z2122 34),Z3117⟩,⟨⟨Z386,Z4148,Z386,Z386⟩,(R u82 Z1323 82),Z2273,Z3564⟩,⟨Z590,(R u34 (R u1 Z1663 1) 34),(R (R Z2483 u80 80) u111 111),Z3808⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1916 34),(R Z2751 u125 125),Z3931⟩⟩,⟨⟨⟨Z172,Z4058,Z172,Z172⟩,(R (R Z1155 u31 31) u55 55),Z2179,Z3324⟩,⟨(R u65 Z434 65),(R (R Z1389 u95 95) u123 123),(R Z2324 u111 111),Z3633⟩,⟨Z638,(R u98 Z1740 98),(R u34 (R u18 Z2557 18) 34),Z3854⟩,⟨Z924,(R u39 Z1965 39),(R u56 Z2872 56),Z3952⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4093,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1211,Z2228,Z3399⟩,⟨(R Z509 u66 66),(R u96 Z1426 96),(R u62 Z2348 62),Z3706⟩,⟨Z675,(R Z1798 u103 103),(R u119 Z2621 119),Z3882⟩,⟨(R u18 Z971 18),(R u56 Z2028 56),Z2947,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4021,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1032,Z2091,(R Z3016 u126 126)⟩,⟨⟨(R u79 Z331 79),Z4131,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1277,Z2258,Z3515⟩,⟨Z554,(R u94 Z1481 94),Z2435,Z3765⟩,⟨Z792,(R u39 Z1868 39),Z2700,Z3915⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4042,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1089 18),(R u98 Z2145 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R Z401 u80 80),Z4155,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u94 (R u82 Z1332 82) 94),Z2277,Z3578⟩,⟨Z611,(R u98 (R u65 Z1689 65) 98),(R (R Z2487 u80 80) u128 128),Z3827⟩,⟨(R u82 Z901 82),(R u98 Z1932 98),(R u56 Z2757 56),Z3935⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4063,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u119 Z1171 119),(R Z2196 u59 59),Z3331⟩,⟨(R u65 Z443 65),Z1394,Z2329,Z3641⟩,⟨(R u79 Z648 79),(R u39 Z1751 39),(R u98 (R u82 Z2583 82) 98),Z3861⟩,⟨Z937,(R (R u39 Z1983 39) u55 55),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3956⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4099,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u96 Z1225 96),Z2233,Z3434⟩,⟨Z516,(R u96 Z1432 96),Z2359,Z3721⟩,⟨(R u94 Z703 94),(R u34 Z1810 34),(R u119 Z2632 119),Z3886⟩,⟨(R u18 Z985 18),Z2055,(R (R Z2960 u123 123) u125 125),Z3999⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4026,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1043,Z2103,Z3086⟩,⟨⟨(R u79 Z343 79),Z4136,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1286,Z2265,Z3539⟩,⟨Z558,(R u96 (R u94 Z1528 94) 96),Z2453,Z3786⟩,⟨(R (R Z802 u15 15) u32 32),Z1888,(R (R Z2724 u55 55) u61 61),Z3921⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4047,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u94 (R u82 Z1119 82) 94),(R u98 Z2154 98),(R (R u62 (R (R Z3199 u30 30) u61 61) 62) u64 64)⟩,⟨⟨Z406,Z4165,Z406,Z406⟩,Z1355,Z2294,Z3591⟩,⟨(R Z616 u80 80),(R u34 (R Z1729 u2 2) 34),Z2512,Z3831⟩,⟨(R u82 Z907 82),(R u98 Z1943 98),(R u62 (R u56 Z2768 56) 62),Z3942⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4084,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1185,(R Z2218 u111 111),Z3339⟩,⟨(R u65 Z450 65),Z1403,Z2333,Z3680⟩,⟨(R u79 Z657 79),(R u39 Z1764 39),Z2597,Z3866⟩,⟨Z951,(R u56 (R u39 Z2014 39) 56),Z2921,Z3982⟩⟩,⟨⟨⟨Z288,Z4116,Z288,Z288⟩,Z1239,Z2240,Z3469⟩,⟨Z528,(R u96 Z1438 96),Z2370,Z3735⟩,⟨(R u94 Z716 94),(R u98 Z1829 98),(R Z2644 u123 123),Z3899⟩,⟨(R u82 Z999 82),(R (R Z2062 u103 103) u120 120),(R (R Z2964 u123 123) u125 125),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4031,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1064,Z2114,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z377,Z4142,Z377,Z377⟩,(R Z1311 u30 30),Z2269,Z3553⟩,⟨Z572,(R (R u94 Z1551 94) u126 126),(R Z2460 u64 64),Z3799⟩,⟨(R u18 (R u1 Z838 1) 18),Z1905,(R u119 Z2738 119),Z3926⟩⟩,⟨⟨⟨Z150,Z4054,Z150,Z150⟩,Z1141,(R u98 Z2161 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R u1 Z421 1),(R (R Z1367 u31 31) u59 59),(R Z2302 u61 61),Z3596⟩,⟨Z625,(R u98 Z1735 98),Z2538,Z3837⟩,⟨(R u82 Z914 82),(R u98 Z1950 98),(R u127 (R u119 Z2847 119) 127),Z3947⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4089,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u56 Z1192 56),(R (R Z2222 u111 111) u123 123),Z3372⟩,⟨Z472,(R Z1415 u32 32),(R u62 Z2341 62),Z3686⟩,⟨Z663,Z1781,(R (R Z2615 u55 55) u59 59),Z3875⟩,⟨Z964,(R u39 Z2020 39),(R (R Z2934 u59 59) u61 61),Z3986⟩⟩,⟨⟨⟨Z300,Z4121,Z300,Z300⟩,Z1248,Z2249,Z3488⟩,⟨Z542,Z1447,(R Z2380 u126 126),Z3741⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u98 Z1839 98),(R u56 Z2654 56),Z3904⟩,⟨(R u82 Z1009 82),Z2070,(R u62 Z2971 62),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4017,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1025,Z2086,Z2994⟩,⟨⟨(R u39 Z319 39),Z4127,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1265,Z2255,Z3500⟩,⟨Z548,(R (R Z1473 u31 31) u61 61),(R u63 Z2394 63),Z3761⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u39 Z1854 39),Z2682,Z3911⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4039,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1076,(R u34 Z2125 34),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z389,Z4149,Z389,Z389⟩,(R u94 (R u82 Z1325 82) 94),Z2274,Z3572⟩,⟨Z595,(R u34 (R u1 Z1666 1) 34),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3809⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1917 34),Z2753,Z3932⟩⟩,⟨⟨⟨Z175,Z4059,Z175,Z175⟩,Z1161,(R Z2191 u59 59),Z3325⟩,⟨(R u65 Z437 65),(R (R Z1390 u95 95) u123 123),(R (R Z2325 u111 111) u125 125),Z3635⟩,⟨(R u79 Z645 79),(R u98 Z1742 98),(R u34 (R u18 Z2560 18) 34),Z3858⟩,⟨Z926,(R u39 Z1971 39),(R u56 Z2878 56),Z3953⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4094,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u96 Z1213 96),Z2229,Z3412⟩,⟨(R Z510 u66 66),(R u96 Z1427 96),(R u62 Z2349 62),Z3716⟩,⟨Z676,Z1799,Z2623,Z3883⟩,⟨(R u18 Z974 18),(R u56 Z2030 56),Z2948,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4023,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1037,Z2093,(R Z3017 u126 126)⟩,⟨⟨Z332,Z4133,Z332,Z332⟩,Z1280,Z2259,Z3517⟩,⟨(R u79 Z555 79),Z1490,Z2446,Z3773⟩,⟨Z795,Z1877,Z2710,Z3916⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4043,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u94 (R u82 Z1107 82) 94),(R u98 Z2148 98),(R Z3123 u128 128)⟩,⟨⟨(R Z403 u80 80),Z4156,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1341,Z2283,Z3579⟩,⟨(R Z612 u80 80),(R u98 (R u65 Z1692 65) 98),Z2488,Z3828⟩,⟨(R u82 Z902 82),(R u98 Z1936 98),(R u62 Z2761 62),Z3937⟩⟩,⟨⟨⟨Z194,Z4081,Z194,Z194⟩,(R u119 Z1174 119),Z2200,Z3333⟩,⟨(R u65 Z446 65),Z1397,Z2330,Z3644⟩,⟨Z651,(R u39 Z1752 39),(R u98 (R u82 Z2586 82) 98),Z3862⟩,⟨Z938,(R (R u39 Z1984 39) u55 55),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3958⟩⟩,⟨⟨⟨Z275,Z4100,Z275,Z275⟩,(R Z1231 u120 120),Z2235,Z3437⟩,⟨Z520,(R u96 Z1433 96),Z2362,Z3722⟩,⟨Z704,(R u98 Z1826 98),(R u119 Z2633 119),Z3895⟩,⟨Z995,(R (R Z2058 u103 103) u120 120),(R (R Z2961 u123 123) u125 125),Z4000⟩⟩⟩,⟨⟨⟨⟨Z88,Z4027,Z88,Z88⟩,Z1046,Z2106,Z3087⟩,⟨⟨(R Z349 u103 103),Z4138,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1288,Z2266,Z3540⟩,⟨Z562,(R u96 (R u94 Z1529 94) 96),(R Z2456 u64 64),Z3787⟩,⟨Z830,Z1898,(R (R Z2726 u55 55) u61 61),Z3922⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4048,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u94 (R u82 Z1120 82) 94),(R u98 Z2157 98),(R (R u62 (R (R Z3200 u30 30) u61 61) 62) u64 64)⟩,⟨(R u1 Z414 1),(R (R Z1363 u31 31) u59 59),(R Z2297 u61 61),Z3593⟩,⟨(R Z617 u80 80),(R u98 Z1730 98),Z2513,Z3832⟩,⟨(R u82 Z909 82),(R u98 Z1944 98),Z2789,Z3943⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4085,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u56 Z1186 56),(R (R Z2219 u111 111) u123 123),Z3341⟩,⟨(R u65 Z452 65),Z1404,(R u62 Z2335 62),Z3682⟩,⟨(R u79 Z658 79),(R u39 Z1765 39),Z2598,Z3868⟩,⟨Z952,(R u39 Z2016 39),Z2922,Z3983⟩⟩,⟨⟨⟨Z289,Z4117,Z289,Z289⟩,Z1241,Z2241,Z3471⟩,⟨Z532,(R u96 Z1439 96),(R Z2376 u126 126),Z3737⟩,⟨(R u94 Z717 94),(R u98 Z1836 98),Z2647,Z3900⟩,⟨(R u82 Z1000 82),Z2064,Z2965,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4032,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1069,Z2115,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z378,Z4143,Z378,Z378⟩,(R u82 Z1316 82),Z2270,Z3559⟩,⟨Z574,(R u96 (R u94 Z1643 94) 96),(R Z2461 u64 64),Z3801⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1906 34),(R u119 Z2739 119),Z3927⟩⟩,⟨⟨⟨Z158,Z4055,Z158,Z158⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2163 98),Z3317⟩,⟨(R u1 Z423 1),Z1370,Z2309,Z3613⟩,⟨Z627,(R u98 Z1736 98),Z2539,Z3842⟩,⟨(R u82 (R Z916 u66 66) 82),Z1955,(R u127 (R u119 Z2850 119) 127),Z3948⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4090,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u56 Z1198 56),Z2223,Z3375⟩,⟨(R Z484 u2 2),(R u96 Z1421 96),(R u62 Z2343 62),Z3697⟩,⟨Z664,Z1792,(R (R Z2616 u55 55) u59 59),Z3876⟩,⟨Z966,(R u56 (R u39 Z2021 39) 56),(R (R Z2935 u59 59) u61 61),Z3990⟩⟩,⟨⟨⟨(R u39 Z304 39),Z4122,(R u39 Z304 39),(R u39 Z304 39)⟩,Z1259,Z2250,Z3491⟩,⟨(R u79 Z543 79),Z1464,(R Z2381 u126 126),Z3756⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u98 Z1840 98),(R u56 Z2664 56),Z3905⟩,⟨(R u82 Z1010 82),Z2076,(R u62 Z2972 62),Z4011⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
