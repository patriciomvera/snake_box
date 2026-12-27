import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2576540 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136351656640566) (lf 90119) (lf 90119)) (lf 58827831877675) (lf 5033746447) (lf 3195139)) (node (node (lf 918828891648401546) (lf 1876064) (lf 918828891648401546) (lf 918828891648401546)) (lf 133603213615283) (lf 1777753) (lf 3350935)) (node (lf 84023517546404981246148614) (lf 136901614297241) (lf 1135028616360984732) (lf 3309941)) (node (lf 19193348118) (lf 827477) (lf 133605831098546) (lf 10469769244))) (node (node (node (lf 4764852231) (lf 13087801408) (lf 4764852231) (lf 4764852231)) (lf 3288702989) (lf 102157552558725185994768402) (lf 3490073)) (node (node (lf 3288473615) (lf 868454) (lf 3288473615) (lf 3288473615)) (lf 7852236853) (lf 136903762026649) (lf 3490127)) (node (lf 101715094446217) (lf 11584825526706189451290) (lf 1612345848116297798) (lf 3473791)) (node (lf 1368227) (lf 6912925767) (lf 139104664576181) (lf 1597475))) (node (node (node (lf 110511187435657) (lf 1597536) (lf 110511187435657) (lf 110511187435657)) (lf 1360112928808026126) (lf 5973385299) (lf 3326245)) (node (lf 5570256915) (lf 101717107957927) (lf 120960977617098) (lf 3244381)) (node (lf 6107127827) (lf 68723570860085) (lf 1630362445917470794) (lf 9664544784)) (node (lf 1368103) (lf 14564270217) (lf 136905641238745) (lf 16241680498))) (node (node (node (lf 11476770955) (lf 14362124374) (lf 11476770955) (lf 11476770955)) (lf 864788446778294416) (lf 16443416725) (lf 3162419)) (node (lf 117108525703317) (lf 66524279136297) (lf 68725987057741) (lf 3342697)) (node (lf 1286173) (lf 106115221553312) (lf 1941681) (lf 10201374744)) (node (lf 3288670217) (lf 6241755211) (lf 14020102025498287898684) (lf 868398)))) (node (node (node (node (lf 1335431) (lf 13087752250) (lf 1335431) (lf 1335431)) (lf 58827831861259) (lf 794641) (lf 3293443)) (node (node (lf 139279) (lf 16643981408) (lf 139279) (lf 139279)) (lf 133603213598867) (lf 53332287348761) (lf 3506497)) (node (lf 118207768879239) (lf 106115288604825) (lf 63229100089443) (lf 3424633)) (node (lf 88521223381137) (lf 1745091) (lf 66528306159669) (lf 10469851164))) (node (node (node (lf 11208302727) (lf 12885729344) (lf 11208302727) (lf 11208302727)) (lf 15906218155) (lf 133605092925651) (lf 3490077)) (node (node (lf 720655664502898824) (lf 16241279082) (lf 720655664502898824) (lf 720655664502898824)) (lf 16443187381) (lf 1117012018962530456) (lf 3342675)) (node (lf 7969714099905612644488) (lf 1414162721943142426) (lf 1908841) (lf 85771570872336)) (node (lf 434221) (lf 109964519030918) (lf 9150688575524852891828) (lf 14362632278))) (node (node (node (lf 900812294115631238) (lf 835651) (lf 900812294115631238) (lf 900812294115631238)) (lf 35737416622121) (lf 7852466261) (lf 3326247)) (node (lf 14161191059) (lf 101167352135830) (lf 990912328639266970) (lf 3408225)) (node (lf 50031738707987) (lf 35738221977629) (lf 1941613) (lf 85772107743256)) (node (lf 30239724199943) (lf 6107537483) (lf 136905574121656) (lf 16912769148))) (node (node (node (lf 13624270987) (lf 133055269191766) (lf 13624270987) (lf 13624270987)) (lf 63225878454323) (lf 1540279456911474758) (lf 3359031)) (node (lf 1677910035) (lf 35737953443865) (lf 105181121517887267174711324) (lf 3539307)) (node (lf 121506840682651) (lf 106115221553312) (lf 64329148555315) (lf 133051108442136)) (node (lf 12416524455) (lf 630797) (lf 16980541660) (lf 102266795671606)))) (node (node (node (node (lf 1597579) (lf 12483076154) (lf 1597579) (lf 1597579)) (lf 102266125508770) (lf 50033618231379) (lf 3482023)) (node (node (lf 3154239499) (lf 868453) (lf 3154239499) (lf 3154239499)) (lf 1482805) (lf 66526963769417) (lf 3195205)) (node (lf 819738705199775878) (lf 9150449853405433594024) (lf 860261) (lf 3219847)) (node (lf 88521156264080) (lf 1745101) (lf 66528305913909) (lf 376867))) (node (node (node (lf 13355835527) (lf 133053792796736) (lf 13355835527) (lf 13355835527)) (lf 1062946280693907596) (lf 133605092909203) (lf 3473695)) (node (node (lf 792721505079361672) (lf 138554706460786) (lf 792721505079361672) (lf 792721505079361672)) (lf 31339772796967) (lf 51133398278219) (lf 3490135)) (node (lf 7969822190145161560200) (lf 12550750362) (lf 13282196222757233557544) (lf 102264245534736)) (node (lf 1482915) (lf 7047028807) (lf 66528306077785) (lf 1335392))) (node (node (node (lf 1006739467) (lf 16241279043) (lf 1006739467) (lf 1006739467)) (lf 11215908654132547092496) (lf 14564368595) (lf 3408175)) (node (lf 12013756563) (lf 1515577) (lf 53332555817037) (lf 3539297)) (node (lf 102814874558603) (lf 68723839311901) (lf 13429720636300764741676) (lf 100065759117336)) (node (lf 88858040197222780681601030) (lf 7181262859) (lf 2072701) (lf 548910))) (node (node (node (lf 7453250302387237781643) (lf 14630559834) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 63225610002451) (lf 119311441748167) (lf 3506487)) (node (lf 47832447000599) (lf 106115288719541) (lf 121510733389981) (lf 3342701)) (node (lf 720662262378037388) (lf 614467) (lf 1666395641519685682) (lf 10940022812)) (node (lf 15637815465) (lf 13758980237) (lf 8658067577) (lf 117659958689846)))) (node (node (node (node (lf 1105927) (lf 133053390143546) (lf 1105927) (lf 1105927)) (lf 3288703019) (lf 63228026216531) (lf 3178765)) (node (node (lf 385039) (lf 16643981413) (lf 385039) (lf 385039)) (lf 4094107701) (lf 119311441764505) (lf 3342661)) (node (lf 10330573028832560988180) (lf 33539064487979) (lf 1908965) (lf 3359103)) (node (lf 319523) (lf 1630279) (lf 139104933028083) (lf 12482723875))) (node (node (node (lf 7305658333200028598407) (lf 14362894422) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 25841409253391) (lf 8929188018558074372242) (lf 3195173)) (node (lf 1812127763) (lf 1396146674501828646) (lf 1558296054712647706) (lf 3473755)) (node (lf 3959660571) (lf 35738222026797) (lf 1117020815994978472) (lf 119856431841296)) (node (lf 1482925) (lf 14564270279) (lf 13872528070710125199416) (lf 1335398))) (node (node (node (lf 2885902347) (lf 16912449603) (lf 2885902347) (lf 2885902347)) (lf 106114751733905) (lf 14832836821) (lf 3522863)) (node (lf 10182981059645284720658) (lf 35737953558569) (lf 68725718605901) (lf 3539303)) (node (lf 120409073868939) (lf 11806492703664571351088) (lf 15906480301) (lf 13087473688)) (node (lf 3288670247) (lf 119860459299010) (lf 68727329235005) (lf 786478))) (node (node (node (lf 95118293082253) (lf 133055537627226) (lf 95118293082253) (lf 95118293082253)) (lf 92487031319405306755432466) (lf 118761685926038) (lf 3391803)) (node (lf 3691175943) (lf 106115288719513) (lf 1135028616763703500) (lf 3424627)) (node (lf 990878240020267148) (lf 1663171) (lf 134156727894194) (lf 105563585773596)) (node (lf 8560118009301034123400) (lf 1062970472097464460) (lf 8658034753) (lf 15369420854))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138550679928886) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 32438747488267) (lf 183623408467982) (lf 3227907)) (node (node (lf 918828892453707914) (lf 835680) (lf 918828892453707914) (lf 918828892453707914)) (lf 102816619585683) (lf 53332287348821) (lf 3375425)) (node (lf 100615582834835) (lf 106115288703129) (lf 6510321753) (lf 3342709)) (node (lf 19193348110) (lf 11953940565911115726914) (lf 2007157) (lf 10469810204))) (node (node (node (lf 2617434119) (lf 117660629778496) (lf 2617434119) (lf 2617434119)) (lf 7315267629) (lf 102158438002440724053245970) (lf 3244315)) (node (node (lf 79724190736521) (lf 16241279078) (lf 79724190736521) (lf 79724190736521)) (lf 12416622771) (lf 136903761928345) (lf 3162451)) (node (lf 119307280490633) (lf 1414163272303001642) (lf 1612345848116297766) (lf 3506559)) (node (lf 1400995) (lf 5839052807) (lf 139104933028053) (lf 1335363))) (node (node (node (lf 110512261177481) (lf 1876035) (lf 110512261177481) (lf 110512261177481)) (lf 1450033) (lf 6241820755) (lf 3162407)) (node (lf 5570453523) (lf 101717107957911) (lf 990912328639266970) (lf 3342685)) (node (lf 3959644171) (lf 33539064438813) (lf 1630362445917470762) (lf 133050571571216)) (node (lf 30239724216359) (lf 15638012041) (lf 136905641238713) (lf 16643981347))) (node (node (node (lf 13624254603) (lf 15369683030) (lf 13624254603) (lf 13624254603)) (lf 1466419) (lf 1761367) (lf 3277107)) (node (lf 954862087250813074) (lf 66524279136281) (lf 53332555702301) (lf 3391851)) (node (lf 10478164998020038606868) (lf 12953518256) (lf 1908913) (lf 15369175064)) (node (lf 7046832169) (lf 7315497035) (lf 139104664527069) (lf 16241279022)))) (node (node (node (node (lf 1597575) (lf 117660227125306) (lf 1597575) (lf 1597575)) (lf 90067113590792198824411146) (lf 6510190609) (lf 3326211)) (node (node (lf 3154255887) (lf 16912449632) (lf 3154255887) (lf 3154255887)) (lf 6863008549520194945170) (lf 66526426882073) (lf 3522881)) (node (lf 118209782161559) (lf 136902151184553) (lf 125359560868002) (lf 3449251)) (node (lf 106113677893785) (lf 1679561) (lf 68727329415253) (lf 133051376877596))) (node (node (node (lf 13355786375) (lf 15369502784) (lf 13355786375) (lf 13355786375)) (lf 11879686285) (lf 133605361361107) (lf 3359007)) (node (node (lf 792713258540826760) (lf 16643981418) (lf 792713258540826760) (lf 792713258540826760)) (lf 16443154581) (lf 1117012018962432152) (lf 3359063)) (node (lf 7969822190145161576596) (lf 102816351084699) (lf 66527500755017) (lf 10939924496)) (node (lf 827445) (lf 1646665) (lf 9298262528114529304756) (lf 14630469667))) (node (node (node (lf 900812294652502150) (lf 1597542) (lf 900812294652502150) (lf 900812294652502150)) (lf 35737416622097) (lf 5973385237) (lf 3162411)) (node (lf 10403111059) (lf 828762948696850582) (lf 120410617757850) (lf 3440993)) (node (lf 85232590957988797898440714) (lf 68723839311925) (lf 68726792478797) (lf 10200834072)) (node (lf 56628540203047) (lf 7181279307) (lf 136905573990584) (lf 12214255662))) (node (node (node (lf 11476885643) (lf 136353804124246) (lf 11476885643) (lf 11476885643)) (lf 63225475784723) (lf 1540279456911474710) (lf 3408183)) (node (lf 1677910023) (lf 66524816023593) (lf 139103053766869) (lf 3178861)) (node (lf 86322065875085) (lf 106115221553312) (lf 64329148424243) (lf 136349643374616)) (node (lf 11342766217) (lf 7315628109) (lf 16980476124) (lf 105565330604086)))) (node (node (node (node (lf 1335443) (lf 15369453626) (lf 1335443) (lf 1335443)) (lf 94569476931722) (lf 63227757764691) (lf 3514795)) (node (node (lf 3154239495) (lf 1876074) (lf 3154239495) (lf 3154239495)) (lf 3825639475) (lf 53332287234073) (lf 3227973)) (node (lf 963853893275631750) (lf 9150418326558640242840) (lf 893029) (lf 3375485)) (node (lf 105563922071704) (lf 1876173) (lf 112434528969722038816768052) (lf 1335342))) (node (node (node (lf 11208417415) (lf 136352327729216) (lf 11208417415) (lf 11208417415)) (lf 26941189349415) (lf 133605361344659) (lf 3490079)) (node (node (lf 1204243) (lf 138555109113976) (lf 1204243) (lf 1204243)) (lf 31339772796951) (lf 51133398278171) (lf 3539287)) (node (lf 1269787) (lf 102816283967642) (lf 16712016073) (lf 105562780467216)) (node (lf 1417385) (lf 729161) (lf 66528306077753) (lf 1876003))) (node (node (node (lf 1812062219) (lf 16241942642) (lf 1812062219) (lf 1812062219)) (lf 106114751766673) (lf 14832804051) (lf 3440943)) (node (lf 14161240211) (lf 35737953558581) (lf 68725987057755) (lf 3408231)) (node (lf 120407060603019) (lf 95509714816837451367415836) (lf 13429788191944442740780) (lf 102264782405656)) (node (lf 88859811120682653817520134) (lf 58829979607051) (lf 70926889492541) (lf 1597486))) (node (node (node (lf 9887797121270329483274) (lf 15369715802) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 63225878437907) (lf 119311441748119) (lf 3522871)) (node (lf 3691175955) (lf 101717107974297) (lf 139103053766813) (lf 3285391)) (node (lf 8117288054694580748428) (lf 680003) (lf 1666395090623021106) (lf 10469359644)) (node (lf 12416524425) (lf 15906611405) (lf 8658067553) (lf 119858981978166)))) (node (node (node (node (lf 1006706695) (lf 136351925076026) (lf 1006706695) (lf 1006706695)) (lf 4094009387) (lf 50033618214931) (lf 3277077)) (node (node (lf 9664848010) (lf 16644874360) (lf 9664848010) (lf 9664848010)) (lf 3825639445) (lf 136903762043081) (lf 3244363)) (node (lf 10330573028832560988168) (lf 33539064487963) (lf 1941733) (lf 3383707)) (node (lf 352291) (lf 5839069255) (lf 136905641320661) (lf 12483584058))) (node (node (node (lf 84122371432583) (lf 14630469699) (lf 84122371432583) (lf 84122371432583)) (lf 1360113478899417126) (lf 8929206032956583854226) (lf 3227941)) (node (lf 3422740499) (lf 1396146674501828630) (lf 1558296054712582170) (lf 3490139)) (node (lf 6107144219) (lf 35738222026781) (lf 59930565173323) (lf 9664462864)) (node (lf 1876141) (lf 15638012103) (lf 13872528070710125068344) (lf 868387))) (node (node (node (lf 5033385995) (lf 16913031292) (lf 5033385995) (lf 5033385995)) (lf 12953460905) (lf 16443449557) (lf 3178801)) (node (lf 86321931657363) (lf 35737953558553) (lf 68725718605853) (lf 3178857)) (node (lf 837755303000948874) (lf 1441222253865304120) (lf 139104127393965) (lf 117657945423896)) (node (lf 3825541159) (lf 112163810721930) (lf 14020102025498824900700) (lf 827438))) (node (node (node (lf 112710479126669) (lf 136354072559706) (lf 112710479126669) (lf 112710479126669)) (lf 102816619602099) (lf 972895731106496662) (lf 3506491)) (node (lf 5838659591) (lf 136902151184567) (lf 995415378645057692) (lf 3473779)) (node (lf 990879889489035404) (lf 1728707) (lf 134156727763122) (lf 13087506460)) (node (lf 1400875) (lf 614471) (lf 8657838145) (lf 12214648886))))) (node (node (node (node (node (lf 1138823) (lf 105565599039546) (lf 1138823) (lf 1138823)) (lf 58827831894059) (lf 794701) (lf 3260675)) (node (node (lf 1171471) (lf 868448) (lf 1171471) (lf 1171471)) (lf 133603213631667) (lf 53332287348809) (lf 3408193)) (node (lf 118207768879251) (lf 136902151184565) (lf 1585337444088905816) (lf 3252619)) (node (lf 19193315342) (lf 1646787) (lf 68727597867123) (lf 15369207836))) (node (node (node (lf 4764917767) (lf 119859653066816) (lf 4764917767) (lf 4764917767)) (lf 7315365933) (lf 102158438020455122562727954) (lf 3326235)) (node (node (lf 97316511015053) (lf 16643981414) (lf 97316511015053) (lf 97316511015053)) (lf 12148170901) (lf 1117012018962530504) (lf 3277139)) (node (lf 119309428007049) (lf 1414163272303001626) (lf 1612345848116068390) (lf 3539327)) (node (lf 1466531) (lf 6912794631) (lf 139104933028021) (lf 1597603))) (node (node (node (lf 110512261243017) (lf 1597541) (lf 110512261243017) (lf 110512261243017)) (lf 35737416622125) (lf 7852433491) (lf 3211559)) (node (lf 10403094675) (lf 100617327796375) (lf 120960977617050) (lf 3318163)) (node (lf 6107127819) (lf 68723570860077) (lf 1630362445917274154) (lf 136349106503696)) (node (lf 56628003282983) (lf 1044953874296258696) (lf 136905641107641) (lf 16644333688))) (node (node (node (lf 10403045515) (lf 14362132566) (lf 10403045515) (lf 10403045515)) (lf 32439284441139) (lf 48934106587207) (lf 3309875)) (node (lf 954862087519248530) (lf 35737953542169) (lf 68725987057693) (lf 3441003)) (node (lf 10478164998020038606860) (lf 12953518240) (lf 15839592624) (lf 10201382936)) (node (lf 7046897705) (lf 761933) (lf 139104597410012) (lf 16643981358)))) (node (node (node (node (lf 1204363) (lf 119859250413626) (lf 1204363) (lf 1204363)) (lf 90068884532266470469812234) (lf 6510157841) (lf 3350935)) (node (node (lf 3154239499) (lf 835685) (lf 3154239499) (lf 3154239499)) (lf 8929043885775664726162) (lf 66526963769429) (lf 3547567)) (node (lf 118209782145171) (lf 136902151184537) (lf 1876069) (lf 3539321)) (node (lf 106113677893777) (lf 1745097) (lf 68727329415221) (lf 136349911810076))) (node (node (node (lf 10134610055) (lf 12885737536) (lf 10134610055) (lf 10134610055)) (lf 15906250925) (lf 133605361377491) (lf 3408159)) (node (node (lf 792721505079378060) (lf 16912449642) (lf 792721505079378060) (lf 792721505079378060)) (lf 1098979476296319124) (lf 1117012018828214424) (lf 3424599)) (node (lf 7969822186296669536392) (lf 12550815914) (lf 66527500754985) (lf 9664053264)) (node (lf 10773348927599370633250) (lf 598087) (lf 9298276040562678857908) (lf 14631067738))) (node (node (node (lf 900812294652559497) (lf 868419) (lf 900812294652559497) (lf 900812294652559497)) (lf 35737416572945) (lf 7852499029) (lf 3309867)) (node (lf 12013723795) (lf 101167352037526) (lf 1810525) (lf 3490145)) (node (lf 102814874558611) (lf 35738221912093) (lf 68726792478765) (lf 10939990040)) (node (lf 56628003266567) (lf 7181393995) (lf 1121530463204868280) (lf 12482723886))) (node (node (node (lf 13624369291) (lf 138552827412566) (lf 13624369291) (lf 13624369291)) (lf 32439284424723) (lf 1540279456911376406) (lf 3424567)) (node (lf 3691192343) (lf 66524816023577) (lf 121510733455517) (lf 3244397)) (node (lf 121506572230805) (lf 1597507) (lf 1666395641519816786) (lf 138548666662936)) (node (lf 15637749927) (lf 14832738507) (lf 139104597410012) (lf 12214362166)))) (node (node (node (node (lf 1597587) (lf 12483084346) (lf 1597587) (lf 1597587)) (lf 102266058326154) (lf 63228026200147) (lf 3547567)) (node (node (lf 122887) (lf 16241279077) (lf 122887) (lf 122887)) (lf 4094074931) (lf 66526963769369) (lf 3260741)) (node (lf 963870385950048390) (lf 9150449853405299277976) (lf 958565) (lf 3391869)) (node (lf 105563922071696) (lf 1876181) (lf 112434676543674628493180980) (lf 12214255651))) (node (node (node (lf 13355901063) (lf 138551351017536) (lf 13355901063) (lf 13355901063)) (lf 26941189349391) (lf 8929206034056162730178) (lf 3522847)) (node (lf 1543675923) (lf 31339772698647) (lf 51133398212635) (lf 3359067)) (node (lf 1946378259) (lf 102816283967642) (lf 16712016041) (lf 13087408144)) (node (lf 1482921) (lf 860233) (lf 66528305946681) (lf 1335397))) (node (node (node (lf 2885804043) (lf 16643981379) (lf 2885804043) (lf 2885804043)) (lf 12953460909) (lf 16443416787) (lf 3457327)) (node (lf 14161436819) (lf 31339772813337) (lf 53332555816989) (lf 3424615)) (node (lf 120409073885339) (lf 1581121) (lf 16980484301) (lf 105563317338136)) (node (lf 92370185240710) (lf 99740291233316286277107722) (lf 68727329366109) (lf 14362001454))) (node (node (node (lf 86321394720907) (lf 14630568026) (lf 86321394720907) (lf 86321394720907)) (lf 92484965266054652776169490) (lf 118211661586583) (lf 3211577)) (node (lf 5838659603) (lf 136901614297269) (lf 139103053717661) (lf 3482023)) (node (lf 990879889489084564) (lf 811075) (lf 134706483585203) (lf 100066027552796)) (node (lf 15637881001) (lf 14832738445) (lf 8658067521) (lf 12214599734)))) (node (node (node (node (lf 1543626759) (lf 138550948364346) (lf 1543626759) (lf 1543626759)) (lf 7315234859) (lf 63227757748243) (lf 3162391)) (node (node (lf 9664848006) (lf 16912449637) (lf 9664848006) (lf 9664848006)) (lf 7852204085) (lf 119311441666201) (lf 3440975)) (node (lf 119307817394327) (lf 33539064422427) (lf 2007269) (lf 3408255)) (node (lf 417827) (lf 6912811079) (lf 136905641320629) (lf 12885426211))) (node (node (node (lf 92919001325703) (lf 14631329882) (lf 92919001325703) (lf 92919001325703)) (lf 1360113478899417102) (lf 8929206034056095482002) (lf 3260709)) (node (lf 5570224147) (lf 1396146674501730326) (lf 1558295504352788506) (lf 3539291)) (node (lf 50031738724379) (lf 68723839311931) (lf 59930565173291) (lf 15369109520)) (node (lf 1876149) (lf 13490512009) (lf 13872496542763149099064) (lf 1335402))) (node (node (node (lf 5033517067) (lf 119861129461846) (lf 5033517067) (lf 5033517067)) (lf 11879653521) (lf 14564368533) (lf 3211569)) (node (lf 99516339626131) (lf 66524816023607) (lf 68725987057749) (lf 3211625)) (node (lf 981870491076804746) (lf 1441222253865304112) (lf 1135037413527748780) (lf 119856968712216)) (node (lf 7046766631) (lf 1679437) (lf 14020102025498824900668) (lf 1876014))) (node (node (node (lf 112711552868493) (lf 138553095848026) (lf 112711552868493) (lf 112711552868493)) (lf 133602945179827) (lf 118761685827734) (lf 3522875)) (node (lf 5838921751) (lf 101717107875993) (lf 1135028616763703452) (lf 3539315)) (node (lf 1812127759) (lf 1859779) (lf 1099011914909499570) (lf 117658213859356)) (node (lf 32438747504683) (lf 614415) (lf 3162371) (lf 12214681654))))) (node (node (node (node (node (lf 1204359) (lf 12482797626) (lf 1204359) (lf 1204359)) (lf 58827026554891) (lf 794697) (lf 3285391)) (node (node (lf 3154255887) (lf 16241279072) (lf 3154255887) (lf 3154255887)) (lf 133602945163411) (lf 66526963769431) (lf 3440961)) (node (lf 100615582834823) (lf 136901614280857) (lf 1859683) (lf 3375481)) (node (lf 157231907782670) (lf 1679555) (lf 66528306159701) (lf 10469818396))) (node (node (node (lf 9597689991) (lf 12885688384) (lf 9597689991) (lf 9597689991)) (lf 11879686315) (lf 120410953392339) (lf 3391773)) (node (node (lf 6493974569610265067656) (lf 16912449638) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16443154611) (lf 977398781112287384) (lf 3293523)) (node (lf 6789122479188201341064) (lf 1414163272302936090) (lf 1612345298024710182) (lf 83572547584016)) (node (lf 1859747) (lf 118210990497927) (lf 9298276040563618513076) (lf 14362001443))) (node (node (node (lf 900803498022609030) (lf 1876163) (lf 900803498022609030) (lf 900803498022609030)) (lf 26941189365777) (lf 6241853525) (lf 3309863)) (node (lf 12013707411) (lf 101167352135846) (lf 120960977551514) (lf 3375457)) (node (lf 6107389979) (lf 68723570860061) (lf 1630361895557480490) (lf 138548129792016)) (node (lf 56628540153895) (lf 1663051) (lf 136905574121688) (lf 16912449571))) (node (node (node (lf 11476787339) (lf 14362165334) (lf 11476787339) (lf 11476787339)) (lf 63225610018867) (lf 48934106587159) (lf 3326259)) (node (lf 1237015) (lf 66524816023605) (lf 105180088500219139439820828) (lf 3457387)) (node (lf 10478164998020038557708) (lf 12953452704) (lf 1990771) (lf 10201415704)) (node (lf 11879653543) (lf 893005) (lf 16980541676) (lf 16912449582)))) (node (node (node (node (lf 1335435) (lf 12483035194) (lf 1335435) (lf 1335435)) (lf 102815948431499) (lf 1728595) (lf 3449251)) (node (node (lf 122891) (lf 1876070) (lf 122891) (lf 122891)) (lf 8929061900174174208146) (lf 53332287332377) (lf 3178821)) (node (lf 118209782145159) (lf 136901614182553) (lf 827491) (lf 3187075)) (node (lf 106113677861009) (lf 1876169) (lf 68727597867061) (lf 138548935098396))) (node (node (node (lf 11208351879) (lf 12885770304) (lf 11208351879) (lf 11208351879)) (lf 15906218125) (lf 120410953375891) (lf 3440927)) (node (node (lf 792721505079378056) (lf 136355683172466) (lf 792721505079378056) (lf 792721505079378056)) (lf 1499191) (lf 1794139) (lf 3473751)) (node (lf 7969822190145161576584) (lf 12550815898) (lf 13282128667113555558440) (lf 100065222246416)) (node (lf 1384611) (lf 5973286983) (lf 2039929) (lf 786467))) (node (node (node (lf 1138699) (lf 1597546) (lf 1138699) (lf 1138699)) (lf 11215841098488869093392) (lf 7852433429) (lf 3359023)) (node (lf 14161207443) (lf 100617260679318) (lf 53332555817045) (lf 3514795)) (node (lf 120407060603027) (lf 68723839311917) (lf 59930564993069) (lf 10200924184)) (node (lf 56628540137479) (lf 6107521035) (lf 136904768684216) (lf 12885426222))) (node (node (node (lf 13624500363) (lf 14630518874) (lf 13624500363) (lf 13624500363)) (lf 63225878470707) (lf 1540278906820018198) (lf 3473719)) (node (lf 5838675991) (lf 94300641405253634983526424) (lf 139103053766861) (lf 3309933)) (node (lf 121506572230797) (lf 581699) (lf 1666395641519816754) (lf 10469269532)) (node (lf 12416589993) (lf 15906480331) (lf 3129472) (lf 13087719478)))) (node (node (node (node (lf 873787397950750854) (lf 12483117114) (lf 873787397950750854) (lf 873787397950750854)) (lf 1417261) (lf 63227623530515) (lf 3383707)) (node (node (lf 3154239495) (lf 16242221170) (lf 3154239495) (lf 3154239495)) (lf 7852171315) (lf 136903762043093) (lf 3293509)) (node (lf 1253401) (lf 1531963) (lf 1876195) (lf 3416479)) (node (lf 1335331) (lf 1026937276964864194) (lf 112434676557187076642734132) (lf 12215148598))) (node (node (node (lf 13356032135) (lf 14362001475) (lf 13356032135) (lf 13356032135)) (lf 26941189316623) (lf 8043744303020015894674) (lf 3178789)) (node (lf 1812111379) (lf 30239992635415) (lf 1558296054712647754) (lf 3391835)) (node (lf 1946378251) (lf 35738222026805) (lf 15638012073) (lf 117657408552976)) (node (lf 1876137) (lf 7047159881) (lf 13872528070710125199448) (lf 835619))) (node (node (node (lf 5033287691) (lf 16644595832) (lf 5033287691) (lf 5033287691)) (lf 11879686289) (lf 14295916693) (lf 3506479)) (node (lf 46732801187861) (lf 66524279136309) (lf 68725718605909) (lf 3457383)) (node (lf 120409073868947) (lf 35738222010417) (lf 16980484269) (lf 10201096216)) (node (lf 1384489) (lf 120410282221707) (lf 68727329366077) (lf 14630469678))) (node (node (node (lf 95118293049483) (lf 14630600794) (lf 95118293049483) (lf 95118293049483)) (lf 92487031301390908245950482) (lf 118761685926086) (lf 3359035)) (node (lf 47832446984211) (lf 106115288719529) (lf 139103053652125) (lf 3391859)) (node (lf 990879889489084556) (lf 1630403) (lf 134156727894226) (lf 102265050841116)) (node (lf 15637749897) (lf 15906480269) (lf 8658034785) (lf 12214640694)))) (node (node (node (node (lf 2617368583) (lf 12885450816) (lf 2617368583) (lf 2617368583)) (lf 4094042157) (lf 63228026183699) (lf 3211543)) (node (node (lf 1187857) (lf 16913309820) (lf 1187857) (lf 1187857)) (lf 4094074901) (lf 136903762043033) (lf 3457359)) (node (lf 119307817394325) (lf 32439015923739) (lf 57731273482279) (lf 3441023)) (node (lf 811043) (lf 56630687899719) (lf 139104664576213) (lf 12886237248))) (node (node (node (lf 92919001391241) (lf 786499) (lf 92919001391241) (lf 92919001391241)) (lf 1360113478899384334) (lf 1744981) (lf 3309861)) (node (lf 3422773267) (lf 1396146124410372118) (lf 121510733439131) (lf 3178845)) (node (lf 3959644179) (lf 33539064504349) (lf 58830516477995) (lf 9664512016)) (node (lf 1026919682631073954) (lf 15638143177) (lf 13872528070709319761976) (lf 16241279011))) (node (node (node (lf 10403029131) (lf 14362083414) (lf 10403029131) (lf 10403029131)) (lf 12953460881) (lf 16443482325) (lf 3244337)) (node (lf 99516339658901) (lf 31339772715033) (lf 53332555767837) (lf 3309929)) (node (lf 981886983751221386) (lf 1441222253865271344) (lf 1941737) (lf 10201333784)) (node (lf 3825606697) (lf 630859) (lf 14020102025498824769596) (lf 835630))) (node (node (node (lf 112711552966797) (lf 827488) (lf 112711552966797) (lf 112711552966797)) (lf 102816485367955) (lf 118211594469526) (lf 3277117)) (node (lf 47832446984199) (lf 136901614297257) (lf 1135028616763637916) (lf 3277173)) (node (lf 157231907782670) (lf 696397) (lf 1099011914909499570) (lf 119857237147676)) (node (lf 58827026571307) (lf 581647) (lf 3187075) (lf 133053121708086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8f245ac42d08ed 0x1c6c31548b7810e 0x60445cc6830c57 0x1b5438586529177) (w 0x22fe24a8764917b 0x602460c71b0d05 0x21ec40d88c3828e 0x1a2e30a868a918b)) (q (w 0x22fc44148c786be 0x184c34448bf914a 0xcba464c63306be 0x1c2c38448cb8266) (w 0x233e0a3880e919b 0x193a468c49d072d 0x18ac38348d38e36 0x1c2438586ca91ab))) (q (q (w 0x236631586c691af 0x1c642f748db830a 0x1c242dd46178c2e 0x1c6c38c47098c1e) (w 0x237e2f786c711bb 0x18fa33bc71b0ced 0x23860d686970d8a 0x184436b48e38706)) (q (w 0x1c1a473c52711cb 0x23a62f788dd91ba 0xb22327c8c10c9d 0x185431a48eb85a2) (w 0x23b60e5823a8c6b 0x8f409981fb0661 0x23c6142832c91df 0x184c479c7230bdd)))) (q (q (q (w 0x1bd431848f58c66 0x39c16448f78caa 0x23ee0e082ce91f3 0x42423e48fd8a4e) (w 0x24060a3818291ff 0x5a481c2050479 0x1982482c1a50512 0x9dc31b86618e1e)) (q (w 0xb7415c4907835a 0x242e19e83589213 0x1772486c2a90b59 0x243e2f8858f0682) (w 0x612488c8f70305 0xa8c145491381da 0x245e11485e6922b 0xd6c19186770d05))) (q (q (w 0x209a48cc5f3067a 0x1c14349491b8316 0x139e27383830d82 0x6fa48ec49f0b9d) (w 0x14cc2e3491f8606 0x20e43d480169243 0x249617e81269247 0x1a24366c6cf0d99)) (q (w 0x1a7e37a869e924f 0x96c1b449298e42 0x1d542fd875e9257 0x1a8636786a0925b) (w 0x1a12307c60f0cd9 0x5a336c7150e2e 0x1ad2342c14f02a6 0x24be36386b58e36))))) (q (q (q (q (w 0x19e2498c6130cf5 0x24ce31686798e2e 0x203a498c9310d75 0x222a49ac8050bf6) (w 0x17ec41249378bea 0x1a14406493990de 0x5a342c8090f36 0x5443d6c83d0f5a)) (q (w 0x1a163428155029a 0x216e3e4885b002d 0x1e7e410879f002d 0x1ec63d88841002d) (w 0x1e6e404879b002d 0xd9a38fc71f0bdd 0x247a49dc5eb045a 0x1264468491f8612))) (q (q (w 0x234630886548933 0x146c49ec51d0bcd 0x4400a815a927f 0xde41bd84c09283) (w 0x19a638d86689287 0x184c33849458d06 0x251e31982bd0ce3 0x252628d851d0bc9)) (q (w 0x18bc356c70b0d59 0x1aaa4a6c46d1297 0x183c31746ab8e36 0x18cc33882be8e37) (w 0x1fbc3cb80168ce3 0x253e37a87208f2f 0x8fc4a8c5ef0caa 0x196630a865892a7)))) (q (q (q (w 0x208c3f882dd10d5 0x255e277839692ab 0x1fd43f884871001 0x256e38b871492b3) (w 0x172a309c6130c65 0x7b40df495d893e 0x209c16e888892bf 0x1c4431c49618fea)) (q (w 0xb2233ac1ad0cea 0x181c33149638602 0x6fa303c63d04f2 0xe0a3d4c8630f52) (w 0x69419649658d1e 0x24fc48f49678346 0x1f240df491f92ce 0xc2448f87c9913e))) (q (q (w 0x183432049678606 0xa6c470460d835a 0x16642e5429b8706 0xd8c113832c8c83) (w 0x14742ce895e91c3 0x257e0d085cb0b9e 0x25a628b851d0af1 0x11e2493c92706b9)) (q (w 0x694167496b885e 0xdec23f496d8342 0x16642bc496f86ee 0x25ce38b86b692e3) (w 0x25d62fa85f11065 0x18c24bbc5990b8d 0x17c444449798d3e 0x17dc419497b8be6)))))) (q (q (q (q (q (w 0x17e4444497d904e 0x20024bec97d0bf6 0xd9a4bfc7f50bee 0x18c40c2498184aa) (w 0x612308c6550c22 0x1c2c34e4655929a 0x228c20c88748d3b 0xcf419d878e9307)) (q (w 0xd744608718930b 0xcec40c47198bde 0xd443f348c18f16 0x23240c249878ee6) (w 0x226433a82ee9193 0x1e4c3e9801685df 0x25bc4b680168ceb 0x25b628488848f27))) (q (q (w 0x21ba072c2a501c9 0x22924c4c7810276 0x15da4c5c8830bee 0x8fa4c6c5170a3a) (w 0x6840ea498f8c22 0x205409c878683ab 0x1c8e36787229323 0x23d40c246338c66)) (q (w 0x265613d832c9327 0x265e28c851d0b91 0x26663ea84870fc9 0x1e0444584db10dd) (w 0xd1c10283269337 0x6cc0dc8312933b 0x2686125835e933f 0x9824d1c70b0df1)))) (q (q (q (w 0x19b41ad426183de 0x72c43a466d8bbe 0x98c19649a58fe6 0x26a628d855c934f) (w 0xd6a4d5c2a3065d 0x1c3c2fe49ad8d06 0x6b40018637135f 0x26ce0ff82071363)) (q (w 0x1bda4dac5870b75 0x81412049b78e2e 0x1bdc38b86d29373 0x8f4327835c8da7) (w 0x26ee125833d0c9f 0x17f62ff85fd0005 0x15c22ffc5830bb9 0x1c5c32849bd8b0a))) (q (q (w 0xb6c16e876a937f 0x206c10287e49383 0x1f2c16e87ce9387 0x185630a867c938b) (w 0x149a33ec5850bbd 0x19dc38949c78396 0x272e16e835e9393 0x17a24e6c5830bc9)) (q (w 0xb7442b49cf8b06 0x13ac4ab49d19042 0x16a24e9c4c112af 0x251415d49d588b6) (w 0x275e15385e8928b 0x273237bc9bf0ded 0x273a4e6c56d0a92 0x55c26249d9899a))))) (q (q (q (q (w 0x277637a86e693b7 0x15124efc26f0649 0x1c5c37149e1840a 0xd8a4f2c66b13c7) (w 0x14242a349e785ee 0x27ae2a485ea93d3 0x150437c870b0dc9 0x185419146f98ada)) (q (w 0x1b8e4df86e293db 0x17aa4dfc1cb0571 0xdec26549ef88be 0x1c3c35149f186f2) (w 0x20ca4f9c68f0d47 0x10b426549f585c6 0x1c2e38586d493ef 0x27e6019803708fd))) (q (q (w 0xe5a4fdc459072d 0xb3a4fec45b0782 0x6cc18a49ff84c6 0x173c15485aa9403) (w 0x14244174a038b8e 0x27342a04a05905a 0x14a42c185c6939b 0x28264ee8544940f)) (q (w 0x752505c8d10479 0xb3c506c2c903d2 0x1d643a68016941f 0xc4d7868e8e9b) (w 0x9b44d8468f8706 0x6bc00b49af84ca 0xd940f78312835f 0x14745014a1186ce)))) (q (q (q (w 0x141c2bc4a138b8e 0x285e14282ce942b 0x142a50cc5290b91 0x10c1cb450b8a2e) (w 0x17ec41a4043836e 0x249c2824a1b8be6 0x13f41c884fe924f 0x13fe142832e89fb)) (q (w 0x15da47fc49911fd 0x10ac2628a1d88be 0x171c0fa85ca943f 0x11fc1dc84789443) (w 0x1f2c043872e9447 0x181e30381ac944b 0x289e26583ed0989 0x1602514c0ef0301))) (q (q (w 0x1c5c3164a2b850a 0x28be4998182945b 0x23762f788dd0b75 0x237c2824a318b0a) (w 0x28d64b9871c9467 0x134c51bc5ef096e 0xf3c3474a398be6 0x24cc19343cf8792)) (q (w 0x130403683da9477 0x1c6c0c24a3d898a 0xd441ad4a3f8576 0x15d42d44a418bea) (w 0xfcc2ae4a43854e 0x151c18f85728abb 0xac1de804a948b 0x29260c58364948f))))))) (q (q (q (q (q (q (w 0x230c35bca2d0d6d 0x1a3a516c1470976 0x12ea525c41b0822 0x1ae2526c3cd0276) (w 0xcb2373c6e70dea 0x4e40c046f5854e 0x2b4013804a949f 0x134c25d40278162)) (q (w 0x24be49785048097 0x18cc0c14a518972 0x294e04c86338bde 0x60252ac2850af1) (w 0x1c6c15d4a5791ea 0x296e044899294b3 0x2976235894b0309 0xe0a4a6c94d0301))) (q (q (w 0x141252fc699080e 0x13345194a61892a 0x29960f381d494c7 0x1c5c38ec71d0bdd) (w 0x1c8c35847158e2a 0x299e23687238bde 0x23d44614a698742 0x29b62728a3294d7)) (q (w 0xe0a537c7150bb5 0x3f453346998d32 0x17bc4a786d694e3 0x253e085874e8daf) (w 0x1c92358c6cf0d61 0x17bc1948a738c2a 0x236646c818094eb 0x1c94339c68d0ce5)))) (q (q (q (w 0x11e2346c5ef0576 0x172a01ac477006a 0xb441b44a778602 0x29ee12d836294f3) (w 0x29f601a83a908ed 0xcc0ea4a7f8902 0x2a0e16382c91503 0x17ba542c14714e9)) (q (w 0x6d454047218e42 0x1d3a540c2c70592 0x3f40c04a878602 0x23a647485be9513) (w 0x15e2545c2f7058d 0x1f2a546c59d04fa 0x1a4c1c14a87950e 0x24be49784b68d27))) (q (q (w 0x1792547c0fd0575 0x17141644a918b32 0x2a560a383289527 0x177a54bc39908f5) (w 0x51c25d4a998b06 0x11fc08584ac9537 0x1a5c1c14a9d88ee 0x160415385ac8d2f)) (q (w 0x7742984a9f8aee 0x1d3a550c5210a4e 0x120424a8479020a 0x2a962cc85e69547) (w 0x134c553c5f31465 0x27ce4f983829553 0x132a35dc6cf0d75 0x29cc2f74aab82b2))))) (q (q (q (q (w 0x2ab62408a3294e7 0xc92557c4eb0bc9 0xbb44a74ab194e6 0x1b524a7c7cf138a) (w 0x28d425c469d8d3a 0x7d41b146d58bde 0x27264e485de938b 0x60a494c9290bdd)) (q (w 0x39c47d4a358112 0x2ace17d85ca91f7 0x142a072c0c701c9 0x694147450b834e) (w 0x10de1bd8436851f 0x16aa2d4c51d0b51 0x69414645ab8a3a 0x10ee1bd843a851b))) (q (q (w 0x84a108c1a30421 0xdec21a42138346 0x10e61bd8438886b 0xea221ec37b0879) (w 0x14742d343a986ee 0xa2e0d2828a8b4f 0x16b2486c51d1219 0x68c10a45ad8a3a)) (q (w 0xf6e1bc83da842b 0x14e21ecc37907b1 0x69448a45398a32 0x27f628e89fc922b) (w 0x290a4eac51d13a9 0x14442974a438a3a 0x165628a85948a5f 0x8321eac37107a9)))) (q (q (q (w 0x1444298420d8336 0x165e28a85968a63 0x9e22c9c5150b25 0x67413b4279833a) (w 0x9d60ce827484ef 0x154a0e8c19903a1 0x144c2a845538a26 0x10961b984248aa3)) (q (w 0x108a210c3730841 0x66c105442386e6 0x74e0cc81d28417 0xbba483c19d120d) (w 0x66c4d942ef8f86 0xf3e1b883ce9367 0x292a493c5fb124d 0x18240014a4b86e6))) (q (q (w 0x182e30580028c13 0xa300c6010005 0x181400146038c06 0x181631b81ac8007) (w 0x6b231bc6390359 0x18f40d646398c76 0x6b631f81ac8c77 0xe0a31ec6910705)) (q (w 0x1c942f743838d2a 0x189e38b86268bdf 0x18a2310c6cf0c41 0x1c3c30e46298d9e) (w 0x18fe38786428c3b 0x1802321c70f0c95 0x1c4431b46018e22 0x18f6388863c8c6f)))))) (q (q (q (q (q (w 0x18e2301c7050c05 0x1c1434946398e0a 0xe37980028c97 0xe0a31dc6f30c75) (w 0x1b1435343838de6 0x182636286088d23 0x1892349c6c50d2d 0x1a0432446258d02)) (q (w 0x199e34086668c93 0x5a305c6810c15 0x6c400b41a18342 0x69e0d380168363) (w 0x5a0cbc197002d 0x69400b41a38346 0x1a063d18016834b 0x5a34ac7b5002d))) (q (q (w 0x1f0400b46978f72 0x1b163b880168d4f 0x5a367c7c5002d 0x1cac00b46f38f7a) (w 0x2600481be802f 0x6fa007c00f037d 0x1e940df40138026 0x1c161be850a837f)) (q (w 0x69a387c4551485 0x1e840cb41a786fa 0x1a061b68680832f 0x6fa34ac8450d29) (w 0x212c34b41bf908e 0x1a9e42986a68d2f 0x1b3a362c77b0d89 0x213c37946cf90ae)))) (q (q (q (w 0x5e39a80168de7 0x100a388c5f51215 0x1a7c25e846f02fa 0x1c7c39089730d5a) (w 0xb0c48a47178e3a 0x3c00481a48e4b 0x1cd61e684bc8e57 0xcec1ad4771828e)) (q (w 0x1e864b9871c8ef7 0x15e23d1c3cd146d 0x238a3d2c43701aa 0xd8a3dac52b0a5a) (w 0x1c542ef47b98b86 0x1f0603582128f7b 0x1f1600380cf141d 0xcba423c06b02b9))) (q (q (w 0x185c341490b81a6 0x290e3048664946f 0xcec55ac1390649 0x2ae61d08468956f) (w 0x160250ec4531439 0x60a55dc57908aa 0x12f255ec40312f2 0x3d43054abf8d6e)) (q (w 0x1832560c18501f6 0x1e845264ac3869e 0x2b1e0678436958b 0xd7a564c1e30c19) (w 0x28bc1934acb946e 0x2b3630586a8945f 0x3c00980090ce9 0xcb42ad87c0959f))))) (q (q (q (q (w 0x28522adc5eb065e 0xb441b14a1584c6 0x2b4e1f785ea95a3 0xb1a56ac3fb0a81) (w 0x103c2624ad783ce 0xd9a56cc46b0266 0x107c1e74adb8486 0x2b7e168836495bb)) (q (w 0x2b3a570ca371481 0x2b8e3ee83050616 0x176a572ca3706b5 0x256c25b856d0a76) (w 0x2ba634f840295cf 0x17a2575c2630ae1 0x1a4c36f4aed88aa 0x2bc630586e095df))) (q (q (w 0x2bce31b86dd0a5d 0x11a42a089dd0d5d 0x10641e683a10a12 0xd406586748d5f) (w 0x1b433a4af588f2 0xd426084c50196 0x2be62138af788f2 0x1302543ca89150d)) (q (w 0x11e257dc40f078e 0x160c2e54afd881e 0x136c25c4aff85a2 0x3543e24b018276) (w 0x4cc131832e8f8b 0x2c1617c8a489607 0x5ec0bb80c501c5 0x2c26018847e960f)))) (q (q (q (w 0x1554585c4cd0bd5 0x2c3e26685e8961b 0x2c462a0821d0aa5 0x2b3a589c5550bd5) (w 0x27cc2114acf8fba 0x2c5e04a868e962b 0x15242a085090fbd 0x14ba58cc7e1079a)) (q (w 0x2c6e46e85b703ca 0x2c7627a84f7072d 0x1bc258fc40f0f45 0x28cc3ec4b218c1a) (w 0x2b3a592c4811647 0x103c23b4b2784ae 0x33c21d4b298732 0x1542595c47d08ee))) (q (q (w 0x2cb62ed85df044a 0x182a2a8c6ed0aa1 0x5142018b2f812a 0x1e443e884770732) (w 0x1aec1e684bb0d42 0x1e8c20f840f11e6 0x12343f084050d32 0x1f6c24089990922)) (q (w 0x2cc651987e50fa2 0x17aa599c25f06cd 0x1c744f187e71632 0x2c6659884d3099a) (w 0xe0c0a086a50845 0x1c744b984050976 0x1f443ed83cd0f46 0x1244243848d0fc2)))))))) (q (q (q (q (q (q (q (w 0x1f3a598c7e51632 0x2cd6121825f06be 0x100a598cb311465 0x2cde1d1846d003a) (w 0x165259cc5031661 0x15da59dc5bf053a 0x16da59ec59f0852 0x273c46e4b3b9676)) (q (w 0x4ba5a0c7e7167f 0x1d3c24e81890082 0xb443e7894f05da 0x63412f836a929f) (w 0x2d04168894f06d7 0x2cf41cb84090e5a 0x1f743e985550a16 0x13543b984cd0fc6))) (q (q (w 0x1f942f584d30fce 0x2cc426987e7099a 0x1f824a7cb391632 0x1542f585490a8a) (w 0x2cdc20184071496 0x278c35084690962 0x1c7c38e88f30d5a 0x253c3ea87df0742)) (q (w 0x134426687910fb6 0x2ce459884d30fce 0x2c66085847c929f 0x100a598c5a10af1) (w 0x1a6430583d1011e 0x1f8407d8407080a 0x1a843c887d10fb6 0x11b405e844311e6)))) (q (q (q (w 0xe8438f86ad08d2 0x6b259cc9990faa 0xd7c148834d05d6 0x9743e78acf06ba) (w 0x1e443ed824304be 0x11b405e8424869b 0x2ce43ef4b4188d2 0x2d0e1f783da9673)) (q (w 0x2c6a5a2c4070d25 0x18f436e871f119a 0x2d264f98b40968f 0x1cb41a6c2570699) (w 0x2d3615982749697 0x1b0632586c109d1 0x10825a7c40f0aed 0x2d462b7856d0186))) (q (q (w 0xd3c2ee822306b9 0x1f3a5a9c2e7035a 0x10243968b5306d6 0x13943b987910fb6) (w 0x14b4295869305a2 0x1f6c51885850b6e 0x23342f7868b0fa2 0x138438e895b0e3e)) (q (w 0xfc40544b5389ba 0xac3a781890932 0x39c305847f01d2 0x60c0c08085011e) (w 0x1f743e984070d32 0x13843c887d10fb6 0x64272877309ba 0x19d457a84090e5a))))) (q (q (q (q (w 0x1314099806d029e 0x1dcc266842d0982 0x2d4c5a34b5589ca 0x13843e887db080e) (w 0x2d543f1858509ba 0x2ce44a787d70fca 0x60a5a3c5ef0c6a 0xf1c263813307fa)) (q (w 0x1f843ef85090a82 0x18d426685eb0a92 0x1f9c38e89e30bde 0x2d4e4a787d7168e) (w 0x28f42aa834d0ac9 0x1a4c3808b3b0a52 0x1f443ed87d30d82 0xd363f387d7099a))) (q (q (w 0x12b401581890151 0x39c1c583f108fe 0x60c0c08a3d010a 0x137c3b9814f0cea) (w 0x1024396834d087e 0x1f943e98407080a 0x13040368af50266 0x1f8c21684cd098a)) (q (w 0x23345a38b530fae 0x17bc38f868b0c6a 0x6021a6c94f1672 0xf842a04af581ce) (w 0x140c1a643e187d6 0x2bde2168af6869b 0x2cb259cc34d1465 0x2d42596c6930dde)))) (q (q (q (w 0x1f84284854b13e6 0x1c744d1895b0bb6 0x1f8c2c287df0e3e 0x121c24887d10fb6) (w 0x287454f49f3891a 0x27cc2168af70a16 0xd343ee87d30ba2 0x253c3eb89990902)) (q (w 0x2b321a6c7e51672 0x15b42b78b510186 0x149c02785b1039e 0xe6433a87cb0a42) (w 0x11e423b80350216 0x12043c887d11546 0x12543a7848d090e 0xf2c2a7854093e7))) (q (q (w 0x182c2fe86990c0a 0x19d413881c7009e 0x11f408581090f96 0x14842918399074a) (w 0x15b42b985b10b12 0x1f6c4f9840f085e 0x124424087910fa2 0x12543a787d7091a)) (q (w 0x268c4f187df0a12 0x1f8438f871d0e16 0x1f9459c89990fc6 0x18245a5454f929e) (w 0x22404a868b0aca 0x264c2f785e3026a 0x13c285857714ae 0x39c1dd86750ee6)))))) (q (q (q (q (q (w 0x11dc01a895709e6 0x10b457b8aa308f2 0x1f4c1a687e70a9e 0x12043c887d10fba) (w 0x2ce44a787d71332 0x394096434d8fca 0x19d61ff846c8a9f 0x1dce2d6890d1501)) (q (w 0x14124a7c155065d 0x23c347499989ca 0x2a0613182ba93e7 0x2a8e26380d30871) (w 0x11a259cc33d0e31 0x16d42ef4b47881e 0x242e06a890a9697 0x39c57e4b538872))) (q (q (w 0x98c207857096af 0x2d6e1e384c696b3 0x131a1a6c34d0fb1 0x10e400680d307b6) (w 0xa141634b5d947a 0x13c4276839696bf 0x2d8e1d3847c96c3 0x15025b2c2fb06c5)) (q (w 0x12243a745d58baa 0x103c1e389cc96cf 0xa3a4e6c4c5098e 0x2da616782cd0546) (w 0x28cc16884810b95 0x2cd42b24b6b86b6 0x171c2e785e305a2 0x1024240872d0a66)))) (q (q (q (w 0x1a2c1a684cd1466 0x3d42374b358bde 0x10144f94b6d883a 0x11a42018413080e) (w 0x27ce1d08b3716da 0x2dbe24d8497072d 0x128625184a1072d 0x2c5a5b8c30d06d1)) (q (w 0x27cc2018483011e 0x101420383a116da 0xe342998a0293e7 0x2a8e55184c0962f) (w 0xd725b9c33d06b5 0x115451e4b75867a 0x1f4c50185c70722 0x23c2fe4b778fba))) (q (q (w 0x2de64c98a57017e 0x15cc1ee858b12ca 0x103c1cb80e70ada 0x1f5423b8af908fa) (w 0xe641d083a5073a 0x2c5c5bb85290a42 0x1f443ed87dd0fa6 0x14243f3834d0f22)) (q (w 0x1f7c38f89a30e16 0x2d4257cc7e10fc6 0x2a841d083fb0baa 0x259436f86a30bab) (w 0x101c20284dd0d26 0x268c38585091466 0x120438e89e30e3e 0x1f6c3f387df15f2))))) (q (q (q (q (w 0x1f8c1a685af0fa2 0x2be63f087d90fae 0x27ce35886a113e5 0x13240998a29150d) (w 0x15b420789f3078e 0x14a42e785c70b06 0x1f443ed83a10a42 0x1482264c6130f22)) (q (w 0x103c1cc856d140e 0x295c073847908fa 0x13243ea89cd0266 0x268c38588f3069a) (w 0x142438e89e30e3e 0x1f843ec87e30fbe 0x1722264c7d715f2 0x191a503c5a505ea))) (q (q (w 0x77401181d10c12 0x2db4538846d07a2 0xe844f985210a4e 0x14243c887d10fb6) (w 0x110c34c41d18d62 0x23c2b684070c16 0x160c51980eb01d2 0x1f6c2f28a570306)) (q (w 0x23cc30987910fa2 0x4cc2aa871f1346 0x127c4e683dd0e9e 0x278c0e887d516de) (w 0x1c7c38e870b1346 0x12043ef850911e6 0xd343ee8af90992 0x1f4c3ec87d70fc6)))) (q (q (q (w 0x1b7c55041dd8fc2 0xf2c24284830d26 0x1f6c1d089f303a2 0x74628487910fa2) (w 0xe9423e80e716f1 0x101c29089650732 0xe5c2c5852907ba 0x114c2b685731406)) (q (w 0x1f5458b8a7d081e 0x1c7c38589a303a2 0x1f4c3ef850911e6 0x1e443e887db0fba) (w 0x1f843f1834d0b5e 0x7462668aad0fce 0x7740e88b3512ad 0x1f643eb87dd0fa6))) (q (q (w 0x7762d285e883a3 0xcb419880d10519 0x1c7c4d1856c8993 0x172a2f2c5090b17) (w 0x9ec197464785ea 0x29c617f85ce93e7 0xe7402c854b0d1d 0x14842a38541074a)) (q (w 0x278c02587df0a12 0x105420f86bb0e16 0x1e8c479871f0e3a 0x1f8c3c887d10fb6) (w 0x74426987e1079a 0xe3453e4a878a52 0x103c20c87d51406 0xd343ee87d30f46))))))) (q (q (q (q (q (q (w 0x74426987e10fc6 0x280e3ec87e7150e 0x2a1e2a085491615 0x182432681470415) (w 0x1e8c25d841f00b2 0x15041d2821d150e 0x1f7c28485210a8e 0x1c7435d870b13c6)) (q (w 0x1e443e888f30e3e 0x7443f083cd0fc6 0x2a1a57cc5291406 0x1c744f187df0a12) (w 0x7443f083cd0fc6 0xcd43e64a039406 0x160c2b78263063e 0x151c09981fb0b8e))) (q (q (w 0x1aec4d189e30976 0x1424479871f0e3a 0xd3457c8a030fbe 0x7443f083cd0fc6) (w 0xcd620a8adc863f 0x1f6418f84811551 0x106455c4a0383a2 0x2be655487d895bb)) (q (w 0x2c9418f4b0b8902 0x142450187e7150e 0x1c744f187e1079a 0x7463f181d10fbe) (w 0x1c7a18fc72315b9 0x2a4c2bc47239346 0x191e2ce86469407 0x1592543c4330b01)))) (q (q (q (w 0x89c2b24a9384ae 0x12ec14288ca95bb 0x1b1c19e86b50f9a 0x1f3c24485050cda) (w 0xb4418082fb0e9e 0x7442e385cf0b06 0x1302336c4d3069a 0x2a423e6c3f307de)) (q (w 0x1f345b74b3589de 0xeec53e47cd885a 0x2de623b87d316ef 0x23cc3098b551465) (w 0x2c2c3eb84810fb2 0x13745a44b5583a2 0xe8420384051646 0x1f5447986b10fbe))) (q (q (w 0x1f6c3f38b0b16aa 0x1f640e885670fa2 0x1f3459a4b0b8902 0x2c3c59247cd96de) (w 0xd340e88b0b0b32 0x3042038b149617 0x1e8a591c04b0882 0x1f842858b25969e)) (q (w 0xb0c34687ca966b 0x2d561fd8520969f 0x74459ac7d31669 0x2dee3f387d909a6) (w 0x1f841e68b230f45 0x166c299839707ba 0x1f6c3ee87d316f6 0xd340e885670fa2))))) (q (q (q (q (w 0x23cc35d87d909a6 0x2c9a57cc7e715f2 0x10242b2872d03de 0x160c2ce85db0a92) (w 0x2be4591c5c70b9e 0xd340e886170e26 0x1f643f384d31616 0x14c00f868e95f3)) (q (w 0x104420d8407080a 0xf343d1804b0806 0x23cc35d86a109a6 0x14943f084118742) (w 0x1c7c3ef870b0742 0x1e443e887db0a52 0x98c15c4b278fb2 0x1f7c28584110b02))) (q (q (w 0x173c33682d10f96 0x1f841e687a3081e 0x1f6c3e9871f0c1e 0xd340e887910fa2) (w 0x2c9c3ec84d31616 0x2de2208c7e715f2 0x98c5a7466d885a 0x173c168850b0b02)) (q (w 0x10b423c80e70cda 0x1f5c585834d0fa6 0xd6a336c1d10822 0x71c3068af98696) (w 0xc3418087cf0f96 0xf7410b86990e9e 0x2b3c24284830912 0x10ac1518469072e)))) (q (q (q (w 0x15dc2bc82d1081e 0x1f6c3ee87d30b96 0x1f641a687910fa2 0x10443eb87e71616) (w 0x2d9a3a7c3a103a2 0x1f3c4c385050312 0x158c03e8363015a 0x100c20480850e5a)) (q (w 0x177c1cb8acf0a76 0x166c2ce85c30bb6 0x1484292874f0b06 0x14cc3ef850b0742) (w 0x1f4c29487e10a6a 0x1f640e8834d0fba 0x1c4c36386830fce 0x23cc35886a10c2e))) (q (q (w 0x19b43ea871f0e16 0x74430b87131646 0x1f9c58587d9069a 0x101c2818b4880fb) (w 0x1f443ed87df0742 0x137447986b10ace 0x1f543ec87e709c2 0x1f5c03e84cd15ee)) (q (w 0x1f658581d10822 0x2cd2208c5570bcd 0xd3403e81d10b32 0xe5c2aa8a908a77) (w 0x1f5a336c42b12ae 0x142c2bb866d0a76 0x171c3ee87d30a66 0x744585807d0b32)))))) (q (q (q (q (q (w 0x1f42cc8b0f069a 0x15da03ec34d03a2 0xa1454141d18f4a 0x142e0028110869b) (w 0x197229dc1330305 0x165a32ec24f0c6e 0x1cb62b68573052e 0x1d3e0c181371581)) (q (w 0x2cb23c8cb61098d 0x17b23d2c5db07ce 0x235c28245ed8e1e 0x1f6e1c684fa8f97) (w 0x1f7e29681c70a45 0x241a3f0c0fd0309 0xe6429048d78526 0x2bde17d8364930f))) (q (q (w 0x2c2e34987010b25 0x259a587c3ed13f5 0x2c8e1b2836704a6 0x2c2a593c40f1471) (w 0x15da596c2a10892 0x2cb42ed459b8b36 0xe442524b2d8bc2 0x3f44614b358716)) (q (w 0x2d3e1df84a49693 0x9d25b3c6b7030d 0x8242a34b798cc6 0x2df60738a5696f7) (w 0x11aa5bfc4510875 0x10642344b818832 0x2e16482832e9707 0x2976077841914b9)))) (q (q (q (w 0x1a62498c931064d 0xa5c5c3c2750cce 0x2e2e2d285ca9713 0x179a5c6cae306c5) (w 0x1ee62af85630f72 0x2b8c56785a50b91 0x2e32571c25504b6 0x2b8c2b28ae30aae)) (q (w 0x1f3c3f287e70f72 0x1f642fd85f70be6 0x1f3e0768a3e8f73 0x179a3ecc5e30b8d) (w 0x1ee403e47e78b42 0x1ee606a843880fb 0xd8a571c30b0b9d 0x116c2d54b8d8486))) (q (q (w 0x12e25c8c5c9171f 0x33c0d04b93827a 0x112c14d4b958066 0x58c0ef822107d2) (w 0x10243fa429b82ca 0x2e5e204872e8897 0x241a5ccc2ed1001 0x50c3054b9b817e)) (q (w 0xb9c57c4b9d827e 0xd6c14e85de95f3 0x9243024b9f8696 0x5143044ba1848a) (w 0xf9c2a94ba38282 0xcdc172835a974b 0x91412481ac974f 0x4c00787969753))))) (q (q (q (q (w 0x5541984bab8ff2 0x2eae0048baa975b 0x2ebe22d84510aed 0x19525d8c451086d) (w 0x112c397465581de 0x2b1e2288ac68897 0x12aa5d9c2810659 0x2eaa254c4a9071a)) (q (w 0xc0c1b244ab8ff2 0x2ed612983669757 0x5d25dbc289065d 0x17ec4794bb9829a) (w 0x37606e8bb89777 0x3160bb80c502f5 0x2c40fb83c3004d 0x1e5c4828a86804f))) (q (q (w 0x16742bc41f78fde 0x34419643c38502 0x4f44ce4a878662 0x2efe09d8182977b) (w 0xb6c4b0849f0ebd 0x4940f9804c9783 0x4964ab84c4809b 0x150a5e1c1c1047d)) (q (w 0x1b4c2b64bc58a92 0x17362c185cc8da7 0x11f25e1c6591785 0x8f25cac477172a) (w 0xa9c1454bc78cb2 0x17725e4c5810aee 0xee41d44bcb8a9a 0x10bc5e6c47f08f2)))) (q (q (q (w 0x2f462168580979f 0x10b42bb82a70b01 0x2f5610d89b097a7 0x10b45e9828b0b01) (w 0x2f065e087f497af 0xb225ecc5070a8d 0x7540da81e9051e 0x7144d84bdb96d2)) (q (w 0xfcc27d4bdd839a 0x15b25efc5e90bce 0x265c44d4be18a12 0x2f964db857097c7) (w 0xae25f3c6590475 0xa9c2f34be984de 0xdd428789b097d7 0x2fbe12a836297db))) (q (q (w 0x2fc61df83bb08f9 0x2fce114822f00e1 0x149257fcaff0bbd 0x114c2634bf5875a) (w 0x220a5fbcaab0872 0x2bb40924bf98396 0x2bb64f8838d09d6 0x2fee13283410645)) (q (w 0x2ff610285090a85 0x21da4ffc1c113fd 0x14242b74bff8a12 0x300e2cc8a549803) (w 0x264a308c6110481 0x25441204c0581da 0x302604c8992980f 0x72c4a94c0b81da))))))))) (q (q (q (q (q (q (q (q (w 0x303e5548824981b 0x19525fccbf90fe9 0x1ec0584c118742 0x26fe4df807c9827) (w 0x28fa60ac1390f01 0x27b42f74c1781fa 0x1a9a60cc33d13db 0x306e44b800f0012)) (q (w 0x204c00780090f35 0x307e2048730983b 0x16a260ec0131839 0x30862f585e708be) (w 0x2400780130f3d 0x2aec4864c239056 0x1f2c2dd4c258af2 0x20b41d088228f97))) (q (q (w 0x30a62298436984f 0x84a4f7c9ef0b51 0x10243d84917922e 0x30b6151832c9857) (w 0x1e3a2d3c9ef0b4d 0x1d224f7c4d309aa 0x1d72617c78d092a 0x14e2618c87b092a)) (q (w 0x17142bb4c3397e2 0xe642014c3588f2 0x132c51383da986f 0xe6457486b89873) (w 0xc2c0044ae9896e 0xf040264c3b860a 0xf062e18564809b 0x1d1261ec4090e71)))) (q (q (q (w 0x139443e4c3f8812 0x229a4f7c9ef0efe 0x16142c487c70f6a 0x16143a14c418a22) (w 0x11642f44c438e8e 0x311e2b085e6988b 0xcc2624c5090ff5 0x102439b4c4b844e)) (q (w 0x266e4f7899a989b 0x15ea627c30b06d1 0x30a2628cbb701a6 0xd40884c53897e) (w 0x1040944c5588f2 0xa4c05d8b4c98af 0x56e036815a969b 0x179a29cc5390ac9))) (q (q (w 0x17ec5194c598b4a 0x11962328aa098b7 0x231a62ec3cd0975 0x5542624c5f8486) (w 0x1a7634e852098c3 0xea2369c6d30a41 0x318e21d8b2b000e 0x1812632c2050a85)) (q (w 0x17dc4594c678cc2 0x209a4bdc97b1116 0xb1a49bca1b126e 0xb6c5654a1b85f6) (w 0x239c3904c698bf6 0xbec2e748e78a12 0x22042438be298d7 0x121c245875e98db))))) (q (q (q (q (w 0x1dac24488888917 0x12543ad448b8916 0x3541474c6f90be 0x31ce153857518e3) (w 0x122e2458c6f10d5 0x22b2637cc3f1111 0xa9c1634c75879a 0x1e4e3c9892298ef)) (q (w 0x221a5bbcb7708ed 0xa3a63cc7690912 0x31ee16682c7019a 0x17ac02f83f70101) (w 0x1bca63ec17502f6 0x224c61d800f0026 0x173a61dc30b060a 0xd9263fc4770776))) (q (q (w 0x9642554c81861a 0x37c0984c8384a6 0x1a64046860a990b 0x12841838c84990f) (w 0x2b1e2398ac69913 0x2eaa2aec51b0ab9 0xde45874bab8316 0x32060c58c80961f)) (q (w 0x2dd2557c59f155d 0x4c3954b758bea 0x19f62f8867c8e57 0x2be258bc38f162d) (w 0xd545e04af98be2 0x2fb60cf8bec9783 0x31fa645c5fb06b5 0x2c47f4c7f8936)))) (q (q (q (w 0x28f64a18a3c91ff 0x2c5254fc98d153d 0x14545854b1586e6 0x19b61bd866c9617) (w 0x3222576c39515d9 0x17c45184c89837a 0x2e7e2fa8b9e9463 0x1ed25eec19917b9)) (q (w 0x161c62047b58a22 0x2d764a18b5c9883 0x26e04d80050139 0x314204ec1bf0e55) (w 0x17d459c472b8512 0x30662fa8c189673 0xd8a628c33b0e31 0x204c60e4c8d8552))) (q (q (w 0x2aec2d68578983b 0x2c260168b08991f 0x148a648c4cd0989 0xbc41b14c938a12) (w 0x325e2048746992b 0x149264cc4090e51 0x1c0ea4c9b8742 0xe844534c9d851e)) (q (w 0x32861d4847c993f 0x292a651c02d0599 0xa9c1644ca5873e 0x4c3674ca78b92) (w 0x32a644d8009001e 0x221c4378b8110bd 0x21a42c2886c9957 0x32be1e68546995b)))))) (q (q (q (q (q (w 0x642658c45508f1 0x9545b24cb382d2 0x1f063e0832e996b 0x279a4cac1b9132a) (w 0x42c16449e784b6 0x32e61428c24996f 0x17aa373c6e70a8d 0x1c146474cbb8aae)) (q (w 0x15b265fc285197b 0x169c2084cc18832 0x14a42b245a78aae 0xd340f38b5e9987) (w 0x225c2c2889e998b 0x161460d489f9136 0x3c00986cf10b6 0x69a663c89f0012))) (q (q (w 0x145c004800f0026 0x332e0fd832c9993 0x16aa666c27b0139 0x18ec33f445588aa) (w 0x19fe2c288008b57 0x15da667c0d30b01 0x10b401a4cd1885a 0x4dc09a860a99a7)) (q (w 0x3356075860a826b 0xd9266bc155098d 0x1ac42374cd9831e 0x1ce039816699b7) (w 0xa145af80330591 0x25bc1dc89fa99bb 0x10da4fdc47908fe 0xbc6514cdf897e)))) (q (q (q (w 0x32462078c909947 0x19f2670c4731455 0x31aa38ac5f10e2a 0x173a671c5351722) (w 0x100a5c7c5c9171e 0x27da672c8f30d42 0x1d32673c06b00de 0x243b1800f0026)) (q (w 0x243794ce98ec6 0x33ae4498013001e 0x33b600980090345 0x2404677c1390efd) (w 0x1bdc11d4cf18306 0x30ac00b46f78ade 0x1694009800f0012 0x9542b18be30b92))) (q (q (w 0x16bc53d836304be 0x15bc4d1862e9857 0x33d62cc85c899e7 0x33ba67bc3cd10dd) (w 0x279415c4cef828e 0x2b3a4f2c1cb18ca 0x30ac18583050aae 0x9bc28489e499f3)) (q (w 0x27941968c1c93cb 0x1a9c0d18cf90d2e 0x4c0048ceb12e2 0x33240df800f013a) (w 0x146c2a485570956 0xc2c17d830505a2 0x11145774cf99856 0xec40f1853107c6))))) (q (q (q (q (w 0x149c2a385730ade 0x8144f2823b0a46 0x277447288d10a12 0xae433589b70cde) (w 0x30ec335c1cb04de 0x25c460d832d183a 0x68c34a86810d2e 0x12ac16885af034a)) (q (w 0xc2c0df8cc905f6 0x224f2cc2b060a 0xc2c18289e5127a 0x3a4f2ccf91856) (w 0xc2c67c89e5127a 0x4a4f2cc2b060a 0xc1467c89e5127a 0xc145678c2b0616))) (q (q (w 0x1d6a49ecc2b0616 0x179a4f2c0fd01da 0x24f412a8c2b0782 0x125451943c199f2) (w 0x203c3a9893d8bee 0x221c49e8768959f 0x4c00487b095df 0x17c04047b1801e)) (q (w 0x202a040c17b02ea 0x1fc2615c75301de 0x27964f2875101de 0x30ee0e580ed0ec9) (w 0x33e611e88f71201 0x1a5a3d8c8810f61 0x223c00780130012 0x306e0098c1a99f7)))) (q (q (q (w 0x151267ec1cb131d 0x33e267fc549078e 0x2f9c2f74d01810e 0x20040e588a497cf) (w 0x34161028d009a07 0x10b451389fb0989 0xeec1df88b49a0f 0x34245878b769a13)) (q (w 0x10b426289f113ee 0x342e04c8402961f 0x3f415e4d0d8742 0x8ec02a8bd49a1f) (w 0x160c50a4d11847e 0x1c2c2dc89090a46 0x2cc250ac8cd0c1e 0x9b415f4d138502))) (q (q (w 0x76c14e81ac9a2b 0x16944be4d178a2a 0x2644c74d19926e 0x347604c81849a37) (w 0x34861648d1f81ce 0x5d40b8807b09f1 0x349604c81829a47 0x1822693c3b70a5d)) (q (w 0x199c3814d29811a 0x164e14b82770b26 0x21743be84f30bd1 0x14642e34d2b90da) (w 0x72c4504d2d8a3a 0x34be11f89030ffa 0x2a7a698c2dd1595 0x34ce1be837b0712))))))) (q (q (q (q (q (q (w 0x15ea69ac20f11e1 0x33423c4d37850a 0x28060dc8a009a73 0x60a498c9310975) (w 0x34f60a38d3b810e 0x322a69fc4dd0d25 0xd2c5614d4185da 0x138426e86989587)) (q (w 0x34fe2708d3e9a87 0xb326a2c3e70bb5 0x9fc1974d47820e 0xb8416b860c9a93) (w 0x35360a689229a97 0x148a6a7c0c11629 0x25541af4d518dae 0x35564ee85429aa7))) (q (q (w 0x185c3898b4b1465 0x101c3068d431697 0x26b26abcaf906b6 0x355a4d6c6171696) (w 0x2ba5a5c6170d06 0x11042114d578312 0x29ce53983269ab3 0x2b926adc1430bf9)) (q (w 0x15426aec33d0bea 0x4e43be45518c72 0x35861ef86989abf 0x295a6b1c33d15c9) (w 0x10da6b2cab10566 0x217a6b3c5811576 0xc243d44d698be6 0x35b60c583669ad7)))) (q (q (q (w 0x217a6b7c0f90bf9 0xecc3474d71989a 0x14422780b5003a 0x60428285df07d2) (w 0x1c4c0b281630306 0x19dc31486130d9a 0x4e427283250cf6 0x452028c5f3068e)) (q (w 0x17e469840b581b6 0x59651a873682c7 0x28d21f4c5fb18a1 0x122c46e444f8c56) (w 0x295c18d868c8cf7 0x34c6222859698a3 0x17a26b9c5990bd1 0x9bc5584d7588b6))) (q (q (w 0x35e61218aca9aef 0x24c6bdc0f90309 0x184c09f81430bfa 0x1c645dd8d651742) (w 0xb4c5724d6595ca 0x20dc42f8d659aca 0x1f543f887a710c2 0x21b4411833d0bea)) (q (w 0x17fe2a485fe9afb 0x2daa6becd7d1015 0x14c25b5c5ef0d16 0x35fe29185270762) (w 0x360617081c30571 0x1cdc15e818d14f1 0x904121808702fa 0x1df443281cb0476))))) (q (q (q (q (w 0x219c10283270272 0x81456d823a94f3 0x4fc1368a7495b7 0x90c6b6875a9b07) (w 0x23cc30989031226 0x1df42f985ef0cb2 0x70c56d4d6d868e 0x17f439b8605031a)) (q (w 0x35b40468093010e 0xd1c1a2877d1b06 0x219c1028bfb14f2 0x1fc43d38861106e) (w 0x19cc32c8d7d0faa 0x217c2f985ef0c2a 0xafa53cc80b10da 0x356a56dc24102fa))) (q (q (w 0x35b63028d5b827e 0x2b6c1a281c90386 0x196453a832317f6 0x2fee2f786150ce6) (w 0x35ba6bec18d15bd 0xc141b24d6f81e6 0x27b610289ec9b07 0x218441b85fb1ac9)) (q (w 0x1fc4411885f0f4e 0x2b926b2c7d51016 0x34c42b94d858bf6 0x2344d74d318ade) (w 0x90411d801d0492 0x19cc48482bd0632 0x17ec0e585ef0cb2 0xf8c2a94d878672)))) (q (q (q (w 0x21926c4c5470a86 0x359443589551b0e 0x1fc43ea885f1046 0x20dc43087a71016) (w 0x13cc38281d09b0f 0x13d62cc8d7309ea 0x34ac224844d14a1 0x2f42b885830b2e)) (q (w 0x80c18e801d0c12 0x183411d823f0e06 0xafc16c8357035a 0x13d4434826f17d2) (w 0x17bc4db86590ce6 0x218441b81cb0e3a 0x217c2fd85d10f4e 0xcec3be83370672))) (q (q (w 0x35946c388650b5e 0x1f543f8880b1046 0x2b4415e44f594f2 0x8ec120824302fa) (w 0x19cc4338205064e 0x1c742f786790cb2 0x2e3411f45978396 0x17dc2cb8864971b)) (q (w 0x13d43ea87f11016 0x26ba2cbc85f10d6 0x20dc15e808d003a 0x17a2695c7a710c2) (w 0xf0427a4d6592ae 0x34a22cbc59714f2 0x7f411d4d298126 0x16526c3c21f03fb)))))) (q (q (q (q (q (w 0x16e42df8701091a 0x34ac04681e30c12 0x90c56882bd003a 0x9b418c82410476) (w 0x17443d3883704ca 0x217c43585f70ace 0x9960e58d87119a 0x34ae53a817d0481)) (q (w 0x99415f8867040a 0x17bc38f86590ce6 0x72c42f886b0bee 0x362e06a828a84cb) (w 0x29e440583c104c9 0x1f543f8859709ea 0x17bc32c8d2a84cb 0x34ac1018d6e9a57))) (q (q (w 0xafc6c082d70c0a 0x19643398d8717d2 0x20dc43585f70bde 0xf0413787a710c2) (w 0x202c0e5826510d2 0x217c53c87d50fe2 0x154a101c59709ea 0x13d630582658de2)) (q (w 0x17ba101c20310c9 0x1c8c2b745978ce6 0x29e604c82408e47 0x21b247bc8f70479) (w 0x217c2fd880b1ac6 0x2ce41228b4a9a57 0x218441b833d0bf6 0x21ac3ea82eb0f4e)))) (q (q (q (w 0x2ea25a5c85f1016 0x2d2c6954d639a7e 0x92411d4b4b90da 0x50c09f890717ba) (w 0x19dc19183270526 0x19de102833d11a6 0x177c22280c30b25 0x25cc4ad83250972)) (q (w 0x51c480862d0cf2 0x23ec120459389a6 0x98c31588d3030a 0x17ec1ad89190d06) (w 0x17fc2b248fb867a 0xec6ab45ff8b92 0x172c49184a71946 0x289c2638c7307ae))) (q (q (w 0x2a0c1cb8b61050e 0x218c2ff85350a66 0x287c3be82031072 0x28bc40581330272) (w 0x23ec16886770e26 0x91439b870510ca 0x81432789bb0486 0x2174430883710ce)) (q (w 0x159c3ea80990b26 0x21b419e8b4b0b5e 0x80c157885f0bf6 0x81419145939016) (w 0x97412b87a88bff 0xc8c05f88d68cef 0x2a645b548d7864e 0x34fc36f48fb8bf6))))) (q (q (q (q (w 0x239c2918d7f0762 0xb4457249bb8a12 0x23ea517c33d0bf6 0xcf42fd86170e26) (w 0x26ec02d8bdc91f7 0x278c38583270a8e 0x9a430a8249048a 0x2ce438e871f04e6)) (q (w 0x23ec10289ed0bde 0x20dc43288670a12 0xcf442f85fb10c2 0x202c3ea88690b5e) (w 0x208c2c98b4b10da 0x164e284857284e7 0x248a47dc3191b11 0x9f459841038206))) (q (q (w 0x2a6646b835a9377 0x16e42df84490b29 0x2cc604387368b2b 0x202a590cb210aa5) (w 0x6240bb4b4b9abe 0x9961f1826496d7 0x328e63285470c1a 0x34ae38e89e30a8d)) (q (w 0x9946324d578a12 0x9a42848d570c1a 0x1a0c33c89e31532 0x185c38e8249048a) (w 0x218443289ed0e32 0x17ec10182af0f4e 0x9963ea880b040a 0x2a6640580991205)))) (q (q (q (w 0x60c4c980231ab5 0x23cc30980990482 0x2e846afc72111a2 0x20dc39088d11532) (w 0x217c2fd87a710c2 0x1f544058205066e 0x217c43385d104ca 0x2a663708d7e84cb)) (q (w 0x9944114d818c1a 0x51c529426584e6 0x361e04c890084e7 0x2ea26c4c0871205) (w 0xf344f04d8d9a52 0x363e2d28c7a93c3 0x6140e080e70599 0x303e60788349b23))) (q (q (w 0x9e26c9c2dd0ee9 0x134c43d4a439486 0x92c4e54d959166 0x365e666832e9397) (w 0x52a6ccc4871551 0x1842311c6030c46 0x21c4c74d9b83f6 0x367e29a84aa9b3b)) (q (w 0x290a6d0c6131775 0x1f2521c19d017e 0x2f1c2f74da39812 0x35166a28698978f) (w 0x93616c824d06bd 0x296607e8a591511 0xa541a9c5ab06a5 0x369620c86d48b57)))))))) (q (q (q (q (q (q (q (w 0x4b26d3c3a1138d 0xb4c3024da9807e 0x23c04a86229b57 0x1014241868e9b5b) (w 0x17cc64b4daf880e 0x36ce20487429b63 0xcba6dac1e706c5 0x1a0c4d04db782d2)) (q (w 0xefc2534db98c2e 0x36ee2e585c908b2 0xe5a3dec4d30f79 0x234453c4dbd80f6) (w 0x2e643a8466f8cde 0x27d43aa4b999382 0x1eac31149f59382 0x37060778d1c9b7f))) (q (q (w 0x33b26e1c8f30c26 0x179a676c1bf001e 0x119c25c451b8a36 0x2c4c1cb4dc58d76) (w 0x39c4b14dc7963a 0xf7c0498c869b93 0x12ec5df841f0882 0x25cc1d986350972)) (q (w 0x135438e85ef1466 0x97404e4c878276 0xb444d04dcb84ae 0x373e4e785709b9b) (w 0x224442687bb190d 0x295a6e8c8a90f12 0x371651988f31b8a 0x295c35884b308d5)))) (q (q (q (w 0x225a6e9c8f31466 0x1f041964dd5931a 0x306e44b8c1a8f83 0x375e3a282dd0e5d) (w 0x37661ae835b0496 0x276646e89d91465 0xb1a5a1c06f1685 0x240078ddb8342)) (q (w 0x377e04587329bbb 0x12a6f0c0e71811 0x134c39c4de3879a 0xcb26f2c4090e8e) (w 0x37a604e8de799da 0x1a62130c2610b9d 0x21326f5c4e309be 0x37b61b9883b0f46))) (q (q (w 0x208a6f7c3490c19 0xb326f8c85f0bf6 0xd4438a4bc39786 0x37d616885ce9be7) (w 0x2b926e2c1471b89 0x39c5e14c5198a2 0x293a5e1c9930bde 0x2ac247cc26311f2)) (q (w 0xeb45a04df784c6 0x37ee1028a729bf3 0x29cc30982351201 0x51c19e88f31672) (w 0x60c18e8bc69bfb 0x14442db4bc79b42 0x1a0c6e64da18a2a 0x6b25e1c6171786))))) (q (q (q (q (w 0x1a4c17382eb0672 0x70416882cc9b9b 0x380618e823c9bff 0x37fe11f8dff06bd) (w 0x380e2a489e10e81 0x381642e80fd0fe5 0x1f02703c1410d1d 0xf7c25d4e098502)) (q (w 0x382e268871d12e6 0x1df2706c0790151 0x21843d3885d190e 0x2a0a707c869106e) (w 0x5446a64e11999a 0x14003815c9a9b 0x384e29a81f882bb 0x1cf25dcc0db1771))) (q (q (w 0x1c0af473d8812 0x2aa4401415f800a 0x385e0a387e89c2b 0x2f0a70cc4f70bd1) (w 0x37c0934bc3810e 0x377604e8ddc9c37 0xb326edc1a51bb5 0x13bc5894e1d83d6)) (q (w 0x270e4e188aa9c3f 0x2f1a710c0f514ad 0x2fc6944bc78bf6 0x389629a891c9c47) (w 0x187c0804e27861e 0x66c0cc82409c53 0x38b66b78ba09c57 0x357a717c0df0255)))) (q (q (q (w 0x184c5d08183063a 0x2642fd8bbb178e 0x101c6a1431d866e 0x2f0e1258bc29777) (w 0x24c6948ba31c41 0x357e2fa8dfc978f 0x361a6fec6131201 0xfc0934e218c26)) (q (w 0x12ec19a84b89c63 0xc1c2ce85ca866b 0x38d60e58c9a9c67 0x1e3271bc3a10a4d) (w 0x13cc2f54d939b26 0x38ee37685529c73 0x21c43d5883b11c5 0x1344267869891c7))) (q (q (w 0x22b426988769c7b 0x15e406a89149c7f 0x8b40534e418aee 0x391629a8cf49c87) (w 0x29e270ece1d025d 0x19640e58a79840a 0x98c15f4e478bde 0x392e2ce85c89c93)) (q (w 0x1a3a724ce490659 0x101c0e68e4d8826 0x239c23483d10796 0xe842438d0d16da) (w 0x1c7c35687210d3e 0x2a161028a848797 0x393e1318285100a 0x32962358ca508d9)))))) (q (q (q (q (q (w 0x1c0434c852b1675 0x28cc5e3860b099e 0x23465280f51552 0x185c38384870126) (w 0x28ca59dc71f0d5a 0x2cee2438b3b09a2 0x368a54ac2051529 0x160c2084bc781ce)) (q (w 0x394626a8a4c994b 0x1b9e10286e71535 0x12f2729caa91069 0x33b21e9c14507a6) (w 0x39443bb4e55844e 0x72c6494e57902e 0x396e04c8c0c9cb3 0x132272ec1390305))) (q (q (w 0x25cc7284e5f83f6 0xf044554e518e3a 0x121c46e4e61915a 0x205c69e87409cc7) (w 0x203404c8cf09ccb 0x39a612a8ca89ccf 0x22cc3c68bbd10f5 0x399a5dec81b1156)) (q (w 0x240440e4e6b977e 0x11ee240847a9cdb 0x3772737c2f906c9 0x32da6eec1bf0026) (w 0x12042a7c10b0a9e 0x39ae73587769ce3 0xb32739c18f1665 0x399443b4db59b6a)))) (q (q (q (w 0x1d746c387529ccb 0x12240778dd29ceb 0x3c00487ac9ba7 0x2bac164400f8026) (w 0xd8c12f81908027 0x6345da4aeb86ca 0x3e439800e9cef 0x361c73cc4951035)) (q (w 0x8fa73dcc311cea 0x12543934d919b22 0x39f628284090e8a 0x379a73fc2f51715) (w 0x22ca6f3c93f199a 0x39aa740c76d092a 0x266c5194e6b8132 0x39e673c87529d07))) (q (q (w 0x325a742cdc10e91 0xd8a743c50509a6 0x6345994e8984be 0x3a2e69d87369667) (w 0x3a3612c818d189d 0x3a3e12c818d06d1 0x1ce2495c2f71255 0x28c460d4e918116)) (q (w 0x21ac65685de9d27 0x1adc62e4e9590da 0x14d45384e978306 0x2a0c546809c9d33) (w 0x2f8c04e4a8d8e0a 0xd8612983609d37 0x1c7c52b86ad15b1 0x3a7604e897095b3))))) (q (q (q (q (w 0xd320e8cbaf03a1 0x32c27f4e9f85f6 0xa1466e82c90226 0x169e0dc85a69d43) (w 0xd34751c7051971 0xcb44ca8cec9d4b 0x24fc1e085a7199a 0xcbc57687b89d4f)) (q (w 0x1ee60aa84f318c2 0x272576cbef0f51 0x2bb4668851d17de 0x3aa63828a8304fa) (w 0xb3423f80371799 0x3ab65d78a9e9d57 0x24341c6845b14f9 0x3aa66e18ea8921b))) (q (q (w 0x237451985d913d9 0x202c435848b10ce 0x243466845d990da 0x323c13185d9085a) (w 0x34cc17882d10e0a 0x370c08b8ea905f6 0x9640c845d993ce 0x219a12cc36506c6)) (q (w 0x361c316897318ba 0x21b4405814709a6 0x8ac0bc490d90ba 0x94c1b14ea986c6) (w 0x13e4754819084a7 0xe3c04e836504a6 0xdc23e84ad0716 0x57e0af810f059a)))) (q (q (q (w 0x1f2460e84d31459 0x2fbc5464253801e 0x94a516c2fb132e 0x2fbc0078ceb079a) (w 0x57c0ea82cd01ce 0x10c4541827d01c6 0x134c3d1415f8852 0x94e0078ceb0f92)) (q (w 0x18ac3638e871879 0xf645f981330306 0xe41c58565034a 0x12040268471095a) (w 0xf666f28e7c809b 0x1dc1c584f902f1 0x8c203bc1a50752 0x8541cb855900fe))) (q (q (w 0x4cc03b8005074e 0xf6436886350306 0x26404d804d08fa 0x9540dd8367031a) (w 0x1b1c5308bbc809b 0x266c316862b0cf2 0x399c0a38a5080ef 0x266c03b8e7b1cd6)) (q (w 0x39b443e4077822e 0x38c619804c8137 0xbc416082c304a6 0x1dc382815f184a) (w 0x45c20784310852 0x370c4868a2d1a66 0x2ebc53e404d8bb2 0x1343828a9f071a))))))) (q (q (q (q (q (q (w 0x17644868a2d1a66 0x236c1ec404d9b86 0x1de12c8e8f0132 0x11cc0afc7050b01) (w 0xbdc0d98a8b12be 0x31cc5638ab2842b 0x11c12d8e1284a7 0x854162825318fe)) (q (w 0x1722023c2f7021e 0xb3475581ed18e6 0x96474680470592 0x39c03b404785ee) (w 0xbdc6da804705ee 0x370c08b890d009a 0x51c43e40478bb2 0x293c617404d903a))) (q (q (w 0xe4425640779cf2 0x94e0da8cbc842b 0x2b1a12cce9f1d49 0x31ac5158ea1085a) (w 0x7b465f82c90e0a 0x265412c82f71516 0x11e08b8047050a 0x9663e48e931951)) (q (w 0x2d94121809912a5 0xbec160c2cd0382 0x1b4432c8b8c8853 0xf6608b809907b2) (w 0x70464a824312a5 0x30e2238c099059a 0x2bb4006842f01a2 0x10a41ec8471051e)))) (q (q (q (w 0xb340e082c91b86 0xf6674480471bc2 0x21ac2458a3110d1 0x3545e6447190da) (w 0x11ce5b482cf000e 0x966654849504b1 0x325c6d98a31187d 0x12042b2822f0156)) (q (w 0xdc017825508fa 0x75461982590052 0xb44178847108e6 0x11c6f0842907b2) (w 0x8fa014c1171b86 0x814456422f8132 0x101c4b243d9903a 0x1640c144298bfa))) (q (q (w 0x17bc30986590482 0x2f6a239c08d11e6 0x17663e28b69006e 0x3842014c9e70051) (w 0x236e17d8997196a 0x1401b84ad1729 0x1ea40ea838f072a 0xb3413d8ccd037e)) (q (w 0x6fe46d8a8317de 0xcc4486c1331a49 0x23cc30985650452 0x11c412c8c3304aa) (w 0x37840df82d105e2 0xa446d8dc3022e 0x9ec4ca4029808e 0xbdc0da8ce2808f))))) (q (q (q (q (w 0xa64f38028837f 0x155c12cc2550ac9 0x21ac6548c3308e3 0x24fc04e49538782) (w 0x19ea4caca8317de 0x28b61e087a9194a 0x2604e8009141d 0x30cc38289bb08e2)) (q (w 0x28b449f8a618782 0x37844a9899505a2 0x26564f387051376 0x5760b484bf02b9) (w 0x752516cd010e89 0x275c147800714f6 0x22147c2c9059a 0xbdc1e085a71292))) (q (q (w 0x13346f0828f05e2 0x370c01489951466 0x279c753428f822e 0x45c4ca828f1517) (w 0x32a2147c0291b86 0x1c144dd8bef14f6 0x37844a949958782 0x1c144dd899505ee)) (q (w 0x2a84594872c92a7 0x18f41c186dd0dfe 0x1c2c2a3854307c6 0x1c7438f89e3136e) (w 0x254c45788bf0a12 0x122c24085d11386 0xf04455889910aa 0x60c1e68abe8e5b)))) (q (q (q (w 0x2640998c31081e 0x1c141978bd10b02 0x22ac3968a8b050a 0x123c24984950916) (w 0x370c08b83c1051e 0xee425640298052 0x16a2147c47908fe 0x68a396c9d51962)) (q (w 0x5762f5836702ba 0xb2416681e71999 0x224a9c93f06c6 0x6fc46d499585ee) (w 0x8a4069815c9517 0x23c4515832f044e 0x3a2a0aec2851a6a 0x4ec4064a8d9696))) (q (q (w 0x36243bb4abf8eee 0x196427287290f12 0x18ca576c5ef1466 0x1d1c09c8b29810e) (w 0x90c576881d0f1e 0x18b433c899c95db 0xdc06a8bda933b 0x32dc23e8479059a)) (q (w 0xdc0ea4b4b8216 0x1e340438e5c971b 0x2a34243881b0e8a 0x1d2447c8050951b) (w 0x23e63ab874b0ec2 0x2e565418c9d18f5 0xa45dec4090e4d 0x4e44ce4bf386d6)))))) (q (q (q (q (q (w 0x1d9c5f9874911f2 0x23e601487530eda 0x1443c2499d9492 0x1f2428687b31086) (w 0x2fbc131809d183a 0x29ec4ce8a8304fa 0xd9408e82c080a3 0x2a0c5ca82a71566)) (q (w 0xb0602888f914f6 0x2bb42408b4b1519 0x184c53d8b95192a 0x14447c82c111e6) (w 0x14647c8cd9133a 0xbc46748e771779 0xa402882f905ee 0x1e161a38dfa8583))) (q (q (w 0xb043a481390ece 0x14417c87530eda 0x155c71c40518052 0xd8c17b8ce91cea) (w 0x184c32c823d0486 0x81404c88f30bde 0x1d4c38287671376 0x90c45b87268583)) (q (w 0x33a21b5c36306d6 0xdac17882f70b4e 0x1d9c10285ef0cb2 0xf0401487530582) (w 0x2982160cb0500a2 0x160c604867b01ce 0xf043b587630822 0xbc417b8ce90b4e)))) (q (q (q (w 0x1441e08aeb05a2 0x3262028c0290582 0x26460f86330272 0x14417c82c119b2) (w 0x293c461877e80a3 0xdae2408a628583 0x257a319c5091399 0xb24750870519c2)) (q (w 0xbec1428b5f11c2 0x144014876b1516 0x47463582528e4f 0x331416481ed06d2) (w 0xbe41428b5f069a 0x1420f6c0510e4e 0x336461f48b79516 0x1c9c17c81ed116e))) (q (q (w 0x1c9e5f98aea83db 0x103c2b685090ecd 0x26dc4c980e708f2 0x19ec24080990e3a) (w 0x3a8c3b485851462 0x7b42d780510eca 0xa439382d10eda 0x336439e809c83db)) (q (w 0xbe4541827b17de 0x7b64f3805103da 0x384233dc9110479 0x7b4393c93f17de) (w 0x22de1b1825b00a2 0x5763ac870502b9 0x23cc19886131219 0x33a40ae8c210452))))) (q (q (q (q (w 0xbc417c82fb05ee 0x14401481ed116e 0xd8c12d87268053 0x1d4c244880a80a3) (w 0x7b628c8b0e82bb 0x169a393c1991a2d 0xbd465347598782 0x6fe1e081be916f)) (q (w 0x36fa2a8c5130aa1 0x144c59048f99076 0x1e464f88790921b 0x1ef2488c19d135d) (w 0x17e44e547bd8be6 0x21445c18836933b 0xa9c54149af86de 0x89c10949cb8bce))) (q (q (w 0x298e1788364939b 0x254e49f899512a5 0x254c0d98a610b4d 0x3aaa4a9c93f008e) (w 0x224cac2c918e2 0x1cb44ca82f70a36 0xb242b08bea8013 0x1d6400482f1192a)) (q (w 0x26dc573400992a6 0x279c3d842f792e6 0x1cb61218cc28a37 0x18d44a9cdc10ebd) (w 0x34a40c249958bde 0xb2413a80e70cca 0x15bc20e82630526 0x17bc31a82af0b16)))) (q (q (q (w 0x29ee168871f1346 0xc5c53d85091105 0x221c42f87af107e 0x9a43da4a7b8052) (w 0x15bc2a5854d0826 0x16142848c650b16 0x1c7c4d1872113ba 0x16dc53d880f1106)) (q (w 0x221430b88dd0e0e 0x161442f87af107e 0x29ee014888b110e 0x268c07384670025) (w 0x1cec043871f1326 0x29ec24582f9031e 0x222c44388890b0a 0x1e02009c02910be))) (q (q (w 0x3bc09c875f1236 0x4e427f880e94f7 0x2a363c08a570266 0x2a34043818d0e75) (w 0x217c3af80ef1326 0x203a573c0290026 0xb240c182850272 0x264c47980e70c26)) (q (w 0x246c39d8781010e 0xd5457382f9031e 0x21ba009c0130052 0x1d7c0c88a5d0f72) (w 0x1ee6443885f0916 0x21c3dc82f900a1 0x14600980290e76 0x1443dcc18f1329)))))))))) (q (q (q (q (q (w 0x60a028c02910be 0x23cc309899314f6 0x21c3dc873a9237 0x217c028880f1236) (w 0x28a2028c02906aa 0x122c3af85bb11aa 0x160c47082d105f2 0x1ac48b81330426)) (q (w 0x222414288f1065e 0x3bc54647b990be 0x1cec0c7818d0ebe 0x1ee4407891b010e) (w 0x217c009805106aa 0xa1c0ad40138052 0x1462c084c50982 0x21c48d8a8b101d))) (q (q (w 0x56e01483550e76 0x184c0ad818f12a5 0xa442f801311e6 0x3a820adc0130782) (w 0xb24470895f023a 0x1ee617d828516be 0xd5439d80871235 0x56c3dc880f10be)) (q (w 0x293a46ac0290026 0x6343af878101de 0x23cc30988d5031e 0x56c42f87b9101e) (w 0x15da009c0290026 0x5440d2415b86f6 0x1ee6198832d150e 0x2356014899510bd)))) (q (q (q (w 0x2352470c40f18c1 0x28c2009c0131cde 0x89c6f348d595be 0x246e53188f106ce) (w 0x254e3c3813d10e9 0x202e4058487101d 0x1f24afc00316f1 0x29b43bb49958026)) (q (w 0x21b2514c81d101e 0x2a0a52ec88b090e 0x1c141428cb904a6 0xddc1c48a9c84a7) (w 0x31ec0f38b9494f7 0x2a2e6178780950f 0x222a546c51f17cd 0x30da56fc07d0052))) (q (q (w 0xa44444ae7878e 0x10b42604aeb80fa 0x2ad61a38ab495db 0x2bf2587c0870cf5) (w 0x378423c4afd8902 0x34841688a310902 0x15b42b7840f04c6 0x16142848613136e)) (q (w 0x221c44288f30e3a 0x2b7c03e80291106 0x21ba575caeb132a 0x29cc131813d17a2) (w 0x22141a3820513da 0x1c144078adf0f02 0x2a7a56fc07d0052 0x1462168051143a))))) (q (q (w 0x2bac1298adf1329 0x4cc683886e95bf 0x184c07381831a7a 0x1cec04388f31326) (w 0x2b7c0c6880f1102 0x2bac129807d0052 0x98c6474adf932a 0x2c862f78615152a)) (q (w 0x10b45e8898d0139 0x30746758b21001e 0x2b7c495898114c6 0x2bac129870500fa) (w 0x995932a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,76473708765675175514923158),(7,981883686357368922),(9,963876435411337263),(11,657604719695413264),(19,8596975459854200217740),(20,869295341987176495),(26,118761685926023),(33,7822338328240803946633),(35,12550856885),(37,12765709902292852490266),(38,1135026965348057115),(40,5111781311830288951767624748294300),(57,47193029763942231168648880212066566154),(59,708176662734945064782347837462),(62,46),(64,66498447125093785481150608),(77,10552672637127211581454),(78,1026919683100868776),(90,64684246671374755394920582),(98,990879889489027212),(110,8117409665079062012051),(114,116560246309013),(129,64684283546847403920375894),(146,76472970792326687394119834),(154,15089733908563463725062),(173,134156727894211),(174,7896044216647773003834),(175,16309174450),(177,66524816007216),(178,1288147150836514842),(203,80273610948643),(208,873790146729820294),(209,873792345753075846),(210,873796743799586950),(211,124804368777350),(214,14905419600110310195234),(215,873791246241448070),(216,873797843311214726),(223,1121529361075724457),(232,9003105606939157668054),(233,10847144912192706764806),(234,11275657350),(238,139104932823221),(246,1094502817254269082),(251,601707171482019217629267410998),(254,11142099159290017587238),(257,117660227911766),(261,10994520702001000833034),(262,10994736881380184383498),(264,12483657899),(265,11544125578),(266,1117012018358452376),(279,166029477404710),(294,11806492703664235683857),(297,1135043461848195255),(300,129757942915245),(304,75264192533143951865381008),(306,117660630597718),(313,70374851567663),(314,11289668611578937106450),(315,11289920813158069854226),(316,11289920815357093109778),(325,837769598330101906),(326,1089971177462849682),(327,9150553451042148909206),(333,3166841946426044125748030028604974470801891354),(352,1288149350664855574),(375,614054529363309102598229131288),(379,8458081755156015649691427482067026),(398,247617326743464694981815820322),(399,4722884453457749278807),(410,7017998479299053705291418459914246),(422,1094477526137757864),(425,2515266397298923014271456770277404),(432,869295894763405457),(437,121510598541409),(449,14794739153262386675778),(468,13423403142),(480,16980582593),(481,1121529913046163637),(485,174244678769698794867704280008054574276642),(487,247615514018863101733507317766),(489,1558304301049856011),(490,12175328519691929477130),(492,1135009369000632363),(493,13691871370),(496,1630361895557636173),(500,436884901942657053),(520,16980541613),(528,12470404365078758055954),(529,12470512451469814947858),(530,12470512453668838203410),(532,2028481146123034820430740391542790),(538,1089990970954121427),(539,981902380739747986),(540,1089988771796639890),(541,1089990970819895442),(542,1089990970954113170),(549,12214992950),(551,27716173841),(554,1135041812513841332),(562,59822521210096064536819649945113616456),(568,139103791751341),(569,70371898605579),(573,968389381894357081),(581,136353804386393),(588,8412692696941886718105),(592,9187505488733100589209),(596,136354006220952),(597,819754099772031030),(612,1089973926376145066),(627,2028478672963555933725056765018140),(634,2515288684753397086542147658792966),(638,138553297944732),(639,133603213631642),(645,819738705199775883),(653,869295345477451872),(663,1621353597059530792),(664,1621361843598065704),(668,1117022463383175336),(669,19194404878),(679,534855084556336815274632355976),(680,32947139636544433371283490),(681,1639378441399271468),(685,1139531665762640050),(686,138554371711148),(709,576524531696156754),(713,13651108587333000773682),(714,7627107077052457967525339045756980),(715,2547840),(717,1121529913046376658),(723,139104865894573),(724,1117027414004367540),(725,2515266397298923009767857142906908),(726,1135043461982617780),(742,1121523865061097589),(746,18582440459704435528984244091176461033486212819231736930664520),(748,8929174500610688868502),(754,4722888963655520280658),(758,9335169523761758757043),(759,3539072),(766,14351864145614343323654),(767,11585037196439035723823),(768,14499438098204019736582),(769,14647012050793696149510),(770,14315123789751604543522),(771,2312442300355490579888528234397714),(772,14942159955973048975366),(773,15089733908562725388294),(774,15089887040847405711394),(775,3449143),(776,211692274780913678),(777,3514655),(778,3547451),(779,3383424),(782,3186967),(784,3514649),(785,1825580289944514897476308764278790),(786,3350811),(787,3416349),(788,3514653),(789,3383583),(793,7505387898412236316570225952514151),(794,3547423),(795,14499591230488700059682),(796,14647165183078376472610),(797,14794739135668052885538),(798,14499591248083033849922),(799,3186983),(800,1139547611231617208),(801,3186987),(803,1121529912375042229),(804,3350823),(805,14647165200672710262850),(807,38688024574640084908064782),(810,396364600662237198),(812,3547439),(814,247603725700719154157431570448),(816,3186995),(819,3350835),(820,3383607),(821,19940752678828459972228400124432670767),(822,76473745663674071132037320),(823,170977212579878),(824,1292563332980850710),(825,3547447),(826,1540279456910983183),(827,963869288183242838),(828,3416379),(829,216198623455821838),(830,14020088512500852293692),(831,9150404784419448447030),(832,80273610948675),(834,707150362641645626),(837,3547457),(838,576491542320398358),(839,2028448957264014187361744988487686),(840,3318099),(841,14942313105852063088706),(842,80273610948709),(843,80273610948710),(844,15052993570294320398402),(846,1508763056686776390),(847,3481935),(848,3514703),(849,3187027),(851,1089951383434608754),(853,3383639),(854,3449175),(855,34760602292582301121052759),(856,3514711),(858,3383643),(859,2842911),(861,3514715),(864,2515266406971510306941989988876316),(866,702641815480746012),(870,3514721),(871,1116972981198831736),(873,35063091988392191936053318),(874,576511335945879578),(875,2941056),(881,2973999),(883,32342381650910975959195695),(889,80273610948714),(890,134702725243050),(891,287236849347309189185243791398),(892,35063092006408789468790858),(898,227),(900,15532735037343984713784),(901,3449191),(903,136355885244595),(904,11806479192865622130736),(906,563016481593065532),(907,4722776358269995270214),(908,70373106745392),(909,2547999),(910,3408000),(911,3440768),(912,3473536),(913,576524531696156722),(914,837771247530205330),(915,1819518574713471015),(917,134156727574675),(918,15838552113),(922,1558304301049856026),(926,15369109601),(934,684627416971264024),(935,123623216985055448724119566),(940,139104462839981),(952,1558304301049856059),(953,9298276040561604878514),(957,11806492703664504242205),(962,38690238395604159854518298),(968,8412701696994047139994),(969,6752183951195412414550),(971,819735405792378934),(973,837749804301860922),(975,864771402066083904),(976,2842752),(977,576519582350270546),(978,63140926257732843958019147754663116866),(980,963869287847886934),(982,981864992377716826),(984,98967590600800),(986,2454431560583041301546289728946210),(988,873801143456866438),(990,563013731606028348),(992,12550815916),(994,14161469587),(996,1135006073687965820),(997,38690090862204860565749816),(998,626472924476817990714052501698),(999,252231819058159630),(1004,9335174027911947329752),(1005,995415378108162204),(1007,13208413748962376736809),(1008,157236001693710),(1011,139104530301109),(1029,963872582959571002),(1059,981878737481195666),(1069,1134987379708313724),(1103,1135043461781430389),(1114,1094495120471548102),(1115,1121523862846480534),(1116,2629919),(1117,21542158358),(1118,2941231),(1119,136349643227225),(1120,8929061886975671803965),(1121,157236270161942),(1122,10552654622728702066710),(1123,1950129011758137392),(1124,4722659247634971279374),(1125,12550815771),(1126,3449209),(1127,102261024579611),(1128,3481903),(1129,3383599),(1130,7121163857119864053848),(1131,52174511276858908223245567086349860904),(1132,23689642006),(1133,1121502422638190760),(1134,576527280542253112),(1135,2891904),(1136,990912327095394387),(1137,539769061058762446553242501160),(1138,3481959),(1139,4722884455657577693222),(1140,576527279736946744),(1141,100617260548153),(1142,11142297321521979711530),(1143,11142675620042320863246),(1144,133603213631658),(1145,3506304),(1146,2351232),(1147,1292559484488859662),(1148,539769060099315557196938428422),(1149,7383693401798299102307407240781868),(1150,108205613165563492789141574),(1151,8412683683694915035271),(1152,157236270161934),(1153,11142315338119512449038),(1154,8965991420966902775942),(1155,282280554095039643588122443794),(1156,11437526296992653131814),(1157,14161502355),(1158,37480722140563735033741346),(1159,14020088512500382261301),(1160,2028404386284037923462673126735878),(1161,157233853964302),(1162,837771247731761298),(1163,139104596877450),(1164,37782510824073876493189162),(1165,76473524077542662844252320),(1166,1121523864993988761),(1167,9334921798841869369497),(1168,136905573990601),(1169,963850593868234838),(1170,55314591967526261657600136),(1171,3579082729848245289008),(1172,2744448),(1173,106115154387104),(1174,105563317870616),(1175,38689205310399632647012426),(1176,27808651491857247890653210),(1177,2580767),(1178,105565599572026),(1179,16913006721),(1180,119859653386330),(1181,1139531664957218976),(1182,66526963793945),(1183,2072805),(1184,107214867234971),(1185,14765744323),(1186,1445686270402904086),(1187,1292563883072208918),(1188,16980418780),(1189,2810143),(1190,396364600662245398),(1191,120409074057373),(1192,2482304),(1193,981870487519322139),(1194,9150548936445525671993),(1195,9335079443522806939842),(1196,1117010367546597430),(1197,3416445),(1198,1121530462063755417),(1199,1338782651207984607975840436797446),(1200,1116998272918749241),(1201,1121496924475826326),(1202,14315123807345938333762),(1203,7121285487298574753916),(1204,16309330098),(1205,986407080079573139),(1206,63228831621216),(1207,14430003350),(1208,1139547611231699122),(1209,3416411),(1210,136352327803005),(1211,1139547611231748312),(1212,2744607),(1213,16913465473),(1214,16644571265),(1215,136351656714294),(1216,12953428128),(1217,1089990963436904531),(1218,1134992872366907451),(1219,1612398074985767010),(1220,119857237196827),(1221,16644055142),(1222,16309330130),(1223,216198623187353614),(1224,102265051201563),(1225,8590114830),(1226,1135043458492719232),(1227,16711983288),(1228,12987084357369814777885),(1229,138553096110173),(1230,11806461178466844139537),(1231,1116994424628682904),(1232,11806492703664302841873),(1233,3449203),(1234,981884780365078567),(1235,12550750259),(1236,138554371571884),(1237,102816753819802),(1238,38690238458675448378826812),(1239,12618662935181008764995),(1240,2028404384168011861222355525255174),(1241,2170465435547780508135207559380998),(1242,113643749955256794804297784),(1243,3416435),(1244,11142315338119445266446),(1245,1139544311555612853),(1246,13651153631026661179442),(1247,1396172513092231218),(1248,1116976274834137143),(1249,136351925076011),(1250,128106058088617),(1251,13208332681418425950255),(1252,11622025295916583059516),(1253,9335115451976444715176),(1254,11879669898),(1255,16980344949),(1256,1116999922856960055),(1257,76472970792326687528386754),(1258,1117027414004408500),(1259,139102986346675),(1260,9334629028576300302392),(1261,990912328639144083),(1262,3481963),(1263,11585073225236054728730),(1264,13355929156955450859567),(1265,3416427),(1266,117659959230487),(1267,12953510057),(1268,13355960682153647882282),(1269,16980344941),(1270,4722848401019082522671),(1271,1135026963334570077),(1272,14698438810),(1273,102816619602074),(1274,1116998270905163831),(1275,1094495120404332698),(1276,118211594215559),(1277,8412710711340798935190),(1278,1103501219409182857),(1279,100615380688935),(1280,1116998273120706712),(1281,75264598406563314047271062),(1282,105560834596928),(1283,1139547610493149365),(1284,1914089222441615402),(1285,1914056233065988110),(1286,824256599552082054),(1287,100617260548230),(1288,9150454355355659141272),(1289,9298280542513307254996),(1290,69955552220664109067963232467118645286),(1291,1094477526070509718),(1292,136905573728361),(1293,1121502422369714342),(1294,133605831188693),(1295,1094498968963555482),(1296,136905573990569),(1297,118211594494102),(1298,100065222246415),(1299,120410617782426),(1300,9297996768450802548794),(1301,1094498968359362743),(1302,614061785242683180695452770346),(1303,833234657050370107),(1304,563016481593032760),(1305,70375254491224),(1306,19193348113),(1307,2629760),(1308,563003285842837578),(1309,1292566082363932698),(1310,120960977617100),(1311,252231819058135054),(1312,1441220604597829661),(1313,282270278373146871828672757766),(1314,7505387856700126030729720984199195),(1315,109412682498185),(1316,106115221397657),(1317,2028466291749516060052333485178886),(1318,1558304301117038621),(1319,157234122432534),(1320,38689205310399632647012378),(1321,8590319642),(1322,1099011914909311159),(1323,8590147606),(1324,391843957598208026),(1325,8590114833),(1326,1135024762164027481),(1327,15052993577441682882626),(1328,626471110534627685467914829974),(1329,106115154485408),(1330,11879637126),(1331,576509136654090262),(1332,576517383058546710),(1333,70374851567638),(1334,576529478290440221),(1335,576529479565672540),(1336,1121523865061089449),(1337,576493741612023834),(1338,576493191252230170),(1339,1121530462130856089),(1340,1360145915297783846),(1341,9150553449941966545079),(1342,972895731106513090),(1343,968389382028935257),(1344,1396214294534086678),(1345,101167352135848),(1346,4722848418061512753199),(1347,8929061902373466046641),(1348,157236001693722),(1349,1116978479696125980),(1350,38689500507848803262783530),(1351,1396163716999209010),(1352,1139547611231781084),(1353,129757942751377),(1354,11585037213481465954351),(1355,972895731106103367),(1356,123323642009937538569273382),(1357,1558296054712582203),(1358,74961333870937287085834423),(1359,9298276039463033012434),(1360,891425031574011810672575840326),(1361,8929215044004330766538),(1362,139104933011692),(1363,68725987049560),(1364,68725987041368),(1365,986403780672577675),(1366,119305602343004),(1367,1139544312226996437),(1368,576493741612089370),(1369,1121530462130938039),(1370,1414199006430904349),(1371,1414166021082071069),(1372,1540287703315832914),(1373,133605831123122),(1374,40686628061198),(1375,981886983817609243),(1376,123623216985055448723996682),(1377,123617277192009961460531234),(1378,576519582350270493),(1379,119861331779735),(1380,123616539322239865447612450),(1381,70373106712624),(1382,12507189738243388162054),(1383,837753101695549498),(1384,12953452601),(1385,139102986543307),(1386,1630362445917470791),(1387,828762948696940713),(1388,8117553751125247320086),(1389,767614100285683728870908674075),(1390,129757942751403),(1392,576529476142694429),(1393,1121523865061171369),(1394,70373106745400),(1395,183632066568206),(1396,7342218522535402225678),(1398,1094495670428688586),(1399,1089954680828477532),(1400,13318846477486608433158),(1401,259998239548003133278107533346),(1402,19194372122),(1403,136902151168160),(1404,1441220608355999797),(1405,120960976576587),(1406,118207567044691),(1407,940909693458729988909940834361),(1408,1558314196654506013),(1409,12549775387),(1410,106115154288793),(1411,66498742309027761852973196),(1412,118211594018951),(1413,297140974714950986839901093940),(1414,16980222045),(1415,216198623455821841),(1416,901329760961706433388141428779),(1417,16980345037),(1418,282280555275775397087943393298),(1419,1135044011537137865),(1420,972895730301067417),(1421,931039717589282765552942252104),(1422,9335079443521531822237),(1423,950329897300754523),(1425,7121285473553404272764),(1426,73753441131996094210474075),(1427,950328247362216010),(1428,70371898507281),(1429,8929206035155875692742),(1430,4237315833064303522959802078134545244209348674),(1431,15089733908562725429258),(1432,963849490866233359),(1433,12953297041),(1434,136354006221005),(1435,12619077197077225750535),(1436,68723839295536),(1437,1427412408315137891016157219593389895143669775),(1438,1139544311555875029),(1439,9335043363591919697976),(1440,846853145309220565352855535686),(1441,15906463915),(1442,14942313112999425572930),(1443,1540347076943732806),(1444,1288079527045980215),(1446,1378133375638200343),(1447,1117020815256895700),(1448,916177787583101432530488442964),(1449,1089988771796639931),(1450,1612345848116297803),(1451,118761684885527),(1452,1666447872617250931),(1453,120960977158219),(1454,8929215044004330766540),(1456,8412710713539151020189),(1457,972895730502123655),(1458,136902151168176),(1459,190767012429838),(1460,8929061901822569136274),(1461,8117274542246364061836),(1462,1540294300318351379),(1463,9187505488733838868674),(1464,1121502421899804825),(1465,11806492736650255753272),(1466,1441220604597854256),(1467,1049457474863251650),(1469,13355924648406880313355),(1470,10134487066),(1471,1089990971155439762),(1472,12618090910408166268950),(1473,12618090910408166268998),(1474,8965991420965225054342),(1475,16617053857906804222975521130776256530),(1476,19441987887311658655405553198144315410),(1477,1139547609419415733),(1478,13356040359),(1479,9298280542513306992820),(1480,76171514204269013099806900),(1481,12765561280206010277917),(1482,8929061902373466046632),(1483,100065222598710),(1484,1116992773347090489),(1485,282280554095039643588122443803),(1486,15089733922307694616582),(1487,14020966716625669070901),(1488,117269494144196338226946082),(1489,14942272563556993163270),(1490,200119438647340),(1491,11806492703664504217625),(1492,122105197422654854925770786),(1493,106115020071065),(1494,120409073991837),(1495,133605831155925),(1496,981904030141407378),(1497,133603213615274),(1498,106114483224721),(1499,133603213394067),(1500,8117409653533988561043),(1501,15053106169082507141186),(1503,157236269916174),(1504,8006855301971831169081),(1505,824229104915439633),(1506,1630433364417462314),(1507,1237120),(1508,8966135548799832473746),(1509,114852675792886373519163437),(1510,118211594076294),(1511,986406525961658502),(1512,1094498968963571890),(1513,1094498968963571893),(1514,16616688737389691836617105506075492358),(1515,73450582456316567458594962),(1516,1630427866859126826),(1517,8929061901821495361670),(1518,2089335797133173826439968242941962),(1519,1139544860774793372),(1520,13651113095330943262802),(1521,15369437304),(1522,1878064824006098994),(1523,576487143736950822),(1524,11437499272096421175334),(1526,29922832695026112912244742),(1527,12953518253),(1528,128107534688406),(1530,1612345848116092966),(1531,599229175598864247485581377675),(1532,100062000963623),(1533,21270183481367067735327128900281384994),(1534,109412029912708484048576559),(1535,981847947598389338),(1536,13651113095330943262770),(1537,9335174031210079281335),(1538,70372435369998),(1539,576486593645559822),(1540,8590319638),(1541,70372435550233),(1542,4722830383871055749134),(1543,9298140903428007329856),(1544,463919145969459214),(1545,7563957791726800871560),(1546,85768349900827),(1547,391843957598208014),(1548,562985691509047338),(1549,1089970077414260850),(1550,837768498281513018),(1551,102264245854266),(1552,1139547061408858292),(1553,864790096045736000),(1555,117660629655616),(1556,995415378779332754),(1557,963872585039691799),(1558,102816753819818),(1560,9150566928848098377817),(1562,75264598406562216347639958),(1564,120410617364618),(1565,684577383084515351),(1566,119856431898714),(1568,623958354122931086016337428524),(1569,9298248963432396005392),(1570,139104597254357),(1571,16980541617),(1572,819718361281486902),(1573,102816216883354),(1574,117657408643158),(1575,1121502421899878560),(1576,4722659249284775862294),(1577,995413179554291858),(1578,7969961829223346929810),(1579,65289410570967669760229521),(1580,139104932954293),(1581,53332488683585),(1582,1558304301117038618),(1583,1950155954020950072),(1584,990912328639144093),(1585,73148055839996933675049160),(1586,13355929156955920621615),(1587,11326751249810657181730),(1588,436884901674221593),(1590,125906430140503),(1591,16644178040),(1594,138546787344459),(1595,1103483076057931942),(1596,1089954680358510679),(1597,8929061902373466046630),(1598,76472675432724834878128272),(1600,136902150955161),(1601,7121262966551994310710),(1602,65288783476248604570755208),(1603,2596433185703174020308357112676381),(1604,616555801939071663091001532552),(1605,1441205211435073592),(1606,134703127896240),(1607,9298276039463032750258),(1608,120406858768467),(1609,13208386729564038815782),(1610,106115154485424),(1611,138548129792097),(1613,1612345848116207654),(1615,138546787311687),(1616,972895730435014790),(1617,4036603678768488501333539082732380446903304226),(1618,16979959925),(1620,1116991675178483832),(1621,103372086783084842814472214),(1622,9298249001915302977622),(1623,1630361895557619754),(1625,995384038738034832),(1626,136902151168173),(1627,968375087236792473),(1629,16980345005),(1632,13651113095330339184727),(1633,15839133801),(1635,76171477310752275358351477),(1636,124806650757288),(1637,12550815787),(1638,8412557571359201657000),(1639,1094498966211616915),(1640,1099011914909573335),(1641,1094495120471548039),(1642,123615100178949695544115210),(1643,990912328102273181),(1644,106115221364881),(1645,1932092074401251350),(1646,1094477526137757831),(1647,8154424767462272884882),(1650,70373710807054),(1651,1094495120404078731),(1652,810742502202212376),(1653,98967590600810),(1654,1026919682631098536),(1655,119857236893723),(1656,1288149350664855566),(1657,1292596872448065586),(1658,1139547611231748280),(1659,119853948862539),(1660,3357573160184586780686),(1661,98967590600806),(1662,3800277003555106373646),(1663,1630433370859986986),(1665,1116992771199459367),(1666,3948013091778749390865),(1667,8966144560948835467414),(1668,1094502817254269129),(1669,183623408468015),(1670,1504258906229653551),(1671,1396163716999208998),(1672,3367548648892260790728930442054176270729756678),(1673,1139544311555645621),(1674,11437247068317056942099),(1676,134703060787329),(1677,26391433494550),(1678,19193520150),(1679,19194372143),(1681,623987674079140805354408018065),(1683,1621353597059670056),(1684,14942159963120948363279),(1685,576519582752784426),(1686,16711983320),(1687,11142653108091565236238),(1688,921139219441970303187357696050),(1691,1099011913835569335),(1692,972895731106341011),(1693,157233317101585),(1695,122408351372412926619615298),(1696,11806461196059701379097),(1697,123315045737123898500644930),(1698,67798335417630530421870603212197265474),(1699,828762947891437703),(1700,102816485163155),(1701,123617129618052973334986786),(1702,7896048723000072126550),(1703,282280555275775397087943393307),(1704,576517933821083686),(1705,6490985156112635803111942389243952),(1706,1914089222441812010),(1707,4722884455657577725994),(1708,12470512453119216607250),(1709,14351864159359312551942),(1710,68723839295544),(1711,562999985562935343),(1712,15052993570294253289538),(1713,170157800778040553344717729201773397532706),(1714,9335151504965135564994),(1715,8966135553199758000274),(1716,117656402239574),(1717,64684652625860011387723862),(1718,2028404386283927211470834052063238),(1719,14351864157160289263626),(1720,14362476630),(1721,139104933011676),(1722,139102986641621),(1723,4722884429816101527578),(1724,97315369525304),(1725,157233853874183),(1726,106113409359929),(1727,108816532174561988472799270),(1728,59485386955573298366970991795922845730),(1729,136902151151776),(1730,53330676514872),(1731,157236270161967),(1733,950361788171845811),(1734,2028404388097315963414624241598479),(1735,626472924550667999259517182118),(1736,91284451747277604525563918),(1737,9150404801458388541468),(1738,9298276025712023183453),(1739,8412557571358731862170),(1740,563016480385097815),(1741,770141377353924622),(1742,216198623187353617),(1743,9187527987488173162550),(1744,1693423836756484184),(1745,1048598),(1746,4722884447410435317786),(1747,13208332681419566800943),(1748,65288783422201560281809041),(1749,960671696029278924051612762146),(1750,222849156487367541195838472207),(1751,2028481147634597923318648470061062),(1752,138548129833057),(1753,133050571571297),(1755,995398333932773533),(1756,576496490189807633),(1757,9187577548526832779416),(1758,68916594038347704447410317),(1760,157236001628185),(1762,4722803382617142648891),(1763,9335079438573729497245),(1764,1121496924475826199),(1765,1026919683100909713),(1766,164713282643592123120496317047152742703138),(1767,13651730146204790177842),(1768,73145768047355095379828783),(1769,576514084724989977),(1770,15369650290),(1771,9150404794861318774800),(1772,792356585258722914493996171311),(1773,7158165463545855164550),(1774,8412544060560386654376),(1775,864770297587687439),(1776,10134487087),(1777,12765709907790813421594),(1780,1026923531458674856),(1781,123314123386407213708361757),(1782,119855358115907),(1783,1012665177679282903948303024157),(1784,117660630130774),(1785,4612231017210392879133),(1786,136904768684089),(1787,806214706070511642),(1788,846853145309220565352855535689),(1789,4722848401019082498074),(1790,235851351547918),(1791,6491118844266153752437046743785486),(1792,91276150149420264703877134),(1793,109416531080383256718598160),(1794,981902378725490711),(1795,16617195854582279560451134473835200518),(1796,133603213615276),(1797,576514084724908058),(1798,6383294111765278867592),(1799,599228873367202145806009942063),(1802,9297978721614217019446),(1803,837769592356388891),(1804,139104597155997),(1805,55617266144289887205113992),(1806,65288783485260751829147798),(1807,16980336845),(1808,235851351547951),(1809,122406174435908355400884239),(1810,1121514517064655001),(1811,136903627448473),(1812,118477903405421912725274630),(1813,166029410197518),(1814,16616688747294119177346791548467208202),(1815,65288783476248604570755222),(1816,55616823422429918951276689),(1817,1121529912375025817),(1818,13208337187767973240879),(1819,1612345298024849446),(1820,139104060399773),(1821,1783493629475127340),(1822,123314123386407214983479362),(1823,1135026959979126877),(1824,9003105606937009922230),(1825,71635238106271946609098888),(1826,1139547611231355049),(1827,4722848424658582560815),(1828,11437823592292419944470),(1829,1121529913448792245),(1830,156546505898354161178027518096747805097990),(1831,4929100957977402257311998371430447),(1832,576519582685814813),(1833,9298023757610490724416),(1834,1026919682966642856),(1835,12765984654306117902394),(1836,108203104088588605979025455),(1837,576517380843634735),(1838,157234122432526),(1839,1089973926376144939),(1840,106111194562666),(1841,4722911482202741727288),(1842,10552519497144876220463),(1844,9150454354255946252408),(1848,532378296750379157181982376025),(1849,12953264273),(1851,106114483200145),(1852,9150422813660022513722),(1854,106394622395774244099989596),(1855,1139547609419407541),(1856,9298275989428407902297),(1857,9298140883638878478424),(1858,10552240255272455888924),(1861,10552501459652729757722),(1864,981863889644150799),(1866,7707939646129764596837884078243900),(1867,481935743770640398),(1868,136903694672041),(1869,6789212565475876470904),(1870,626472924476817994559859818664),(1877,968389380955103382),(1878,9298276039463033053394)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576540,get4 s2576540 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576540 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a52541cad71505 0x121c3d84ad784c6 0x206a56fc7a91952 0x27fc2934aeb9016) (w 0x11f420783990ae6 0x4f462e49ff88f2 0x244f38a609643 0x265400988811bc2)) (q (w 0x29ea004c07d0052 0x27fa009c38506f6 0x4344b549958a12 0x7560f581d492d7) (w 0xa1438289f3191d 0xa145068a1683d7 0x28360868a0e93e7 0x2ea438c4a7b8506))) (q (q (w 0x28cc6a18d3f1586 0x283a5afc52b1697 0x1614085847916b2 0x2d6641a88311046) (w 0x2d623c9c10b0f25 0x26525acc4870902 0xb4416549958216 0xd6c19e881896f3)) (q (w 0x2da25dec5b50b0a 0x36a25f5c2cf01aa 0x83c6cb4bf385fa 0x321c3b44c258662) (w 0x1d2c3ab87490eba 0x321c45147498ec2 0x2124446878710ea 0xa0c0d14c2f8f6e)))) (q (q (q (w 0x153a619c331065e 0x30944ab82fd008a 0x38745f98194808b 0x42c081419585fa) (w 0x121c23c82648207 0x7540554bf38902 0x40c3a641d594ca 0x11ac13241038196)) (q (w 0x39c085807694cb 0x39e44618c3080ef 0x291261bc0e70216 0x10b43b387690a12) (w 0x131c26283c7081e 0x1dc73c84f314ae 0x23cc30980e70216 0x30fe38e89b713c6))) (q (q (w 0xc523a6c7930e99 0x376c0d781b1022e 0x6c623180130e9a 0x259400e861d0201) (w 0x1df47058bbf14ae 0x23cc309885d10c2 0x187627984c4862b 0x1d3641787351049)) (q (w 0x10a600e80f50851 0x2e9c47483390f69 0x185c34182ed1a82 0x1c646e6835e8f27) (w 0x185c34180a1081a 0x31ae02080a88143 0x12e2638c4f30f19 0x23cc35d8a3315fa))))) (q (q (q (q (w 0x31ce52b80e715fb 0x31fe06580d1141d 0x3282230c46102f1 0x321e21d838d08a2) (w 0x38f2230c4610b51 0x2e0c282860b073e 0x121c5c080fb01ea 0x1e7441688311046)) (q (w 0x1b34358881f1052 0x6740cf85728b53 0xe7c34c860b1933 0x2e045c180fb01ea) (w 0x15242a24c9d8832 0xcc42f584b503f6 0x1efc4548b3b0306 0x1ac43098c9d1162))) (q (q (w 0x2aa438e89e31346 0x133438f88cd1b42 0x1b3428284d1099e 0xeb43474ca191e6) (w 0x2e045c180fb01ea 0x1ac465087b71146 0x133c38f88cd1b42 0x23cc366850509a2)) (q (w 0x2f160fd8bc49943 0x21b428483310bd6 0x3284432886910ce 0x141455489af099a) (w 0x278c47986cd0d62 0xf9c5c34ca18e3a 0xbdc537856f083e 0x3a5452e8cad0696)))) (q (q (q (w 0x1c4c38f89a30e3a 0x21a443088370c2e 0x6d45e28c2085ef 0xbda5c3cc250662) (w 0x14245c38a5d09a6 0x2194431886910ce 0x3284243848d0922 0x23cc38e89e30b52)) (q (w 0x13c18b82af00fa 0x2b22d4c4ff0012 0xf2c03e4bc58312 0x1eac438883b10ee) (w 0x217427f887910ea 0x27ac2a043cb8b52 0x27bc3c58509079a 0x1e2a2d4c4cd09aa))) (q (q (w 0x125409d8749132a 0x16a45198c730902 0x374438589a313c6 0x1f438f871d185e) (w 0x2e1a3a4c3cb0b53 0x20bc41a89958a12 0x30be415882d1062 0x38ea5c3c949170d)) (q (w 0x15042a3864b03fe 0x2e1c42c83cd080e 0x2e1e38e89e30a12 0x1d40da84610bd1) (w 0x38fc3a08461984a 0x1d0a639c4cd1126 0x3286458889708c2 0x223c45384610e7d)))))) (q (q (q (q (q (w 0x2f0c6398ca1170e 0x133426784d1185e 0x23345198aa91b42 0x1f438e89e30e3e) (w 0x17445ac44618012 0x2e1e24a8c2f0eaa 0x1c2c2848de113fd 0x30be240871f1346)) (q (w 0x38fc45685850f49 0x1c4c6178891109a 0x30be248848d0c2e 0x1d9a4cac93f1329) (w 0x15844ca8741178a 0x184033827b1842 0x278c6178331065e 0x26565e184950e3a))) (q (q (w 0x10ec22b845302f1 0x10ee03a810b08f2 0x115e00687430ed2 0x265445f843b0e7d) (w 0x12545c38bc308ae 0x268c4f184610902 0x2403e871f0e3a 0x10ee3a483cb001a)) (q (w 0x115e24a8b590ea9 0x27ca230c03f0155 0x10ee21d807d1bc2 0x39c4ff8b7f1799) (w 0x1d2643a88791812 0x21e400688770a12 0x21d438f89a30e16 0x37ca1e5c3cb0876)))) (q (q (q (w 0x265643e877f1336 0x13fc21d83cb0fad 0x219c28482f68797 0x121c246849110ca) (w 0xcba17bc99b1466 0x29ec0d842838506 0x1a5c20c85928877 0x20e4427885304c6)) (q (w 0x10ec619832f002a 0xf2c38f89a30012 0x20c451888348b27 0xd7c10f835a94f7) (w 0x134445888591882 0x2aa447488dd0d06 0x29ee53d86171466 0x2d7a2c9c4ff0b25))) (q (q (w 0x28c457c85b705d6 0x1a0c38f88cd0b0a 0xa0c3d64b598c2e 0x2402141c5930796) (w 0x12d453943cb9676 0x31942a3890d044a 0x229c17382eb0a12 0x29ec71f88350f8e)) (q (w 0x278c40e83d91162 0x28cc2688aa90e3a 0x345e38bda896b 0x2f3253dc2830b27) (w 0x13440504b5f990e 0x21643a3809b099e 0x20d444e881d0f8e 0x23cc5548a330c26))))) (q (q (q (q (w 0x67453a87988143 0x2cdc5254b878336 0xeb425984b1170e 0x12c6132846d08d6) (w 0x12ce42c8b3b0135 0xe84525c3cd1a15 0x380c2f54b3b902e 0x20ba5e2c9030496)) (q (w 0x21341e54c2f9c9e 0x98c59d8a850f76 0x1c142b3800d1ace 0x1c7c4668da10c26) (w 0x99424388f30d42 0x52434743cb80fa 0x29d420383cd166e 0x22841028d6704c6))) (q (q (w 0xf2c3db8849102a 0x1a84382804f001a 0x23346d088f30d62 0x28cc26884cf0e3e) (w 0x2403e8265090e 0xf2e38785e88293 0x2f1c542ca0f179a 0x28cc2668aa9103a)) (q (w 0x1f447986131b0e 0x140c3d14b378506 0x51c57e4b3b902e 0x103c6c38b3a95fb) (w 0x29ec0a48c3717e6 0xa0c03e88f30c26 0x29ec0a48b370012 0x292c40b41498506)))) (q (q (q (w 0x292e1cc88f30d42 0x2a253dc50315f9 0x2ea41af4afd810a 0xf7c3d286930b6a) (w 0x1a0c2698af91472 0x124424686170e26 0x9ce139807c966f 0x15cc2c583ad1711)) (q (w 0x23cc35884191706 0x2f3259dc71f1346 0x9945c4c10d0f8a 0x141426784d11676) (w 0x2430b86c7055e 0x142405988071022 0x27fa59dc815102e 0x2cec2408aeb186e))) (q (q (w 0x268c38588f30c26 0x205c284879b0e3e 0x327259dc819102a 0x9cc59d4c4187a6) (w 0x1602139c2830292 0x1e6c59dc2870f8a 0x1f44798e210e0a 0x526141814904e6)) (q (w 0x150a139cb3b0361 0x1334102850913d6 0x1c74519887713c6 0x21c441d8b5910fa) (w 0x21e440688750f56 0x88c3da49eb890e 0x2ce457c85b70bba 0x1a0c26e8585067a))))))) (q (q (q (q (q (q (w 0xf9430b87130e0e 0x27ac03e4b3b9466 0x524004882504ca 0x12446b149eb8506) (w 0x2d6459c8af90e2a 0x31ce30b8683067a 0x1c7c4d1870b0e91 0x21d403e88770a12)) (q (w 0x5244f58b8910f2 0x2d2c3488df88e93 0x137457c82491752 0x1a0c2438a331672) (w 0x27ae47986b10c2e 0x16dc63283571519 0x17ac2c185491cc6 0x185c38384870bd2))) (q (q (w 0x2a36102871d13c6 0xb9c17582451735 0x2b9438c89ed064e 0x21f443b8205151a) (w 0x28cc30a84cd13d6 0x1eac438883b0bde 0x2d2e2438567101a 0x20ec3da8bf511c5)) (q (w 0x2d2c03e48e38f56 0x21d441282af04ca 0x235c11988e29697 0x13741ad82450492) (w 0x21c419e8b3915f2 0x1c7c38586170d06 0x28cc1f285ef0c2a 0x27b41ab8be691c7)))) (q (q (q (w 0x32dc16682630382 0x1d7408582d1040a 0x21f443b8b3f05da 0xabc51984cd11c6) (w 0x21d42b38009104a 0x16d469f85de91c7 0x2ce457c835b1752 0x185c3898683067a)) (q (w 0xc744f645b58922 0x2094507826310ee 0x1eac438883b0012 0x23cc30988e3186e) (w 0x245a5880d00fa 0xa0c0a4874911c7 0x1bc0068bf68293 0x1de426688e08507))) (q (q (w 0x14245368a330b16 0x24418882d105e 0x2441885850292 0x17962f2882e8e93) (w 0x42c23c840f105a 0x121c24a88230eaa 0x20d42c287490902 0xcc23a4c0091062)) (q (w 0x2d6442d48e180de 0x1a5c0cb86810d4e 0x131c6d0890b11c2 0x185c2668707098a) (w 0x1d240a4807d1466 0x30cc14183309713 0x2d64353428393e2 0x1a5434b81970d02))))) (q (q (q (q (w 0x118612e84609737 0x2fd660d874315de 0x331c62184611d01 0x2f0c5fa8571137a) (w 0x132c263840f099a 0x184033826304f6 0xcc4197820f00de 0x1d245c4871f1346)) (q (w 0x1f4141843b0292 0x20ba030c1490012 0x13344d189e30c66 0x20c4519871f0e3a) (w 0x183452f4461905a 0x23840d2832e8e93 0x133426284c71216 0x242e0a489f11466))) (q (q (w 0x14243b3810b0329 0x98c0728ccd0ae6 0x120419785a7127e 0x153a072c71f1346) (w 0x30944ab82fd0082 0x133444b8aef1b66 0x11445f419589e6 0x13cc0ca80e5111e)) (q (w 0x132c263840f08a6 0x125424089f10012 0x242c141843b11c2 0x11603081490012) (w 0x1334262840f0bc9 0x20d422b85851466 0x20b438f89a31062 0x3960738bda80c3)))) (q (q (q (w 0x2d620cac0450b25 0x22b2141c9bd033a 0xa0e14183d91aae 0x229c5ba8af91ac5) (w 0x27aa22bc7b7102a 0xa0c40c88b10f7e 0x11a41b783ad08ae 0x1ac43418a3304ca)) (q (w 0x368438f89a311e6 0x216a141c6170e0e 0x654141842f1736 0x1314263840f078e) (w 0x1f42578a33099a 0x524004804500c2 0x20645f08816832b 0x2ef42ef833d102a))) (q (q (w 0x11f42d889868507 0x1db4284810b0b16 0xa0c45388b1115a 0x132c263840f099a) (w 0x185c38986830902 0x153e38f89a30e16 0x143c2848c73102d 0x26f42b6819d06ea)) (q (w 0x21443df85b48b27 0x115a2d8c819112a 0x15b42c983750a1e 0x12445de82830b62) (w 0x268c30b87130d06 0x27a445642838e3e 0x164e45388b107b2 0x42c38a833d1cf1)))))) (q (q (q (q (q (w 0x103c2628bf3099a 0xf1c2c985b10506 0x125438e89e30a9e 0x654004848704ca) (w 0x524022806100fa 0x18cc3b340618012 0x29920cac7650ed2 0x2f6a2a7c0e70216)) (q (w 0x6542a785938f8a 0x131459f840f05da 0x5242308a33099a 0x1c7c4d188f30d62) (w 0x114030871d13c6 0x30fc45f41958012 0x12044b58bdb0216 0x2fcc279807688c3))) (q (q (w 0x153e2438265098a 0x121c24a846104c9 0x1840228009032a 0x115c61340458292) (w 0xeb41b782650742 0x1c1c3588da108d2 0x185c4798a330d06 0x7ac03e8265090e)) (q (w 0x24262840f085a 0x2a7a030c149008a 0x11e403b870509da 0x121c3098265085a) (w 0x13fc51988f30902 0x1842668149008a 0xf2c16440618012 0x39c59f82d1098a)))) (q (q (q (w 0x23cc358826508d6 0x103c00484ff085a 0x2de459f4077898a 0x1da0cac1a1034a) (w 0x13142168265090e 0x524022806109fe 0x10b42a740778012 0x28cc309848704ca)) (q (w 0x13fc03b84cd11e6 0x240a4804500c2 0x14dc02183c4808b 0x383c5be84788087) (w 0x1f45198481090e 0x186099815113de 0x1de3d68aa910b5 0x52603b814d1d05))) (q (q (w 0x208c42e82f710d1 0x10ec0a484871a9a 0xc5c0228009055e 0x20944ca88788293) (w 0x544030843d0b52 0x1140048149001a 0x2fcc61b826480c3 0x2d6443e4149890e)) (q (w 0x209441d887510f2 0x185c38384b51b42 0x99461b859283d7 0x184c0f584870292) (w 0x18403e8b8711e6 0x18602281330012 0x1e7c1a884e50e29 0x56436286a710b6))))) (q (q (q (q (w 0x1de20f5c15502ae 0x1e2217bc83509ca 0x29cc10283d914da 0x28a451982f7130a) (w 0x54c21dc07d05ef 0x65c59d443d8266 0x216c3cf86810d2e 0x10ea0cbc79b0d4e)) (q (w 0x4cc21e8197029e 0x1e143bc414f83d6 0x65e4028835105e 0x20741ec898514e5) (w 0x103c03e81970506 0x240998b7d17e6 0x28bc165419782a6 0x6843cd885b0f3e))) (q (q (w 0x25ac0cb8103034a 0x121c24a82650026 0x1840f5814f0902 0x241a030c0450012) (w 0x32743c341038432 0x13544d7878b0efa 0x137c214414f899e 0x1dfc42e8a570306)) (q (w 0x184c0a7883b0f56 0x1c7c4d188f30d62 0x2d7a0a7ca3307ca 0x36840a7819796fa) (w 0x13c0a886170e0e 0x133c620414f8266 0x382c35886bb1346 0x23cc38f8a330832)))) (q (q (q (w 0x1a5434086971246 0x1bcc3d681b10d4e 0x1140998009029e 0x13344758b3e829f) (w 0x53c06880cb1466 0x248a0a7c061008a 0x2f425c41a18362 0xc5426a8a570d76)) (q (w 0x217441b877d11e6 0x6840a8819703d7 0x1140998009055e 0x12442468495090e) (w 0x11e40f54197829e 0x65c06580d3029a 0x12040228133055e 0x12442468495090e))) (q (q (w 0x250c0ca414f829e 0x295c51980e7099a 0x55c0ac81a1090e 0x1140998009029e) (w 0x317c368406180c2 0x8145468a72829f 0x1bcc3cd879f0d2e 0x20145fe8830832b)) (q (w 0x2f6a0cbc82f105a 0x11463f813316fa 0x1ac478406180c2 0x34c21b81b103d7) (w 0x241428a2b1576 0x6c63828061008a 0x3992141c4b3114d 0x75404c8c1f178a)))))))) (q (q (q (q (q (q (q (w 0x2cfc168807d059a 0x19425880e7185e 0x6546b3804f00be 0x2e1c38285670506) (w 0x1ab40998e0b1552 0x278c2f786350cb2 0x1334390869f0e3a 0x23346d08b4b1466)) (q (w 0x994243807d0e3e 0x160c4758e628507 0x34406580d30afa 0x2413287050506) (w 0x32e0d88061008a 0x2a40bd81210595 0x2df4131818903aa 0x1e4c53a80a10eda))) (q (q (w 0x21641ec84cd099e 0x17c032881d114e 0x2aa451982f71ca6 0x4cc5c38e0b00ee) (w 0x2df4542405f80fa 0x17c0998a33099a 0x2402281b111c6 0x292a02fc0cb00c2)) (q (w 0x18d461b847d14f6 0x18447180cb0bde 0x17c24081b100fa 0x17c006827280bf) (w 0x32c38280610012 0x1960688cce80bf 0x684073848715b1 0x28ac0ac89f3097e)))) (q (q (q (w 0x17c38280450012 0x1a044f5407780c2 0x216c3cd879f0d2a 0x12bc099843d170e) (w 0xf2c50740a1890e 0x1304207846b01ce 0x1ab4266819500da 0x121c099871f1466)) (q (w 0x1142b3805f0142 0x1f413280610012 0x1d5203bc00900ee 0x125473c8a8b07d2) (w 0x159408582431466 0x255c2f189fb1a12 0x130402884cd09de 0x26340d2806d02a6))) (q (q (w 0x10b45e88cd11456 0x19400480770026 0x114030870500be 0x1162848cae8027) (w 0x3932028c00d1865 0x120c4b2405f883a 0x343418f84070792 0x302407a80fb0bfa)) (q (w 0x226442a87c310d6 0x23cc35088af009e 0x347c5af404f914a 0x23cc309887b009e) (w 0x206a027c0130d9e 0x13c3f240619b0e 0xf1c686404f8026 0x22aa036c86b17ee))))) (q (q (q (q (w 0x98c2b980778a12 0x39c5e68a0f081e 0x22bc367806d1a3a 0x268c47986a10c26) (w 0x1b645287e50e3e 0xa7413484130ae1 0x2b0417783df0d32 0x1f0c0778d0d080e)) (q (w 0x268c350889910aa 0x184c68e80990e3e 0x39468e40a191e6 0x1f94479861300da) (w 0x235a027c04f0026 0x1c640ef82451386 0x17bc30a831d1b0a 0x1f9444c88550f86))) (q (q (w 0x13c27f881b0ace 0x4c0048833055e 0x13c42b8050809f 0x184c03080518026) (w 0x4c3f2887b11e6 0x2845e7826480c3 0x39c0a181df048a 0x30240c18d850e32)) (q (w 0x14440d8099063a 0x1f0c15788f30c26 0x24419889910aa 0x22bc45287e5009e) (w 0x3432028c0610026 0x21ac479806d8d42 0x43468340a1914a 0x10cc26583c70142)))) (q (q (q (w 0x226c3f2805100c2 0x11f2027c04f0026 0x10c42c04037806e 0x5645fb4051850e) (w 0x4345e74061801a 0x32e1eb84c08143 0x3461bd837708ed 0x3961c883ef1545)) (q (w 0x276a086c3bb0751 0x32c51e4121885e 0x54e28486d28197 0x33b20cac9e50579) (w 0x114451e41a184aa 0xdec00a8bc88363 0x27d43f541d586fa 0x22b462e887c84e7))) (q (q (w 0xa763d08c5c8507 0x2644168cfd0fd5 0x1fe407687628597 0xc560a384b885ef) (w 0x33e218ec0ed14b5 0x90c675800f040a 0x396c45043bb84b6 0x3b453543c98ffa)) (q (w 0xe2c1c684f88797 0xfbe12d8c4e87af 0x301a209cb1f14f9 0x2e7c58544298396) (w 0x256c2248405080e 0x1c743de8aa90d16 0xff454d443b8bde 0x18d44b98901087b)))))) (q (q (q (q (q (w 0x115e26685ef0e3a 0x256c57f4461926e 0x26b443d871d1b0a 0x11844378825067a) (w 0x2212230c937099a 0x361c03e429d853a 0x317435e863508ef 0x12c60a384cd110a)) (q (w 0x1ec222bc4570be6 0x12ce1f789811b06 0x1f425ace470fe5 0x14de43b88750012) (w 0x6342b28b71004d 0x9e1fa83f304be 0x28742a7c4f9187a 0x21bc27e85370e0a))) (q (q (w 0x118422b886f0be6 0x25cc21e809a88af 0xc5c2f7871d0c6a 0x133449b809b90fa) (w 0x25ec04d443d88ae 0x118622b809b899a 0x13e429bc027192d 0x222c27e8705143a)) (q (w 0x10f622b843d08c2 0xaf222bc4310515 0x2c52230c2e1038e 0x15f62208405080e) (w 0x15e22c9c0cd0e49 0x1af4283861515ae 0x51c1e68c5d0dce 0x15e418284568b53)))) (q (q (q (w 0x115e55985cb0aee 0x3aaa2d8ca3310dd 0xb6c46b45b5986a 0x12c6258886e8bcb) (w 0x10f425885f306d5 0x18ce2408aa68963 0x2a7a340cd8710dd 0x22b43828695963e)) (q (w 0x133462d88348d2f 0x10f4258888b0902 0x14dc258809a8d7b 0x13f444584f90d7a) (w 0x26e21e84590962 0x25cc3d18b930f11 0x39c160443d8e3a 0x184c21e840f08f2))) (q (q (w 0xe9c47f42c191e6 0x21bc6188c5a887b 0x2c843c044b1904a 0x4f419d89308a6f) (w 0x22143c08cf7040a 0xb064be82c08d7b 0x1dfc43b833b1bf5 0x1f467782c1104a)) (q (w 0x2a6a160c97d099a 0x1602362c88519ee 0x1b3e23c8bc9019a 0x1b3c07381491189) (w 0x1c1418a840f08f2 0x25cc30986c51466 0xc5c266871d11e6 0x1ed42ca414992fa))))) (q (q (q (q (w 0x1b4e1ad8339066e 0xb74097810b0fe5 0x62402086d305a2 0x1a4c39c870110ea) (w 0x30c424684050812 0x185c519868b0e0e 0x17442b384cd0bde 0x21ec3d588711076)) (q (w 0x21bc4398b1d0756 0x25f404d8149104a 0x251c0c041498582 0x1b4e03a87ac8583) (w 0x2d8a373c38b0fb5 0x2cf45ef4701821e 0x26c0a485990e0a 0x15e421887248f0b))) (q (q (w 0x2c745f8870516ee 0x34b432083170f0a 0x26c0a485990b8e 0x22142d4886e8293) (w 0x17dc2d48e608e4b 0x16a639285f710f6 0x21d23c2c7050aed 0x1aec18a8877096a)) (q (w 0x16a401484b591e6 0x1744266807d0e4a 0x26c0a48785081e 0x14e44e285648e4b) (w 0x1ec42fb8ca88f0b 0x1b3e38286ce8f27 0x8144e185f71109 0x21ba3cdc31700fa)))) (q (q (q (w 0xc543cfc87b0bee 0x1e6c120865112e6 0x262c4bf80990396 0x1b3c207807d096a) (w 0x27225ac317099a 0x9662c08b7704b2 0x1e7c18a814716cd 0x39c04c8259081e)) (q (w 0x1c144f3807d14c2 0x178c2d084b50012 0x52426687250a3a 0x3b40c342598136) (w 0x1fd43af81470132 0x16643828456830f 0x26c18b814904b2 0x96635e88268293))) (q (q (w 0x1f412c897d1559 0x25f42d884cd0292 0x9660a48481099a 0x1f42bb820517b1) (w 0x23744f1840f0b06 0x221467b871d0f46 0x209c24c875f05da 0x120426688811112)) (q (w 0x9644be84f70292 0x25f41b543158136 0x12c218ac149062a 0x13dc18a88730932) (w 0x52404d84cd04b2 0x25cc29b888484b3 0xd7a18ac4cd0e3a 0x95429c44579732))))))) (q (q (q (q (q (q (w 0x278448681d70f62 0x1ae45ef89dd0b42 0x24c462e8343067e 0x33dc1ee83f3027a) (w 0x1b9c27d87810f36 0x1f418a87af110a 0x52422c85d1099a 0x61a18ac09b04b2)) (q (w 0x61e03e86c50d6e 0x1c144f389bb0f61 0xefc23884cd030e 0x13dc4408499072e) (w 0x9640a48459062a 0xdac0a441878136 0x96c7344315830e 0x17dc5ef87850b42))) (q (q (w 0x1b9c04d8259062a 0x52422c84fb07e6 0xeec2b24315830e 0x16a404c85e30b42) (w 0x12b41df847106d6 0x52422c85d1099a 0x96404d807d030e 0x26c49f84f70932)) (q (w 0xdaa0c3c149062a 0x61c43d886f0bee 0x11645ef41878292 0x5240c3809b0b32) (w 0x96449f8b1c84b3 0x5240c3849b0136 0xe1c1c484f88137 0x5242cc8a9c8293)))) (q (q (q (w 0xddc1c481d50aee 0x26c1be838506f6 0x17e441a409b862e 0x1dca0c3c9751166) (w 0x1de212cca55050a 0x27ca18ac82f158a 0x263a01bca17006e 0x2934456436b81da)) (q (w 0x104c45643bb8f1e 0x21f42fa88248827 0xf3458087888963 0x26421444b5896e) (w 0x1cfc0e5872e8a6f 0x16c669c8c548b53 0x1ade58a814118b9 0x1e8c201840f152d))) (q (q (w 0x123458a46b9879a 0x22444558b370d7b 0x60c0a086b90f76 0x101434f861301ce) (w 0x30246f684810766 0x118c519872111e6 0x84a362c0990ace 0x1412367c07500f2)) (q (w 0x25cc36384b70afa 0x2ba225bc62d0c56 0x15f623c847d081e 0x13fc035814d0345) (w 0x1e8c442406b91e2 0x1e8c362882e8e4b 0x103c0c387250d2e 0x133403e8705153e))))) (q (q (q (q (w 0x2e820c3c705143a 0x30346b7843b0696 0x17d440388110f32 0x205c74b8145103a) (w 0x103c497443b899a 0x1fa42be85b50902 0x12dc68e80e70876 0x203c04c8e970282)) (q (w 0x205403e83cd0bea 0x205c408881d100a 0x26c2b384cd08c6 0x10ee0c385af0e0a) (w 0x183c5e08263137d 0x103c38f8a7d0b02 0x209c44187f50e4a 0x16c71644b78e0a))) (q (q (w 0x1eec44887fd0792 0x1e8c51c84b91812 0x104c53e8b9f081e 0x25cc4ad86830902) (w 0x1c7430b8a331bda 0xf34073857c8793 0x120441780991b46 0x24dc25b8a330792)) (q (w 0xf261eb84cd00fa 0x1aa209cac71405 0x28ac2098037021e 0x61c21d83c9050a) (w 0x319a01bc70509fa 0x177c13c852d044a 0x160c14885b914de 0x98c05d8579191e)))) (q (q (q (w 0x1c1c3078909057a 0x1c7c16e81cb12b6 0x9643f9871d0c2e 0x159c266887b0fae) (w 0x21f43d58871143a 0x12c443a8825101a 0x3cc07c8622830f 0x2642398c090306)) (q (w 0x5840e588f30c26 0xcb212cc7ab1076 0x3c1a685c315ba 0x28ac52a84131d32) (w 0x1f5c12c87f3050a 0x61c1e184f907e6 0xdc40688750962 0x13f404d8705143a))) (q (q (w 0x1c1450e8694806f 0x205c40e881b0be2 0x12e20c3c09b099a 0x1c844b988d111de) (w 0x90c03e80990e3a 0x25ec27c83f30f0a 0x287454f840f07ae 0xdc26681870e0a)) (q (w 0x13e40138c1e830f 0xc7439d4259901e 0x1d0218ec7f50ebe 0x120420480e70d72) (w 0x1a7c18e8a331812 0xcc218ec0990e42 0x5a40e580ed1b36 0x12cc44187f50ebe)))))) (q (q (q (q (q (w 0x26418e8db11902 0x9c64084cd00fa 0x1c1450e825909f2 0xdc27e81870136) (w 0x9c4f388da804f 0x61c3828a1d04b2 0x9e01b84fd0136 0x90c12f8e911819)) (q (w 0xf5c27c83f30f0a 0x28743eb82530fe6 0x21ec2f8870510ea 0x26c013880d10fa) (w 0x153c4374187806e 0x9c0c38705143a 0xcca013c4fd006e 0x68c196403783f6))) (q (q (w 0x2e140a88905029a 0x5460768d1c829b 0x2f320c3c18b0625 0xb7450a41a38222) (w 0x114c22c8a7c84a7 0xc7661d82b884b3 0xcce229845f1a6d 0xa21a6c7cf0eb9)) (q (w 0x101435e43c98be6 0x101c62e80c10a0a 0x185c47986c70d76 0x1334231881b0f46) (w 0x24d440b880f1022 0x205c3828b2487af 0x133449a83d70b32 0x26c40680270ace)))) (q (q (q (w 0x2034728877687af 0x203c40d85f7102e 0x2ccc39844138136 0x26c40784130812) (w 0xf04013441387ae 0xd4a21dc3d70826 0x2dbc49044738542 0x251c68e44b1963a)) (q (w 0xc5618a88248967 0x2a0225bc5f91589 0x27ec2c0867301ce 0x13343d1840f0bde) (w 0x1e3456288aa8973 0x13f62d8858089f3 0x153e3c08ac51109 0x29fa2daccc304a5))) (q (q (w 0x1a563d18a33081e 0x24405d848d0d1d 0xaf42958505012e 0x94c366823f1212) (w 0x1a1c34488d30cd2 0xb740e5835f0d06 0x1fd434a87fc8d2f 0x16d431746b98fe6)) (q (w 0x72c34b8bbf0486 0x22443c488a10132 0x13e42a786950f76 0xd244d944f99bda) (w 0x1a1c329835b0482 0x3cc2b2852904a6 0x12cc121824901f2 0xb7404c81cb0d2e))))) (q (q (q (q (w 0x21dc43d887510de 0x13e443887ab0efe 0x1f46f686b9062a 0xf7426686e712fa) (w 0x1c1459e84fb07e6 0x3b42594315804e 0x1a0c469822e89f3 0x5322a7c2dd06be)) (q (w 0x10421e80b100ea 0x3b43a087670312 0x153c25982430496 0xb7403e88a10396) (w 0x10f436980b0829b 0x1d740c480410862 0x39c076873913f6 0x153c25982430496))) (q (q (w 0x53425c88750396 0x2c744be84f705ba 0x1f43828027127e 0x178c6e58564829b) (w 0x1d142bb858116ee 0x28cc204840f0902 0x21ec45588890f46 0x24fc4be84cd029a)) (q (w 0x9c3828d13062a 0x123435b414d8876 0x1c745198973080a 0x1fdc3fa87fd0f46) (w 0x118c0a687f31002 0xeac4be8567099a 0x9c18a893f163a 0x103c5e389fa829b)))) (q (q (q (w 0x20ac266882f0f46 0x534412897d09ee 0x1d7a0a6c027062a 0x1c94437431589f2) (w 0x153e0e584f88973 0x37a22dac8a10ece 0xfcc3c2825b04aa 0x1c1412c8d1309f6)) (q (w 0x10ec0a68027127e 0x11d41e6857c8d2b 0x7cc16883c50b6a 0x157c2b0809d06c6) (w 0x24fc2f384110af2 0x1a520f9c7051a26 0xc7451f44758dce 0x39f43688673172e))) (q (q (w 0xd3218ec0990972 0xb4418e897f03e6 0x15d42f3856106c6 0x98c38284fd081e) (w 0x1daa0f9c07d0132 0x72c3e783150bee 0x103c18e898b12fe 0x141b181a305a2)) (q (w 0x11c404e821304b6 0x1f404c81f3077e 0x2edc0c6893f163a 0x5a419782630662) (w 0x11d43828d131422 0x1334013814d0876 0x247c11387b882d3 0x62c524843d06ce))))))))) (q (q (q (q (q (q (q (q (w 0x11d427b8b1d02d2 0x9c21d814d127e 0x5a612d81a0829b 0x5342cc825917bd) (w 0x3a720d0c6e7004e 0x24fc25841a39992 0x5342cc81a109ee 0x12dc40d414d804e)) (q (w 0x13344028777102e 0x4a0d0c09b101a 0x127456741f38e02 0x206c40285f903e6) (w 0x204c0d08b1d101e 0x534013809b099a 0x13fc42388f08343 0x13fa028c70500a2))) (q (q (w 0x1440d041eb83d6 0x10f450041f3829a 0x7ac66e83970426 0x13dc03588f1127e) (w 0x9c0d0833303e6 0x17dc407406b829a 0x36dc495891a8343 0xa14013806b00a2)) (q (w 0x300a028c14d0826 0xfcc552406b8e0a 0x204c1eb8ab316de 0x534028859900d6) (w 0x11ea013c09b004e 0x14634688dd01ce 0xddc41089d10bf2 0x4400a8a2b0f2e)))) (q (q (q (w 0x160c2c082630016 0x215c1be837b0aee 0x1446be801680d7 0x210427d85f70812) (w 0x160c2cc885700d6 0x16042bb879704c6 0xe1c40481491456 0xddc1c48011002a)) (q (w 0x9c1be800b06f6 0xf0445840178136 0x14d457140278be6 0x14d41858b9100a3) (w 0x56a035c3c1036a 0x15541cb809b86fa 0x5264a48a910b32 0x5220a6c27d1d35))) (q (q (w 0x100a0a4c5991242 0x11ba0adc3a10d3a 0x305c3fd41eb9296 0x25044f841f390ca) (w 0xc8c2e98c6484fb 0x240c328867913c6 0x1a62185c509040a 0x172a18ac48f0926)) (q (w 0xc7663d82f518ee 0x182a199c2171835 0x23dc0c2434d81d2 0xfcc0bd437d810e) (w 0x129c1cb811d07ee 0x110c060868e870f 0x8c0ed8bd487af 0x8fc11e80b900b2))))) (q (q (q (q (w 0x18d432c81850306 0x16430544138532 0x8fc11e80b90046 0x18ac4698d1d0306) (w 0x104c1ae443b8132 0x602209c68b06be 0x2de0748119016e 0x11d634586591bfd)) (q (w 0x11ee18483031835 0x2c2253ce311835 0x1ec0b9c1730246 0x12de1028a748963) (w 0x2cfa25cc45b1889 0x9c45744fd8bf2 0x39c4a640278bee 0x55c0678c388b6b))) (q (q (w 0x55e0098832819f 0x24da2e9c6bb18b9 0x106425e46958bce 0x308c2fd87b08d2f) (w 0x1cec68288848d3b 0x171c68c869c8d6f 0x20c433587ea8d73 0x20a440f882d105e)) (q (w 0x221c33587f48d8b 0x21fc41f8883110a 0x19ac2fd86c48cd7 0x6dc0dd869c8cd7) (w 0x17ec41046c5837a 0x17ec41646d39082 0x17ec41747019106 0x17ec4434725910a)))) (q (q (q (w 0x1c042a181970a12 0x65e49a8725040a 0x1dce3fa85fb0fd5 0x1dde44385fb1061) (w 0x19ac17f82f50d39 0x1e8637585528f0b 0x826104820109e9 0x13d643f85fb1051)) (q (w 0x2bc23d6c5fb0ef1 0x7c0cc8373083a 0x8ec2348aa10122 0x1964356870b1206) (w 0x8140cb86e90dca 0xc5c27a897d0b5e 0xe8439287770a12 0x16640e840918e02))) (q (q (w 0x24dc49c86af0eee 0x65e6f8897d0902 0x84c030c06f00c1 0x16642f18b5c80df) (w 0x1a7417f891483a3 0x25c42bb82a301aa 0x1a7206ac97d126e 0x3543c245e385fe)) (q (w 0x25f42d785c905a2 0x35649a807d0e0a 0x1322030c061122d 0x155c0308c2d0bc6) (w 0x18649b897d03a2 0x1acc33989bf0ee5 0x2954131840f08d2 0xb4403089710aee)))))) (q (q (q (q (q (w 0x155c0e885c901aa 0x1c144be8481126e 0x1863808df10742 0x132409985b50599) (w 0x6cc0f3806f0662 0x3563808df10742 0x98c0998cf30305 0xcb4198809903a3)) (q (w 0x142406a869d044e 0x160c2cc85c50eee 0x120449b8c590d2a 0x1f4392870112fa) (w 0x2a9404840d580c2 0x159412180d5126a 0x126c6f8819700c2 0xe2c1c683ab077e))) (q (q (w 0x1c144be8481126e 0x18603e87250e02 0x81c04b839d0d1d 0x1c2c11d823f0a4e) (w 0x1ba437284150cb2 0x14241e685410df2 0x25e4ab85ea8123 0x1b1440f8091104a)) (q (w 0x1c9438084f50da6 0x24dc2aa83dd00fa 0x25c49c40d58486 0x17ec41f8091012f) (w 0x1b140ce827101aa 0xf7439284f50da6 0x72c12189370aaa 0x1502048c07d0e02)))) (q (q (q (w 0x277411f85270802 0x1bf437d865911ca 0x1dcc0e580910ade 0x1c04284807d1506) (w 0x25a048c2430e4a 0x1bec4ee8541079a 0x159404882630ade 0xe5c3bb85550a12)) (q (w 0x168c2cc85c10b8a 0x1b144be89370b06 0x18439287010da6 0x65c22c81b08123) (w 0x1a542aa8b6f072e 0x25f449b80610122 0x1c0438286d30d8a 0x17042f340618e4a))) (q (q (w 0x1842a4897d0aca 0x9bc37b4091926e 0x2a1c3b940978396 0x1f449a8205012e) (w 0x1c043bb85090486 0x377c2fd873a81ab 0x196411e81978116 0x98c6e5856f0dfa)) (q (w 0x274a0d8c2430d8a 0x24e42078df10936 0x32bc2b68da7078e 0x278c4db870b0a8e) (w 0x72c11d86510ca6 0x1b140d88a830ee6 0x160c121807d0da6 0x1ddc28485c50b4a))))) (q (q (q (q (w 0x152404886950b32 0x1c044be893700c2 0x171406a8e5f0e4a 0x169439285830b32) (w 0x1842a480910d2a 0x364206ac93712fa 0x1bf432c8635032e 0x2a0c1318dcb0ade)) (q (w 0x17143bb850901aa 0x1a542c185a50b32 0x1842a480910486 0x24dc380872500fa) (w 0xc9a030c6c512fa 0x9ca048c225043a 0x9bc15f40d59732 0x6c65bb85c6832f))) (q (q (w 0x25a0f3c5551479 0x13bc2f542258a12 0x318c21a4273926e 0x1cca1dfc5a3073b) (w 0x1f221ac73b0bf6 0x1f642b244f58132 0x1be03782108b6b 0x16d412b825d0d71)) (q (w 0x13bc27583970a66 0x1844be86d30d8a 0x9842da4211926e 0x13bc27583970a66) (w 0x1844be86d30d8a 0x24d2130c211126e 0x25f42d784c90cd6 0x27fc742877c8b93)))) (q (q (q (w 0x4e44db870b0c26 0x1944329865701ce 0x814481837d0cf6 0xdf628484f500c2) (w 0x24d419681d10661 0xb442e4830106fa 0x89c20885830b9e 0x1c0428482610372)) (q (w 0x1ddc27984f500fa 0x16d412189770e4a 0x13bc27583970a66 0x1844be86d30d8a) (w 0x74649b8211086a 0xe2c1c6814916b9 0x1844be81d1126e 0x155c13983968293))) (q (q (w 0x281c2e3869d0b46 0x24dc0e889491286 0x846030897d1d32 0x1a7c2378afb0805) (w 0x3f431786310d5a 0x4cc55e42278fc2 0x250c2608125078e 0x131c31a853a824b)) (q (w 0x56c29083c70db2 0x19b43bb87250a12 0x5241088529024a 0x1c041d082270ee6) (w 0x252427a897d08c6 0x131a092c93703a2 0x39c099847d15ce 0x18d434f81850306))))))) (q (q (q (q (q (q (w 0x24da0a4c6fd0df6 0x2f84392415b8bd2 0x17ac0f38701081e 0x56c2c185990eee) (w 0x1840928df10292 0x24dc0e884f512fa 0x4bc01980b4824b 0xfc48e81f90262)) (q (w 0x14d474c825d061e 0x1a7468c85e88067 0x13d43f08772816b 0x5264be80611d32) (w 0x100c49c83cd0e49 0xe840a486310d3e 0x37c4380812509ea 0x6144bc84028293))) (q (q (w 0x1dcc39280ed079a 0x2cac49683991272 0x28842e785a3061e 0x3a6409284f50292) (w 0x25f4030853512ee 0x32ec05a4149926e 0x262205ac149126e 0x56e49c813b0f5a)) (q (w 0x7464be80610b8d 0x2c740ad8e970e49 0x24dc0e8853302b7 0x1b4c36284f512fa) (w 0x2d426681251272 0x1b1427a815a83a3 0x133409289390da6 0x16d20adc937016a)))) (q (q (q (w 0x169434e80611896 0x7440ad85330292 0x24d4099897d126e 0x13343928e97028e) (w 0x49449c84f5016a 0x205460687e880c3 0x106423740b59a5e 0x203c3bd8780824b)) (q (w 0x8ba0a4c061104e 0x184479415b8382 0x8465f2871c83a3 0x135c25e83d31c0d) (w 0xe8c1cd897309b2 0xf3438b871d0f46 0x1454287858a844f 0x66c0cf8546845f))) (q (q (w 0x8bc1b7822684bb 0x278c12e84190e2e 0x11ba113c3cd0e3a 0x5fe25e817f0802) (w 0x28c42dc86e11a4d 0x21844368cad1586 0x21a441180610f4e 0x248c6a68d48845f)) (q (w 0x986504872084bb 0x80a139c02d0151 0x24921bec265160a 0x1412083c03d020e) (w 0x12846a9439b89a6 0x31f4057807b0486 0xe6c266886d02f6 0x4c4240885f0a0a))))) (q (q (q (q (w 0x55442e88631072 0x3534016803d0366 0x60431586c70d06 0x208c030813301ce) (w 0x31321d1c37d1492 0xe8c0b5885f0152 0xdf46a6802d007a 0xe8c18481d08747)) (q (w 0x4cc07381810c26 0x100630981d08747 0x184240839b10bd 0x2b0c6b044358d8e) (w 0xd6c435848d0922 0xb44187839b0096 0x1b1c21a812f10be 0x18b431589730d06))) (q (q (w 0x4cc41b87a710c2 0xf40eb815510ba 0x1841d1837d1a9a 0x23c6b744c19046) (w 0xd6c57c834f0c0a 0x28dc41b87a710c2 0x1fc4168830f10d6 0x4cc0c1818103ae)) (q (w 0xd7411185e089b3 0x18245cf81ad069e 0x1b2402b868b12b6 0xe6c269804b0da2) (w 0x120421a86b510be 0x60407984d9025e 0x18441184c10306 0x4cc41b87a710c2)))) (q (q (q (w 0xf40eb87f10032 0x55442e83a31a9a 0xc2452444c186fa 0x2c746ba84a489b3) (w 0x5ac09443b98772 0xe40b280a70772 0x218c41c8183010a 0xdf46a6803d0266)) (q (w 0x100418781e903de 0x1364260886d0746 0x59633b80b08073 0x218c41c85550941) (w 0x21ac4aa85ba83d3 0x18bc46681e983d2 0x18409980850306 0x17a42c1812f0902))) (q (q (w 0xe4093816d0bd6 0x21b46a6803d0746 0xee61be84d90982 0x1204030870703d1) (w 0x4bc0998737089e 0x5b42f485830bd6 0xf41d18039024e 0x1364260886d1a9a)) (q (w 0x5ac1dc80a906fa 0xf41d18039024e 0x1ea201cc37d1a9a 0xf606f816b1c86) (w 0x7a62e282a90621 0x5ac3d4822d0161 0x255438442a981be 0x604251862f10d6)))))) (q (q (q (q (q (w 0xaa409380e7070e 0x20e42c1845b03d2 0x1204030813310c6 0x90c4aa88c68553) (w 0x141405884a10da2 0x17a4266816f09ee 0xec43188390552 0x208c030885f1a9a)) (q (w 0x15ac15c42a98902 0x18141af842303b2 0x11141a782d10d4a 0xf409380031ade) (w 0x15c2ed8b9f0bc2 0x256c04280e701e6 0x60c0c084bb0d16 0x19a435a86d10d92))) (q (q (w 0x10d41cd8a510c56 0x1204154886d09a6 0x4cc41b87a710c2 0x1fc400c815510ba) (w 0xdf46a6803b0072 0x1524411806110be 0x39c01e81288553 0x4cc0c18181010a)) (q (w 0x5ac01681288623 0xe1e01d80b1015e 0xb401e43a38486 0xd7c168812f0262) (w 0xc4431586830746 0x353401d80390552 0xf6411806106fa 0x1a0c3158afd0305)))) (q (q (q (w 0x9cc09782d106be 0x353401d813302d6 0x39c45d835e84e7 0x9cc098812905a2) (w 0x9ce6a6803b0266 0x1a2443686cd0735 0xb440f4835f0bce 0xaa6240882300c2)) (q (w 0x2a4436816f0bd5 0xb40c0862b086a 0x55442e813301ce 0xf41be8d4d0076) (w 0x35bc16c860482df 0x12c345805706be 0x1b441a581830302 0xe6c493862b0d6a))) (q (q (w 0x85c43684d3086a 0x37c0b687a90bd6 0x1204154816f024e 0x20dc3d3886104e6) (w 0x1fc40aa885d0266 0xdf46a6803b0072 0xf4411806110be 0xec0b580b082db)) (q (w 0x21aa139c2431a9a 0x181425081e30b7e 0x29c6b7834f00f6 0x21402b835b173e) (w 0x12c345895b119a 0x1b2436581830302 0xe6c31586b50da2 0x179c43684d3086a))))) (q (q (q (q (w 0x5bc09382d103d2 0x20dc3d388610902 0x1fc40aa885d0266 0x20e442f8d4d0076) (w 0x9cc121806110c6 0xe4411803d02da 0x5b4121838706fa 0x1ea201ec37d1a9a)) (q (w 0xe401e8e771756 0x351201ec1890073 0x9e4248848d0b0a 0x183426686610a0a) (w 0x87c0ba83530c0a 0x1a0c363835b052a 0x18b431580b312b6 0x61451f88c9022a))) (q (q (w 0xc3c073802d10d6 0x2184098812905a2 0xc5c3f888370f4e 0x208c03081d702c2) (w 0x12e042820309b2 0x4bc03a81ef0161 0x36c41c8115035e 0x217c01f803d0096)) (q (w 0xf146de40a78312 0x4bc0f781f50162 0x384053802d0062 0x62443188390096) (w 0x12e01e803f10be 0x1a0c226843b0d31 0x21ac4aa835f0b76 0x133433b84b10942)))) (q (q (q (w 0x1c342828407080a 0x218441c84130da2 0x62443188370f4e 0x208c03081b510be) (w 0x29e240803d09b2 0x62405886cf0661 0x1f540538243007e 0x12c042803d0406)) (q (w 0x62433b80ae8097 0x12e025803f036a 0x1c41f68c6b072d 0x38406d8923041e) (w 0x20e403c817102ee 0x62401c820310c6 0x14140a780ae80e3 0x972053c4cd0902))) (q (q (w 0x1ea406f817100ea 0x80c02581890072 0x26ac3d4407180e2 0x62401c817100f2) (w 0x29a097c2030096 0x3214524882312aa 0x322443585f7025e 0x5c41fa80790f52)) (q (w 0x12c42f883902ea 0x1c401d81890072 0x37c70687a88073 0xec0c4804b0072) (w 0x72c117403980e2 0x174413c824f0ace 0x18e41a986610cbe 0xaf410f81d90c0a)))))))) (q (q (q (q (q (w 0x25541af835b0576 0x3224030882310d6 0x28c3d483670522 0x5c41fa8079014a) (w 0x2334307868302ea 0x18bc31580b301b6 0xb40c28d4d022a 0x1e9c430883901ce)) (q (w 0x58418b87f1013e 0x214101804b0312 0x184519402d8072 0x4a409383030902) (w 0x133403c80a30f52 0x217c0c4817502e2 0xb601680390096 0xcc2038c03b02c9))) (q (q (w 0x1e4038892300ce 0xb406d80df0f52 0x6240258039007a 0xe63ad802d8406) (w 0xd8a01ec3051c95 0x12846dd404b860a 0x128432040718c82 0x1df416d80388147)) (q (w 0x2964f284b28073 0x35aa053c5970571 0x2943f840b38606 0x49e5988c0c814b) (w 0x181a053c263014d 0xa5430341298176 0x4c637a85e6825f 0x2bca0a7c5f710bd)))) (q (q (q (w 0xac46bf416583c6 0xd7c1a8803882db 0x3a2a01cc7f106ba 0x22c209416f8266) (w 0x22c606886482e3 0x1fc4121825f0e6e 0x5bc19841af8faa 0x1b5c72c416f83f6)) (q (w 0x49a0f4c86910ce 0x1574072420f8072 0x6e426440e59352 0xf3442e80e5045f) (w 0x15242a1854103f6 0x219443385090406 0x39639089dd10d2 0x208c04580390e6d))) (q (q (w 0x159412181af181a 0x7a4294886d01ca 0x1a0c3f887d510ca 0x4c433b40398c2e) (w 0x8ec04581fb0e6e 0x72c1218561181a 0x152456a40e590ca 0x80c01c80e50aca)) (q (w 0x72c43388e70a12 0x21940f4852910d2 0x17bc32c87f10faa 0x21aa01cc72113ba) (w 0x35a443683c1029e 0x276201cc03900c2 0xc2442f848b0bee 0x1ea412d836305a2))))) (q (q (q (w 0x35c2072c3c110d6 0x26045f7899f031e 0x1cac629414f8782 0x168419785e90af6) (w 0x53c07281af8502 0x982072c2030072 0x39144aa414f879a 0x7a6072803905a2)) (q (w 0x80c3f880a70f81 0x72c3d481e900c2 0x1f5438288651a26 0x39410180390fe2) (w 0x16040328cde814f 0x1cb42dc41e9865e 0x19a4341870706be 0x72c0f482630572))) (q (q (w 0x21ac4aa870510ca 0x17ac2c1859f0faa 0x29c2ab8411154a 0x18410180390fe2) (w 0x10da053c0e51046 0x39622984bf01a6 0x93e4368d6915c1 0x172c240899910bd)) (w 0x29c4368d6912aa 0x4bb 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,136352395354240),(7,981883686357368922),(9,9150409292967616389217),(11,133605495619799),(19,1089977221353717857),(20,869295341987176495),(22,7896026205001801146454),(25,75263602025646817144938641),(26,118761685926023),(27,102816283836459),(28,133055269748822),(30,1121529913448865973),(33,534854177566900768565951275153),(34,13355960682153648021546),(35,12550856885),(37,136902151151792),(38,1135026965348057115),(39,9150409303963135377505),(40,136903694753961),(47,19109680895795185690677187267669344262),(48,1572993),(50,133605830647955),(53,136905439584425),(54,1932100870829850671),(55,1089991520709607595),(56,42041886290877463574036334810712522936),(57,47193029763942231168648880212066566154),(59,1116958686003912803),(62,46),(64,66498447125093785481150608),(72,1414190210337841178),(75,2353044271366085089298874074783786),(77,16376553667),(78,1026919683100868776),(80,986406528176251014),(81,626472924476817982466171535513),(82,64684246648819917242359846),(83,139102583701590),(89,7896075759992140144726),(90,91280762389425426790735886),(91,10552798666439797186579),(98,990879889489027212),(101,120960977617035),(103,986391132865978506),(104,14497276099),(106,1116998272919207993),(110,8117409665079062012051),(114,121510397894811),(129,2312442299146564760276648040136722),(131,6752269527285920596103),(134,15637995654),(144,990912328974688403),(146,12618090910408099020822),(147,529881862866479285221070340143),(148,2312442300355490579888528234397719),(151,2312442301262406305528384630046738),(152,1139540460647653546),(154,15089733908563463725062),(164,11806781000567619321912),(166,73449032767664997121982584),(167,576520133112717354),(168,157233854144537),(169,35063092001903540909523014),(171,74960485190063720978194496),(173,166037463367727),(174,7896044216647773003834),(175,16309174450),(177,66524816007216),(178,259998239548003133278443110434),(180,1026926829993599147),(182,7302553858654304744000000899833896),(183,86446092151161834606813227),(184,8782600301256811104263360223658001),(185,4462667431979057076604786407776396),(191,856757880895007686586844528662),(195,614076596982460083579682824349),(202,93699647046336007551508518),(203,11437499272096353927190),(208,102263239417914),(209,76473745663674068514472104),(210,873796743799586950),(211,124804368777350),(214,14905419600110310195234),(215,1139544310750339253),(216,9187577545778121031874),(223,1121529361075724457),(232,3506368),(233,10847144912192706764806),(234,133603750527158),(238,139104932823221),(243,1139541012618371282),(244,73450582465323218702393522),(245,1292580927314640918),(246,1094502817254269082),(249,7896026174758721044494),(251,601707171482019217629267410998),(254,11142099159290017587238),(257,117660227911766),(260,20605244982255134494965230216925036550),(261,10994520702001000833034),(262,10994736881380184383498),(263,435596990199403978030113028441951370084399),(264,576524531696025650),(265,11544125578),(266,1117012018358452376),(274,2353044272575195376354240345006122),(275,4722929496052166516823),(279,1089973926376087722),(294,11806492703664235683857),(295,9298122830753233829917),(297,8539496120686536751460355525763110),(300,995413729444692162),(302,7140012359909174982672941306028061),(306,117660630597718),(314,11289668611578937106450),(315,11289920813158069854226),(318,120409610993820),(321,12766281925968196763674),(325,837769598330101906),(326,1089971177462849682),(327,9150553451042148909206),(333,3166841946426044125748030028604974470801891354),(334,576513535036317722),(352,252231818252861462),(357,7084369414624242950166),(375,614054529363309102598229131288),(379,125906296438807),(389,21436337017990776510984055863848067086),(394,123314123386405014953541657),(398,75264561468022127991382182),(399,4722884453457749278807),(409,1089970077145382957),(410,7017998479299053705291418459914246),(422,123615100178949695544049670),(425,2515266397298923014271456770277404),(432,869295894763405457),(437,2029358046731238055950),(449,14794739153262386675778),(461,12987084357369814802520),(462,8929206035155674357960),(468,13423403142),(477,12766281891883336302683),(479,626472924550668016853850939592),(480,16980582593),(481,1121529913046163637),(484,869295341785849903),(485,576510784042360857),(487,247615514018863101733507317766),(489,1558304301049856011),(490,12175328519691929477130),(491,16617236416925606785221221818539524102),(492,1135009369000632363),(493,13691871370),(496,1630361895557636173),(500,436884901942657053),(503,136902151053472),(512,2351296),(520,16980541613),(521,8782600301256811104263360223657998),(528,12470404365078758055954),(529,12470512451469814947858),(530,12470512453668838203410),(532,4722830383870988599310),(540,1089988771796639890),(542,8412683683695116361863),(549,12214992950),(554,1135041812513841332),(555,96723215973969597569703984),(560,11437526317883373985814),(562,59822521210096064536819649945113616456),(568,139103791751341),(569,2515308499047396165929477815418908),(570,1072111387911986405949902807054),(571,19193880635),(573,8929093428119875035250),(581,136353804386393),(588,8412692696941886718105),(592,9187505488733100589209),(595,40212879281571180919325734689263722610),(596,136354006220952),(597,819754099772031030),(600,4462667440744359578133654846775441),(602,12765849529274531012690),(603,4722848400468722704410),(604,16980320469),(612,1089973926376145066),(627,2028478672963555933725056765018140),(634,15),(636,252231818856939545),(638,9335043359741414219832),(639,133603213631642),(645,819738705199775883),(653,869295345477451872),(663,1621353597059530792),(664,1621361843598065704),(667,576517380843626538),(668,1117022463383175336),(679,463901551636111385),(680,32947139636544433371283490),(681,1639378441399271468),(685,1139531665762640050),(702,65289927034732198289293326),(709,576524531696156754),(713,102266997989527),(714,7627107077052457967525339045756980),(717,1121529913046376658),(723,139104865894573),(724,819734300173066256),(725,2515266397298923009767857142906908),(726,1135043461982617780),(728,7969961829223347151000),(730,9335174025162430021808),(742,1121523865061097589),(745,1932103070188789786),(746,18582440459704435528984244091176461033486212819231736930664520),(748,8929174500610688868502),(754,427413596380040555867525794764878065762329),(758,9335169523761758757043),(759,3539072),(766,14351864145614343323654),(767,11585037196439035723823),(768,14499438098204019736582),(769,14647012050793696149510),(770,14315123789751604543522),(772,14942159955973048975366),(773,15089733908562725388294),(774,15089887040847405711394),(775,3449143),(776,211692274780913678),(777,3514655),(778,3547451),(779,3383424),(782,1139531116342124698),(784,3514649),(785,1825580289944514897476308764278790),(786,3350811),(787,3416349),(788,3514653),(789,3383583),(793,119305401016412),(794,3547423),(795,14499591230488700059682),(796,14647165183078376472610),(797,14794739135668052885538),(798,14499591248083033849922),(799,3186983),(801,3186987),(803,1121529912375042229),(804,3350823),(805,14647165200672710262850),(807,38688024574640084908064782),(810,396364600662237198),(812,3547439),(814,247603725700719154157431570448),(816,3186995),(819,3350835),(820,3383607),(822,76473745663674071132037320),(823,170977212579878),(824,1292563332980850710),(825,3547447),(826,1540279456910983183),(827,963869288183242838),(828,3416379),(829,216198623455821838),(830,14020088512500852293692),(831,9150404784419448447030),(832,1288149346638323759),(834,707150362641645626),(837,3547457),(838,576491542320398358),(839,2028448957264014187361744988487686),(840,3318099),(841,14942313105852063088706),(843,12765664862997775466522),(844,15052993570294320398402),(847,3481935),(848,3514703),(849,3187027),(851,1089951383434608754),(853,3383639),(854,3449175),(856,3514711),(859,5313094688824317313071),(861,3514715),(862,20106885878558996460207921833785753618),(864,2515266406971510306941989988876316),(870,3514721),(874,576511335945879578),(881,2973999),(883,121510666248348),(889,80273610948714),(898,227),(901,3449191),(903,136355885244595),(904,11806479192865622130736),(906,563016481593065532),(907,4722776358269995270214),(908,70373106745392),(909,2547999),(910,3408000),(911,3440768),(912,3473536),(913,576524531696156722),(915,1819518574713471015),(922,1558304301049856026),(926,15369109601),(932,2028481146123034820440637741269026),(934,12766128789284396204058),(935,123623216985055448724119566),(940,139104462839981),(952,1558304301049856059),(957,11806492703664504242205),(968,8412701696994047139994),(969,1116991675178483841),(971,819735405792378934),(973,136348099371051),(975,136354072633434),(976,1747464832456163372),(977,576519582350270546),(978,63140926257732843958019147754663116866),(980,963869287847886934),(984,98967590600800),(986,2454431560583041301546289728946210),(992,12550815916),(996,1135006073687965820),(997,38690090862204860565749816),(998,626472924476817990714052501698),(999,252231819058159630),(1007,13208413748962376736809),(1008,157236001693710),(1011,139104530301109),(1029,963872582959571002),(1069,1134987379708313724),(1103,1135043461781430389),(1114,1094495120471548102),(1115,1121523862846480534),(1116,2629919),(1118,2941231),(1120,8929061886975671803965),(1121,157236270161942),(1122,10552654622728702066710),(1125,12550815771),(1126,3449209),(1127,102261024579611),(1128,3481903),(1129,3383599),(1130,7121163857119864053848),(1131,52174511276858908223245567086349860904),(1132,23689642006),(1133,1121502422638190760),(1134,576527280542253112),(1135,2891904),(1138,3481959),(1139,4722884455657577693222),(1140,576527279736946744),(1142,11142297321521979711530),(1145,3506304),(1146,2351232),(1148,539769060099315557196938428422),(1149,7383693401798299102307407240781868),(1150,108205613165563492789141574),(1152,157236270161934),(1153,11142315338119512449038),(1154,8965991420966902775942),(1155,282280554095039643588122443794),(1156,11437526296992653131814),(1158,37480722140563735033741346),(1159,14020088512500382261301),(1160,2028404386284037923462673126735878),(1161,157233853964302),(1164,37782510824073876493189162),(1166,1121523864993988761),(1167,9334921798841869369497),(1172,2744448),(1173,106115154387104),(1177,2580767),(1181,1139531664957218976),(1182,66526963793945),(1183,2072805),(1185,14765744323),(1186,1445686270402904086),(1191,120409074057373),(1192,2482304),(1193,981870487519322139),(1194,9150548936445525671993),(1195,9335079443522806939842),(1196,1117010367546597430),(1197,3416445),(1198,1121530462063755417),(1199,1338782651207984607975840436797446),(1200,1116998272918749241),(1201,1121496924475826326),(1202,14315123807345938333762),(1203,7121285487298574753916),(1204,16309330098),(1206,63228831621216),(1207,14430003350),(1208,1139547611231699122),(1209,3416411),(1211,1139547611231748312),(1212,2744607),(1213,16913465473),(1215,136351656714294),(1216,12953428128),(1217,1089990963436904531),(1220,119857237196827),(1221,16644055142),(1223,216198623187353614),(1224,102265051201563),(1225,8590114830),(1227,16711983288),(1228,12987084357369814777885),(1229,138553096110173),(1230,11806461178466844139537),(1231,1116994424628682904),(1232,11806492703664302841873),(1233,3449203),(1234,981884780365078567),(1235,12550750259),(1237,102816753819802),(1238,38690238458675448378826812),(1240,2028404384168011861222355525255174),(1241,2170465435547780508135207559380998),(1242,113643749955256794804297784),(1243,3416435),(1244,11142315338119445266446),(1245,1139544311555612853),(1246,13651153631026661179442),(1248,1116976274834137143),(1249,136351925076011),(1251,13208332681418425950255),(1252,11622025295916583059516),(1253,9335115451976444715176),(1254,11879669898),(1255,16980344949),(1256,1116999922856960055),(1257,76472970792326687528386754),(1258,1117027414004408500),(1259,139102986346675),(1262,3481963),(1263,11585073225236054728730),(1264,13355929156955450859567),(1265,3416427),(1266,117659959230487),(1267,12953510057),(1270,4722848401019082522671),(1272,14698438810),(1275,1094495120404332698),(1276,118211594215559),(1277,8412710711340798935190),(1278,1103501219409182857),(1282,105560834596928),(1285,1914056233065988110),(1286,968374537145180294),(1288,9150454355355659141272),(1289,9298280542513307254996),(1292,136905573728361),(1293,1121502422369714342),(1294,133605831188693),(1295,1094498968963555482),(1296,136905573990569),(1297,118211594494102),(1298,100065222246415),(1299,120410617782426),(1301,1094498968359362743),(1302,614061785242683180695452770346),(1304,563016481593032760),(1305,70375254491224),(1306,19193348113),(1307,2629760),(1308,563003285842837578),(1309,1292566082363932698),(1310,120960977617100),(1311,252231819058135054),(1312,1441220604597829661),(1313,282270278373146871828672757766),(1314,7505387856700126030729720984199195),(1315,109412682498185),(1316,106115221397657),(1318,1558304301117038621),(1319,157234122432534),(1321,8590319642),(1322,1099011914909311159),(1323,8590147606),(1324,391843957598208026),(1326,1135024762164027481),(1327,15052993577441682882626),(1329,106115154485408),(1331,576509136654090262),(1332,576517383058546710),(1333,70374851567638),(1334,576529478290440221),(1335,576529479565672540),(1336,1121523865061089449),(1337,576493741612023834),(1338,576493191252230170),(1339,1121530462130856089),(1340,1360145915297783846),(1342,972895731106513090),(1345,101167352135857),(1348,157236001693722),(1351,1396163716999209010),(1353,129757942751377),(1354,11585037213481465954351),(1356,123323642009937538569273382),(1359,9298276039463033012434),(1360,891425031574011810672575840326),(1362,139104933011692),(1363,68725987049560),(1364,68725987041368),(1365,986403780672577675),(1367,1139544312226996437),(1368,576493741612089370),(1370,1414199006430904349),(1371,1414166021082071069),(1372,1540287703315832914),(1373,133605831123122),(1374,40686628061198),(1375,981886983817609243),(1376,123623216985055448723996682),(1377,123617277192009961460531234),(1380,123616539322239865447612450),(1381,70373106712624),(1382,12507189738243388162054),(1384,12953452601),(1385,139102986543307),(1389,767614100285683728870908674075),(1391,9150548929847785488473),(1394,70373106745400),(1397,1117010367815032890),(1398,1094495670428688586),(1399,1089954680828477532),(1402,19194372122),(1403,136902151168160),(1404,1441220608355999797),(1407,940909693458729988909940834361),(1409,12549775387),(1411,66498742309027761852973196),(1412,118211594018951),(1414,16980222045),(1415,216198623455821841),(1416,901329760961706433388141428779),(1417,16980345037),(1418,282280555275775397087943393298),(1419,1135044011537137865),(1420,972895730301067417),(1421,931039717589282765552942252104),(1422,9335079443521531822237),(1425,7121285473553404272764),(1427,950328247362216010),(1428,70371898507281),(1430,4237315833064303522959802078134545244209348674),(1431,15089733908562725429258),(1432,963849490866233359),(1434,136354006221005),(1436,68723839295536),(1438,1139544311555875029),(1440,846853145309220565352855535686),(1441,15906463915),(1442,14942313112999425572930),(1443,1540347076943732806),(1444,1288079527045980215),(1446,1378133375638200343),(1447,1117020815256895700),(1448,916177787583101432530488442964),(1449,1089988771796639931),(1450,1612345848116297803),(1451,118761684885527),(1453,120960977158219),(1454,8929215044004330766540),(1455,8929206034601757261958),(1456,8412710713539151020189),(1458,136902151168176),(1460,8929061901822569136274),(1461,8117274542246364061836),(1462,1540294300318351379),(1463,9187505488733838868674),(1465,11806492736650255753272),(1466,1441220604597854256),(1467,1049457474863251650),(1469,13355924648406880313355),(1471,1089990971155439762),(1472,12618090910408166268950),(1473,12618090910408166268998),(1477,1139547609419415733),(1478,13356040359),(1479,9298280542513306992820),(1482,8929061902373466046632),(1483,100065222598710),(1486,15089733922307694616582),(1487,14020966716625669070901),(1488,117269494144196338226946082),(1489,14942272563556993163270),(1490,200119438647340),(1491,11806492703664504217625),(1492,122105197422654854925770786),(1493,106115020071065),(1494,120409073991837),(1495,133605831155925),(1496,981904030141407378),(1497,133603213615274),(1498,106114483224721),(1500,8117409653533988561043),(1501,15053106169082507141186),(1508,8966135548799832473746),(1509,114852675792886373519163437),(1510,118211594076294),(1512,1094498968963571890),(1513,1094498968963571893),(1515,73450582456316567458594962),(1517,8929061901821495361670),(1518,2089335797133173826439968242941962),(1521,15369437304),(1523,576487143736950822),(1524,11437499272096421175334),(1525,8929174493463661822102),(1526,29922832695026112912244742),(1527,12953518253),(1529,63475689917244338323857497),(1532,100062000963623),(1533,21270183481367067735327128900281384994),(1535,981847947598389338),(1536,13651113095330943262770),(1538,70372435369998),(1540,8590319638),(1541,70372435550233),(1542,4722830383871055749134),(1543,9298140903428007329856),(1544,463919145969459214),(1545,7563957791726800871560),(1546,85768349900827),(1547,391843957598208014),(1548,562985691509047338),(1549,1089970077414260850),(1550,837768498281513018),(1552,1139547061408858292),(1553,864790096045736000),(1556,995415378779332754),(1557,963872585039691799),(1558,102816753819818),(1564,120410617364618),(1565,684577383084515351),(1571,16980541617),(1572,819718361281486902),(1574,117657408643158),(1576,4722659249284775862294),(1578,7969961829223346929810),(1579,65289410570967669760229521),(1581,53332488683585),(1582,1558304301117038618),(1584,990912328639144093),(1586,13355929156955920621615),(1588,436884901674221593),(1590,125906430140503),(1591,16644178040),(1592,9335169515515353694236),(1594,138546787344459),(1596,1089954680358510679),(1600,136902150955161),(1601,7121262966551994310710),(1605,1441205211435073592),(1606,134703127896240),(1607,9298276039463032750258),(1608,120406858768467),(1609,13208386729564038815782),(1610,106115154485424),(1611,138548129792097),(1612,203417369329699),(1613,1612345848116207654),(1615,138546787311687),(1617,4036603678768488501333539082732380446903304226),(1618,16979959925),(1620,1116991675178483832),(1621,103372086783084842814472214),(1623,1630361895557619754),(1625,995384038738034832),(1626,136902151168173),(1629,16980345005),(1632,13651113095330339184727),(1633,15839133801),(1637,12550815787),(1640,1099011914909573335),(1641,1094495120471548039),(1642,123615100178949695544115210),(1643,990912328102273181),(1644,106115221364881),(1645,1932092074401251350),(1650,70373710807054),(1651,1094495120404078731),(1652,810742502202212376),(1655,119857236893723),(1656,1288149350664855566),(1658,1139547611231748280),(1659,119853948862539),(1661,98967590600806),(1663,1630433370859986986),(1665,1116992771199459367),(1667,8966144560948835467414),(1668,1094502817254269129),(1669,183623408468015),(1670,1504258906229653551),(1671,1396163716999208998),(1672,3367548648892260790728930442054176270729756678),(1673,1139544311555645621),(1674,11437247068317056942099),(1677,26391433494550),(1678,19193520150),(1681,623987674079140805354408018065),(1684,14942159963120948363279),(1685,576519582752784426),(1688,921139219441970303187357696050),(1693,157233317101585),(1695,122408351372412926619615298),(1696,11806461196059701379097),(1697,123315045737123898500644930),(1699,828762947891437703),(1701,123617129618052973334986786),(1703,282280555275775397087943393307),(1704,576517933821083686),(1706,1914089222441812010),(1708,12470512453119216607250),(1709,14351864159359312551942),(1710,68723839295544),(1711,562999985562935343),(1714,9335151504965135564994),(1716,117656402239574),(1718,2028404386283927211470834052063238),(1719,14351864157160289263626),(1721,139104933011676),(1722,139102986641621),(1723,4722884429816101527578),(1724,97315369525304),(1725,157233853874183),(1727,108816532174561988472799270),(1728,59485386955573298366970991795922845730),(1729,136902151151776),(1730,53330676514872),(1733,950361788171845811),(1734,2028404388097315963414624241598479),(1735,626472924550667999259517182118),(1737,9150404801458388541468),(1738,9298276025712023183453),(1740,563016480385097815),(1742,216198623187353617),(1743,9187527987488173162550),(1744,1693423836756484184),(1746,4722884447410435317786),(1747,13208332681419566800943),(1749,960671696029278924051612762146),(1750,222849156487367541195838472207),(1751,2028481147634597923318648470061062),(1753,133050571571297),(1756,576496490189807633),(1760,157236001628185),(1762,4722803382617142648891),(1763,9335079438573729497245),(1764,1121496924475826199),(1765,1026919683100909713),(1767,13651730146204790177842),(1769,576514084724989977),(1770,15369650290),(1771,9150404794861318774800),(1772,792356585258722914493996171311),(1774,8412544060560386654376),(1776,10134487087),(1777,12765709907790813421594),(1780,1026923531458674856),(1781,123314123386407213708361757),(1783,1012665177679282903948303024157),(1786,136904768684089),(1787,806214706070511642),(1789,4722848401019082498074),(1790,235851351547918),(1792,91276150149420264703877134),(1794,981902378725490711),(1796,133603213615276),(1802,9297978721614217019446),(1803,837769592356388891),(1804,139104597155997),(1805,55617266144289887205113992),(1807,16980336845),(1809,122406174435908355400884239),(1810,1121514517064655001),(1811,136903627448473),(1812,118477903405421912725274630),(1813,166029410197518),(1815,65288783476248604570755222),(1817,1121529912375025817),(1818,13208337187767973240879),(1819,1612345298024849446),(1820,139104060399773),(1824,9003105606937009922230),(1828,11437823592292419944470),(1834,1026919682966642856),(1835,12765984654306117902394),(1836,108203104088588605979025455),(1838,157234122432526),(1840,106111194562666),(1848,532378296750379157181982376025),(1849,12953264273),(1855,1139547609419407541),(1868,136903694672041),(1878,9298276039463033053394)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576540 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1774291853d0a6d 0x185c390871311ca 0x98643288670396 0xae41318ccb0851) (w 0x902139c1cb0c1e 0x9cc329862f02de 0x1f5404388650396 0x35a43f8818f0e6e)) (q (w 0xb4410180a710da 0x233424585be82df 0x26ac09981810c5e 0xb440b789e50626) (w 0x21b46b4836706c6 0x21ac2948203014e 0x208c053824e82df 0x1cdc51b899c849f))) (q (q (w 0x1fc4127877d005a 0x208c053886d1ad2 0x264c711868c849f 0x2be422b8ba914ae) (w 0x7c2c78a4284e7 0xaec15e85b900a6 0x19a44668181030a 0x9cc34186870c56)) (q (w 0x20dc3d3886113ca 0xe42b383170fe2 0x80c053886d1ad2 0x2554411886b0a52) (w 0xb4520877c803f 0x36e430b87370d06 0x9ce053886d1ad2 0x2554435824f003d)))) (q (q (q (w 0x5be0b7807d003f 0xb740cac2730329 0x17bc33987f10396 0x1f54053886d1ad2) (w 0xd8c411886510d6 0x35420b7c16f03ea 0x47c0bb41f58a0e 0x5545b0807f02f2)) (q (w 0xb6c3be83970eb6 0x208c12e84511762 0xae41688bef0b96 0x15e42bb82630512) (w 0x14cc43187f11072 0xe410183c30f52 0xd5c130411f8a6a 0x35a43f88529041e))) (q (q (w 0x65443280a710da 0x160c2e18bef1046 0x1b1c3d48673023e 0x185c1e185ef0d06) (w 0xe43f881cb0e0a 0x80c053886d1ad2 0x1f40b788650a6a 0x5be0fa83c2823f)) (q (w 0x72c0b78677024d 0xe43f888650faa 0x80c053886d1ad2 0x49e08f82430a52) (w 0x7c12a8e090f51 0x47c0f882030072 0x279200fc07d024e 0xafc168803999b2))))) (q (q (q (q (w 0x17ba08fc7f10572 0x49e053886d1ad2 0xb43ad82db0149 0x2cc411f402d8fe2) (w 0x72c01687370496 0x173a016c6590fe2 0x290416889550c66 0x208c016877d09ca)) (q (w 0x1a2c00f80a710da 0xacc68e401f824e 0x2cc0c78980805b 0xb415e8039014a) (w 0x31343f881cb023e 0x49c31a8673003e 0x6e43e0401f90be 0x219201cc281005b))) (q (q (w 0x1cd200fc7d5003e 0x2963f987fd0832 0x15400e82011361 0x184c52b8183064e) (w 0x15638e867911e6 0x29e24184850d31 0xd9c1b281ef1ca9 0x47e1e088028167)) (q (w 0x6c10f829f1361 0xd7c05b811903c2 0x29ba00dc1850236 0x10344b240b78b0a) (w 0x6c1ad41198816 0x46e030871c8037 0x49e5c18e0508d9 0x5be40d82dd1009)))) (q (q (q (w 0x25ea0cac7e10ffd 0x29d20f0c0610eb2 0x24cc55a41f184de 0x22a41028be683eb) (w 0x35b40c142039032 0x3e416982d90672 0x264c56587190c6a 0x83e1aa80610bde)) (q (w 0x35bc19283370c09 0x356c6d5424f82fa 0x24441278a570d1a 0xd5403085ef0c2a) (w 0xce416c808f012a 0x1a0c1ae835f041e 0x83e1aa80610c2e 0x93e12a825b1835))) (q (q (w 0x292212ec18918ad 0xa8c059426192ce 0x7ac3f0427386ca 0x268c2b741eb81fa) (w 0xa7e284872284f3 0x236a154c0611bc1 0x30443af41bf837e 0x1f2181c88310be)) (q (w 0x18460442a98552 0xc464b68882861f 0x1ab45198c9108d5 0xe84092437d8e3e) (w 0x2dbc2508112824b 0xa140df82a88227 0xaa66008876837f 0x30043c4438790f2)))))) (q (q (q (q (q (w 0xee66e580aa8747 0xe1e2b88419070d 0xf1668e89791a15 0x27417f8535171d) (w 0x1f2a205c27b050a 0x37f4479440d8bee 0xbec5f18ddc886b 0x37dc16444378b5e)) (q (w 0x270c516443b81ce 0xa42fb881b10f6 0x1adc437402980fa 0x90c12f8029101e) (w 0xa603e8c950782 0x6864e1879b0341 0x293a227c4d31b89 0x25ec00441f583ea))) (q (q (w 0x1cec2fb8744894b 0x260453187928967 0x2c3a260c3c11256 0x10ec52b44d98272) (w 0x6fe0df82cc8877 0x5a275c2fb1436 0x17ac27f81e9097e 0xa1455d8a2b0aae)) (q (w 0x20b414f883083d3 0x359214fc061105e 0x141225fc38d0b46 0x17c2344507890e) (w 0x1d3c047809507fe 0x6fc16345379bd6 0xb1e1d08b46837f 0x15da013c02700c1)))) (q (q (q (w 0x17cc4cc453b8b32 0x28600380a08a7b 0xe6a2a3c5f516e5 0x1304030439b8be6) (w 0x12fe1ca84be8983 0x10f2009c5f70025 0x34067443d8716 0x15760688a7c819f)) (q (w 0x9622b5c0d116ed 0x1840ab4259871a 0x596288816482af 0x10a2b8c5f314d9) (w 0x6240194043871a 0xe361b983d68067 0x49a1ebc1890961 0xdcc02f412788c6))) (q (q (w 0x8260cd820880bf 0x26b2258c2430ac9 0x17041df45778bf6 0x94e2fc8252877f) (w 0x15e61aa806106b9 0x4a25fc389097d 0xe3c21e40138b5e 0x9661c48258887b)) (q (w 0xefa05bc5f1016d 0x127c66943898b32 0xe8404481ea877f 0x15ee243840c83d7) (w 0x2ca2c7c5110a45 0x2f2a2cbcbab0316 0x1b8c120459f868a 0x155c28d45a38a8a))))) (q (q (q (q (w 0x1c144dd85eb0a37 0x1f0401445a5894a 0x1d644f387b113ae 0x3252014c4a50b4a) (w 0x146c38782f11506 0x17dc2f585e903ce 0xa228dc4a50012 0xa628d80090bee)) (q (w 0x71431c865f04a1 0xca412082950686 0x18c433c88d1064e 0x26472e867b0c5a) (w 0x27c0c6878d0272 0xd5440d879b18de 0x130445288990f86 0xd0e3f284a50012))) (q (q (w 0x7a62d3870503d1 0x279c0f480471951 0x272a0f4c4a50686 0x14244f18c650a92) (w 0x26ec11e88870ca2 0xc5c38281a1110a 0x90c17881b51106 0x325412f873b0116)) (q (w 0x7a42fb807d094a 0x11c40741b58012 0x7a400485f7036a 0x16f42948470808f) (w 0xe8423486ab0e0e 0x2f44207885f0916 0x6d620885830b02 0xbc624580990605)))) (q (q (q (w 0x6d438782c3051e 0x2874208807d1106 0xb44014870503c2 0x17dc3d88bef05f2) (w 0x129402381e90012 0xb0e3738538836b 0xbe40da801705e1 0xa43d881e117de)) (q (w 0x242fb804700fa 0x37a2004c9e703d2 0x7040df4029927e 0x6d621b8008808f) (w 0x1e020f0cb650011 0x98c073818d03ea 0xbec50d82cd15ee 0x24275880f0012))) (q (q (w 0x346c1218b6483d3 0xb2407381bf0382 0x2f8c1e08cb50816 0x1f400482fb0b5e) (w 0x2417d8a8283eb 0x220c18885228593 0x53445b88870a52 0x194c38582c9058a)) (q (w 0x16bc39d808b047e 0x97c12181c105f6 0x78412a825b036a 0xf2464b41b58012) (w 0xf040f0825f036a 0x97c64b41b58012 0xf041e482fb06c6 0x96c0a641e18012))))))) (q (q (q (q (q (q (w 0x2417d85af04aa 0x6d40048a1b16ca 0x240c1858950829b 0x221c1b182431106) (w 0x286c13182fb029a 0x1cec04581f5101e 0x241e0888b03d2 0x78444281e1036a)) (q (w 0xe1c4c1400980fa 0x272045c211136e 0x3b43f9414d93ae 0xeec43e41b58eba) (w 0x7a6026828283c3 0x4b4095818f0091 0x4b620482508093 0x203a0fac6711a39))) (q (q (w 0x21bc3fa875f0796 0x33c455f81828507 0x10c41448580858b 0xbc65b78a708593) (w 0x290a17ccc7510f9 0x110458a42fb8526 0x5be0b787e88607 0x151a185c0990f9d)) (q (w 0xe1e43d834385ba 0x5921ddc06111bd 0xba41af41658f6a 0x2ac0c48a468793) (w 0x2400f440b815a 0x2eec282426584ca 0x2e7c11186048863 0xd741ad81df0bc2)))) (q (q (q (w 0xa6e1d9829a886f 0x183406c822102cd 0x3661c186990c36 0x12042438cd304c9) (w 0x8861f584e682cf 0x2882252ccef157d 0xb6c41244c18b32 0x385c3f944e78eba)) (q (w 0x68e26081a289d7 0x10646d28b030421 0xd6c14d85048983 0x189c34186c706ba) (w 0xa6e19d862d0c56 0x2ca28dc567162d 0xa0619783310502 0xb645d081fd0c09))) (q (q (w 0x3dc68a41fd85a6 0xf7c1f3854081ef 0x7940ed85228b4b 0x1a0c15887108b7b) (w 0x81430b89ed17ce 0x39042e545c9867a 0x178e2f98a6e8bc3 0x17d640b85091029)) (q (w 0x1fd22fccc490ff9 0x81447645fb94b2 0x186e4e483268c0f 0x369a313c6e10a61) (w 0x10a438f853f0e16 0x18c61d089290806 0x2c22319c64d0419 0xe943474641885a))))) (q (q (q (q (w 0x107c20a8caf00b2 0x317420185a5075a 0x1a7c1e687a30a12 0x23cc35d872113ba) (w 0x1c62cc8070882b 0x5c220fc3011a8d 0xd443c341718496 0x3304430464d914e)) (q (w 0x14542878871112a 0x22e045871c8ca3 0x316a0b8c1710bdd 0x357c43a46698912) (w 0xd7c12182308cd7 0xbce1798e1a8ce3 0x1fc11883f302ed 0x17dc2f98e6080ff))) (q (q (w 0x2e3423e423180c2 0xd6756803487e7 0x66c0cf8caf0f75 0x2b0c1728ae48cef) (w 0x19ee44a87bf0c1a 0x221a343cba71ad9 0x9c4c946899b66 0x165e2cb83308d1f)) (q (w 0x1a560c78bb508f5 0x63c34a8361094d 0x9c60487e286c3 0x1ffc3b480ed110e) (w 0x31c34483610012 0x1f8a063c0cd04fe 0xd8600487ff1816 0xd84253c027110d)))) (q (q (q (w 0x1a56243853c86c3 0x8f40e182470c09 0xcc46b781fb0482 0x196431a8183026e) (w 0x21443df868f0bde 0x9c00487ff112a 0x62c3a180870f16 0x1da44438365031e)) (q (w 0xa8c14887e306c2 0x8f600480c7051a 0x295c0768cd90ed1 0xd8609980090ffe) (w 0x9c1b08b290e85 0x31c14682a30fc6 0x221c11e81330012 0x31c3ac87c0818f))) (q (q (w 0x22c42f885ee847b 0x8f631a88af047a 0x63c5da847b06c9 0x17c62f88a6c86c3) (w 0x1f8c69d83610e85 0x31e06388cb047a 0x228c0048c0d0ffd 0xd8c1218027010e)) (q (w 0x1f8c1b08743110e 0x1ffa063c0c7061a 0x1da411ec009180a 0x1f8c04c84a7018e) (w 0xd8660587fe818f 0x8f2127c24f06d1 0x93a11ec099004e 0x62c4c08bab08f6)))))) (q (q (q (q (q (w 0x23cc3098e5d0f16 0x9c04c823d0ed2 0x221c3f180c71032 0x592063c3bb004f) (w 0xa8410f844d076a 0x2b9456588dd11d2 0x1efc063850507ca 0x20c4176806110a2)) (q (w 0x592063c495004e 0x87c22683b5080a 0x2b2c46e88e90542 0x21443df8ae515de) (w 0x125441882ed00c2 0x31c3b441658ed2 0x8f62798cd6818f 0x15345d483c90c19))) (q (q (w 0x21443df8b2d173e 0x20c403087e3112a 0x14d4199424f804e 0xb942e78b8b0c1a) (w 0x22543df82d105d2 0xf6c03a81788667 0x48466b838b01c6 0x1e2c0aa84f31b8e)) (q (w 0x2ea425f82910692 0x22c41998ae51596 0xc5434988a9049e 0x124c4ad8683080a) (w 0x1c7430b8481091e 0x225442887bf1466 0x1843f18853112e 0x22bc01388310ed2)))) (q (q (q (w 0x19a44344179818e 0x9c418876902f2 0xd7c19988b082f3 0xc543498ba9049e) (w 0x1f8c44a88510f7e 0x22bc013883100c2 0x93e249848f0902 0x93c1ef83e70a89)) (q (w 0x1a0c5d388a9040a 0x1c7430b89dd12b6 0x5e440c8a330e42 0x20c43b480610fc6) (w 0x140c0bcc0c7004e 0xb440e0831c849f 0x31a41af82030ffe 0x1842f7868b1062))) (q (q (w 0x235a18ec7e3004e 0x32ec60d433386ae 0xccc2a388b11cfe 0x20c444a87ff1d32) (w 0x2fb402b854486d3 0x35fc136801d121a 0xae421482bd0a8e 0x1b741b482db0396)) (q (w 0x91412486371146 0x22bc44a87bf063a 0x1c7c38586150ce6 0x81418b872113ba) (w 0x17bc3458ba71152 0x9c03088310fc6 0x151c58988b0863b 0xb6c19943699062))))) (q (q (q (q (w 0x2254122824906d2 0x17bc30a868b1062 0x22a4102802700c2 0x371c45843338fc6) (w 0xccc1ae8b751182 0x225c24b8b6f0936 0x17bc345883110a6 0xd7618b802700c2)) (q (w 0x7044588d8f0bd1 0x80c5ba87ff05a2 0x1a2c4188c6906be 0x1f8c01380610bde) (w 0x12e45ae4203862e 0xcf42f2854686d3 0x92419983691162 0xc741ae8203048a))) (q (q (w 0x20c44578895040a 0x17bc30a868b1152 0x80e3f1802700c2 0x2254428867b0861) (w 0x23cc366883100c2 0x1f8c124824500c2 0xd8218ec0271062 0x103c55c886905e2)) (q (w 0x14d42b281e70aaa 0x22c40ee8cbb1836 0x225c12188a3063a 0x23cc35888af10a6) (w 0x13343f1802700c2 0xb440ad81be83cf 0x79c634835f0ffe 0x93c1f282031032)))) (q (q (q (w 0x1da44188179099a 0x196434580c7115e 0x1f8c01380610bde 0xae4119814e818f) (w 0x9141248353052a 0x17bc3398c6915ca 0xc5c2f585491152 0x135426688950f7e)) (q (w 0x1f8c16d84d31162 0x56e01380611062 0x206401380610795 0xa5415c415b82b6) (w 0x1a64451860d0396 0x183c20282450492 0x31a4572848f0926 0x21443df8a330e3e))) (q (q (w 0x1da43f182db112a 0x56c01380611062 0x56e063876910f2 0x5e61cd8ac30629) (w 0x155c2b285c30821 0x90c12481791162 0xbfc1af8c8b1836 0x21443df82d105ea)) (q (w 0x1b3441887e3112a 0x18430b868311e6 0x124c6a74179804e 0x1e8c62e848f18f2) (w 0x17ac26688a90a0a 0x1aec44a8c1b0aae 0x18447986cd080a 0x1da40638879004e)))))))) (q (q (q (q (q (q (q (w 0x14c41198c9a83cf 0xbc436e814f10d2 0x1594589863d0a92 0x133426784071146) (w 0x3a6424088a91466 0x225c44a88510a6a 0x101438f870b10a6 0x92412188af00c2)) (q (w 0x53e01388310fc6 0x22a426a89e106a5 0x39fc48684811466 0x1efc0a781e70522) (w 0x22bc39089dd112a 0x1ffc030840502ca 0x22c4063887902b6 0x20c43f18249048a))) (q (q (w 0x133c5a2414f804e 0x2ea430683151466 0x9240a7835b05ca 0x225442887bf048a) (w 0x1f8c20286170d06 0x31c43c88310ed2 0x8ea0a7c02700c2 0xce410d8819008e)) (q (w 0x11e01388310fc6 0xc5451984cf14bd 0x11c38c41e7880a 0x234441887e3048a) (w 0x11e01380610e42 0xd7c6458ac3029d 0x1a0c3df860d05ca 0x214444a81e70c2e)))) (q (q (q (w 0x1842028179008e 0x1ffc0b288af10f2 0x20c43b480c702b6 0xba45654047804e) (w 0x1843f180470492 0x1a2401388310ed2 0x2f425e4047910e 0x23cc35d814114ae)) (q (w 0x7e40708b4e818f 0x1e460d810705fa 0xec01780b105e6 0x5ca017c0470312) (w 0xbc05741078312 0x62406d81230d4e 0x41c03a8175008e 0x12642508869032a))) (q (q (w 0x39c429889707ae 0x214420982431812 0x4cc44a87bf0bde 0x184c3f180990306) (w 0x141426680470312 0x18447986cd110e 0x306a017c0271062 0xe5c01880790086)) (q (w 0xec60980af0162 0xee0c48853112e 0xe5c60d855907f1 0x2c40348041007e) (w 0xec3538075015a 0x5d406d80e101be 0x225c28284cd005e 0x90c366888710a6))))) (q (q (q (q (w 0x1efc2f788510826 0x2640c18133112a 0x23cc30988310fc6 0x11c0c4802700c2) (w 0xe5c03f8c1a805f 0x2c40338041007e 0xec3538075015a 0x225c06d80e101be)) (q (w 0x1a6201dc18910a6 0x10145618d23087e 0x2c7457284071162 0x4ac0ba82d116c2) (w 0xbc240803b04ba 0x11c42988970312 0x90c60480e7110e 0x17bc42884130492))) (q (q (w 0x60c09988950f7e 0x184c41887e30132 0xbe013806111e6 0x186406b834900e5) (w 0x17f434c8deb1752 0x9420281350c12 0x2e41228d0b075a 0x112406c403b826e)) (q (w 0xfe5cf83510bbe 0x10e120853f0a4d 0x36141688e7116a5 0x2f740e583490ffe) (w 0x10445488a30086 0xfec01f88b112ae 0x114c5198407080a 0xf1c26384cb099a)))) (q (q (q (w 0x397443c88190076 0xbc3c5813b026e 0x91412481330172 0x26460484130306) (w 0x1c2c468895b0d06 0x17bc31486130d42 0x1c7c390871d0c2e 0x225442887bf11e6)) (q (w 0x1843f18853112e 0x9c4188887022e 0x9e344809f008e 0x5fa017cb430bd5) (w 0x13f201dc41b01ea 0xd3418a403f899a 0xd540308c508083 0x1842d98ae48087))) (q (q (w 0xf1c522404786aa 0x1874279840f098e 0x15ca039c13300cf 0x17f4325826b082e) (w 0x154c48686eb0dda 0x15c010822303c6 0x324c1208be70762 0x1c8447285ef0cb2)) (q (w 0x34ac1f1871d136e 0xd1c38a40218a12 0x18406a8ae480eb 0xcf457f854680ff) (w 0x2be2c985ce815b 0x2592058c00913c9 0xc8a06bc4cf09a2 0x3661378be90466)))))) (q (q (q (q (q (w 0x9a06dc20517f5 0xf043b540e197a2 0x1d7c2f9876d0bee 0x15ec52c8800820f) (w 0x179c13185830bf6 0x8b409984cd065a 0x24ec05982d1061a 0x7c1b283670502)) (q (w 0x243ac81b9127e 0x18d451281828167 0x121c2dd870d14b2 0x57a091c5fb0bee) (w 0xcb411485eb01ca 0x7c0918263065e 0xb44059818f0eb2 0x21c60b40e58012))) (q (q (w 0x13342bd87f50e76 0xcbc11482630bd6 0x7c07281330662 0xb44059818f00fa) (w 0x343a072cca50012 0x614317860f1a06 0x20043a280fd010e 0x7c168830d01ca)) (q (w 0x2cc0c7800900fa 0xf0418940b397de 0x2cc5f781b30372 0xc1415640b38012) (w 0x7ec3078e4881cb 0x72c0c286110c5e 0x262c60441238132 0x18d40a8412b80fa)))) (q (q (q (w 0x4ac1d0846d0d66 0x7c1e0848b00fa 0x1d92095c0b10012 0x2c403e812b0246) (w 0x7c2458a688247 0x1fec1e0897f0162 0x32aa058c0090246 0x4c2078c75f01e2)) (q (w 0x158401487c10656 0x247c091c36304b6 0x122095c0b10166 0x13ec373811508b2) (w 0x15544e6806f000a 0xa9c13f82a50bce 0x96c0b4814d035e 0xd8c0958331065e))) (q (q (w 0x2cc0588261123e 0x1262e88009127e 0x2212037c3c10341 0x17cc1ec40b18462) (w 0x814030806f101e 0x99c4d9406f8162 0xaec0e181c904e2 0x17cc3e440b3857a)) (q (w 0xfbc6c181158f62 0x4ae03089810782 0xd9c61681ef0051 0x2604095897b06ca) (w 0xa60fd806f00c2 0x1bc0fd89a70f9d 0x32cc0a6412b810e 0xcb4198836304b6))))) (q (q (q (q (w 0xa40fd889b12f6 0x2fbc1718117013e 0x4ac030806f05a2 0x220c2f988a68053) (w 0x263c0a6c1cb0263 0xa41e083630486 0x21c030812b05a2 0x21642f9883e8053)) (q (w 0x21fa095c0610782 0xaf20a7c89d0be6 0x56e030800917f2 0x12042c082c7003d) (w 0x14d40288263123a 0x220c5fc8115057e 0x7ec0048bb30e0a 0x2fbc1e086ad0c1e))) (q (q (w 0x18da028c061061a 0xafc0afc6dd0526 0xc445fc85bd1afe 0x56c02880271106) (w 0x7fc0cd80090ebe 0x16bc385860f0162 0x14603083c1029e 0xafc0f2815f1afd)) (q (w 0x229c0e58e590a12 0x7fc0cd80270166 0xf040a785af0162 0x102402840b380c2) (w 0x48e5f7812280a3 0xcc41318a3f05a2 0xa4028897b065a 0x7ec04381850c5e)))) (q (q (q (w 0x12ca014c06100de 0xaec168836304be 0x4cc0c0862f0c1e 0xcb419883c104c6) (w 0x17cc39d405180c2 0xd8c059825f02b7 0x183c09580610786 0x94468d40b38e16)) (q (w 0x4540eb86390cbe 0xafc14987050166 0xd545f7814d057a 0x2c40ff819b00c2) (w 0xa4028814f12f6 0xa630781fb00de 0xa416889a70575 0xa60fd806f0c1e))) (q (q (w 0x3472028c15b0e8d 0x47a014c0290c5e 0x243fa897f0be6 0x54c01340b380c2) (w 0x45420783990786 0x11f42c187050257 0x14a429a88a708f2 0x247424f895d17de)) (q (w 0x25ec030876d061a 0x1c140958130829b 0x14d423c847d0b06 0x127c4ae8bef0a52) (w 0x17cc3af830d123a 0x4ae030897b029a 0x48e03081230661 0x26415c871b0305))))))) (q (q (q (q (q (q (w 0x48c168898b0396 0xcc41e082630266 0x3b4073812b065a 0x2cc01480fd003e) (w 0x18400481fb0162 0x1b6c6bf402980de 0x2ce083806080df 0x41e47688bd1cb1)) (q (w 0x243fa85f31005 0x2864083412380c2 0x9c2b1803c820f 0xa9c0988123020e) (w 0x90c4bd8115060a 0xf6030825504b6 0xa9c01480b1188e 0x2407e897e820f))) (q (q (w 0x41c3c9414d80c2 0xa4058803d0782 0xf6030825b04aa 0x262c0e5866f0571) (w 0xf04030800912fe 0xd8c16882630052 0x48a083c03d00c2 0x25ec18680b30616)) (q (w 0x18401e836305a2 0x206a01ec263020e 0x2072083c80f0bee 0x7a0a7c80f0be6) (w 0x13e4059412b8256 0xd8c168830d02a7 0x1844bd81230396 0x39c076812a82b7)))) (q (q (q (w 0x184004898f0fc2 0x14404381230162 0x1e3c2f987808257 0x2ce1b580b282bf) (w 0x160c2ce8225004d 0x57c05980df01ca 0x184c095814f09b2 0x14408a8657010e)) (q (w 0x96c12f825511da 0x1840e5815b0486 0x25ec058803d0052 0x14a464940518246) (w 0x1460288130810f 0x2602059c581004d 0x6e40d98bef030e 0x54a06fc3c10012))) (q (q (w 0x96c1b182d10612 0x1441e0897f0396 0xf044c580610012 0x150a072c05100c2) (w 0x72c28482410dc6 0x103c0a6846e822b 0x11c43c985a10afe 0x7c1d08e350a52)) (q (w 0x1ab4385879f17a2 0x168c0138653079a 0x262c0e581150482 0x2c401e80290e0a) (w 0xf04072800912fe 0x41a08ac05100c2 0x179c2c187c1012e 0x2c401e898b0a12))))) (q (q (q (q (w 0xa4121800912fe 0x9543c987e7004e 0x39404c81150a92 0xa602880610782) (w 0x1d642f38c8d0f25 0x25e2b380610782 0x7ac00f8bd1002d 0x262c0c7840f0966)) (q (w 0x2fbc4c0899f0b02 0x1f9c2f587930e0a 0x15240148097004e 0x25fc0728099022a) (w 0x1441e0803d0012 0x9a4192402980c2 0x323c013403d867e 0x1862f0802680a3))) (q (q (w 0x23d4014c02900f9 0xa44c940979512 0x3961fe84ba8163 0x1542083c02914a5) (w 0x50401d41158446 0x48e35d80e48077 0x9a095c42d004d 0xa41ac4131920a)) (q (w 0x53e2b3828c829b 0x9a0a9c0290a09 0xa42dd415b8b32 0x59601485be82bf) (w 0x16e20b4c0290b6d 0x10ac01341738052 0x5fe2b3843882f3 0x9a0c3c433004d)))) (q (q (q (w 0xa42ed41958aea 0x6be01485dc8343 0x9a0f2c0290bbd 0xa2401341eb850a) (w 0x7e6143802683df 0x9a101c02906b5 0x159c4ea422593ee 0x8b601489b48453)) (q (w 0x28ca118c5671425 0x287c013423b8052 0x97654f8026849f 0x9a12fc0290d19) (w 0xa438b4261967a 0x9fe014861684d7 0x2c6a140c02911b9 0xa42f742858052))) (q (q (w 0xa26014871e850f 0x23ca146c0290e39 0xa439042ad8052 0xba601487a28577) (w 0x9a178ca1d004d 0xa452b42f3955e 0xbf645a802685eb 0x9a17fc7cd004d)) (q (w 0x191c01343058cda 0xc2e014831e8613 0x193a189cbaf004d 0x2f5c013431d8052) (w 0xcae2b38bda863f 0x2da2196cbd3004d 0xf0c01343338ace 0x7de0fb8026867f)))))) (q (q (q (q (q (w 0x162a1a3c02911cd 0x25c4013434d8052 0xd6e669802686b3 0x227a1aeccd1004d) (w 0x159c2d3435f8ace 0xd9e52a802686c3 0x30821b4caa5004d 0x33d4013436b8ace)) (q (w 0xf0e5e480268777 0x2ac21e4cce7004d 0x7b401343cb8052 0xf5e683802683db) (w 0x33921f3cd13004d 0x342401343ef8052 0xfee01489ec87f3 0x9a20bc0290e31))) (q (q (w 0xa42ca441b9ae6 0x10b60148be68857 0x3682219c0291b89 0xa44d044398052) (w 0x114e0148c0c8893 0x302222cc0290f49 0xa4539446f8052 0x936014824c88f7)) (q (w 0x1322245c0291ba5 0xa46bb448f8ace 0x129e2b38b948927 0x1d62259c5670bb1) (w 0xa447444b98ace 0x12fe0148a6a8977 0x2d7a264c56717d5 0xa402744d98ace)))) (q (q (q (w 0x1960328026809f 0x10a200bc017004d 0xa422b44298052 0x13e6576802688af) (w 0x1b52129c253004d 0x75401344fd8052 0x1ae2b3806a83ab 0x2b2a209c0290825)) (q (w 0xa423a45058052 0x2d601480b488eb 0x9a1cec5670739 0x26c01345318a76) (w 0x14ee4bb80268137 0x1dea22ac56708a9 0x28c01345598052 0x7c601481f08147))) (q (q (w 0x376202ac02900a9 0xa400d45638052 0x15d60148a688037 0x34aa113c029044d) (w 0x13fc013457f8052 0xe601c802689ff 0xdf2283c0290a0d 0xa4533437d8052)) (q (w 0x113e014844e8b03 0x10ea2c5c567171d 0x159c14f443b8052 0x164e2b38b7e853f) (w 0x8421dfc3bf004d 0x25a401342118052 0x1666014859e8b2b 0x9a117c567045d))))) (q (q (q (q (w 0x68c013459b8b36 0x16760148ae48347 0x10d225bc029096d 0xa421844358052) (w 0x59e0b380268863 0x9a141c0290505 0xa414d42c98592 0x10de01484368537)) (q (w 0x35e2260c0290981 0xa40b8459f8052 0x1c6038802682e3 0xa722d0c0291bf5) (w 0xa420a429d8052 0x168e014861a882b 0x22a2d3c0290c61 0x1942045c5670052))) (q (q (w 0xa40f345b78ace 0x16e6014868683cf 0x9a2ddc0290ce1 0xa42e44035806a) (w 0x170e32080268b7f 0x82063c029018d 0xa405640218052 0xa601480da815b)) (q (w 0x9a06dc56701e1 0x375c39940279c66 0xc8410c857881e3 0xb4c15986050672) (w 0xc8630a868b05b2 0x136e26d85d30559 0x35522b3c12b1871 0x21ea2e4c2bb0a12)))) (q (q (q (w 0x1dc22e9c86f090e 0x9fc34145d9881e 0x17fc15082108bb7 0xa86143861504d2) (w 0x205c40a8e590fd1 0x177e266823a8bbb 0x17863f5826f053d 0x20b44178e590fd5)) (q (w 0x17be13784b68bcb 0x200a2f9c23b0fe9 0x13342f945f78ae2 0x12042ef45f38902) (w 0x4840a7855a8bf7 0x1fe43f78b6f03ba 0x1fcc26a823a8243 0x1fd42f984810242))) (q (q (w 0x12043fa85f70eea 0x120411d41218eea 0x1dd424085f08ab7 0xa9c01645f19002) (w 0x17c440185e90452 0xb62f981210fea 0x1fd42408b0d0475 0x387c3f941219006)) (q (w 0x126403f42a789aa 0xd543f787f916de 0xb43f487750676 0x1dd4240857080ff) (w 0x1fe3fa807f0242 0x2d52090c38b0429 0x150410085890f6a 0x1fec2fc85c916a2))))))))) (q (q (q (q (q (q (q (q (w 0xa244d1870b0f2a 0xe0c35282bb13ba 0xeac23187ed0fee 0x35d41cb42158ffa) (w 0x17ac2a48121042a 0x133426a84e309be 0x20042b8823b1006 0x1fa424087ef0ff2)) (q (w 0x1dd43fa8117005a 0x12042b8811e842b 0x1dd43fa807f0fd6 0x139403a407f842a) (w 0x200c153815280eb 0x200413f86c700ea 0x1fc3a88499093e 0x1fe401687e90fea))) (q (q (w 0xb63ba84810fde 0x1e543fb84070a6d 0x18d435884e30fda 0xb400f8287055a) (w 0x15d2016c4810eea 0x156a03ac7fb13ca 0x6ba016c7f5005a 0x1fe2c2867d0442)) (q (w 0x2e0408fc6ad0511 0x886152832e842b 0x5540ba80c901c6 0x28c2064c451005a) (w 0xa96240880101aa 0x177c01680c918c1 0x5da064c7f50902 0x1274278879107e2)))) (q (q (q (w 0x5543f787f90932 0x5fa153c0c9005a 0x133463084511772 0xb43fa84810476) (w 0x1a5a064c2a70192 0x17f40a2818300ae 0x3ec11d83ad01ae 0x1aec309821501ea)) (q (w 0x1ac402bc127055a 0x1e543fb801f055a 0x1fcc3fa84810fda 0x8ec5868802824f) (w 0x1fe409384991552 0x1fcc3fa84810fde 0x1ec0ee8b06824f 0x17a20bfc3910242))) (q (q (w 0x5ec22e80e30556 0x882062c02d018a 0x39c14740e382d6 0x38c0ba813305ea) (w 0x12a406280dd0b26 0x116c114802d0192 0x2dba062c4cd0bd2 0x1fe426680c502fe)) (q (w 0x122c00f802d0fde 0x1fd406487f30ea2 0x3163fa84810476 0x17ac0ee83f7160d) (w 0x3765b7849709ee 0x8a415581b90101 0x37409085f30bd2 0xb43f787f9018a))))) (q (q (q (q (w 0x1fcc3a8848b003e 0x49c70a87f50192 0x1fd424080c90fe6 0xb444e782808103) (w 0x200a062c48106ca 0x12043f580c511aa 0x1cc3f940c99002 0x11ec19181470ad2)) (q (w 0x1ff43a482010672 0xbac2c385851006 0x1fdc0b2816905ce 0x1fa401687ed0f2a) (w 0xa244d187071002 0xaec4ee82870c2a 0x9fc240823b07ca 0x2b2428240738fea))) (q (q (w 0x11c2d986990672 0xd32023c5870b12 0x183434c84430bf2 0x3763f687950fee) (w 0xce42bc824500f9 0xa0417382eb01ba 0xf9403983b5008e 0x9fc34180c90476)) (q (w 0x1fb43ca87f71002 0x2043f487f50902 0x279423740738be6 0x15e41268dee8103) (w 0x1e344198745014e 0x121c42a88990f86 0x32613f823b0d06 0x8ea06ec163104d)))) (q (q (q (w 0x37606e80e3890e 0x1d1407e8d031b39 0x95c12a807d01ba 0x37626682af0486) (w 0x38d4093c8e50575 0x1f9445285650a52 0x5962ab82af003e 0x221444180990b4d)) (q (w 0x179c16885830af6 0x7c2ab8bef00fa 0x330c129416b855e 0x209c5fc88830512) (w 0x5ac03e80e3055e 0xabc00f80dd02ca 0x115a06ec4cd0aae 0x69421e89c1128a))) (q (q (w 0x395419881590596 0x98c1e1807d0486 0x39c06684710aca 0x4ac4fd83f901c2) (w 0xabc4ab870501ba 0x155c0dd81b30372 0x274416040dd89de 0x212c4c087d30396)) (q (w 0x39c256811d0266 0x6ec4fd80d1044a 0xe14277855705e6 0x38e06e837906f6) (w 0x75402489d10af5 0x38c00f84110b06 0x133406e88571082 0xda42ab85eb055e)))))) (q (q (q (q (q (w 0x11945a840dd8aae 0xe0c31e86a50dba 0x27741a685a50882 0x8ec1d9870b1346) (w 0x212c14482bb0a12 0xdb4422884f1082 0xb442dd40e38b5e 0x395411585cf0e66)) (q (w 0x6e4204856504ae 0x1a2c29981bb0366 0x37d42cf411d850e 0x209c29985570aca) (w 0x38c4ab811d823a 0x12bc26684110b06 0x37425c85570376 0x209c16d859e82cb))) (q (q (w 0x12840a985650ebe 0x14cc27781650902 0x10442c180e312ae 0x6ec2ab84af099a) (w 0x37425c827f0d8e 0x3741b085570bd6 0x38e2998a9281bb 0x1424144826f04f1)) (q (w 0x596427884b1012 0x4761e085570239 0x142409980370afd 0x5940a783cd18ba) (w 0x5441e884f1096 0x179c2c1811d163a 0x6e4157828d12e6 0x3742ab83690376)))) (q (q (q (w 0x210201bccbb099a 0x1ab406d411d8476 0x128400f82890476 0xdc240811d16de) (w 0xda465d84cd09ee 0x3742ab81bb055e 0x7a06dc361006f 0x1b1c4138507002e)) (q (w 0x36c2f584cd04fe 0x47615780dd0aae 0xb740b9859f1985 0x160c14488cd023a) (w 0x7a08ec5570bce 0x2a4c00b85291c6a 0x181c1a94165855e 0x1124125824d05a6))) (q (q (w 0x1c2c0b285630e8a 0xa1c144868b0cb2 0x1f0c41988ab114a 0x174403e811d1132) (w 0x58406e8217055e 0x155c06d85eb006e 0xb0c2f5403781be 0x9541e085570366)) (q (w 0x209a06dc03701ba 0x124a064c5050192 0x5b469840df8676 0x18ec30686ff0dc2) (w 0x360208ec2d305b2 0x163c0e581658492 0x85c282807d0396 0x163a0b5c2890e16))))) (q (q (q (q (w 0x99c0b5811d0562 0x179c2c1856f033a 0x1c2c2ab82170ba2 0x15aa0b5c2891346) (w 0x12c429985c10712 0x13040fd801f085a 0x160c03e81cb045e 0x21dc2f585e7099a)) (q (w 0xabc0b585090bea 0x5ae06e85af0aae 0x20bc65781fb091d 0x2094402882f0a12) (w 0x27740dc82af02d6 0x5ae06e80db0576 0x17ac2668a4d10e9 0xd840b588a10f0e))) (q (q (w 0xdc2ab828d12e6 0x37c416416b81ba 0x47206fc9530f0e 0x4f40cd887117fe) (w 0x15644ef832305ba 0x9bc10b85d10676 0x1c2c14386150d16 0x5ac06f82891346)) (q (w 0x4f606e803701b6 0x4f42f385830bc1 0x5ac06d8557055e 0x179c2c183a2827b) (w 0x268c06f813d0aae 0xdc0b5826f0512 0x52206fc0dd01b6 0x10244b0413d92c2)))) (q (q (q (w 0x36c12b82af01e2 0x37437381b30a72 0x155c1b480370bd6 0x32400f40f181be) (w 0x90c12b80f1002e 0x1b9c27d83dd0a72 0x179c1b484cd08be 0xdc06d80df0bd6)) (q (w 0x6cc10b855701ba 0x17445914037855e 0x19406683d68193 0x2732032c31f01c2) (w 0x3541b183310792 0x20043fa840d05a2 0x1fbc240849916de 0x1fe4032835d0b06))) (q (q (w 0x13142668a270e0a 0xee439740cd8256 0x1fd406dc7f90812 0x1e5c1de806900c6) (w 0xe5c066835b05fa 0x1fbc1278225144e 0x3840f7832d0256 0x18e3fc870500ca)) (q (w 0xbf429881211479 0x13140ac81f70212 0x4ac23f87f900ca 0x200c46c853c80d3) (w 0x13143ba813300d2 0x4ac23f80e718c2 0x19417e87f50902 0x320c0c940698ff2))))))) (q (q (q (q (q (q (w 0xac51280a90156 0x60c073808508fe 0x54c363862b0302 0xfd41ad83bf0902) (w 0x5540ac850103ee 0x4ac12e80630266 0x13343fc8065065a 0x18d457a408585e2)) (q (w 0x54c27786d113f6 0xd6c24087f5010a 0x194095815903ee 0x18c09984cd0ff2) (w 0x1fd41f880da80c7 0xe9c0158313072e 0x5640fb85c306b6 0x18c27c84c500d2))) (q (q (w 0x1fbc070832d00ca 0xae382812b0ff2 0xed434986df0509 0x1d400f406382d2) (w 0x1fe42508b6f0902 0x19fc03140698fde 0x12043f687f709ba 0x18e40083e50fea)) (q (w 0x31403ac18d172d 0x200411d84cd005a 0x1fd4554880300d2 0x11ca042c4810fe6) (w 0x78c10f83b5008e 0x115c6a084bb0502 0x7c24c875101aa 0x200404287eb00ae)))) (q (q (q (w 0x2aa426886ad0d06 0x8ec144827f00d2 0x1e543fb84810fe6 0x5843fc87ef0fda) (w 0x1b02023c7f5005a 0x35411684bb076a 0x5843f687f7054a 0xf9414488cd005a)) (q (w 0x200424087f50476 0x1fbc24c807300ea 0x11c257802d0ff2 0x1ca023c7f500d2) (w 0x6245cb405780d2 0xb402384a900ae 0x2c4a023c0690fea 0x200c023802d09ee))) (q (q (w 0x2d442848062805b 0x5a41da83830d4a 0xf743fb8801119a 0x137414489a30fda) (w 0x1fd4554867f0476 0x11c59a84630902 0x1fea02bc02d0ffa 0x15c2d787fd0baa)) (q (w 0x278c14489a30e16 0x34fc36f85f9051a 0x2aa420383830d4a 0x120411d84dd0fee) (w 0x11c1ee802d0fea 0x268c144402d8fda 0x15e0738474808f 0x80a031cd951111))))) (q (q (q (q (w 0x336c156406985ba 0xb442ed814c80e7 0x216168843a80eb 0x31b2054c2630b29) (w 0x72c55c82b905a2 0x1f467d860f0d5a 0x103c3fc87a90512 0x37541b3835d04c6)) (q (w 0x6dc28b81bd0b2a 0x1f02062c1bb0a3a 0x120462d40cd8376 0xd7c51e8231099a) (w 0x98c2b9856f081e 0x142414489a3019a 0xe541c9889319f6 0x3144408c230a32))) (q (q (w 0x3160de81bb036e 0x1ecc28680990829 0x31443984d31086 0x6ec0db87c91102) (w 0x223c449807d037a 0x24241688be2818b 0x72c144860f0572 0x6dc611807d19f6)) (q (w 0x98c3fc81bb037a 0x145c062859506ce 0x1d425340c58a3a 0x6f40db81bb1846) (w 0x16541318c1880eb 0x16fc3fc8075019b 0x6f40db8c23067a 0x1f440982050376)))) (q (q (q (w 0x6dc0668c2280eb 0x204c10281bb037a 0x182404a89b8819b 0x9a402d8ba917ba) (w 0x16842bf8659017e 0x334284828707f6 0x33ec1028075048a 0x204c19e807d1126)) (q (w 0x1ecc28687c9018a 0x6f40db8c231086 0x247203ac93f0376 0xc344cb40c58602) (w 0x103c1a640cd80ea 0x120456f855d0a12 0x1f241c785851462 0x6ec67d8893127e))) (q (q (w 0x36e2d781bd036e 0x19cc06d80a90571 0x6ec67d81cb050e 0x243fc81bd036e) (w 0xb44054c07d00ea 0x1d40668cd91136 0xbdc15e40cd8e7a 0xa1c33981cb05a2)) (q (w 0x6f40db81bb19f6 0x1d400487f90fba 0xb8c05440db819a 0x3343b180db17c6) (w 0x220403a80090ff2 0x2a652e88b280eb 0x10a2066c9d70515 0x1d42cb40db840a)))))) (q (q (q (q (q (w 0x3c603a839681bf 0x2dba0a4c07512ad 0x1d417f414d80ea 0x5b603a830482d7) (w 0x2720bac07516c1 0x1d44e9409d80ea 0x5fe03a83d682f7 0x28a0c6c0751b95)) (q (w 0x1d408940a380ea 0x64e03a81a28227 0x9ca038c07500e1 0x1d403241a380ea) (w 0x304566842480cb 0xe842ba80730882 0x2c417a8053012a 0x6ce15a850480eb))) (q (q (w 0xdc403e82050afd 0x149a0dbc80706ea 0x21243e881cb024e 0x15ca0dcc37506de) (w 0x47c2344047808e 0x215208fc37306de 0x121c03987571b92 0xdcc1b7811f0912)) (q (w 0x47e0dc87ed03d6 0x4cc55e80990fa1 0x1f420ddc37106de 0x6ec0bf80e7078a) (w 0x28320ddc37106de 0x6da0dec00703f2 0x20dc41f884d023e 0x6dc426411f8376)))) (q (q (q (w 0x1aec25e813309fe 0x241b9837103a2 0x6e43f6811f1076 0x6de24080ac823f) (w 0x11a0ddc2ed0b39 0x11e08f837306ea 0xa24131870b11f9 0x6fc403411f808e)) (q (w 0x105c282831b05a2 0x149c0e08047103e 0x1fb400482890e16 0x21241b783750372) (w 0x11c11b87d0808f 0x149c087801310aa 0xbd4039870b106e 0xdd41b782890162))) (q (q (w 0x20fc0dc87ed06e6 0x212408f80e71092 0x6e43f6837506de 0x23c0a28182808f) (w 0x11c0748cd4823f 0x2c40a08b2e81d3 0x79c08f80e90302 0x209c3ce88290eaa)) (q (w 0x6e602382870c6a 0x106a0eeca050afd 0x22e410141eb802e 0x92430641f78302) (w 0x96426241f9848a 0x28ec0c04215884e 0x343c02982fa8443 0x19cc54487e1057e))))) (q (q (q (q (w 0x2c2112c0470c6a 0x8a614486ad0cea 0x3572115c46f00f9 0x924486422d85b6) (w 0x1fdc209422f8446 0x26411f81990366 0xaec468828708de 0x1646b741b3808e)) (q (w 0x892125c047020e 0xa1c2828093046e 0x5a2112c0fd0162 0x9362958521075e) (w 0x956288850f0a41 0x6640cf8e370f6d 0x216042859c833f 0x101c08f8d6f01ad))) (q (q (w 0x11c156823b0c26 0x80c0ef88d684af 0x9ce34586150af2 0x182213cc3ff0b01) (w 0x2a3c15f8727039e 0x10b2142c04701fa 0xaec46889b91b1a 0x36bc13c428b808e)) (q (w 0xbd40588143012a 0x101402f4279808e 0xf345888cae851f 0x4160828478854b) (w 0x180a153c0471365 0x11c00142ab808e 0xb0602386088007 0x2b02161c0470c15)))) (q (q (q (w 0x11c34942e3808e 0xbce023896485db 0x18f217bc0470d31 0x11c2fe42fb808e) (w 0xc16023860085ff 0x2e72189c0471745 0x11c5ee431f808e 0xd8602387b486bf)) (q (w 0x34fa09ac0470269 0x11c6884365808e 0xdb60238d4286cf 0x34a21b7c04714bd) (w 0x11c6b74371808e 0xdd60238d5a86e7 0x11621c1c0470c45 0x11c5214385808e))) (q (q (w 0xe2e023874e8713 0x104a1c7c0471b59 0x11c18a4391808e 0x8260238208862b) (w 0x6a02ac04700a9 0x11c107401b808e 0x29e02380a6841f 0x10c208cc0470231)) (q (w 0x11c14d4393808e 0x5c602381708537 0x16e20f3c04703cd 0x11c4af4395808e) (w 0x860238020872f 0x10206bc04701ad 0x11c0144041808e 0x1fe023807e8053)))))))) (q (q (q (q (q (q (w 0x2842023c04700e9 0x245f940758012 0xe9e70085788747 0x184c34586590306) (w 0x11ea1d5c1d1050e 0x9c415f43af8272 0xbd409f8278876b 0xef609584c48773)) (q (w 0x324a1e1c2c900c9 0x4cc0834127824e 0xd3c175860487af 0x1a0c57c84170a0a) (w 0xf445bd43f184fe 0x150c28f842a87a3 0x183411787030b92 0x277419e833706ae))) (q (q (w 0x7942a9422f8576 0xa0428f844718ca 0xbcc173859102e6 0x2fc17f835f0dd6) (w 0x9fc38983fb0b42 0x1812140c2bb13ba 0x16419243f586e6 0xacc17a43238646)) (q (w 0xbfc30242b38796 0xfe601085c887ef 0x1952206c0990851 0xf3a208c3a10912) (w 0xec13584850906 0x184c1d0830b0832 0x9ae15686bb0d62 0x9f2080c1e70201)))) (q (q (q (w 0xfba13ec94309e6 0x504161430b8742 0x3a405882f5012a 0x47c3ca87f703ce) (w 0xcd2074c2ad0c26 0x80a19ac183012a 0xfbe13a82e5052a 0x104e41281471009)) (q (w 0xb0a20ac2ff01ad 0xc14714442580b6 0x240446180950857 0x1234179442d823e) (w 0x184c08f837304ae 0x76432e4431855a 0x58c48483370672 0x3b4237443b80d2))) (q (q (w 0x111e1b881ac887b 0x1460d381a500a1 0x3c20d3c70504b9 0xbda224c96f1446) (w 0x2d5c27e44518c1a 0x1a6c1ea445785ea 0x39cc3a042ab8556 0x101421843d58812)) (q (w 0x4cc1be4459897e 0x117604a831e88b7 0x1d9c004843d0ff9 0x15fa1eac07d07aa) (w 0x2ea222fc05900b6 0x140c05644658626 0x1eac023887488e3 0x6e029801a88e7))))) (q (q (q (q (w 0x229201fc03f0475 0x13cc3c04475808e 0x122e20282ec8913 0x188430986830035) (w 0x9fc17a80b109ce 0x21c441287f3055a 0x5e42cd401b8f56 0x2d0435182f282f3)) (q (w 0x1ab41f284dd080e 0x2212247c2890476 0xf4c17f43d587aa 0x60c02d830a87a7) (w 0x101c55c805f011e 0x3ec31a86ad07ca 0x15d414382890476 0x124e467886e80bf))) (q (q (w 0x8a2183c3071c5d 0x1e6402f4499890e 0x127640d880b1022 0x9920cbc0fd032d) (w 0x3ec161449d893a 0x3f43ca805e8943 0x17a253c0fd0fee 0x12a6144870b033e)) (q (w 0x35c07a80fb07a5 0x22ac3e184190866 0x121c57585d3118a 0x8a206bc265090a) (w 0xbfc36d43d3894e 0x12b61608ba8894f 0x21f44018b491039 0x29654480a48963)))) (q (q (q (w 0x11d624c87c308e9 0x10c221cc4391131 0x206c3f48431880e 0x95a24cc4051022) (w 0x226440084bb8a06 0x1ff42ec84788983 0xa9444844d1805a 0x10ea26ac6eb0a1e)) (q (w 0x378c40b44e38812 0x126440744e5901e 0xf3406382fe89cf 0x47c3fb87fd05e6) (w 0x1352278c2ad0c26 0x101c278845906e6 0x101407284c1099e 0x25417a811f0cee))) (q (q (w 0x130615686130306 0x141c20386bd05d1 0xe6c408881b102e 0x504026840509a6) (w 0x2072267c493028e 0x135640d816f1462 0x13c613b83710cc9 0xe6e4078aeb0735)) (q (w 0x95a27bc44f0fe9 0x116625f84590922 0x183427cc3150725 0xe4a172c40505ca) (w 0xb9417744fb8082 0x13f607e83b885df 0x2ada286c0a70725 0x206c400878d04de)))))) (q (q (q (q (q (w 0x1466175865c8a2f 0x101c17b848d0725 0xacc2ac451d880a 0x9fc34181390676) (w 0x14ae0bf82648a43 0x9ca22dc45b05e9 0x117417a4537840a 0x3cc161445d8162)) (q (w 0x2e8229cc45d01f2 0x60c1d38e2b06ea 0x203472b880e874f 0xa7614e886e8a7b) (w 0x155e4378cf70d2d 0x31c00c82ff0dd5 0xf3408f8013054a 0x205c3f485f5080a))) (q (q (w 0x20343cc881b101e 0x21da2adc2ad0c26 0x11de156861308ee 0x13622b1cd1d00f9) (w 0x11e2027c04f01a6 0x2f32069c47d0966 0x27e4199404f809e 0x1e02780070b26)) (q (w 0x31c2a080950411 0xa741f08435195e 0xc44437849319ee 0x158c07380d3000e) (w 0xab430985d108ee 0x8a446185d2800f 0x1052027c2ad0c26 0x106404683ad1932)))) (q (q (q (w 0xab435884351706 0x34e11d82891346 0x34c3d5805f10e9 0x1aec30980d700fa) (w 0xa244d185b7055a 0x99402780f501f6 0x124c2ab8884809f 0x1aec0038265009e)) (q (w 0x1e08d89e3055a 0x1fcc3fa84eb0981 0x1aec4f1855b000e 0x1e2e882ad0236) (w 0x24f2027c33b075d 0x2e4263842b099a 0x11bc083813308be 0x6423183db00fa))) (q (q (w 0x17d4009849d000a 0x203c40b87e9102a 0xa02069c7991036 0x26e4203822f039a) (w 0x1e0c1228249040a 0x38ac1d587890f1a 0x264409c8143080a 0x9fc38381070132)) (q (w 0x41c60a82870cb2 0x387c069807d01af 0xa845d04209800e 0x4c17f88991156) (w 0xf6c6858005004a 0x4fc1d584c7078e 0x41c04c81330286 0x326415686a108de))))) (q (q (q (q (w 0x28f420782891346 0x26e40e683a68453 0x21fc44180990542 0x103c03e8229110a) (w 0x1a0c10484f3147a 0x1964156861304fe 0x1c70f80d3050e 0x86451a85188413)) (q (w 0x4e42ac803d009e 0x1a0c3ba80d707d2 0x1854156861304fe 0x20043fb87f5050e) (w 0x273c2b6403d8f2a 0xf42798a3d081e 0x268c06982090bf2 0x1e0038e1f0512))) (q (q (w 0x66c3bf878308b1 0x4f428b81f10a42 0x1a0c15784a50a7a 0x185415686bb04fe) (w 0x8642d5403d850e 0x1a402287df04be 0x20542fa84e702c6 0x1e6440d881702de)) (q (w 0x1a0c157880d1022 0x278c144870b04fe 0xf601e81610236 0xab435d81470981) (w 0x21c4271887a809f 0x1a0c157804f0f56 0x9bc144860f04fe 0x21dc04c80da81a7)))) (q (q (w 0xabc02780d310ea 0x1a0451a843a809f 0x124c3d7887f1112 0x1a0c01e826f009e) (w 0x183c156861304fe 0xf608d89e30512 0x13e1a4848b0359 0xd4c2c482950add)) (q (w 0x1f7c10f848d009e 0x58c0348407007e 0x203c0b788150bea 0x174440887991036) (w 0x1c2c13f8683055e 0x27c2891346 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(3,76473708540479245992337462),(4,1581239),(7,981883686357368922),(9,100614307520609),(11,121510666362994),(13,539799892283066741513970196502),(15,14362787926),(16,168799163856272483143475468774585410043938),(19,1121515066619011186),(20,309517352276634317415055220770),(21,986406528108871734),(22,119309226369078),(23,139102986526891),(25,9187451419146138624145),(26,76171477238713925323776114),(27,16979959863),(28,12550840434),(29,12766687287315840819219),(30,614084153027105075652584808503),(31,9334597490184165007416),(32,2028481147634191950828891317288966),(33,292766415130648598),(34,13355960682153648021546),(35,4206321569051258929174),(36,139102583791803),(37,136902151151792),(38,1135026965348057115),(39,626472620363605983169228521527),(40,623996740358795194363834056818),(42,2170465433734650055646644197867538),(43,130872971774374953070288910),(47,34760417793613067897724962),(48,75264635300050911911919730),(49,1135043460169924701),(50,8338914727845095194738),(51,503678055741790088286143465109240276279323),(52,1441218405574606903),(53,136902151053427),(54,1932100870829850671),(55,117279012911864392695742502),(56,626472923665098192828168077426),(57,47834259308566),(58,1116998822540869784),(59,1116958686003912803),(62,46),(63,517249969361716922252418954640481151582236),(64,117659959230511),(66,824194469963718682),(67,13208918158718316372006),(69,981848498159411250),(72,1414190210337841178),(75,5838921754),(77,16376160370),(78,98968060395688),(80,120410953146515),(81,76473745488014991617630322),(82,104582635916160367518736410),(83,15052993577442018517068),(84,1135043459901522009),(86,940931153109909574209830920251),(87,9187523502580646174871),(88,180238),(89,124258908258418),(90,11142671190110039826446),(91,563016481593196636),(98,1121523864993980569),(99,6107512851),(100,9334921798840191492241),(101,120960977617035),(102,9335043395481851289746),(103,120409073836179),(104,14497276099),(106,1116998272919207993),(108,6369444173129812637842476311650351),(110,139102919172151),(111,869297542957056153),(112,1017933926738837618),(113,1121526063077630097),(114,1558296054712188943),(116,819708464602726425),(120,116561924391106),(123,11437373171306787553299),(128,67796266542517852348368487818916413446),(129,2312442299146564760276648040136722),(130,972895731106128019),(131,385050),(134,15637995654),(137,75263639076779642816970886),(138,32947139636544433706827810),(140,1747451637511389201),(141,3408064),(142,33801217365467661710456948560858443338369357676578),(143,19193880587),(144,136354006147224),(145,1932094823783940111),(146,12618090917005437362198),(147,517972787999858726),(148,2312442300355490579888528234397719),(149,120410953375858),(150,11216057281166923104296),(151,2312442301262406305528384630046738),(152,7158178972145177116786),(154,1841990941238583302),(164,1139532216458084546),(166,1121515618656944322),(167,819754100241612915),(168,157233854144537),(169,193520556802136),(171,9150449852302700060736),(173,139104933027954),(174,7896044216647773003834),(175,1693419988130136120),(177,66524816007216),(178,3991996743188942522144407684479892077878231074),(179,66195551420748845068066905),(180,1693419988130267224),(181,76473745555581632492617842),(182,9335174018014933221490),(183,9150449853955188408377),(184,450395700019347473),(185,1693419988130267192),(186,995415927595483293),(188,1121520566727778418),(189,9335038905077705801922),(191,986406526230118514),(195,120410684416114),(198,98968060436625),(201,9335174016363585175666),(202,134704335839346),(203,11437499287489785290790),(207,24025686051),(208,1711436585663037532),(209,106114885968032),(210,873796743799586950),(211,1135043459768008818),(214,14905419600110310195234),(215,1711436585663037500),(216,9187577545778121031874),(217,100059920597039),(218,981884784526180375),(219,940931153109499728501597020219),(220,105563317559360),(221,66524816048153),(222,118209782112370),(223,1121499123901980838),(232,3506368),(233,10847144912192706764806),(234,107214867447922),(238,7084067697090454093866),(240,12766281925970344509532),(242,1711436585662906428),(243,1837523630058856473),(244,12766281925972357775452),(245,1139547609553887346),(246,1049459124130234482),(247,102816350888050),(249,7896026174758721044494),(250,247725470450499606),(251,292766964886224918),(252,123616354697173141394153506),(254,64473683330876377718920003313610309666),(257,175926223011896),(261,10994520702001000833034),(262,10994736881380184383498),(263,3689641581156973805602),(264,63779392602162),(265,11544125578),(266,120410953392282),(272,270248416054034454),(274,34457595885251622315941935),(275,563013182521303127),(277,22),(278,562985691509088281),(280,9298280537014675341427),(285,6510313560),(286,1139531115805499549),(293,14351814613166945746967),(294,113652235457531251960594505),(295,1017933926604423282),(297,1042382087290659613793833115686),(298,196819494412358),(299,30226724568591977314271255),(300,14832820437),(302,9298276030116244635762),(303,30790016974870),(304,1139534964968824946),(306,14362820694),(309,284757342565278253867430330374),(313,8782565638935674197615565276020778),(314,11289668611578937106450),(315,11289920813158069854226),(316,30226724550561634476802066),(318,139102919352506),(319,413),(321,981886985563209824),(322,51509958133631061579194132508990128138),(323,432),(324,420),(325,17780452845533653648742641614165655570),(326,416),(327,2332724721747460407770850443476998),(333,5821299173575732107058574642094106),(335,864754907847589938),(338,110025605586145804857073740),(339,264949393471234821048244518918),(340,111833681617250121631350834),(341,262470491963684835303855570950),(342,428),(345,270248417060904986),(349,424),(352,1823976541990764550),(353,1841990940500246534),(354,1288149352678916110),(355,1540347077950373975),(356,1017931725836279922),(357,7084369414624242950166),(369,15090724729618878808074),(370,58488567363354081573105672748999655449),(372,58830046847058),(374,1824012830304206920),(375,32155801483845605906637762598541042604198238421026),(376,124259646742642),(377,1747451636638908488),(378,213014),(379,1837523629186318408),(380,138553095848011),(381,1769969634775760968),(382,986407080079966322),(383,1751918947952836614),(385,282280555386464868729455443986),(386,1769933346462318598),(387,75263602079690012673384598),(388,1121515066753458290),(389,56630687907854),(391,12885286934),(392,7718330464),(393,1824007879146037254),(394,15052993577442018426905),(398,2398346971951317467150),(399,1842004685469474822),(400,71952335094392443547660377490425331735),(401,1414163272303001611),(405,6863013036624933077107),(406,1017933926738862194),(409,6863013045421294633075),(410,7018421859326256281319520256409626),(415,1121520564580032626),(417,11806479223652350386231),(419,517972787932479526),(422,63779392733266),(425,2515266397298923014271456770277404),(428,1139547610090455154),(429,986407080079450226),(430,1099002568590942322),(431,255045873156951779398740230154),(432,299613227610234533879222730786),(434,14942425704640249831496),(435,411077715827796721407849408258558233034758),(436,139104932954226),(437,1139547061005746291),(438,15053106169082507141192),(439,1837523630058799180),(440,1823983689890152463),(441,1751930493898776586),(442,1751932692922064902),(446,8080367511959618904086),(449,222846737750257574251306500102),(450,940872213068874027727917318216),(451,792356586586802898517442912311),(452,34456525915544701768908806),(453,15090724729618878930958),(454,2028471242300489109506482273075206),(455,27202970916779489044348943),(456,130869909614858717284810766),(457,15054128499942016950360),(458,53171148233307038469627069818600628230),(459,143617366974359995321851920390),(461,106394622675020510539767866),(462,8043753310219270684787),(465,63475468542804654927126617),(467,53175245827228865735690668003481993222),(468,13423403142),(469,7083842490719061532686),(474,11437499269896189689875),(476,3689785711738480771094),(477,1139547610493157490),(478,990912328974418034),(479,9187464955233519591538),(480,16980582593),(481,8338914727844826472562),(482,40686628233238),(484,986406527370879090),(485,32989308665882),(487,247615514018863101733507317766),(488,1630361895557357579),(489,6715132813418783506519),(490,1581162),(491,1269807),(492,1135009369000632363),(496,1630361895557636173),(499,1139534963089514610),(503,792374110366181863118170431506),(504,117270416733627992190091298),(505,972895728287670422),(506,247604632505755320172889169930),(507,247603725516224686323537100806),(508,20605366676720917908702815054700265506),(509,481918149437308975),(512,2351296),(517,60150553536432805996773516),(518,56628540203050),(520,463924093771784206),(521,981890284365807643),(522,2028481148843671343907465085403142),(523,4362567728),(525,139104932823154),(527,1121496923670519943),(528,12470404365078758055954),(529,12470512451469814947858),(530,15089774440959975768070),(532,463901001343385614),(533,212942008510136900825406062598),(534,708129208706739472801177206802),(536,299611716231630611905832566807),(537,436899747497435195),(538,6107389966),(539,7870515857365382719099762832277538),(540,206724829847640),(542,3691372569),(547,247603725626923168463912583183),(548,968390482211733654),(549,12214992950),(551,563003285842878523),(552,247613398103517349159771635746),(553,463901001410535438),(554,1135041810433212531),(555,972895723186774042),(557,986341650614378518),(558,224854087581718),(559,58830448975883),(560,11437526317883373985814),(562,2028466285099280232428369197883398),(567,385046),(568,7708108006276379231929685288427579),(569,981847396970061846),(570,9150098524249812295702),(573,32989308600346),(580,1139532216457232412),(583,309519467896989799045954986054),(585,119859250462747),(588,614074481251212438632392835095),(592,15089828484155235778570),(595,1625818158386462726),(596,4243215062696907702359),(597,819754099772031030),(598,2028401908288117789427740214116358),(600,86447494243346121168486487),(602,12765849529274531012690),(603,481917599077490714),(604,139101174341747),(605,30226724577600825836453911),(607,6107389974),(612,7785363769252576936051),(615,871585959134110382707926851611),(616,856719493663577882550742769718),(618,623996740285035259456425492538),(621,563008783400542234),(626,12765984637263284748314),(627,74960263824607592638070807),(629,981886985562406939),(632,282266651374322593258453221391),(634,15),(635,6715177842817316118582),(636,123323420671525002857250841),(637,555399311382334926454206189777778399854598),(638,3689785711738480943138),(639,102816619380850),(642,4362534960),(643,1585333595798208599),(645,819738705199775883),(646,123323420671525002857341004),(651,777501304935043455967577399361),(653,1135044009792184435),(654,15054128499943426261089),(656,35738087776285),(661,8080511658487937122390),(663,1621353597059530792),(664,1139547610090717298),(667,71946777731502781862255609681201717292),(668,1842004686878818314),(669,1139547610493419634),(675,1441220604597854264),(679,463901551636111385),(680,32947139636544433371283490),(681,1639378441399271468),(684,1441187618846343197),(686,118761685926088),(689,2342934),(691,986406526230020210),(696,68725987016733),(699,4612231007314788229180),(702,65289927034732198289293326),(703,58830449360938),(709,9298280537012527595635),(716,14020088509751536082989),(718,4362567736),(720,481918149437284378),(721,37783211921946417352228890),(722,199018786078797),(724,819734300173066256),(726,1135043461982617780),(728,7969961829223347151000),(730,9335174025162430021808),(734,1612345298024603689),(737,986406525491798130),(740,517973337956999210),(742,1121523865061097589),(750,108205723864023092169228335),(752,7084369443216041705531),(753,563013732344275036),(754,108205945224951976683896879),(758,9335169523761758757043),(759,4243233054552609906714),(762,102262299713594),(764,100063276458038),(765,14832836705),(767,11585037196439035723823),(770,14315123789751604543522),(771,91277847448039477437923375),(774,15089887040847405711394),(775,3449143),(776,211692274780913678),(777,3514655),(778,3547451),(782,1139531116342124698),(786,3350811),(787,1837534625711849512),(789,3383583),(793,14905446625006609326090),(794,3547423),(799,3186983),(801,3186987),(804,3350823),(806,1134992874849968189),(812,3547439),(816,3186995),(819,3350835),(821,8043343422170241392687),(825,3547447),(827,24294154275),(828,3416379),(831,9150404784419448447030),(834,707150362641645626),(837,3547457),(840,3318099),(842,12987070844371909402653),(847,3481935),(848,3514703),(849,3187027),(856,3514711),(861,3514715),(870,3514721),(889,80273610948714),(898,227),(901,3449191),(904,11806479192865622130736),(906,563016481593065532),(934,12766128789284396204058),(976,1747464832456163372),(984,98967590600800),(992,12550815916),(1007,13208413748962376736809),(1008,157236001693710),(1069,1134987379708313724),(1128,3481903),(1129,3383599),(1138,3481959),(1142,11142297321521979711530),(1148,539769060099315557196938428422),(1149,7383693401798299102307407240781868),(1155,282280554095039643588122443794),(1156,11437526296992653131814),(1158,37480722140563735033741346),(1159,14020088512500382261301),(1161,157233853964302),(1164,37782510824073876493189162),(1185,14765744323),(1191,120409074057373),(1196,1117010367546597430),(1197,3416445),(1200,1116998272918749241),(1201,1121496924475826326),(1207,14430003350),(1209,3416411),(1220,119857237196827),(1224,102265051201563),(1229,138553096110173),(1233,3449203),(1234,981884780365078567),(1237,102816753819802),(1243,3416435),(1244,11142315338119445266446),(1246,13651153631026661179442),(1249,136351925076011),(1251,13208332681418425950255),(1259,139102986346675),(1262,3481963),(1263,11585073225236054728730),(1265,3416427),(1266,117659959230487),(1272,14698438810),(1276,118211594215559),(1278,1103501219409182857),(1282,105560834596928),(1285,1914056233065988110),(1297,118211594494102),(1298,100065222246415),(1299,120410617782426),(1304,563016481593032760),(1308,563003285842837578),(1310,120960977617100),(1311,252231819058135054),(1339,1121530462130856089),(1340,1360145915297783846),(1348,157236001693722),(1351,1396163716999209010),(1354,11585037213481465954351),(1356,123323642009937538569273382),(1360,891425031574011810672575840326),(1363,68725987049560),(1364,68725987041368),(1365,986403780672577675),(1372,1540287703315832914),(1377,123617277192009961460531234),(1384,12953452601),(1385,139102986543307),(1389,767614100285683728870908674075),(1397,1117010367815032890),(1404,1441220608355999797),(1417,16980345037),(1420,972895730301067417),(1427,950328247362216010),(1436,68723839295536),(1441,15906463915),(1446,1378133375638200343),(1453,120960977158219),(1461,8117274542246364061836),(1462,1540294300318351379),(1466,1441220604597854256),(1478,13356040359),(1487,14020966716625669070901),(1488,117269494144196338226946082),(1490,200119438647340),(1492,122105197422654854925770786),(1494,120409073991837),(1496,981904030141407378),(1510,118211594076294),(1524,11437499272096421175334),(1526,29922832695026112912244742),(1527,12953518253),(1532,100062000963623),(1543,9298140903428007329856),(1548,562985691509047338),(1550,837768498281513018),(1553,864790096045736000),(1556,995415378779332754),(1557,963872585039691799),(1564,120410617364618),(1565,684577383084515351),(1578,7969961829223346929810),(1581,53332488683585),(1582,1558304301117038618),(1584,990912328639144093),(1586,13355929156955920621615),(1592,9335169515515353694236),(1600,136902150955161),(1609,13208386729564038815782),(1615,138546787311687),(1617,4036603678768488501333539082732380446903304226),(1629,16980345005),(1652,810742502202212376),(1661,98967590600806),(1663,1630433370859986986),(1665,1116992771199459367),(1669,183623408468015),(1670,1504258906229653551),(1671,1396163716999208998),(1678,19193520150),(1688,921139219441970303187357696050),(1701,123617129618052973334986786),(1708,12470512453119216607250),(1711,562999985562935343),(1725,157233853874183),(1727,108816532174561988472799270),(1728,59485386955573298366970991795922845730),(1730,53330676514872),(1733,950361788171845811),(1737,9150404801458388541468),(1740,563016480385097815),(1743,9187527987488173162550),(1760,157236001628185),(1767,13651730146204790177842),(1794,981902378725490711),(1804,139104597155997),(1807,16980336845),(1810,1121514517064655001),(1811,136903627448473),(1813,166029410197518),(1820,139104060399773),(1836,108203104088588605979025455),(1849,12953264273),(1868,136903694672041)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576540 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x73c1e880f307ed 0x10c19b8339038e 0x364c03489090a12 0x1e1c3c4876f0f06) (w 0x9fc34182af0a2e 0xa1c30a82890c1e 0x373a069c52104de 0xa244d18a3d081e)) (q (w 0x35c27980d281af 0xf470f804f04de 0x1744003811b13c6 0x9bc54a807c800f) (w 0x131a01ec2870c2a 0x13e099813918e2 0x4cc09c80670f01 0xdd4438860480cf))) (q (q (w 0x23c0c140d3828e 0x1cc0be830a81af 0x1874263840f078e 0x4cc09c878109e6) (w 0x4540d740db8742 0x4f6333851c822b 0xd3c24685a506c1 0xb7403484d502e6)) (q (w 0x30c09e8275055e 0x268c4f18af90ade 0x46c34586cd0e0e 0xab41a6827f0512) (w 0x20542fa82870b0a 0x1e6440d8817103a 0x9142a9413d9022 0x2641ba83ab0dd6)))) (q (q (q (w 0x15fc1f181c7820e 0x6403e83d918ca 0x22b428487c70026 0x7c608d89e3114e) (w 0x183401e86a90841 0xcdc19c80f3088a 0x97c54785730ade 0x9bc16e80690fbe)) (q (w 0x1c2c4d181f11006 0x1424144868b0ce6 0x22743e388ad050e 0x1c09e88a71166) (w 0x8042a68542807b 0x9a41af828a83e3 0x16841fd8143027e 0x1f0c44c807d1386))) (q (q (w 0x46c4f181f11156 0xcf445288ab0a12 0x826003813d007a 0x138417382eb0229) (w 0x2ce42bb859d0e26 0x1eec08ac33d04fe 0x4fc0ce83f68453 0x1f42d083fb0286)) (q (w 0x6bc28982230452 0x167438982e705d6 0x4c00c827f1672 0x934228422f867a) (w 0x17e43fd87f70f2a 0xb7417382eb0b32 0x1c4c38584e109ba 0x15dc2ce82290e0e))))) (q (q (q (q (w 0x161419e827f0512 0xf41048585045e 0x114201ec007027a 0x16640ef83e10886) (w 0x167438a8af9049a 0x1c1c389870b13c6 0xcf459c834d0d06 0x161413f82890236)) (q (w 0x21fc44488831116 0xc44442880f0f5e 0x34c2003c007007a 0x1834378870311f6) (w 0xa244d183370672 0x8041118542807b 0x78c0ec8126827b 0x14242ce8505007a))) (q (q (w 0x14241028ca283b3 0x1e243c3876f0f06 0x826632807c8403 0x7740998b5b0825) (w 0x278c104880483bb 0x8264178a050236 0x201410e81dd0121 0x2ec134805483bb)) (q (w 0x1bba02ac2f50796 0xecc5d2848d05da 0x1de2111c23b0b4a 0x774209813909e6) (w 0x20d2048c8050122 0x24411184cd0bd6 0x20cc41482090a92 0x46c4f182870c2a)))) (q (q (q (w 0x1c41a882f140a 0x2c62048c007104e 0x76c3f585250732 0xdb43aa81ad1a96) (w 0x124424a826506ca 0x5cc0b48481090e 0x138426e834506c2 0x1e7405b81af121e)) (q (w 0x1c1c2c288051052 0xa24385827f0e26 0xc6c1c6871483b7 0x13741b041dd8286) (w 0x39c1d1815302d2 0x152c00c81dd05ea 0x20a43ce81db0026 0x166438386c7105a))) (q (q (w 0x9a413f87130b0a 0x1fa0edc40f100a 0x4e418d87150886 0x13d40c1407f828e) (w 0x17840ed807f03bb 0x1c2c383824d105e 0x28141a6882d0512 0x9fc3898585053e)) (q (w 0x20a440288330122 0x1e00382ad0c26 0x3474686861f0201 0x6403e83050586) (w 0x1a8430982af0026 0x139c2b1407f855a 0x1e6440883cd00fe 0x5040a288151036)))))) (q (q (q (q (q (w 0x205c1568613101a 0xcdc139407f901e 0x81404c83a70352 0xabc009801900fa) (w 0x101417940918cb2 0x10c01f8373091a 0x101c04884eb05ba 0xa1c43887ab0286)) (q (w 0xab4309827f0d06 0x51c43d814710ee 0x1c03f8493009a 0xf1c6868264809b) (w 0x54c26684c7077a 0x2054009816700fa 0xab4350827f0d8e 0x1c140328aea80ff))) (q (q (w 0x1c03f816f007e 0x1fe40e880f1036 0xab43508d0d1149 0x13cc1de826500fa) (w 0x22cc027878d078e 0x992027c1390266 0xef40be840f08d6 0xb9c26683a7098a)) (q (w 0x59c01f81530872 0x4cc009807d0032 0x9fc38386c70d06 0x196415686b10c26) (w 0x5f40f94091850e 0x13cc021831b077a 0x1fec4c882dd00d2 0x40613f86830266)))) (q (q (q (w 0x13120b3c70500c9 0x76e28384cd058e 0x4040b38265090e 0x9fc36381330122) (w 0x1e02048c2ad0d62 0x1b415641018c3a 0x3f4021406d9106 0x1f2021c9610fea)) (q (w 0x122426383c700da 0x244080812b04ca 0x1b609c8133000e 0xef4048c4ed034d) (w 0x2a40ed41018256 0x1b1c099810104ca 0x229c15686b104fe 0x4e4036878f1116))) (q (q (w 0x134099807f009e 0x5f4023404d800e 0x43c009404f8616 0x3f4295406d82fe) (w 0x41c03e407f81ce 0x1aa2026c04d0153 0x692080c4230586 0x16720d2c0b30196)) (q (w 0xb0a0d3c8010566 0x76e009851d0032 0x9fc363839b1019 0x5140e7838883e7) (w 0x5bc5448d0f151e 0x1c40a880d0fd2 0x9fc36384ce839f 0x402104c80d0ba2))))) (q (q (q (q (w 0x317406384bd09ae 0x7435d808f079a 0xbd415686130306 0x1e6440688170412) (w 0x4062318007009a 0x4c00c84ad00f9 0x2ce42ce82e70926 0x4fc43d87ab10e2)) (q (w 0x21419e81470286 0x1340808209867a 0x88c10481f28447 0x120422b41f3809a) (w 0xe1a104c4d31552 0x1fca111c4eb028e 0xacc0ce80bb085a 0x45c11182f50796))) (q (q (w 0x40419e854701aa 0x1a0c156861308c6 0x4060f9804d04fe 0x45e40d8af9039d) (w 0x88c54484f70fe5 0x183c0808265022e 0xab414486830c26 0x40602681f304fe)) (q (w 0x45e40d806d101d 0xe0c2668351086d 0x2e407d84c705fe 0x13c02383c700b6) (w 0x9fc3898683095e 0x45c132804f8266 0x1c080804d0266 0x45e40a87991022)))) (q (q (q (w 0xdc417f8ba907e1 0x9fc3418af9011a 0x184c08b81dc839f 0x16c1554117855a) (w 0x1e320eec40307be 0x6ec3af40918122 0xef4085809100da 0x1b6099812b02fe)) (q (w 0x2ae40be82e3014d 0x1ac43098475080a 0x22943e18899055a 0x93c12e840f1112) (w 0x50c09984af0e0a 0xcf409c806d04ca 0x11d444140918ba2 0xa24385819f008e))) (q (q (w 0x145408a887e8377 0x9dc60c8219035a 0x3ec00182c10cc6 0x2ce40ef819f0376) (w 0x167417382890e16 0x1f208ac2af067a 0xc331827707f6 0xabc0cf81bb01f6)) (q (w 0x167417382890e16 0x50c2578115067a 0x1b40488265027e 0x1b619e85d10272) (w 0x24628a8513035d 0x45c080800700d9 0x864177406d809a 0xc945ba829303be))))))) (q (q (q (q (q (q (w 0x18ac33c86830d8e 0x6040fb82210c5a 0x4563e18899067a 0x39c5e687050069) (w 0x4ac15785d1022a 0x24448341159112 0xb9c05d81bb8432 0xf2c23d81df0e26)) (q (w 0x2ce413f859d05ea 0x45619e82af022a 0x1c4c07a82930375 0xbd41e5847b03be) (w 0x99459c827f0b3a 0x45c19e806d022a 0x4040268007055e 0x2c405f838e80db))) (q (q (w 0x1744280816104be 0x85407387e90f32 0x4ac0bf83bd144e 0x1c08084af009a) (w 0x456099806d02de 0xd3c05f8461025d 0xa242ce825f0c1e 0x13408a826501fa)) (q (w 0x206c3cc8811000e 0x1b40b787e9102a 0x4040038166822b 0x25c132411780da) (w 0x1b43f48115022e 0x45607e8046812f 0x12bc3e188a51002 0x404036816704ca)))) (q (q (q (w 0xeb42344117800e 0x1314171840f06da 0x141c1be84cd02fa 0xd0c3ca804312b2) (w 0x1a0c0998143022e 0xab435886130d8e 0x99413f87130122 0x1b404b833d02ce)) (q (w 0x10e003804d0202 0xbd417380bb0205 0x69c15983cb08f6 0x77c38980910086) (w 0xcf459c827f0b3a 0x1c026806d012e 0x13614d81828087 0x1b621a81230559))) (q (q (w 0x23c20380bd0829 0x20a43ce874d00da 0x209425f8435003a 0x201420982ad0d76) (w 0x7602188270086 0x14740ed85390fd5 0x121c55c406d906a 0x18741de840f04ca)) (q (w 0x4fc3bc806d09e6 0x1e7409981390286 0x1b1c41688051052 0x2a415686b104fe) (w 0x10c003801d1066 0xc2a003c043104e 0x38ac1c8401d879a 0x133420d40438cb2))))) (q (q (q (q (w 0x2546bd406d8866 0x4061d28d0a812f 0x1bac32182ff0416 0x47c2a082a5043a) (w 0x1a842bf89e3080a 0xf3408d80c70c26 0x20542fa8817055a 0x51c05441038f32)) (q (w 0x48e2e88103022f 0x9941fe8b270ab9 0xab435881250162 0xf3a0b3caa90902) (w 0xe741d4843f0032 0x5be2ae847d0afa 0x5bc13280fb04d5 0x5040b380e702fa))) (q (q (w 0x101c24083350a36 0xab455486130d76 0x1e6440a881d09a6 0x48c08b81679022) (w 0xf3440b4123800e 0x1b440a80990616 0x1b603e81eb04ca 0x5be74c83091839)) (q (w 0x50403e8d0d0605 0x205c27283cd05d2 0x1a8435d8405080e 0x207426982ad1552) (w 0x45c0368811102a 0x2432036c0070246 0x17fc6328269080a 0x4f403e82870c2a)))) (q (q (q (w 0x7642de803d082e 0x20342d788770a12 0xa2438588710f56 0x43423e411790ea) (w 0x10ac062849f0032 0x4fc07382e50eba 0x41c23782450286 0x1eac157846300fa)) (q (w 0x2ce40ef86c710e2 0x9fc341880d0a8e 0x48e2408470818b 0x203406282650952) (w 0x9fc389868310e2 0x46c4f1811710ea 0x28a062c06d000e 0x184c16283011c32))) (q (q (w 0x3bc15680990eba 0x7ac132847300fa 0xd7a077c83d02b6 0xb3208bc143027e) (w 0x506712849f07e6 0xb44172875d0216 0x13ea085c8710f56 0x50c0e6842b063e)) (q (w 0x34740c189b90176 0x2464341862b11a6 0x1b44202810b0a8e 0xc74124824504e6) (w 0x118c03e8099040a 0x21c43d58875055e 0x2034077887d067a 0x1b400380c510ee)))))) (q (q (q (q (q (w 0x1a0c38981228217 0x9941d0827f091e 0x314077887d0216 0x1b4406887510e2) (w 0x124c054406d800e 0x59c406406d80da 0x3be7028472818b 0x203408185d10189)) (q (w 0x143c25d40c5800e 0x14e419b87031a62 0x19dc072826f13be 0x99410484d1023e) (w 0x12fc21a80a501ce 0x1aec30985af028e 0x185414489a3055a 0x1c08d89e3050e))) (q (q (w 0x6c3ae40a5818a 0x1084240849f01e6 0x1fcc41e84630362 0x1074142401b881e) (w 0x1114354801b04ca 0xaa42b985390b06 0x9bc28483d1027a 0x21c43f98877041e)) (q (w 0x31405288750f56 0x278c14489a30c1e 0x6e03680070236 0x20745548d591471) (w 0x11b2052c46303d6 0x9941d080fd014e 0xc16186a5014a 0x31c202811f012e)))) (q (q (q (w 0xab41e686130d62 0x1e6440a87e9102e 0x12ec0f440a59022 0x1aec401889d0f8e) (w 0x106c15684bf0412 0x3160528147002e 0x1334309841b0961 0x9942278433055a)) (q (w 0x3a062c0a5018a 0x9c71280d3042e 0xacc16c82d3093e 0x8b42a3875d05a2) (w 0x1eac0f5887d067a 0x184c04b827f0d06 0x3bc132400f855a 0x31440687f3001e))) (q (q (w 0x1b4003801b001f 0x1ec401b888a8037 0xc8401983070a8e 0x1cec1b9849f0312) (w 0x224047878104ca 0x148434180e701fa 0x9fc14384bf086a 0x21bc24987f50506)) (q (w 0x6c40787af10fe 0x16d200dc00700da 0x9e0a4849b0a66 0x15cc2a082971219) (w 0x131c20783c70ada 0x205c2fa8027098a 0x174414489a30f32 0x3ec21280a68067))))) (q (q (q (q (w 0xcc132805f1a1a 0x2e41218249048a 0x11bc1c884050266 0x204403e8099020e) (w 0xab435082870f32 0x107c3a94033902a 0x11f418a8b8d021a 0x12043068e990462)) (q (w 0x133412c8153173e 0x1b640e87991022 0x342c2c683a5072d 0x103c1e3856d0ae6) (w 0x17d422f84c5098e 0x924122806d102e 0xe4409980b901ce 0x1f404c810708de))) (q (q (w 0xa1c3cc8811055e 0xab435087130d06 0x207420282891346 0x1b640a827f0d8e) (w 0x2a8428485030709 0xbec53b86dd0b06 0x1204241815d090a 0x1b4132805f0742)) (q (w 0x278c019881d080a 0xa2408d87130e16 0x20443cc881504fe 0x132019c0070b5e) (w 0x22343db87871322 0x91419b8200809b 0x16742ac89e30492 0x9fc341811b0756)))) (q (q (q (w 0x126c29985cf05a2 0x1f42e884f30292 0xe04274406d800e 0x1204361839518b6) (w 0x9423e82c30856 0x131c1e38d0b0732 0x39c12482451c56 0x4cc09c8143027e)) (q (w 0x101434186a10cb2 0xa1c083846f0756 0x118c036827f055a 0x174401982af095e) (w 0x29a036c07d0132 0x1334279823b0f06 0x22840e989b88113 0x22426383c70616))) (q (q (w 0x67c17183050c8a 0x50c09f80fb0492 0x1c2c32c81330272 0x11bc1d584050c26) (w 0xab41448287020e 0x1f404c806d04ca 0x1572036c033055e 0x146a062c427092e)) (q (w 0x22441ca40c78936 0x640e0842b1372 0x914715832b0666 0x50c09f80e70492) (w 0x11bc1d586830cb2 0x26413f8287020e 0xabc23180a100fa 0x2272050c01b0066)))))))) (q (q (q (q (q (q (q (w 0x8ec24080a7015a 0x2b613f87130d06 0x396446850d114d 0xf1c0e084c90985) (w 0xe8418581dd068e 0xc7c05684cd01ca 0x39c07a80fb0266 0x12bc20280b10306)) (q (w 0x1a84309827f0d8e 0xa24385819f055a 0x2b45b682c281df 0xab4358840507fe) (w 0x212081c08f012a 0x229c19e83b902fa 0xa24385819f111a 0x17e053805e810b))) (q (q (w 0xf945b682c304aa 0x23c08180850742 0xab435880ef012a 0x216144870b033e) (w 0x133404acb5b0615 0x992056c0ad01ca 0xcc03680a1010a 0x132019c0070036)) (q (w 0x45a026c4cd09e6 0xcaa036c9b904d2 0x5403e846f01ce 0x2ba019c0330016) (w 0x7b4513810f0226 0x1572042c12b02fe 0x12042a4816f01c6 0xb32050c1530342)))) (q (q (q (w 0xd6c08789f90b8a 0x1b1c05084cd034a 0x60c316862b12b6 0x160c40e80850266) (w 0x1c141ae85310166 0x4ac0de84090e62 0x207427780a2810b 0x4cc0278301098e)) (q (w 0x11c08383c71856 0x205404282650616 0x26425788110f32 0x56c0b581b0810b) (w 0xe6417e40a18256 0x39c0878113078a 0x132c0bf8a27078e 0xcf41ec40a38256))) (q (q (w 0x2cc13183250652 0x19e409580a10e0a 0x28c09981830c5a 0x2be0428099037a) (w 0x1360ad804d0bd1 0x101402680890129 0x3ec0cf831f015a 0x1b1c38581330272)) (q (w 0xa24083846f080a 0x214057826504fe 0xcf42d1404d8132 0x160c09984cd040a) (w 0x250c13e86f310b6 0x54404809b13e2 0x1f4026800b0022 0x4600d8033000e))))) (q (q (q (q (w 0x41c442831100cd 0xa244d1880f00fa 0x26403685fe8067 0xc4402a81f100fa) (w 0x2ce42a381df110a 0x1ebc019888b067a 0x203c13f868310fe 0x220c14386150cb2)) (q (w 0x4408d89e30036 0x99406d81068067 0x136420880f0142 0x19e419382051109) (w 0x28c09981830c5a 0xcf404c8841037a 0x220c03e804d1116 0x203c003801b0066))) (q (q (w 0x14dc0ee40558022 0x1a8407a80fb048a 0xa1c0238b39020e 0x15413283a1055a) (w 0x264026888b067a 0x203c15784af00fa 0xcc441887f0f5e 0x4600880070036)) (q (w 0xce2d489b90e81 0xe6423e8b130299 0x9c26383c71a16 0x11bc121813301ce) (w 0xab435081b3020e 0xa3a013c27d00fa 0x25c2428073011e 0xf4c1d080fd0fc2)))) (q (q (q (w 0x20443cc88150fd2 0x34c2023c2ad0c26 0xb4c38182790a1e 0x2a24547845d027e) (w 0xab4309826f01fa 0x13614489a30c1e 0x101463280fb038d 0x1f43fe85f908de)) (q (w 0x994023819f009a 0x1c2c2d785d1004e 0x4408d89e30512 0x1ba013c0070036) (w 0x6cc23782490496 0x1f404c81cb0852 0x1e6440a87e90bea 0x156144870b0b5e))) (q (q (w 0x25bc068849f0221 0x102a005c00b002a 0x1ec29a810d0062 0xb43ba823108fa) (w 0xcf426e8436802b 0xc644888ad06de 0x10a4033cc19114d 0x14e41b98031040a)) (q (w 0x38ac019801504de 0x90c09c814301ce 0x6cc083846f0132 0x1c4c341840900fa) (w 0x154143865904fe 0x31400580f107ba 0x2441dc400b818e 0x1c4c07e804d067a)))))) (q (q (q (q (q (w 0x35c161401584fe 0x29c5b680fb063e 0xf4c1d084050772 0x67c00a87fb0fee) (w 0x1c2c15686b10c26 0x2c13280470512 0x6c00385af004e 0xb442ac400b8022)) (q (w 0x13cc27780710eea 0xd640c380cc802b 0x1fa40ea80150a62 0x48c24740158056) (w 0x1fdc25780151006 0x1a0c01582650fd2 0xe84382827f0e26 0x563fd802b04ca))) (q (q (w 0x131a013c48708b5 0xc62798e3919fe 0x15cc2b784450841 0x21d410488a68067) (w 0xa401888a6808f 0x26940e5888d1322 0x4cc0a38adb0332 0x81400485ef04de)) (q (w 0xa1c32c82890c1e 0x21d2014c28d13c6 0x4cc0be807f0852 0x814014814708de) (w 0x1f2026c07d020e 0x104215405594f2 0x200c237839300be 0x13ac18f87750062)))) (q (q (q (w 0x4cc09c8143027e 0x9fc36387950fee 0x8143fd85c907c6 0x41c004828d13c6) (w 0x15fc32c8055039a 0x1f410285f9050e 0x156004804d0ff6 0xa5c0f284dd0231)) (q (w 0x45c1ba834107f6 0x2c44dc824701f6 0x1f43978a25016a 0x1c4c3ca87f70ff6) (w 0x1b6143865904fe 0x6a41a2827707f5 0x71432d866504a2 0x2d44dc83750582))) (q (q (w 0x1fec1aa817d01f6 0x99409f81430f2a 0x200c14386590056 0x1dd414689e30062) (w 0x13ac10281330272 0x1b404f8d1d0012 0x184c4f180311006 0xac13282ad051a)) (q (w 0x4cc09c84eb0eea 0x13403e82050012 0x13c40c1403180aa 0xbd430980bb052a) (w 0xc415684b70b42 0x1f4026879500aa 0x8ea018c00907aa 0xa403e404d8886))))) (q (q (q (q (w 0xc400487f507aa 0x124c03f822a8053 0xc43fa81330052 0xa9a014c0a90012) (w 0xafc049827104ce 0xc6144860f0162 0x23402ac2930711 0x2c415f82bd0126)) (q (w 0x29424c406d85ea 0x994032880d0f32 0x1be38287e901fa 0x1b40148009101e) (w 0x183c3f488150396 0x1b600480290512 0x1f202ac0550579 0x196c096406d80da))) (q (q (w 0x114c0ff824b03c6 0xd542ee80990852 0x205c40788150f32 0x1fa403682890e16) (w 0x8ac03e80090052 0x24c02a82be8053 0x18ca029c0530396 0x114c02c82190582)) (q (w 0x3cc07c817d0852 0x604029818480ab 0x271a029c6350ce6 0x10bc08240218042) (w 0x860108c6480db 0x1c61ac8d8b0a61 0x131a039c029000d 0x3fc1b3407b8266)))) (q (q (q (w 0x23b415f80f70336 0x15ba03fc3190396 0x1732042c5150a1e 0x103c29282110a52) (w 0x39c23e84790732 0x1c2c1438673057e 0x7c044c49f0512 0x20942098208811b)) (q (w 0x134c0db8aa8811f 0x25613f87130d06 0x23b414c82d900fd 0x19cc32c84170a0a) (w 0x13f4413407f850e 0x45445340978f3a 0x26e144870b033e 0x1c4204fc40501c9))) (q (q (w 0x1a2c339861501b2 0x357c43740a3867a 0x1b624f806c814b 0x72c303835717d1) (w 0x19c054c26f07f6 0x23a033c26f040a 0x7a047c02900ca 0x26e25780650136)) (q (w 0x2b613682b10515 0x87c124826706a5 0x19cc2ce85050572 0x91447640af850e) (w 0xd240b240b383fe 0x4742ce8505015e 0x1e642d785d10bea 0x268c38581cb1022))))))) (q (q (q (q (q (q (w 0xa1c32c80b30512 0xa4402881500e6 0x17ec4eb40af902e 0x56c1ac807100c2) (w 0x1cc1578705015e 0x28605081ea80c3 0x186407806100f9 0x281410281cb0041)) (q (w 0x1c2c3ce882f105a 0x9bc042828d13c6 0xe9a010c2891346 0x14140e48337046e) (w 0x9fc3418be90b3a 0xa1c33986350cb2 0xa244d1826f010a 0x1744030807d0042))) (q (q (w 0x2343b340af8052 0xabc0e580a9032e 0x9bc14386730cb2 0x1edc5f6803c811b) (w 0x50c56d83390392 0x81425b83fb027e 0x19642d7808d1142 0xa344f182870ce6)) (q (w 0xa244d1826f010a 0xbfc1ab8322807b 0x7c07f80f700fe 0x1eec3b381fd0112) (w 0xabc0e580a9057e 0xa1c30a86730cb2 0xa244d1826f010a 0xf203fc2db05a2)))) (q (q (q (w 0xb4416982db05b2 0x17440148021015e 0xf603e807300c2 0xa8c1b4855f0775) (w 0x1c1401e835900e2 0x59201ec073055e 0x1a0c10185050696 0x186144870b04fe)) (q (w 0x18416982d91b01 0x205440e81cb0166 0x204440b88050bea 0xa1c32c80290f32) (w 0x1c601e82890e16 0x841fd85d718c9 0x278c417829f140a 0x28a010c26f051a))) (q (q (w 0x19c45688a100fe 0x16bc03e80710042 0xa1c32c867300e6 0x7a010c03d0052) (w 0x3c17a8065009e 0x1c14157800700de 0x201440887990042 0xf440e88150052)) (q (w 0x9240944007901e 0x141415c82bd0696 0x19cc13f86830406 0x25c00f4067850e) (w 0x20a44138835011e 0x8438282af0052 0x3a037c007007a 0xf4157888b0136))))) (q (q (q (q (w 0x1bc03980210e0a 0x1eec27e8884801f 0xfec0ce80ac807b 0x19400f803d040a) (w 0x84157807d0e0a 0xb4c389833d0122 0x9fc341800f0a8e 0x34a010c06f000e)) (q (w 0x1eac4dc82b30126 0x19ac04a81cb10ee 0xa1c32c8021014a 0x924122833d00e6) (w 0x151c169807d1672 0x1c13f8683001e 0x30a420d400780de 0x861318358801f))) (q (q (w 0x6c3fa800b0029 0x2e00380290022 0x2ae2008c3010281 0x101c05382f7009a) (w 0x50c008826505c6 0x101407386350d62 0x11bc14382ad020e 0x1fac4138099105a)) (q (w 0x2c402879d1052 0x1cc03e80070052 0x1134502856c800f 0xe4c2748407071a) (w 0x1040bf86bf0476 0x104c1ba831f136e 0x3ac09981430272 0x46c20286cd01ce)))) (q (q (q (w 0x74418781070372 0x209c414879d100a 0x2c00380290eaa 0x99200ac07300fa) (w 0x1d5441680150822 0xa400588270132 0x1e03e800700e6 0x2ea2005c40509f1)) (q (w 0x327c1a3401585da 0x14c200dc8a7115a 0xc5c003400f801e 0x18745a185ec8053) (w 0x55411e894f09e6 0x2eb4003403d800e 0x1961988006809b 0x1a037c27b000d))) (q (q (w 0x56400340718262 0x1fe197800680e7 0x9d2044c0290419 0xa40a5408d8052) (w 0x2460f78006811f 0x1a04ac0290d09 0x2aac00340979356 0x28e19f80068137)) (q (w 0x1a052c0291699 0xf9c00340a798c2 0x2b601483528153 0x1a057c02911f1) (w 0x1f0400340b5819e 0xe601c8006818b 0x1a066c1bf000d 0xb2400340cf89fe)))))) (q (q (q (q (q (w 0x34e014839681a3 0x1a06bc94f000d 0x37c00340498092 0x326064800681b3) (w 0x892003c23d000d 0xa41f740db8052 0x13e014804e81bf 0x4ba02ac02900a9)) (q (w 0xa402940e38052 0xa6014806680a7 0x1e00384f3005d 0x2ec05e85f90ae5) (w 0x1a543ba402f81e6 0x142033c8011006 0x4ac1e1832d006a 0x524569817a806b))) (q (q (w 0x32a028ca230892 0x4ac01a85ad05e2 0x15b201ac32d06ba 0x32e2fc88030cfe) (w 0x3a203bc0771149 0x144c2f140e581da 0x128402f40ef8a2a 0x228443381250076)) (q (w 0x1c026403b823e 0x25e04b8362800f 0x1fd2078c1fb00c9 0x4ec26d406780ce) (w 0x1ff440187f30eea 0x120409d845681ef 0xae461d825e81ff 0x60a081c2890c1e)))) (q (q (q (w 0xae2082c0b100aa 0x84a085c26705a6 0x1fc25c814f001a 0x162414f400d80ca) (w 0xbc07c82a704ce 0x14b41a383f90062 0x20a441785e50396 0x20b441987eb0f3a)) (q (w 0xa244d182bb11ca 0x16242978172821b 0xdcc5f684910db6 0x1514441805b007e) (w 0x60c2a4802f0a86 0x8dc119836b0162 0xb740b188a1048a 0x340c0e581c90386))) (q (q (w 0x1c1c15686130332 0x268c15d89dd04fe 0xa9a01fc07d0512 0x3e412481270a22) (w 0x2c42298105005e 0x42c4d182ad0c26 0x43e0cd82890c1e 0x86c44c80770239)) (q (w 0x8d4282841702c6 0x2394206819b021e 0x44614489a30576 0x3e415383710481) (w 0x75c15e82711752 0x33ec16e890902c6 0x1edc44688a51142 0xdc01f810b0222))))) (q (q (q (q (w 0x183c15d88d10ba2 0xdaa01fc07d0512 0x10a085c5c90a92 0x15ba089c2390466) (w 0x10ac2c4866301be 0xe8406fc2a70006 0x8d4058802f004a 0xa244d1827f0d06)) (q (w 0x149c3fe82070f2a 0x1fdc08985230a5a 0xaec47285f9050e 0x1ff408581b30ff6) (w 0x1f401f87fb1002 0x1f400685d1021a 0x35fc1b986da807f 0xfe40eb8031040e))) (q (q (w 0x72c01b89c71846 0x1e74414882f140a 0x23942e8882d0fd6 0x26408740318576) (w 0x7a085c1cb081a 0x3f4087c7651c4e 0x42c67d846f087a 0xbfc3d0410b806e)) (q (w 0x17242bf81cd07c6 0x44e15d88d10482 0xd1c6bf83a5094d 0x92412281130466) (w 0x2640d980b908be 0x17e43fe810708de 0x174408587950ff6 0xc415d88e50b5e)))) (q (q (q (w 0x1f4006803f0b5e 0x184c7158104801b 0xc615d88d1055a 0xfe13382d70571) (w 0xb043ef85110359 0x81c0ff85091cb2 0x10a4018802f01f2 0x239446880b11c56)) (q (w 0x72c01f89a30576 0x1f404c82890c1e 0x81c1618a98820b 0x10a401780f903c6) (w 0xa244d180b108a6 0xaec47281cb0a46 0x1dc45580990217 0x41603e81050f86))) (q (q (w 0x1b7c35183130841 0x11041db852f0db6 0xadc51881730422 0x9fc38381c3056a) (w 0x5ca08ac0f90b0a 0x90415382e103c6 0x3e408a803f047e 0x2c43f08183005e)) (q (w 0x9fc38382ad0c26 0x268c30782bb11a2 0x228444687b70512 0x229445380990b0a) (w 0xe3201fc07d020a 0xa5438a81af07d6 0xd1a061c0c301a6 0x117c06181cd004a))))))))) (q (q (q (q (q (q (q (q (w 0xab430980b10306 0xa244d1856f0e26 0x1c1c15d88e5049a 0x1ff404c80c384fe) (w 0x200c2fc88010cfe 0x1e543fb87fb0196 0x1f414489a3007e 0x3b40874105801a)) (q (w 0xab430980b10fc2 0xc4284810a821f 0x26415d88d11c56 0x42e03e80318b5e) (w 0xc4c0bb817510e9 0x19345d4818900f2 0x1674282873f0696 0xb4418685e502e2))) (q (q (w 0x11542e385cb0a52 0x1d94063849f08f2 0x39c07c80ed003e 0x2c43f0818319f6) (w 0x23941568613021e 0x22343db807d0576 0x1f404c810b114e 0x1fa063c105001a)) (q (w 0xd7c2c6856f04c6 0xa244d187f7042e 0x78c1618626821f 0x49c11f80250762) (w 0xd2c2ce4115868e 0x1fac16880431752 0x12ac6cf806b0b9e 0x4540e6810f0582)))) (q (q (q (w 0x2c40c1802f08be 0x200c3fb87950b5e 0xab43098287005a 0xa244d182bb11a2) (w 0x2643fe85f90ff6 0x1f40068105018e 0xb650582ba801b 0xfd2035c0f30769)) (q (w 0x2c40ff82070386 0xaec468802d047e 0xa4403e80c78132 0xc1a082c88d0f6e) (w 0x4dc24f87870312 0x3b41b9801f0eca 0x2c43f0818301ce 0x43e3db82ad0c26))) (q (q (w 0x1ae11b806b06e1 0x2ea45d0873f021e 0x90c025882d02e2 0x34148803f020a) (w 0x1edc03e82890c1e 0x31a082c8a1111a 0x31e44687b70522 0x229409b80ad00d1)) (q (w 0x2c40c1810f06e6 0x924122873f00d6 0x20b40b88ba91742 0x17440638243012e) (w 0x1edc44688a1020a 0xab4309800d0522 0xa24307827f0d06 0x264229406b80fa))))) (q (q (q (q (w 0x1ac018803e815b 0x444086403180fa 0x2b412180970216 0x1ac0e580310ba2) (w 0xd7a018c07d001a 0x2c410381ff005e 0xaec468802d047e 0xd7a016c2891346)) (q (w 0x12c08a87eb048a 0x1fdc3ca82910b5e 0x19fc061403f8486 0x117c01f88010196) (w 0x2c40c1802d005e 0x184c14888030132 0x268c15d88d1055a 0x1fec3fb87950512))) (q (q (w 0xb201fc7fd0bf2 0x1fec3fb82910132 0x94293402d8ffa 0xbc22f82c106be) (w 0xab430980b10306 0xa244d182bb11ca 0x8d41fc8526805f 0x9145d4802f046e)) (q (w 0xb412180970fd6 0x17e43fe803f0ba2 0xc43ca87f70ff6 0xa4403e82bb11ca) (w 0x3603e83d7001a 0xaf2016c18f0191 0xa9c120402f846e 0xfe16982b50063)))) (q (q (q (w 0xc4a025c4810af9 0x7e2035c1ad01f2 0xa1c34581b315f2 0xf601e804c812f) (w 0x264143805708dd 0x2b657c846480af 0xb946c28ac309f1 0xb0c0f3842a818f)) (q (w 0x80a064c0b9028a 0x902065c2e70692 0x23c0fd800103a6 0x615784af009a) (w 0xca047c0c30699 0x98c352805f0372 0xb3c00182c30602 0x4540e081cd019a))) (q (q (w 0x268c07380b908be 0x11bc08384050cb2 0x20b450282870512 0x1e74414882f104e) (w 0xe2d780090132 0x1041b784df0475 0x1e24019c137026a 0x3ac0648877000e)) (q (w 0x22444428767080a 0x1c01987868083 0x101407580c910ea 0x452003c8830eca) (w 0x142422f81130466 0xa1c32c8e2b0172 0xcc44680068067 0xabc23180110082)))))) (q (q (q (q (q (w 0x39c08385d10b5e 0xa1c32c8e2b08de 0xec0ee40078132 0x228420283a101f6) (w 0x1a84309888510ce 0x2e415686bb0d62 0x70407882408077 0x37043b28301019a)) (q (w 0x16bc01d803310ca 0xab4309846f0ba2 0x196471581070266 0x2242020c099050e) (w 0x1c020888d0066 0x15c2378107048a 0xc04c85d10b5e 0x31a003c07d001a))) (q (q (w 0x10615686cd080a 0xe2c43a80010f0d 0x27c11386250c92 0x1043b2801110ca) (w 0x223445388a11106 0x39c15686cd0c26 0x914083846f0172 0x196471580570492)) (q (w 0x1d9a000c099050e 0x10645688850082 0xd2c030845f06bd 0x2e402080330a12) (w 0x19647158249048a 0x34a02fc59d050e 0x2143b0845f01d6 0x268c28781ab1122)))) (q (q (q (w 0x452030c0b90512 0xb4422f80cd0382 0x184020805f0a12 0x11bc05c85af055e) (w 0x15c1248245020e 0x26414386591c56 0x162c043803a8083 0x98c03781c1010a)) (q (w 0x441808963019a 0x39c71580010082 0x41c32c870b1346 0x264143828908de) (w 0x18fc0e980308003 0xa008c2491742 0x3403e80070002 0xf34269804a8003))) (q (q (w 0xe41a8825181e 0x342c120853f0add 0x19840128023011a 0x902003cba10022) (w 0x1a8400340118112 0x38ac14489a3055a 0x1e04c82870cb2 0x73c06080bf1379)) (q (w 0x268c17a80b10126 0x2f410840238512 0x24c0e740258176 0xbcc2c3829e8063) (w 0x6403f82ff04c6 0x1e740ab8405080e 0x209c00488331052 0x41c22f81330172))))) (q (q (q (q (w 0x1f44178a0508de 0xee000800d0012 0x562c485870029 0x22941c882450065) (w 0x41c23788991156 0xa1c32c80991c56 0x84400a80568067 0x30e4131840f010a)) (q (w 0x1014203800500fe 0x38ac14489a30026 0x4cc14386590132 0xe941a34005820e) (w 0x924089835f054e 0xe4422f80cb048a 0x221444183110f02 0x1a2c01e800510fe))) (q (q (w 0xa1c32c80991c56 0xcc23781070172 0x3241548874800b 0x2141c880150116) (w 0x101c00c807f04c6 0x268c1578013080a 0x264715846f0512 0x41c09982870cb2)) (q (w 0x21bc07880448027 0x1400988851106 0x41c099828d13c6 0x37a002c07d0066) (w 0x8cc1a3801b074a 0x914124845f0226 0x227445683910a12 0x2e40198005114e)))) (q (q (q (w 0x26423781071c56 0xa1c32c868b055e 0x3403e82891346 0x2da002c03b0002) (w 0x10841bf84430aa2 0x1a44330808d137a 0x9141248ba91742 0x2be432c8e2b0722)) (q (w 0x190c00840138d16 0xe441228ba106be 0x5a2008c6591c56 0x26f42b784670a3e) (w 0x19840098241011a 0x445d0814500b2 0xab430981830722 0x268c13f87070cb2))) (q (q (w 0xa1c3458af90512 0x1672008c023004a 0xd2c332856f014a 0x7341af82c10b1a) (w 0xe4422f8245022a 0x226445588a500ee 0x26471582891346 0x41c05c82870cb2)) (q (w 0x1c1c8401388de 0x264715888d1142 0x41c05c82870cb2 0x1424047400788de) (w 0xa1c32c8e2b0022 0x73406940118b0a 0x22440428c9308be 0x1c00885110a1e))))))) (q (q (q (q (q (q (w 0x2e4009858515f2 0x26423781071c56 0x1c2c14386590d16 0xec00282891346) (w 0x34157807d0002 0x35c0d1804c8003 0x1fac2a7882c800b 0x4cc06740078eaa)) (q (w 0x1f404c80010306 0x864306800a801b 0x18ac16586110d8e 0xb7c16a80ed0396) (w 0x26441680071226 0x209c3f58755106a 0xa1a005c79d1052 0x2794115401180a6))) (q (q (w 0x141412280288027 0x36200800c802b 0x72c06a8021057d 0x1c1441680070016) (w 0x544076862f0c1e 0x403e87eb0eaa 0x2e00080a0800f 0x5fc2b380b50a15)) (q (w 0x40c14a82a68033 0x33a40eb859d0852 0x3e43b087650ece 0xdc11580f301da) (w 0x26400087050152 0x1c00580d500fa 0x1fcc07280b08017 0x2c3a887f50056)))) (q (q (q (w 0x2e03e80010132 0x914124803f0051 0x1d9c14381b30cb2 0x30ec3b0874b0eda) (w 0x11bc07980ed01f2 0x6e03e80990002 0x1fd401580e90fe5 0x400d87510043)) (q (w 0x3400980070016 0x97c0738448800f 0x3142aa8263032a 0xdc13085eb0bd2) (w 0x154104400b8002 0x6e16c803e8027 0x1f0c68180151165 0x8e000807d1132))) (q (q (w 0x27f404185c30155 0xdc0c680710242 0x384039819118aa 0xf4095802b06ba) (w 0x12406880090032 0x1c01c83c100ea 0x57c40040198002 0x16c416884810206)) (q (w 0x3141b18263032a 0x32ec38385610b06 0x5c13f85eb0bd2 0x1f438283c10032) (w 0x1c00080490012 0xd8c12d809c8033 0xd7462a85c517de 0xe4004812b01c2))))) (q (q (q (q (w 0x12c554402581a2 0x1db43af84d3079a 0x11bc07380ed036a 0x400c8009004a) (w 0xf5403e80990e0a 0x1c0048081000e 0x24074402580fa 0xac208801e8053)) (q (w 0x243fd80290fe6 0x9404c87510fea 0x1f400080070012 0xa62028430804b) (w 0x1d843b5875f036a 0x27940768e2b006a 0x415d822b11a2 0x26400380090e0a))) (q (q (w 0x844f2403380fa 0x4019875108de 0x24012807d0032 0x4403e4007800e) (w 0x158456840118002 0x8aa00cc5eb0016 0x42010c01f01fa 0x963f5882d01fa)) (q (w 0x9400f80130021 0x209c4168825106a 0x4e03e879d0fd6 0x2424288819d01c5) (w 0x1472012c1cb04a6 0x200c0e880970d9a 0x1e543fb87f51002 0x21d46cc88a68067)))) (q (q (q (w 0x3f400888a51106 0xee16e8d028073 0x14c40c984a302d9 0x4051800701ba) (w 0x26c1f68500807b 0x1b40708071034a 0x5e400383bf0256 0xf24032403f8002)) (q (w 0xfc04a80710083 0x12bc00383bf01c2 0xf401080010e0a 0x14cc29d403d8e0a) (w 0x4298816d0946 0x13c0834045800e 0x1c143fd80451006 0x1fdc3f5802b003e))) (q (q (w 0x403e803d0f2a 0x2440f5800e807b 0x2ec2007c00106b2 0x14c40c98091093e) (w 0x28c003803706b2 0x39c00140458002 0x20b4104801102fa 0x209c0098825106a)) (q (w 0x5404c801a8007 0x12d43d58877134a 0x11e420781e101de 0x8ac07380f301f2) (w 0x1f415d88d10002 0x1c140228007093e 0x21bc4c484568027 0x1c14022899b0026)))))) (q (q (q (q (q (w 0x342a009c007093e 0x174214404d85f2 0x41c6858875015e 0xdca027c4d30132) (w 0x342c7158ba100b6 0x234404c81070366 0x3bc5cf82bb0d3e 0x11f41cc804d009e)) (q (w 0x8ac07380f301f2 0x9fc3418007093e 0x11403e82bb0d3e 0x111c00d404d8e0a) (w 0x3cc07c82d905a6 0x2fe400880b3002a 0x1ebc44588851106 0x4c0b0804d10fe))) (q (q (w 0xaec4b9895b11a2 0x402280030236 0x8401e807d0e0a 0x4cc03c8b6a8007) (w 0x824255801701ee 0x28c3f980071c4e 0x72009c8030002 0x4c00ac01f0132)) (q (w 0x1fdc3ca81710e5e 0x1c143fd807d0fe6 0x1fd4382800f0ffa 0xe01e80030fd6) (w 0x20a43ce8029061d 0x209c0138832801f 0x20cc00788248027 0x39c028400f904e)))) (q (q (q (w 0x4ac03e81f50037 0x20b40e582630002 0xec51f401d80fa 0x98c03e809903ea) (w 0x6c382800101c2 0x1c1400082610256 0x413080e1003a 0x229200dc0030e0a)) (q (w 0x7607e80270022 0x3f400e80111105 0x6e001801b003e 0x41c26683c700f5) (w 0x1f404c823b0616 0x256400f87fb0fea 0xc00d80010056 0x7616e88a48037))) (q (q (w 0x3f4009801101b6 0xd92009c07d0002 0x103c5d48469073e 0x2be401880a70086) (w 0x1a0c07a84cd0eea 0xa1c55385710d62 0x2564156827f004e 0x1fd440088030ff6)) (q (w 0x4c3ca87f70fd6 0x400d8035003e 0x4e001807d0e0a 0x4c001800f00f9) (w 0x95c281804a801f 0x22ac43d8099079a 0x6e07388990f86 0x1f400d82dd0015))))) (q (q (q (q (w 0x38a005c001002e 0x2cc484806903ae 0x220c5fc88890f62 0x2c43f87af110a) (w 0x1a0c11580f3006e 0x2344144860f04fe 0x4054807d0576 0x14c00e400b8e0a)) (q (w 0x2c00f80fd01b6 0x1f4000800f050e 0x322005c0130006 0x60c05883cd0202) (w 0x1a7c3fb87950132 0x1fcc3fe84630576 0x184c00a807d0ff6 0x1ff43f987fb03a2))) (q (q (w 0x4c03e800b0fea 0x2e7c16c806a8017 0x8c00880b30412 0x22ac459887b00c6) (w 0x226445287c31112 0xaec468827f0d06 0x4601c801f00fa 0x229a00ac02f0161)) (q (w 0x1edc43a8047015a 0x6e13f8683111a 0x183c000802500f9 0x7400d8882803b) (w 0x92400a80f301f2 0xb740b18069048a 0x3c01c801f0022 0x9fc341811b12b6)))) (q (q (q (w 0x4c00582890c1e 0x1faa007c00300fa 0x1f4005800f0066 0x102001c00d0006) (w 0xc024800100e6 0x14408480708017 0x1c095800b01c2 0xc024800104c2)) (q (w 0x5c00c844a8017 0xb400487050016 0xc0008049000e 0x1ca407f823a8017) (w 0x1a006c73b0e72 0x12007c0031ce6 0x1600180070316 0x184c008c7e10895))) (q (q (w 0x320401f801f055a 0x2640058009000e 0xc382807d001e 0x184c3f080668027) (w 0x9fc15686c7000a 0xd400f807d0132 0x2c00087050026 0x41a000c0030012)) (q (w 0x102400640059312 0x4cc06c899b000a 0x184c00780990306 0x2c000807d055a) (w 0x7a000c003000e 0xab430980010022 0x3c04c80030012 0xe1bd800180fa)))))))) (q (q (w 0x2002c3770001 0xf5c265400786f2 0x11fa003c0070006 0xc41c846f01ce) (w 0x212a001c001000a 0x1c41e83cd0616 0x442780990006 0xfa)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h40 h55 h59 h61 h79 h94 h95 h103 h112 h119 h120 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u117 := (R u127 (R u120 (R u119 Z2834 119) 120) 127)
  have u115 := (R u127 (R u120 (R u119 Z2837 119) 120) 127)
  have u87 := (R u127 (R u120 (R u119 Z2841 119) 120) 127)
  have good : Claims4 f s2576540 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4048,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1032,(R u39 Z1971 39),Z3319⟩,⟨⟨(R Z296 u66 66),(R Z4134 u112 112),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1268,Z2223,Z3613⟩,⟨Z536,Z1430,(R Z2381 u112 112),Z3848⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u34 Z1726 34),(R (R Z2964 u123 123) u125 125),(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4066,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1088 18),Z2086,Z3437⟩,⟨⟨(R u40 Z363 40),(R (R Z4153 u115 115) u117 117),(R u40 Z363 40),(R u40 Z363 40)⟩,(R u18 Z1306 18),Z2265,Z3686⟩,⟨Z605,(R Z1468 u31 31),(R (R Z2615 u55 55) u59 59),Z3884⟩,⟨(R u82 (R u65 Z859 65) 82),(R u39 Z1763 39),Z2998,Z3990⟩⟩,⟨⟨⟨Z185,(R Z4086 u112 112),Z185,Z185⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2119 34),Z3496⟩,⟨(R u1 Z424 1),Z1369,(R (R Z2323 u111 111) u125 125),Z3745⟩,⟨(R u15 Z631 15),Z1507,(R (R Z2721 u55 55) u61 61),(R Z3913 u117 117)⟩,⟨Z917,(R u98 Z1840 98),Z3111,Z4012⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4116,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1229 u87 87),(R u98 Z2163 98),Z3553⟩,⟨Z498,Z1403,Z2343,Z3800⟩,⟨Z671,(R (R Z1653 u94 94) u95 95),(R u120 (R u119 Z2889 119) 120),Z3932⟩,⟨(R u18 Z982 18),(R u34 Z1910 34),(R Z3201 u61 61),(R (R Z4029 u87 87) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4052,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1043,(R u40 (R u39 Z2020 39) 40),Z3325⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R Z4139 u112 112),(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,Z1280,Z2230,Z3618⟩,⟨Z547,Z1437,Z2499,Z3860⟩,⟨Z814,(R u98 Z1732 98),Z2969,(R Z3956 u117 117)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4071,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1109 82),Z2093,Z3456⟩,⟨⟨(R Z401 u104 104),(R Z4159 u117 117),(R Z401 u104 104),(R Z401 u104 104)⟩,(R u82 Z1329 82),(R Z2272 u112 112),Z3706⟩,⟨Z613,(R (R Z1473 u31 31) u61 61),Z2647,Z3896⟩,⟨(R u18 Z894 18),(R (R Z1795 u103 103) u115 115),Z3015,Z3996⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4091 u115 115),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1187,(R u34 Z2131 34),Z3506⟩,⟨(R u65 Z441 65),(R (R Z1390 u95 95) u123 123),(R Z2327 u125 125),Z3759⟩,⟨Z637,Z1512,Z2753,Z3918⟩,⟨Z934,(R u39 Z1854 39),(R (R Z3119 u123 123) u128 128),Z4016⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4121,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1242,(R (R Z2191 u47 47) u59 59),Z3572⟩,⟨(R u15 Z513 15),Z1411,Z2354,Z3809⟩,⟨Z701,(R (R Z1657 u95 95) u128 128),Z2921,Z3937⟩,⟨(R u82 Z998 82),(R u40 (R u34 Z1918 34) 40),(R (R (R Z3226 u94 94) u125 125) u128 128),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4057,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1071 u87 87) u117 117),Z2065,Z3335⟩,⟨⟨(R u39 Z316 39),(R Z4143 u117 117),(R u39 Z316 39),(R u39 Z316 39)⟩,Z1288,Z2240,Z3633⟩,⟨(R Z559 u79 79),Z1442,(R u34 (R u18 Z2557 18) 34),Z3868⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1739 98),Z2981,(R Z3981 u87 87)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4076,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1126 u94 94),Z2106,Z3464⟩,⟨⟨(R Z405 u104 104),Z4166,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1343,Z2281,Z3722⟩,⟨Z617,(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z2673 u56 56),Z3902⟩,⟨(R u82 Z903 82),(R u34 Z1802 34),Z3085,(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4097,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1208 u56 56),(R u98 Z2145 98),Z3538⟩,⟨(R u65 Z449 65),Z1394,Z2331,Z3764⟩,⟨Z652,Z1516,(R Z2776 u56 56),Z3923⟩,⟨Z938,(R u39 Z1868 39),Z3177,(R Z4020 u87 87)⟩⟩,⟨⟨⟨Z244,Z4125,Z244,Z244⟩,Z1251,Z2198,Z3578⟩,⟨Z522,Z1421,Z2364,Z3817⟩,⟨(R Z718 u94 94),(R u34 (R u1 Z1666 1) 34),(R (R Z2935 u59 59) u61 61),Z3942⟩,⟨(R u82 Z1009 82),(R u98 Z1938 98),(R u63 Z3265 63),Z4039⟩⟩⟩,⟨⟨⟨⟨Z88,Z4062,Z88,Z88⟩,(R u18 Z1077 18),Z2076,Z3372⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4149,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,(R u18 Z1299 18),Z2253,Z3641⟩,⟨(R Z588 u16 16),Z1452,(R u98 (R u82 Z2583 82) 98),Z3880⟩,⟨(R u18 (R u1 Z833 1) 18),Z1746,Z2992,Z3985⟩⟩,⟨⟨⟨Z139,Z4082,Z139,Z139⟩,Z1141,Z2114,Z3489⟩,⟨(R u1 Z417 1),(R (R Z1363 u31 31) u59 59),(R (R Z2299 u47 47) u61 61),Z3738⟩,⟨(R u15 Z621 15),Z1502,(R Z2697 u115 115),Z3908⟩,⟨(R u82 Z910 82),(R u98 Z1827 98),(R Z3093 u59 59),(R Z4006 u115 115)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4101,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1225,(R u98 Z2154 98),Z3543⟩,⟨(R Z483 u2 2),Z1399,Z2337,Z3792⟩,⟨Z664,(R Z1628 u31 31),(R u120 Z2795 120),Z3927⟩,⟨(R u18 Z971 18),(R (R Z1899 u103 103) u117 117),Z3196,(R (R Z4025 u87 87) u112 112)⟩⟩,⟨⟨⟨Z287,Z4130,Z287,Z287⟩,Z1260,(R (R Z2219 u111 111) u123 123),Z3591⟩,⟨(R u15 Z529 15),Z1426,(R Z2376 u112 112),Z3837⟩,⟨(R Z722 u94 94),(R u98 (R u65 Z1692 65) 98),(R (R Z2960 u123 123) u125 125),Z3946⟩,⟨Z1021,(R Z1955 u104 104),(R u63 Z3271 63),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4049,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1037,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3321⟩,⟨⟨(R Z298 u66 66),(R (R Z4135 u112 112) u115 115),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1273,Z2224,Z3614⟩,⟨Z541,Z1432,(R u40 Z2446 40),Z3849⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u34 (R Z1729 u2 2) 34),Z2965,Z3953⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4068,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1089 18),Z2088,Z3445⟩,⟨⟨Z380,(R Z4155 u115 115),Z380,Z380⟩,(R u82 Z1316 82),Z2269,Z3697⟩,⟨Z606,(R (R Z1469 u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3885⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z1764 39),Z3003,Z3991⟩⟩,⟨⟨⟨Z186,Z4088,Z186,Z186⟩,Z1182,(R u34 Z2122 34),Z3498⟩,⟨(R u1 Z426 1),Z1370,(R Z2324 u111 111),Z3749⟩,⟨(R u15 Z632 15),Z1508,(R (R Z2722 u55 55) u61 61),Z3915⟩,⟨Z922,(R u98 Z1841 98),Z3112,Z4013⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4117,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1235,Z2170,Z3559⟩,⟨(R Z509 u66 66),Z1404,Z2344,Z3803⟩,⟨(R Z694 u16 16),(R (R (R Z1654 u94 94) u95 95) u128 128),(R u120 (R u119 Z2892 119) 120),Z3933⟩,⟨(R u18 Z983 18),(R u34 Z1911 34),Z3220,(R Z4031 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4054,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1044,(R u40 Z2026 40),Z3327⟩,⟨⟨(R u39 Z310 39),(R Z4140 u112 112),(R u39 Z310 39),(R u39 Z310 39)⟩,Z1282,Z2233,Z3619⟩,⟨Z548,Z1438,(R (R Z2537 u115 115) u117 117),Z3861⟩,⟨Z815,(R u98 Z1735 98),Z2971,Z3958⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4072,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1114 82),Z2096,Z3460⟩,⟨⟨(R Z402 u104 104),(R Z4160 u117 117),(R Z402 u104 104),(R Z402 u104 104)⟩,(R u82 Z1334 82),(R Z2274 u112 112),Z3716⟩,⟨Z614,Z1490,Z2655,Z3899⟩,⟨(R u18 Z898 18),Z1799,Z3016,Z3997⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4092 u115 115),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1190,(R u34 Z2132 34),Z3517⟩,⟨(R u65 Z443 65),(R Z1391 u123 123),(R (R Z2328 u111 111) u125 125),Z3760⟩,⟨Z643,Z1513,Z2761,Z3920⟩,⟨Z935,(R u39 Z1855 39),(R (R Z3120 u123 123) u128 128),(R Z4017 u87 87)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4122,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1245,(R (R Z2193 u47 47) u59 59),Z3574⟩,⟨(R u15 Z517 15),Z1412,Z2361,Z3810⟩,⟨Z702,(R (R Z1658 u94 94) u128 128),Z2922,Z3938⟩,⟨(R u82 Z999 82),(R u34 Z1922 34),(R (R (R Z3227 u94 94) u125 125) u128 128),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4058,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1072 u87 87) u117 117),Z2067,Z3337⟩,⟨⟨(R u15 Z317 15),(R Z4144 u117 117),(R u15 Z317 15),(R u15 Z317 15)⟩,(R u18 Z1290 18),Z2241,Z3635⟩,⟨(R Z560 u79 79),Z1444,(R u34 (R u18 Z2560 18) 34),Z3873⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1740 98),Z2989,(R Z3982 u87 87)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4077,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1130,Z2109,Z3465⟩,⟨⟨Z406,Z4167,Z406,Z406⟩,Z1344,Z2283,Z3724⟩,⟨Z618,(R (R Z1498 u94 94) u125 125),(R u120 Z2690 120),Z3903⟩,⟨(R u82 Z906 82),(R u40 (R u34 Z1810 34) 40),Z3086,Z4002⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4098,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1222,(R u98 Z2148 98),Z3539⟩,⟨(R u65 Z450 65),Z1395,Z2332,Z3786⟩,⟨Z653,Z1525,(R Z2779 u56 56),Z3924⟩,⟨Z941,Z1872,Z3192,(R Z4021 u87 87)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4126,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1254,Z2200,Z3579⟩,⟨(R u15 Z524 15),Z1423,Z2365,Z3823⟩,⟨Z719,(R u34 (R u1 Z1668 1) 34),(R (R Z2938 u59 59) u61 61),(R Z3943 u87 87)⟩,⟨(R u82 Z1010 82),(R u98 Z1948 98),(R u63 Z3267 63),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4063,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1081 18),Z2077,Z3417⟩,⟨⟨(R (R (R Z350 u79 79) u87 87) u103 103),Z4150,(R (R (R Z350 u79 79) u87 87) u103 103),(R (R (R Z350 u79 79) u87 87) u103 103)⟩,(R u18 Z1302 18),Z2257,Z3665⟩,⟨(R Z590 u16 16),Z1453,(R u98 (R u82 Z2586 82) 98),Z3881⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z1751 39),Z2994,Z3986⟩⟩,⟨⟨⟨Z172,Z4083,Z172,Z172⟩,(R (R Z1151 u31 31) u55 55),Z2115,Z3491⟩,⟨(R u1 Z420 1),(R (R Z1364 u31 31) u59 59),(R (R Z2300 u47 47) u61 61),Z3739⟩,⟨(R u15 Z622 15),Z1503,Z2706,(R Z3909 u112 112)⟩,⟨(R u82 Z912 82),(R u98 Z1828 98),(R Z3094 u59 59),(R Z4007 u117 117)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4102,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u120 Z1226 120),(R u98 Z2157 98),Z3545⟩,⟨Z486,Z1400,Z2339,Z3793⟩,⟨(R Z665 u79 79),(R (R Z1629 u16 16) u31 31),Z2799,Z3929⟩,⟨(R u18 Z972 18),(R (R Z1901 u103 103) u117 117),(R Z3198 u61 61),(R Z4026 u87 87)⟩⟩,⟨⟨⟨Z288,Z4131,Z288,Z288⟩,Z1262,(R Z2220 u123 123),Z3595⟩,⟨(R u15 Z530 15),Z1427,(R Z2377 u112 112),Z3839⟩,⟨(R Z723 u94 94),(R u98 (R u65 Z1694 65) 98),(R (R Z2961 u123 123) u125 125),Z3948⟩,⟨Z1023,(R u40 (R u39 Z1959 39) 40),(R u63 Z3274 63),(R Z4044 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4050,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1038,(R u40 (R u39 Z2013 39) 40),Z3323⟩,⟨⟨Z300,(R (R Z4136 u112 112) u117 117),Z300,Z300⟩,Z1274,Z2228,Z3615⟩,⟨Z542,Z1433,(R (R Z2458 u16 16) u47 47),Z3854⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u98 Z1730 98),Z2966,Z3954⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4069,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1094 18),Z2089,Z3449⟩,⟨⟨Z382,(R Z4156 u115 115),Z382,Z382⟩,(R u82 Z1322 82),(R Z2270 u112 112),Z3703⟩,⟨Z611,(R (R Z1470 u31 31) u61 61),(R (R Z2619 u55 55) u59 59),Z3886⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1765 39),Z3004,Z3992⟩⟩,⟨⟨⟨Z187,Z4089,Z187,Z187⟩,Z1184,(R u34 Z2125 34),Z3500⟩,⟨(R u65 Z437 65),Z1381,(R (R Z2325 u111 111) u125 125),Z3756⟩,⟨(R u15 Z633 15),Z1509,(R (R Z2724 u55 55) u61 61),Z3916⟩,⟨Z924,(R Z1850 u104 104),Z3113,Z4014⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4118 u115 115),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1236,Z2172,Z3560⟩,⟨(R Z510 u66 66),Z1406,Z2345,Z3805⟩,⟨(R Z695 u16 16),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R u120 (R Z2911 u104 104) 120) u128 128),(R Z3934 u115 115)⟩,⟨(R u18 Z985 18),(R u40 (R u34 Z1916 34) 40),(R (R Z3224 u125 125) u128 128),(R Z4032 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4055,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1048,(R u40 Z2029 40),Z3328⟩,⟨⟨(R u15 Z314 15),(R Z4141 u115 115),(R u15 Z314 15),(R u15 Z314 15)⟩,Z1285,Z2235,Z3620⟩,⟨Z554,Z1439,Z2541,Z3864⟩,⟨Z817,(R u98 Z1736 98),Z2972,Z3959⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4073 u115 115),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1115 82),Z2102,Z3462⟩,⟨⟨(R Z403 u104 104),(R Z4161 u117 117),(R Z403 u104 104),(R Z403 u104 104)⟩,(R Z1337 u94 94),(R Z2275 u112 112),Z3719⟩,⟨Z615,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2656,(R Z3900 u87 87)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u40 (R u34 Z1800 34) 40),Z3017,Z3998⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4093 u117 117),(R Z193 u66 66),(R Z193 u66 66)⟩,Z1199,(R u34 Z2134 34),Z3524⟩,⟨(R u65 Z446 65),(R (R Z1392 u95 95) u123 123),Z2329,Z3762⟩,⟨Z650,Z1514,Z2762,Z3921⟩,⟨Z936,(R u39 Z1866 39),(R Z3121 u123 123),(R Z4018 u87 87)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4123,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1247,(R (R Z2195 u47 47) u59 59),Z3575⟩,⟨(R u15 Z518 15),Z1413,Z2362,Z3813⟩,⟨Z704,Z1659,(R (R Z2933 u59 59) u61 61),Z3939⟩,⟨(R u82 Z1000 82),(R u98 Z1936 98),(R (R Z3228 u94 94) u125 125),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4059 u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1075 u87 87) u117 117),Z2070,Z3339⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4147,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,(R u18 Z1293 18),Z2242,Z3637⟩,⟨(R Z564 u79 79),Z1446,(R u34 (R u18 Z2561 18) 34),Z3874⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1742 98),Z2990,Z3983⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4078,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1132,Z2111,Z3467⟩,⟨(R u1 Z408 1),Z1349,Z2285,Z3733⟩,⟨(R u15 Z619 15),(R (R Z1499 u95 95) u125 125),(R u120 Z2691 120),Z3905⟩,⟨(R u82 Z907 82),(R u40 (R u34 Z1811 34) 40),Z3087,Z4003⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4099,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u120 Z1223 120),(R u98 Z2151 98),Z3540⟩,⟨(R u65 Z452 65),Z1397,Z2333,Z3787⟩,⟨Z654,Z1606,(R u120 Z2793 120),Z3925⟩,⟨(R (R Z966 u87 87) u115 115),Z1877,Z3194,(R Z4023 u87 87)⟩⟩,⟨⟨⟨Z275,(R Z4127 u115 115),Z275,Z275⟩,Z1256,Z2211,Z3582⟩,⟨(R u15 Z525 15),Z1424,Z2374,Z3830⟩,⟨(R Z720 u94 94),(R u34 (R u1 Z1669 1) 34),Z2948,Z3944⟩,⟨(R u82 Z1011 82),(R u98 Z1949 98),(R u63 Z3268 63),(R Z4041 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4064,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1083 18),Z2080,Z3422⟩,⟨⟨(R (R (R Z351 u79 79) u87 87) u103 103),Z4151,(R (R (R Z351 u79 79) u87 87) u103 103),(R (R (R Z351 u79 79) u87 87) u103 103)⟩,(R u18 Z1303 18),Z2258,Z3683⟩,⟨Z598,Z1455,(R u98 (R u82 Z2587 82) 98),Z3882⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z1752 39),Z2995,Z3987⟩⟩,⟨⟨⟨Z175,Z4084,Z175,Z175⟩,(R (R Z1153 u31 31) u55 55),Z2116,Z3493⟩,⟨(R u1 Z421 1),(R (R Z1366 u31 31) u59 59),(R (R Z2302 u47 47) u61 61),Z3741⟩,⟨Z628,Z1504,Z2707,Z3911⟩,⟨(R u82 Z914 82),(R u98 Z1829 98),(R Z3095 u59 59),(R Z4008 u117 117)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4114,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u120 Z1227 120),(R u98 Z2158 98),Z3546⟩,⟨Z491,Z1401,Z2341,Z3794⟩,⟨(R Z666 u79 79),(R (R Z1630 u16 16) u31 31),(R Z2804 u117 117),Z3930⟩,⟨(R u18 Z974 18),Z1905,(R Z3199 u61 61),(R Z4027 u87 87)⟩⟩,⟨⟨⟨Z289,Z4132,Z289,Z289⟩,Z1265,(R (R Z2221 u111 111) u123 123),Z3596⟩,⟨(R u15 Z531 15),Z1428,(R Z2378 u112 112),Z3841⟩,⟨(R u15 Z735 15),(R u98 (R u65 Z1695 65) 98),(R Z2962 u123 123),Z3950⟩,⟨Z1025,(R u40 (R u39 Z1962 39) 40),Z3317,(R Z4045 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4051,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,(R u40 (R u39 Z2016 39) 40),Z3324⟩,⟨⟨(R u15 Z308 15),(R Z4138 u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1277,Z2229,Z3616⟩,⟨Z546,Z1436,Z2488,Z3858⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1731 98),Z2968,(R Z3955 u115 115)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4070 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1103 82),Z2091,Z3452⟩,⟨⟨Z400,(R Z4157 u115 115),Z400,Z400⟩,(R u82 Z1323 82),(R Z2271 u112 112),Z3704⟩,⟨Z612,(R (R Z1471 u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3895⟩,⟨(R u82 (R u65 Z866 65) 82),Z1781,Z3013,Z3995⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4090,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1185,(R u34 Z2128 34),Z3505⟩,⟨(R u65 Z440 65),(R (R Z1389 u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3758⟩,⟨(R u15 Z634 15),Z1510,(R (R Z2726 u55 55) u61 61),Z3917⟩,⟨Z926,Z1852,(R (R Z3118 u123 123) u128 128),Z4015⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4119 u117 117),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1239,Z2174,Z3561⟩,⟨Z512,Z1407,Z2351,Z3806⟩,⟨(R Z697 u16 16),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2912,(R Z3935 u117 117)⟩,⟨(R u82 Z997 82),(R u40 (R u34 Z1917 34) 40),(R (R (R Z3225 u94 94) u125 125) u128 128),(R Z4033 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4056 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1057,Z2064,Z3333⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R Z4142 u115 115),(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,Z1286,Z2236,Z3632⟩,⟨Z558,Z1440,(R u34 (R u18 Z2551 18) 34),Z3866⟩,⟨Z820,(R u98 Z1737 98),Z2978,Z3960⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4074 u117 117),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1121 82),Z2103,Z3463⟩,⟨⟨(R Z404 u104 104),Z4165,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1341,Z2276,Z3721⟩,⟨Z616,(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z2670 u56 56),Z3901⟩,⟨(R u82 Z901 82),(R u34 Z1801 34),Z3071,(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z194,(R Z4094 u117 117),Z194,Z194⟩,(R Z1205 u56 56),(R u34 Z2137 34),Z3536⟩,⟨(R u65 Z447 65),(R (R Z1393 u95 95) u123 123),Z2330,Z3763⟩,⟨Z651,Z1515,Z2763,(R Z3922 u87 87)⟩,⟨Z937,(R u39 Z1867 39),(R (R Z3122 u123 123) u128 128),(R Z4019 u87 87)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4124 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1248,(R (R Z2196 u47 47) u59 59),Z3577⟩,⟨(R u15 Z519 15),Z1418,Z2363,Z3816⟩,⟨Z706,(R u34 (R u1 Z1663 1) 34),(R (R Z2934 u59 59) u61 61),Z3941⟩,⟨(R u82 Z1007 82),(R u98 Z1937 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4060 u117 117),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1076,Z2074,Z3341⟩,⟨⟨(R u39 Z319 39),Z4148,(R u39 Z319 39),(R u39 Z319 39)⟩,(R u18 Z1297 18),Z2252,Z3639⟩,⟨Z565,Z1447,(R u98 (R u82 Z2577 82) 98),Z3875⟩,⟨Z830,(R u98 (R Z1745 u66 66) 98),Z2991,Z3984⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4081,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1135,Z2112,Z3488⟩,⟨(R u1 Z411 1),Z1355,(R (R Z2297 u47 47) u61 61),Z3735⟩,⟨(R u15 Z620 15),Z1501,(R u120 Z2692 120),Z3907⟩,⟨(R u82 Z909 82),(R u34 Z1813 34),(R Z3092 u59 59),(R Z4005 u115 115)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4100,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u120 Z1224 120),(R u98 Z2152 98),Z3542⟩,⟨Z478,Z1398,Z2335,Z3789⟩,⟨Z663,Z1617,(R u120 Z2794 120),Z3926⟩,⟨Z970,Z1887,Z3195,(R Z4024 u87 87)⟩⟩,⟨⟨⟨Z281,(R Z4128 u117 117),Z281,Z281⟩,Z1259,(R (R Z2217 u111 111) u123 123),Z3589⟩,⟨Z528,Z1425,Z2375,Z3835⟩,⟨(R Z721 u94 94),(R u98 (R u65 Z1689 65) 98),(R (R Z2959 u123 123) u125 125),Z3945⟩,⟨(R u82 Z1012 82),(R u98 Z1950 98),(R u63 Z3270 63),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4065,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1087 18),Z2083,Z3424⟩,⟨⟨Z353,Z4152,Z353,Z353⟩,(R u18 Z1305 18),Z2259,Z3684⟩,⟨Z604,Z1464,Z2598,Z3883⟩,⟨(R u18 (R u1 Z840 1) 18),Z1754,Z2997,Z3988⟩⟩,⟨⟨⟨Z184,(R Z4085 u112 112),Z184,Z184⟩,(R (R Z1154 u31 31) u55 55),Z2117,Z3495⟩,⟨(R u1 Z423 1),(R (R Z1367 u31 31) u59 59),Z2309,Z3742⟩,⟨(R u15 Z630 15),Z1506,Z2719,(R Z3912 u115 115)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1839 98),(R Z3096 u59 59),Z4011⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4115 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u120 Z1228 120),(R u98 Z2160 98),Z3547⟩,⟨Z497,Z1402,Z2342,Z3799⟩,⟨(R Z670 u79 79),(R (R Z1631 u16 16) u31 31),(R u120 (R u119 Z2886 119) 120),(R Z3931 u112 112)⟩,⟨(R u18 Z981 18),(R u40 (R u34 Z1906 34) 40),(R Z3200 u61 61),(R (R Z4028 u87 87) u115 115)⟩⟩,⟨⟨⟨Z293,(R Z4133 u112 112),Z293,Z293⟩,Z1267,(R (R Z2222 u111 111) u123 123),Z3602⟩,⟨Z532,Z1429,(R Z2379 u112 112),Z3847⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u34 Z1723 34),(R Z2963 u125 125),Z3951⟩,⟨Z1027,(R u40 (R u39 Z1965 39) 40),Z3318,Z4047⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
