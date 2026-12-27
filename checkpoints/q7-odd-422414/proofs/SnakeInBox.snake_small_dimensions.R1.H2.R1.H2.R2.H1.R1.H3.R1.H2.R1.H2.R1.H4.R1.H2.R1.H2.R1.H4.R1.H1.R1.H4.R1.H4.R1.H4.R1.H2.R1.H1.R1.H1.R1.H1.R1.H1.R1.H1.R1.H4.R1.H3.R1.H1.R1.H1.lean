import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2573638 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 136902151184537) (lf 1062978719843958954) (lf 10469810204)) (node (lf 96766755192972) (lf 127007486189767) (lf 1135043461982748884) (lf 126456722931776)) (node (lf 188431) (lf 6241853525) (lf 3309861) (lf 188431)) (node (lf 1071953480082866342) (lf 778319) (lf 3375473) (lf 1071953480082866342))) (node (node (lf 10134610055) (lf 102816283967642) (lf 16175194343) (lf 13825761358)) (node (lf 47830433718291) (lf 58829979639883) (lf 136905573990584) (lf 13825130574)) (node (lf 811043) (lf 1777753) (lf 3506487) (lf 811043)) (node (lf 132504104607889) (lf 133606435250403) (lf 3359103) (lf 132504104607889))) (node (node (lf 13624254603) (lf 138551150198940) (lf 132507192107185) (lf 105564793733166)) (node (lf 972861642219094152) (lf 761933) (lf 139104597409980) (lf 15369715802)) (node (lf 127005875364007) (lf 12765570287405265141786) (lf 3293509) (lf 127005875364007)) (node (lf 1089973376620322978) (lf 1612345848116297798) (lf 15369109520) (lf 1089973376620322978))) (node (node (lf 43433863553039) (lf 811075) (lf 134156727763122) (lf 12482797626)) (node (lf 120409073868939) (lf 1071978770998018190) (lf 3260675) (lf 128658296356966)) (node (lf 129205167022219) (lf 14832853205) (lf 3178845) (lf 129205167022219)) (node (lf 100617260679318) (lf 136904835915977) (lf 15369175064) (lf 100617260679318)))) (node (node (node (lf 1204363) (lf 32439015923739) (lf 62129722712141) (lf 131951865233436)) (node (lf 10403094675) (lf 126457260597382) (lf 66528305946681) (lf 136352327729216)) (node (lf 237585) (lf 16443416787) (lf 3326247) (lf 237585)) (node (lf 1450033) (lf 14967087321) (lf 3424627) (lf 1450033))) (node (node (lf 13355901063) (lf 68723570860085) (lf 16040943823) (lf 1876003)) (node (lf 47832447000599) (lf 129206509478091) (lf 68727329366109) (lf 126457662455886)) (node (lf 1859747) (lf 16711885013) (lf 3391803) (lf 1859747)) (node (lf 32439284441139) (lf 1876069) (lf 3473791) (lf 32439284441139))) (node (node (lf 11476885643) (lf 4362575929) (lf 132507124990128) (lf 102266795671606)) (node (lf 6107144219) (lf 13758980237) (lf 25636634718) (lf 136354072559706)) (node (lf 3825541159) (lf 122610245066955) (lf 3490127) (lf 3825541159)) (node (lf 7852171315) (lf 131407143526567) (lf 136349106503696) (lf 7852171315))) (node (node (lf 5301723143) (lf 1876169) (lf 2007157) (lf 15369453626)) (node (lf 981886983751221386) (lf 1513252360850833424) (lf 3449251) (lf 131957099724906)) (node (lf 1053944578863022218) (lf 139103053766861) (lf 3260771) (lf 1053944578863022218)) (node (lf 35737953558553) (lf 59930565173291) (lf 133051108442136) (lf 35737953558553)))) (node (node (node (lf 1105927) (lf 1414162721943142426) (lf 139104396091627) (lf 11678277678)) (node (lf 14161207443) (lf 729161) (lf 13872528070710125068344) (lf 14630469699)) (node (lf 532497) (lf 16443482325) (lf 3457327) (lf 532497)) (node (lf 62126769446959) (lf 1818844) (lf 3375481) (lf 62126769446959))) (node (node (lf 84122371432583) (lf 68723839311917) (lf 16040714415) (lf 15704342563)) (node (lf 5838921751) (lf 129206509461643) (lf 14020102025498824900668) (lf 136353267253326)) (node (lf 30239724216359) (lf 16711884953) (lf 3522875) (lf 30239724216359)) (node (lf 63225878437907) (lf 958565) (lf 85771570872336) (lf 63225878437907))) (node (node (lf 112709673787531) (lf 106115490054320) (lf 64329148424243) (lf 12214517814)) (node (lf 3959644171) (lf 5302181903) (lf 8658067569) (lf 16107044965)) (node (lf 32438747504683) (lf 999920078253801626) (lf 3424599) (lf 32438747504683)) (node (lf 31339772698647) (lf 1071984270166769830) (lf 100065759117336) (lf 31339772698647))) (node (node (lf 113809185431687) (lf 125358554317000) (lf 68727329415253) (lf 136351925076026)) (node (lf 51131384569883) (lf 63228026216531) (lf 3383707) (lf 136355548954736)) (node (lf 1433647) (lf 14832738461) (lf 3408231) (lf 1433647)) (node (lf 66524279136281) (lf 1630362445917274154) (lf 10940022812) (lf 66524279136281)))) (node (node (node (lf 4764917767) (lf 102816351084699) (lf 1080994218402152652) (lf 12885426211)) (node (lf 7748434236364146507923) (lf 15638143177) (lf 136905641107641) (lf 16107044931)) (node (lf 1335331) (lf 12617996333166656897094) (lf 3359031) (lf 1335331)) (node (lf 62126769446929) (lf 63229100089443) (lf 3219847) (lf 62126769446929))) (node (node (lf 5033287691) (lf 139101174472891) (lf 62129722695729) (lf 16241680498)) (node (lf 1253401) (lf 1053962173263995018) (lf 139104664527037) (lf 1876054)) (node (lf 88858040197222780681601030) (lf 50033349713947) (lf 3522881) (lf 88858040197222780681601030)) (node (lf 133603213631667) (lf 2007269) (lf 102264245534736) (lf 133603213631667))) (node (node (lf 1171471) (lf 12953518256) (lf 1666395090623021106) (lf 128655075131446)) (node (lf 102814874558603) (lf 1071978770998051014) (lf 8657969217) (lf 16643981413)) (node (lf 58827026554891) (lf 68725718605901) (lf 3440987) (lf 58827026554891)) (node (lf 1396146124410372118) (lf 66528037642313) (lf 113259898847256) (lf 1396146124410372118))) (node (node (lf 783705509597364358) (lf 56630687948871) (lf 139104933028083) (lf 12885606464)) (node (lf 990895282651873420) (lf 133055538430163) (lf 3522847) (lf 990895282651873420)) (node (lf 1360113478899417102) (lf 6376087631) (lf 3359083) (lf 1360113478899417102)) (node (lf 94300641436780481642561560) (lf 131407411962027) (lf 10469531676) (lf 94300641436780481642561560))))) (node (node (node (node (lf 1138823) (lf 136351858475160) (lf 1071985919098699946) (lf 15369207836)) (node (lf 96766755192968) (lf 113812943986823) (lf 2039929) (lf 128655746220096)) (node (lf 1812127759) (lf 7852499029) (lf 3326245) (lf 1812127759)) (node (lf 1071953480082866318) (lf 1827035) (lf 3457393) (lf 1071953480082866318))) (node (node (lf 11208351879) (lf 1548349) (lf 16175194319) (lf 704547)) (node (lf 3691192343) (lf 50033081278475) (lf 136904768684216) (lf 119860592590926)) (node (lf 1368227) (lf 66526426882133) (lf 3522871) (lf 1368227)) (node (lf 131954281685166) (lf 1053968771944571042) (lf 3383707) (lf 131954281685166))) (node (node (lf 10403045515) (lf 138551351550108) (lf 132507057856689) (lf 11677491246)) (node (lf 972878684850667656) (lf 893005) (lf 139104597278908) (lf 126458467762266)) (node (lf 127005875298439) (lf 122610379350227) (lf 3342661) (lf 127005875298439)) (node (lf 1089971177395601554) (lf 1612345848116297766) (lf 126453501706256) (lf 1089971177395601554))) (node (node (lf 3154239499) (lf 11953940565911115726914) (lf 1099011914909499570) (lf 113262180548666)) (node (lf 981870491076804746) (lf 7583948877) (lf 3293443) (lf 131956831289446)) (node (lf 837765199679471754) (lf 14832853197) (lf 3318163) (lf 837765199679471754)) (node (lf 1515577) (lf 136905372803273) (lf 126454038577176) (lf 1515577)))) (node (node (node (lf 1335435) (lf 1414163272303001642) (lf 62129722712109) (lf 133051376877596)) (node (lf 14161191059) (lf 1646665) (lf 66527500640313) (lf 138551351017536)) (node (lf 532509) (lf 14295916693) (lf 3326251) (lf 532509)) (node (lf 62125695688749) (lf 14899970264) (lf 3277173) (lf 62125695688749))) (node (node (lf 13356032135) (lf 68723570860077) (lf 16040943791) (lf 1335397)) (node (lf 5838659603) (lf 129207314784459) (lf 68727329366077) (lf 128656685744206)) (node (lf 10773348927599370633250) (lf 14564368537) (lf 3440955) (lf 10773348927599370633250)) (node (lf 32439284424723) (lf 827491) (lf 3506559) (lf 32439284424723))) (node (node (lf 13624369291) (lf 4362543153) (lf 132507124957360) (lf 105565330604086)) (node (lf 50031738724379) (lf 15906611405) (lf 1958111) (lf 138553095848026)) (node (lf 3825606697) (lf 120410684874907) (lf 3244369) (lf 3825606697)) (node (lf 4094107701) (lf 1071984270166999238) (lf 138548129792016) (lf 4094107701))) (node (node (lf 5301985295) (lf 1745101) (lf 68727597867123) (lf 126456320278586)) (node (lf 1286173) (lf 1728595) (lf 3482023) (lf 136355146301546)) (node (lf 7315234859) (lf 16980353237) (lf 3309923) (lf 7315234859)) (node (lf 66524816023607) (lf 58830516477995) (lf 136349643374616) (lf 66524816023607)))) (node (node (node (lf 2617368583) (lf 103916399648939) (lf 132507057873101) (lf 12215148598)) (node (lf 12013756563) (lf 860233) (lf 13872528070709319761976) (lf 1876035)) (node (lf 1946361873) (lf 48934106587207) (lf 3522863) (lf 1946361873)) (node (lf 62125695688721) (lf 1818840) (lf 3424633) (lf 62125695688721))) (node (node (lf 110511187435657) (lf 68723839311901) (lf 8855513644349823500462) (lf 15704809578)) (node (lf 100615582834835) (lf 129207314768011) (lf 14020102025498824769596) (lf 138552290541646)) (node (lf 30239724199943) (lf 1117012018828214424) (lf 3326269) (lf 30239724199943)) (node (lf 92484965266054652776169490) (lf 1876195) (lf 10939924496) (lf 92484965266054652776169490))) (node (node (lf 112710479126669) (lf 106115490054320) (lf 1666395641519816786) (lf 119858981978166)) (node (lf 6107127819) (lf 43435743043599) (lf 8658067521) (lf 16108003440)) (node (lf 58827026571307) (lf 999919527894007962) (lf 3490135) (lf 58827026571307)) (node (lf 1396146674501828646) (lf 1071983720075411622) (lf 102264782405656) (lf 1396146674501828646))) (node (node (lf 113811198713999) (lf 1630279) (lf 68727597867093) (lf 138550948364346)) (node (lf 121506572181645) (lf 50033618214931) (lf 3522823) (lf 138554572243056)) (node (lf 26941189349415) (lf 16980353181) (lf 3424615) (lf 26941189349415)) (node (lf 66524816023605) (lf 1630361895557480490) (lf 100066027552796) (lf 66524816023605)))) (node (node (node (lf 4765048839) (lf 103366643826858) (lf 1135037413930598604) (lf 12886237248)) (node (lf 86321931657363) (lf 1663051) (lf 136904835801273) (lf 16241279043)) (node (lf 319523) (lf 12617996333166656897046) (lf 3408183) (lf 319523)) (node (lf 106114751783057) (lf 106993846205060452603936802) (lf 3375485) (lf 106114751783057))) (node (node (lf 2885902347) (lf 139100906021021) (lf 7584194609) (lf 16644333688)) (node (lf 5972893719) (lf 1679437) (lf 139104664395965) (lf 16107044950)) (node (lf 88859811084653856798556166) (lf 12765570287955625001034) (lf 3547567) (lf 88859811084653856798556166)) (node (lf 133602945163411) (lf 1892455) (lf 105562780467216) (lf 133602945163411))) (node (node (lf 25839664226311) (lf 581699) (lf 134706483716275) (lf 131953610063926)) (node (lf 120407060603019) (lf 999912930287337614) (lf 3162371) (lf 16644874360)) (node (lf 90068884532266470469812234) (lf 51133398229021) (lf 3473755) (lf 90068884532266470469812234)) (node (lf 101167352135846) (lf 66528037642281) (lf 10201251864) (lf 101167352135846))) (node (node (lf 1187857) (lf 47834057990151) (lf 139104664576213) (lf 119859653066816)) (node (lf 990895282651824268) (lf 119860996235410) (lf 3277089) (lf 990895282651824268)) (node (lf 1360113478899384334) (lf 778331) (lf 3391851) (lf 1360113478899384334)) (node (lf 106115288719513) (lf 1071986469458690250) (lf 113260167282716) (lf 106115288719513))))) (node (node (node (node (lf 1204359) (lf 1531963) (lf 1941613) (lf 126454307012636)) (node (lf 96766755176584) (lf 127007486173319) (lf 66528306077785) (lf 131954281152576)) (node (lf 1288081172219478030) (lf 14564368595) (lf 3211559) (lf 1288081172219478030)) (node (lf 1071953480082833550) (lf 1827023) (lf 3482023) (lf 1071953480082833550))) (node (node (lf 13355835527) (lf 35738222026781) (lf 16175194287) (lf 1335382)) (node (lf 5838675991) (lf 58829979607051) (lf 1121530463204868280) (lf 13825253454)) (node (lf 1400995) (lf 66526426882121) (lf 3309881) (lf 1400995)) (node (lf 131954281685136) (lf 1089997568963535010) (lf 3408255) (lf 131954281685136))) (node (node (lf 11476787339) (lf 1581121) (lf 132507124990184) (lf 15369355310)) (node (lf 1269787) (lf 14832738507) (lf 139104060407996) (lf 128657491050586)) (node (lf 819750800901554310) (lf 121510733439179) (lf 3162439) (lf 819750800901554310)) (node (lf 1089973376418857106) (lf 1612345848116068390) (lf 128652524994576) (lf 1089973376418857106))) (node (node (lf 5301723147) (lf 1679561) (lf 1099011914909499570) (lf 119859250413626)) (node (lf 981886983818403986) (lf 7583948873) (lf 3326211) (lf 136354877866086)) (node (lf 1053944579064422562) (lf 16980353243) (lf 3514795) (lf 1053944579064422562)) (node (lf 31339772813337) (lf 1117024664621449416) (lf 128653061865496) (lf 31339772813337)))) (node (node (node (lf 1335443) (lf 1414163272303001626) (lf 68727060930637) (lf 136349911810076)) (node (lf 10403111059) (lf 5973286983) (lf 13872528070710125199448) (lf 13825065027)) (node (lf 204817) (lf 14832836821) (lf 3408175) (lf 204817)) (node (lf 62125695688745) (lf 14899970264) (lf 3309941) (lf 62125695688745))) (node (node (lf 7305658333200028598407) (lf 68723570860061) (lf 16040911055) (lf 15435874339)) (node (lf 47832446984211) (lf 129207314800843) (lf 68726792364093) (lf 131955220676686)) (node (lf 1867938) (lf 16711885001) (lf 3473723) (lf 1867938)) (node (lf 63225878470707) (lf 860261) (lf 3539327) (lf 63225878470707))) (node (node (lf 13624500363) (lf 11806492703664571351088) (lf 132506990739632) (lf 12214362166)) (node (lf 3959644179) (lf 14832738445) (lf 1949918) (lf 15436914790)) (node (lf 7046897705) (lf 999920078253867210) (lf 3359063) (lf 7046897705)) (node (lf 7852204085) (lf 1071984270166999206) (lf 85772107743256) (lf 7852204085))) (node (node (lf 113809185431691) (lf 1876173) (lf 66528306159701) (lf 128655343566906)) (node (lf 4093878299) (lf 50033618231379) (lf 3514795) (lf 138554169589866)) (node (lf 4094042157) (lf 14832803997) (lf 3342691) (lf 4094042157)) (node (lf 31339772715033) (lf 1630362445917470794) (lf 138548666662936) (lf 31339772715033)))) (node (node (node (lf 4764852231) (lf 103916399648923) (lf 139104127639757) (lf 12482723875)) (node (lf 14161240211) (lf 14564270279) (lf 136905641238745) (lf 15435874371)) (node (lf 4362313753) (lf 48934106587159) (lf 3162419) (lf 4362313753)) (node (lf 62126769446957) (lf 1802456) (lf 3449251) (lf 62126769446957))) (node (node (lf 1138699) (lf 95507501207548606221221916) (lf 1974385) (lf 16107044899)) (node (lf 100615582834823) (lf 981897982156300426) (lf 14020102025498287898684) (lf 14630469718)) (node (lf 56628540203047) (lf 1794139) (lf 3350935) (lf 56628540203047)) (node (lf 92487031301390908245950482) (lf 1908965) (lf 95667175669776) (lf 92487031301390908245950482))) (node (node (lf 112159850864778) (lf 12953551032) (lf 1666395641519816754) (lf 15369420854)) (node (lf 6107389979) (lf 12322848423038629232654) (lf 8658034801) (lf 16241279077)) (node (lf 32438747488267) (lf 1810525) (lf 3539287) (lf 32438747488267)) (node (lf 1396146674501828630) (lf 1908841) (lf 105563317338136) (lf 1396146674501828630))) (node (node (lf 113811198697611) (lf 47834058006599) (lf 68727597867061) (lf 12885450816)) (node (lf 990878240020267148) (lf 133605361361107) (lf 3408159) (lf 138555109113976)) (node (lf 25841409253391) (lf 9298154428528259072156) (lf 3457383) (lf 25841409253391)) (node (lf 66524816023593) (lf 131407546245323) (lf 102265050841116) (lf 66524816023593)))) (node (node (node (lf 79187223900077411688054791) (lf 103366643826842) (lf 1135039063399366860) (lf 1335363)) (node (lf 117108525703317) (lf 50033081294923) (lf 136905574121688) (lf 16643981379)) (node (lf 352291) (lf 12617996333166656798742) (lf 3424567) (lf 352291)) (node (lf 132504104607919) (lf 106994141352965631956762658) (lf 3391869) (lf 132504104607919))) (node (node (lf 5033517067) (lf 139101174472861) (lf 8657969201) (lf 16912449571)) (node (lf 119307280490633) (lf 630859) (lf 139104127525053) (lf 16912449622)) (node (lf 88859811120682653817520134) (lf 12765570287955625000986) (lf 3178821) (lf 88859811120682653817520134)) (node (lf 133603213598867) (lf 57731273482311) (lf 113259361976336) (lf 133603213598867))) (node (node (lf 3154255887) (lf 614467) (lf 134156727894226) (lf 136351656640566)) (node (lf 120409073885339) (lf 1071970524325265550) (lf 3187075) (lf 16912449637)) (node (lf 102816082649227) (lf 68725718605853) (lf 3490139) (lf 102816082649227)) (node (lf 101167352135830) (lf 136905372803303) (lf 119856968712216) (lf 101167352135830))) (node (node (lf 401425) (lf 56630687883271) (lf 1117027414004498644) (lf 12885729344)) (node (lf 221207) (lf 133055135768722) (lf 3178789) (lf 221207)) (node (lf 1360112928808026126) (lf 6376054863) (lf 3457387) (lf 1360112928808026126)) (node (lf 136902151184567) (lf 1071986469458690218) (lf 10469687324) (lf 136902151184567))))) (node (node (node (node (lf 1335431) (lf 33539064422427) (lf 68727060930667) (lf 128653330300956)) (node (lf 3422773267) (lf 113263121064070) (lf 66528306077753) (lf 133053792796736)) (node (lf 237593) (lf 14832804051) (lf 3309863) (lf 237593)) (node (lf 1071952929991475342) (lf 14967070927) (lf 3391859) (lf 1071952929991475342))) (node (node (lf 11208417415) (lf 68723839311931) (lf 16040943847) (lf 14631067738)) (node (lf 47830433718279) (lf 120410416455883) (lf 2072701) (lf 15369617486)) (node (lf 1466531) (lf 66526426882073) (lf 3359035) (lf 1466531)) (node (lf 1466419) (lf 1089999767986790562) (lf 3441023) (lf 1466419))) (node (node (lf 13624270987) (lf 35738222010417) (lf 1085498367919587504) (lf 131953073193006)) (node (lf 3959660571) (lf 15906480331) (lf 1139544861982818492) (lf 131956025983066)) (node (lf 1035923583015338118) (lf 121510733439131) (lf 3457359) (lf 1035923583015338118)) (node (lf 4094074931) (lf 1612345298024710182) (lf 131951059927056) (lf 4094074931))) (node (node (lf 3154239495) (lf 1745097) (lf 133605831098546) (lf 12483076154)) (node (lf 981886983818403978) (lf 7583948817) (lf 3350935) (lf 138553901154406)) (node (lf 1053937981793255562) (lf 14832853149) (lf 3162467) (lf 1053937981793255562)) (node (lf 66524279136309) (lf 1925227) (lf 131951596797976) (lf 66524279136309)))) (node (node (node (lf 89070240874630) (lf 1414163272302936090) (lf 68727060930605) (lf 138548935098396)) (node (lf 12013723795) (lf 7047028807) (lf 13872528070710125199416) (lf 704579)) (node (lf 532505) (lf 16443449557) (lf 3440943) (lf 532505)) (node (lf 35737416622097) (lf 14899970264) (lf 3252619) (lf 35737416622097))) (node (node (lf 13745036271623) (lf 68723839311925) (lf 16040911023) (lf 15436374118)) (node (lf 5838659591) (lf 120410416439435) (lf 14020102025498824900700) (lf 133054732320846)) (node (lf 1368103) (lf 14564270233) (lf 3506491) (lf 1368103)) (node (lf 63225610002451) (lf 893029) (lf 83572547584016) (lf 63225610002451))) (node (node (lf 86321394720907) (lf 106115557171377) (lf 1990771) (lf 113261912113206)) (node (lf 6107127827) (lf 1695823) (lf 8658067577) (lf 15705350250)) (node (lf 1400875) (lf 999920078253867162) (lf 3408215) (lf 1400875)) (node (lf 1499191) (lf 1044962122311188646) (lf 10939990040) (lf 1499191))) (node (node (lf 96216999387271) (lf 1876181) (lf 66528306159669) (lf 131953878499386)) (node (lf 6241361947) (lf 63227757764691) (lf 3547567) (lf 133057014022256)) (node (lf 7315365933) (lf 16980353229) (lf 3359079) (lf 7315365933)) (node (lf 66524279136297) (lf 1630362445917470762) (lf 10469269532) (lf 66524279136297)))) (node (node (node (lf 2617434119) (lf 103916399583387) (lf 139104396091597) (lf 12483584058)) (node (lf 14161436819) (lf 15638012103) (lf 136905641238713) (lf 15704342595)) (node (lf 1297071878934036496) (lf 47834326425623) (lf 3277107) (lf 1297071878934036496)) (node (lf 62126769446953) (lf 1859683) (lf 3187075) (lf 62126769446953))) (node (node (lf 1812062219) (lf 106115557187741) (lf 7584194665) (lf 16107462768)) (node (lf 83573018345606) (lf 1053955576194228362) (lf 139104664527069) (lf 827478)) (node (lf 56628540137479) (lf 51133398278219) (lf 3375425) (lf 56628540137479)) (node (lf 102816619585683) (lf 1941733) (lf 100065222246416) (lf 102816619585683))) (node (node (lf 112160656171146) (lf 12953551024) (lf 1666395641519685682) (lf 126456051843126)) (node (lf 102814874558611) (lf 113813078204559) (lf 8658034753) (lf 16242221170)) (node (lf 58827831894059) (lf 68725718605909) (lf 3391835) (lf 58827831894059)) (node (lf 1396146674501730326) (lf 66528037642343) (lf 10201096216) (lf 1396146674501730326))) (node (node (lf 113811198697607) (lf 56630687899719) (lf 112434676543674628493180980) (lf 113262583201856)) (node (lf 990895282651873428) (lf 133605361344659) (lf 3490079) (lf 990895282651873428)) (node (lf 1360113478899417126) (lf 6376087639) (lf 3539303) (lf 1360113478899417126)) (node (lf 66524816023577) (lf 131407546245291) (lf 105563585773596) (lf 66524816023577)))) (node (node (node (lf 11208302727) (lf 103366643761306) (lf 16175194347) (lf 13825064995)) (node (lf 1237015) (lf 58829979623499) (lf 136905574121656) (lf 16912449603)) (node (lf 417827) (lf 12617996332616565440534) (lf 3473719) (lf 417827)) (node (lf 132503030849681) (lf 106994141370980030466244642) (lf 3416479) (lf 132503030849681))) (node (node (lf 10403029131) (lf 138551351550138) (lf 13577380161132188991536) (lf 16912769148)) (node (lf 119309428007049) (lf 6241755211) (lf 139104597410012) (lf 14630559834)) (node (lf 100617059360903) (lf 12765570287955624935450) (lf 3227973) (lf 100617059360903)) (node (lf 837769598262853778) (lf 56631493189671) (lf 119856431841296) (lf 837769598262853778))) (node (node (lf 5301739535) (lf 680003) (lf 134156727894194) (lf 105565599039546)) (node (lf 120409073868947) (lf 1071978770998050958) (lf 3195139) (lf 16913309820)) (node (lf 129205167055019) (lf 12839492372788570325020) (lf 3539291) (lf 129205167055019)) (node (lf 101167352037526) (lf 132506789404873) (lf 10201374744) (lf 101167352037526))) (node (node (lf 79724123619464) (lf 98531217785703672605851654) (lf 1135041812513980628) (lf 15369502784)) (node (lf 221199) (lf 7852433491) (lf 3195173) (lf 221199)) (node (lf 97318524510351) (lf 778327) (lf 3285391) (lf 97318524510351)) (node (lf 136901614297241) (lf 1071986469458493610) (lf 119857237147676) (lf 136901614297241))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x6660c981990c81 0x6642da81910b75 0x96c13083c08333 0x46c09083c28b6b) (w 0x1be602e81788def 0x143a2b7c5a30add 0x1bf62b986fb8b2a 0xb7a37fc04505bd)) (q (w 0x13bc29c470180e6 0x164e2ca85928a73 0x1232381c3a10795 0x354335470587ae) (w 0x168426447078d86 0x168c2c844f189e2 0x16862d185a08e13 0x1402293c5a30a4d))) (q (q (w 0x98c09585410ac6 0x1c3627585748e17 0x13242d0c5a10b21 0x1462388c7050e1f) (w 0xab41a645198e12 0x1c4e13982d88e13 0xabc1a8804305bd 0x13e627784f88e2b)) (q (w 0xb8238bc13502ed 0x6e410d47198046 0x1c762d584c88e37 0x5e238fc27305c1) (w 0x165c28a472182ae 0x6d609581b509fa 0x12c228ac2270499 0x1c8e26784750452)))) (q (q (q (w 0x1c9633d83650d15 0xe42393c4110889 0x163c29f47298706 0x1cb60a083cc8e57) (w 0xe4a397c32f0725 0x16142a347318662 0x82610481d88a8f 0x1b6c10083310949)) (q (w 0x1522252c3b50772 0x13a428e45498aca 0x14be276852e89d3 0x13d4399c59f0a51) (w 0x14be297855c8e6b 0x3a313c627001d 0x185c007461b8c36 0x1cde12082548c2f))) (q (q (w 0x132239cc4e70a85 0xdbc1c845a78b4e 0xe4c197832b04e2 0x9c239ec3850e77) (w 0x1ca239fc36f06d6 0x13ac288474186ca 0x3923a2c17b0e87 0x1902072c0e70012)) (q (w 0x1482073c6770862 0xee425f464189da 0xd941c84747876e 0x15462ca85508e93) (w 0x15362c885a30a99 0x16a2309c613001d 0x144626485110b0a 0x13bc289474b82f6))))) (q (q (q (q (w 0x1d362aa817b0a27 0x16723a7c14103c1 0x13b427b47518b3e 0x1b7c31f812c89db) (w 0x1ae4312812c89ef 0x18fe29e82628c4b 0x1d4e09281270435 0x1d561db83b90981)) (q (w 0x140a3a9c753025a 0x117a273c12b09ce 0x1332281c3b30772 0x1ccc28d47578862) (w 0x1d6e23c845e8eb3 0x13323aec3a107f9 0x167c2ab475f870a 0x1a223b1c54f0ec3))) (q (q (w 0x1a223b2c4d3099e 0xe423b3c4d509b2 0x1bec28e47698e7e 0xb6416282708a3b) (w 0xabc1a646fb8722 0x89c112860e8ed7 0x19ec17886868edb 0xf161eb83c48edf)) (q (w 0x1172310c621001d 0x51a3b8c3b30772 0x31c30241478246 0x15942d547738cd6) (w 0xed41dc849e8b57 0x2cc0db81dc8eeb 0x1de614c844a8eef 0x15e22c1c4eb0b05)))) (q (q (q (w 0xa1417045798b46 0x8b40ab820e8b47 0x16262ca85888ef7 0x4d4361477d8a56) (w 0x15e42cd46538ca6 0x161c2cf851a8af3 0x1dfe2c884928a37 0xb823c0c3b70835)) (q (w 0x14740be47838052 0x1e1e2cb84da8f0b 0x564095800109fa 0x167c2c3415382a6) (w 0x1bac0f586828b0f 0x1e2e14d83ec8f13 0x136e26e84db0001 0x124a26ec46b08ad))) (q (q (w 0x143228cc1d70a32 0x14a6294878d8b3e 0x1e3e0f481eb0bd5 0x12ca277c4ef0a61) (w 0x4d41e3453188d6 0x4a41d983a48f23 0x149e293859a874b 0x100a275c4eb0a3d)) (q (w 0x100a3c9c0490096 0x1dfa022c045008e 0x10441fe477f87ae 0x1d663ac81d28f2b) (w 0x87a3cbc411097d 0x16142be4799868e 0x15d22c2c52d0afb 0x6b410644eb89d6)))))) (q (q (q (q (q (w 0x1e6e0ab83f08aeb 0x16161f88585041d 0x82a3cec59f0af5 0x1e342bd479f89de) (w 0x1e3623586b28af7 0x644323818f0b8d 0x101c25a418f82e2 0x1e860f886888c8f)) (q (w 0xb7a2b9c5950ae5 0x10b40a345958862 0x1e961b182708f47 0x9c23d3c3630699) (w 0xb9c2dd47a9861a 0x108c26647ab8d0a 0x147628e81768f5b 0x197a3d7c32d04e1))) (q (q (w 0x11fc24e47b182ae 0x1ed61b087a48f67 0x8823dbc3270921 0x13ac0eb47b9834e) (w 0x1eee2be83f089d7 0x5e23dec42305b1 0x51c0f047bf8e86 0x173e2e7800e8f83)) (q (w 0x14f23e1c18904b1 0x14f613180010f0e 0x1e1e217842b0745 0x9523e2c4bb0901) (w 0xee43d947c78406 0xb9c36347c9893a 0x6e40f047cb8b7e 0x9ac19983928f9b)))) (q (q (q (w 0xf5424f47cf84ca 0x1f4e0dc82208fa3 0x12fa3eac1890899 0x12ec12147d7861e) (w 0xe8e1d983a28fb3 0xbd41a7831108b9 0x10a415682d88fb7 0x1f7e1b284c28fbb)) (q (w 0xd3a3aec4270eb9 0x119a3f0c353058a 0x167c27a47e38372 0x13242d0849089eb) (w 0x16923f2c46b0b43 0x132419d87e78ec2 0xa74151853c8fd3 0x1fb61d0845c8fd7))) (q (q (w 0xd3c1a6804b056d 0x106e165841a8097 0x1ef23f7c40707d9 0xf7422547bd870a) (w 0x13d627a85568fe3 0xba4131872b0a95 0x1cae26583908aaf 0x1fce17982ed0a79)) (q (w 0x1fd6197832b04e1 0xcfa3d7c3290f5d 0x17323fbc2a10192 0xfea3fcc5af0212) (w 0x6e422f4415882a 0x1914308812c8ff7 0x75432085528c23 0x5860b087d28c83))))) (q (q (q (q (w 0x132216ec4cb05b9 0x16742cf85a58b4a 0x13242d585528b3b 0x12ba2d5c31d0b3f) (w 0x8dc12a46458b3a 0x150e2a182628ffb 0x13322d5c0b10b55 0x15942a947ff8852)) (q (w 0x200627785ac8aa7 0x148a108c4c90422 0x7542d685238a76 0x9416c48038992) (w 0x78c12c402585be 0x201e190838a900b 0xa22404c52303b1 0x51a405c2d9004a))) (q (q (w 0x20360ed81dd004e 0x1322407c0d50421 0x1c3c24945a98b52 0x20461eb83c08e1f) (w 0x98a409c4270999 0xac143453f8a7e 0xf4a40ac3cb079a 0xf941e54817850a)) (q (w 0x206e23c84be9033 0xaa621482a91015 0x1e9a40ec3210725 0xd541c847a78556) (w 0x208606a833e903f 0x98a411c3550729 0x120422e45418a82 0x98c39c8508904b)))) (q (q (q (w 0x142620f84cc84c7 0xd4a2aec5650ab9 0x2004264456581c2 0xfec02682b48e73) (w 0x1ce4106480187fa 0x94e11182528e73 0x1f9e26487e70679 0xc341c948278196)) (q (w 0x1cfc25f48298722 0x20b61c1838a9057 0x76a417c3dd0889 0xe8a418c1dd004e) (w 0x49c0e243a38252 0x5160918144838b 0x11fa23ec3b908f9 0x4a41d3447f8772))) (q (q (w 0x70e09381c2874f 0x5920b1c12502c5 0x4940b44165824a 0x59e092816682d3) (w 0x6fa0e0c1270381 0xee424041bf824e 0x10661db84188903 0x10721f2c3b507c9)) (q (w 0x4a43c3441d876e 0x1f1618887c48f0f 0x11da382c4d50e09 0x4740ad44778762) (w 0x6ce08f81b282b7 0x4f209cc11b0271 0x46c09d413d8236 0x9fe12d827e8277))))))) (q (q (q (q (q (q (w 0xe6a1cec1210739 0x4841cf439b8242 0x1dae1c3876a873f 0x1c22419c3850049) (w 0xe141c94709870e 0x6d608f81b4906b 0x4b241bc36d0715 0x4740a94839824a)) (q (w 0x1fae12e87ea82a7 0x1bea3f9c25f0fe5 0x1c09646fb84ca 0x138e2718000800f) (w 0x2272c4e50001 0x138400044df89be 0x76279801c8003 0x4aa270c4fd0255))) (q (q (w 0x140409544f389fe 0x13262d684c88257 0x159a00ec53b0039 0x165c2a244fd8b2e) (w 0x137e2cc84de89ff 0x14fa279c59909e5 0x15fc2b445018b1e 0x62bf80008a77)) (q (w 0x1502271c56309c5 0x14d4285453f8ac6 0x14ce29a85328a17 0x3a272c53509c9) (w 0x4a400741238246 0x46608c800e8253 0x3a092c125001d 0x18740074127824e)))) (q (q (q (w 0x1506315800e8a6b 0x3a2a2c62f001d 0x18dc00745638c72 0x15a62f8800e8acf) (w 0x3a2bfc63b001d 0x16cc007458f8c66 0x2e005812c801f 0xe72006c00d0259)) (q (w 0x9841cd412d84c2 0xe76130839e8737 0xe6a096c3ab0259 0xeac1ce439b8756) (w 0xe7e1d983a6873b 0x1f121d3c3b30f0d 0x108c41945978772 0x145626985148b33))) (q (q (w 0x16aa2d6c2390ea5 0x9b437d45ab86fe 0x17c61c184cc8b67 0x187619283230a7d) (w 0xd0418f810305a9 0x16a43b085510a8e 0x123a315c5a50b4e 0x10fc2588247848e)) (q (w 0x13c42c187510b22 0x49a317c5a90b4a 0xe42319c00b000e 0x1d842d2463786e2) (w 0x18ee15087e88c73 0x117417d809708bd 0x1d4e148870a8df7 0x8823c3c04902cd))))) (q (q (q (q (w 0x2404a87c582ce 0x12442a6831a8fd3 0x20ce063820c8a9b 0x119a41dc2a71015) (w 0x1332184c45f0612 0x11c15c483d8842 0x1332023c2e105b2 0x1e04222483f885a)) (q (w 0x15e62bc87ee8f03 0x14f2118c23109cd 0x1fda420c27b04ea 0xbac23047f786ba) (w 0x94e0f182529087 0x1f4a422c2eb0635 0x1fd41ca484782ce 0x212e19883949093))) (q (q (w 0x20122a6c0a90a99 0x114425948058312 0x213e20e83fa909b 0x1c2a2a6c1f10a99) (w 0x952385c40f081a 0xe143ff48518446 0x215620c84be90a7 0xcf2427c2ad109d)) (q (w 0x156242bc0c906ba 0x7ec12a48598b12 0x217623e84be90b7 0x1f5e42e830d0fad) (w 0x95a42ec407095d 0x109c381485f8342 0x21861d088248e07 0x218e21383a107f5)))) (q (q (q (w 0x123424981cd08ed 0x21962b5839a88ef 0x1fa433c1a104b1 0x107c39342c98592) (w 0x2176235885c8e4f 0xa5e1e982970799 0x1c9a434c1c30441 0x69c0ea486b8532)) (q (w 0xd4404a82fc90db 0xd8c15587a710df 0x1452438c38304d6 0x1faa28ac19703ea) (w 0x9e418c4873815e 0x1fa604b87e890eb 0x1e1e10d87870439 0x1c2c0fa81970499))) (q (q (w 0x12d4259847508e6 0x10841ef878090ef 0xadc1a843df84ca 0xbf4004809510f3) (w 0x6e40ed487b8096 0xfec165841c90fb 0x2206015814490ff 0xf2a441c417097d)) (q (w 0x1112440c3cd1102 0xf841e544138826 0xf2c14a8814910b 0x22261008258910f) (w 0x1ece13383e30f65 0x952437c86f0699 0xaac20a488b8402 0x87c04981c2882b)))))) (q (q (q (q (q (w 0x109c1d241c38436 0x169c2c48452911b 0x22461658394911f 0xe52449c4cb0725) (w 0xbc443a48958e7e 0x119a2cfc59f10eb 0x6e410e489785ee 0x226e0dc880c9133)) (q (w 0xcf244ec32d0725 0x11a424f489f81fa 0xb6414a880a9143 0x1c2618287089017) (w 0xc7a437c2a710dd 0x9ac43748a381fa 0x1c261868708914b 0x6560ca819709cd))) (q (q (w 0x5120cbc2390435 0x7f412a48a78046 0x1ea616287a89153 0x21121e8c3d507a1) (w 0x78c0e94845813e 0x22b607081609157 0x1112158c2b105bd 0x99415448af858e)) (q (w 0x22be45787808553 0x35419f84f50209 0x6ce28b81b289eb 0x206228bc53f0b19) (w 0x22122c6c3cb0532 0x20fa442c42d0502 0x9ac20c483f870e 0x22ce14182e09163)))) (q (q (q (w 0xc6245ac2f10635 0x13c43bf48b785e2 0x14be297820e8eff 0x11a45cc3850721) (w 0x69c0ed48bb852a 0x22fe1968768917b 0x99414a886b008d 0x22fe45f839290d7)) (q (w 0x21aa460c4ef041d 0x11fa3b4c7690846 0x11fa435c4a10622 0xf9223fc49f061e) (w 0x11cc38548c38532 0x32c19e48c588ea 0x23260a78178918f 0x1c2a32ec1f70cb9))) (q (q (w 0x6d2465c3d907b6 0x34427248cd810e 0x34c27148cf819a 0xdb413848d1819e) (w 0x2c309436d86e2 0x87a469c655001a 0x6740c048d581ba 0x234e00388d291af)) (q (w 0x2366187830508b9 0xe1c16f48db8742 0x1e9618687a491bb 0xd320b4c169030d) (w 0x1eba46fc351012a 0x1d8c18c44138826 0xb1c15a48e18682 0x11da471c40307fa))))) (q (q (q (q (w 0x195446945178a2e 0x239631b87f491a7 0x22607c808901f5 0x236c443829904e1) (w 0x3d2473c3a1084e 0x10c4170405580aa 0x1dec293864691d3 0x6fc2334527845a)) (q (w 0x23ae0ae88688ef7 0x83a476c13f02d1 0x10b42d145298a52 0x1d663ac820c8b47) (w 0xfc2477c1630805 0x6b422b457b8af6 0x7640a787b888af 0x10a415847b982ee))) (q (q (w 0x23c63ba86da8563 0x74a479c51302ed 0x10b416f48f5835a 0xbf4183835091ef) (w 0x22f22b2c56511f3 0x13bc0bb820b025e 0x108c45948bd8a26 0x6a4114820a9167)) (q (w 0x23ee140873e8453 0x100247ec2950511 0x12fc26083450426 0x1e6625e879891ff) (w 0x240620184cb06a1 0xd261fa83490999 0x1e6426182151201 0x13341a184c287eb)))) (q (q (q (w 0xd241fa83f70426 0x25c37d81bf11fe 0x236423c845f08ba 0x12741da86328427) (w 0x117c22e80970426 0xb1c201421388f2 0x1742de42c787fa 0x14440be434380d6)) (q (w 0xfd609a874a8693 0x19da1fbc0b10635 0x10741fe45118322 0x1e7c26442c7858e) (w 0x2c0038562883b 0x1c30b45638dae 0x6023a5c6690016 0x2c00381250246))) (q (q (w 0x1d2e006874a8f33 0x11f23ccc00d0f31 0xc4626284c10622 0x1c005800d0c35) (w 0x2d40f0479f8cfe 0xc2424048ff827e 0xa14016490188be 0xa1e14b8286805b)) (q (w 0x19e2481c3a107a5 0xf32482c68104f2 0xc1c17d49078742 0x242e1d3845e9213) (w 0xade1a987e1056d 0x1aba3f0c42b11c5 0x110426046af8f1a 0x107c21083a28f1b)))))))) (q (q (q (q (q (q (q (w 0x243e13c864e921b 0x2446151829d0fe5 0x1f82489c2cb0831 0x11a442147e182be) (w 0x130448984c29087 0x72c16087529227 0x12c4257816d0296 0x10fa0a5c4d1087e)) (q (w 0x1d4e0c8816d87ae 0xcfa48ac0330181 0x3741a749178542 0x246e0ab83ee9233) (w 0x1c0e14c82950e05 0x1c022a6c3270a99 0xb7416d4701870a 0xb760fe81da85b7))) (q (q (w 0x15fa48ec2f1118d 0x128a48fc5cf064e 0x1c941c544a383fa 0x248615086ec8e4b) (w 0x77c0ed808f0389 0x249621584cc9247 0xb7a493c7f50725 0x1332494c2650572)) (q (w 0xd9c394492b885e 0x106e1db841a925b 0x1c02417c421105d 0xdec41047018862) (w 0x24be00686329043 0x191a298c4cf0a61 0xdfc1fb464789a2 0x22d61bb88b487ef)))) (q (q (q (w 0x1fda42bc37b10ad 0xde443a47f786f2 0x1ece13487b290eb 0x16ca3a9c4d50ea5) (w 0x1dc441245b384d6 0x167e1bc859e904b 0x149a209c41f0825 0x1354388452789a2)) (q (w 0x1f9626787e48e23 0x1c2a41dc2651075 0xddc470470b875e 0x232e1d688ca91c3) (w 0x1332462c3af1189 0xe043154931884a 0x18ae267862e8703 0x1f72317c3830f4d))) (q (q (w 0xddc45b47a7870e 0x16ce1c285b28fbb 0x2172427c429109d 0x24475485d89aa) (w 0x13d61bd84f4916f 0x18ea41dc3871075 0x19a43a5463b86f2 0x23ae1cc83c28e97)) (q (w 0xe72499c2ad11b9 0xedc40049358ada 0xecc49cc26d126f 0x71400281469277) (w 0xed41db8446838b 0x1acc13c86e6888f 0xf3414b83e4927b 0x24fe3d4839087cb))))) (q (q (q (q (w 0x58a4a0c3850ead 0x58e1fe83fb009a 0x1e0e21880770f05 0x250e37083d70dd5) (w 0x1c005800d0a89 0x342bf49458d9a 0x251e36d80070016 0xd02143c28707a5)) (q (w 0x231425a49498542 0xa841f948c58966 0x253615680249297 0xd424a7c3831255) (w 0x23410e49518706 0x25560dc890092a7 0x1312229c2f108a5 0x34094495786ca))) (q (q (w 0x25661d980070016 0x2c4adc00d0245 0x1bcc23586ee92bb 0x18341ae86c88ddf) (w 0x25863d7838a92bf 0x20424b1c0a51169 0xe1440549658732 0x5fe0bf82de92cf)) (q (w 0x119a4b4c3d7091d 0x3741a8496b812a 0x25be497822092db 0x1002037c06f030d) (w 0x882446c3ff111a 0x24bc0ee408d811a 0x25ce19388b492e3 0x244c18888b108f9)))) (q (q (q (w 0x133c2ce85308623 0xcf442184b28b3b 0x1c74278855d0b36 0x11fe23f84a28967) (w 0x7c419380a90a31 0x1466216875e8947 0xb52421c1ad03a9 0x173a458c71d0a92)) (q (w 0x1c2f0800b001a 0x1c2c745cf8bc2 0x25d6367800d0016 0x25de0fe89591201) (w 0x3400580070c41 0x4d432746218d4e 0x31c2ff49798d52 0x55c2bd872092f7))) (q (q (w 0x25f61ee88808af7 0x5f41e382d307e5 0x14b43a1870d0afa 0xe6409a81570416) (w 0x18442a289750c42 0x1094210841f0846 0xf54450497f835a 0x1c342c483c308aa)) (q (w 0x14b42958399026a 0x55c4be820b0a8a 0x22860d681cf02e2 0x25d445088d70c21) (w 0x1d2c111897f0f2a 0x1d6c2b181250472 0x1c0918959125e 0x120c478800d0016)))))) (q (q (q (q (q (w 0x76c469479584aa 0x3400381230f2a 0x120c478800b125e 0xed41db84448f2b) (w 0x235e06386069143 0x1b0a2c2c1570b09 0x3544bd497d8732 0x125c1f1882a92f7)) (q (w 0x1e54127844d076a 0x260624b84c092ff 0x130424c88930889 0x1e563ca897f1302) (w 0x1ebc24e84b70729 0x25fe3ca83b7082e 0x1ebc4bf83e31129 0xf8e3ca83b7082e))) (q (q (w 0xf743cac4211101 0x25fe2238798912b 0x28c2ed4981884a 0x55c32c49838162) (w 0x29432849858c92 0x3a328c9830ba2 0x342b149878016 0x23ce47984c88ac7)) (q (w 0x14f24c4c4210799 0x13442d4498b8582 0x9e403582d4931b 0x264605881d6931f) (w 0x74e09a851d03a5 0x4aa28ec1ab03b1 0x264e1d88149039a 0x115a4cac06309c5)))) (q (q (q (w 0xed424e445785e2 0x66434249978772 0x4d4370418f831e 0x6660bd87210cb2) (w 0x266626c84d70de1 0x1fd248dc4071235 0x266e35c85fd06e2 0x178a4cec1a30101)) (q (w 0x66c12b499f821e 0x268e0dc84609343 0xfe61d383f902cd 0x24ca297c52f067d) (w 0x8bc11849338852 0x8c63ed8270845f 0x5dc0bc80130279 0x7bc0f384e6827b))) (q (q (w 0x10fc24384b083cf 0x123c255843e890f 0x26962be83ee8957 0x136a4d3c2ad11bd) (w 0xf7424f49a981a2 0x26ae19884a0893f 0x26b620389a51319 0xe4a460c8c10991)) (q (w 0x239441a49af8f5e 0xc8441148e5870a 0x26ce31b89269363 0x20d24dac3211069) (w 0xc2417d49b78662 0xd8c437430988ce 0xe42437c38304d6 0x1cd408249b986ce))))) (q (q (q (q (w 0xdcc1c849bb841e 0x26fe1c1834e937b 0x23724e0c1ad0e71 0x11615688ef008a) (w 0x11243bc82cb04e1 0x5f408181d88893 0x138406689a882fb 0x5f411581330262)) (q (w 0x144c108820b0452 0x5f626484ef0a46 0xe1441a86370f5d 0x1de61b187ae8453) (w 0x23761c883630fe9 0x26ba20ec1570839 0x270e39489a986c6 0x27161c88371135d))) (q (q (w 0x271e2cd881f0a61 0x4ac1cd846f08a9 0x10a4022446f8ad6 0x26560338994808b) (w 0x21424e4c12d0ad6 0xc34224485183c6 0x272e1b983948893 0x22fa4e6c2011355)) (q (w 0x55c10549cf870a 0x274e1cc845893a3 0x135c1eb824702d9 0x1e6e150879a848f) (w 0x14a60ab85290e41 0x13724eac1eb0be5 0x97c18f49d785e2 0x9e43c849d984b6)))) (q (q (q (w 0x1be0af806e8f23 0x215a4edc077030d 0x19742e849dd85e2 0x1e842ea465d8f1e) (w 0x2c071478f8f1e 0x1b5c2b140e3801a 0x17240f585b68ac7 0x76e09181da8f43)) (q (w 0x1b1a4efc0070016 0x8824f0c6090192 0x1ce2071c83901c6 0xeb42464221834e) (w 0x81c0bc49e38762 0x2796067853c840f 0x2d403881430059 0x24bc071402d8062))) (q (q (w 0x1c006898681c7 0x3d602980f4930f 0x76a4efc92f13bd 0x1e140ec4127824e) (w 0x1e1626588e283b7 0xf1a455c1a71155 0x101c35648e384f2 0x275430649e78d56)) (q (w 0x234c0f5894693ab 0x1c006856893d3 0x342b349eb8016 0x203a4f6c00b000e) (w 0x69c0dc865f02ae 0xbc444f88b4901f 0x34c1528340913f 0x27be09a88ea854b))))))) (q (q (q (q (q (q (w 0x27c6497800d0611 0x1ba24f9c92f0611 0x277a4fac66f02ae 0x1ac33149df801a) (w 0x132c49c80e293ef 0x24e441c49f992b2 0x1e164ac84cb0f0a 0x27ca436c0b110d9)) (q (w 0x189a49cc00d12b2 0x189e006800b000e 0x1b8a4f6c6d313d9 0x1b0431346e384f2) (w 0x24bc41c81968c4f 0x17044c341978eaa 0x27ce0d089ec930f 0x1aca4fdc1070c1d))) (q (q (w 0x1f942b149fd93ce 0x2806478892e93ff 0x58e20f841102c5 0x2552208c83d074a) (w 0x1f32501c4cd121a 0x24bc4bb40218042 0x19cc06a86ca940b 0x13dc4ff8946940f)) (q (w 0x19cc0ab86ec93ff 0x282e1da83ca9413 0x256e005800712b5 0x2836006812305b9) (w 0x283e2fa80c90cc9 0x248a508c02b028d 0x19120e2c80d038a 0xf244804a13880e)))) (q (q (q (w 0x24060dc887d099a 0x27aa201c1250805 0x28563fe89eb8c06 0x15142bf877f0acd) (w 0x63e0b8818e8aff 0x1d2a4c9c11b1325 0x10bc3964a178476 0x276e21889da8e5b)) (q (w 0x254a152c37b0549 0xdf44c7408f811e 0x5b626a816c86fb 0x22c223fc1fd08fd) (w 0xddc44f48b186f2 0x145e4f1851686ef 0x1ba43bc4d910ed 0xde448b406f8856))) (q (q (w 0x1126223844886f3 0x21e21bdc37b101d 0xadc17e830704d6 0x1a6c3ee868e856f) (w 0xd9437d469b84b6 0xe4c4148332901f 0xff421482b490f3 0xbc4413488d911a)) (q (w 0x227e364895f0ce2 0x167248bc91f0afd 0x227c37a491f903e 0x2944b9489f8c1a) (w 0x158c2e789470c4a 0x254e2d385510c4e 0x257e2df810d0bb9 0x27aa4c7c10d0b61))))) (q (q (q (q (w 0x189250cc5cf020e 0x189c2b184f713ba 0x7ec2d28761142a 0xd5446349dd92a6) (w 0x247c27b4a158722 0x26cc44f491f8446 0x954312891f0db6 0x158c4ee895303f6)) (q (w 0x254e0838608913f 0x27fc2e783270c49 0x23524eec25503c6 0x247c4ee48d5846e) (w 0x26e4305491f928e 0x227c48f85e9020e 0x247e11189c68c17 0x271e1c88363124d))) (q (q (w 0x13c444f891f0dbe 0x247e30581fb04aa 0x227c48f86db138d 0x1b5c4e3491f8c16) (w 0x182e44f860b123e 0x1fe63fc8107131d 0x2804003800b1419 0x227e0fe87750906)) (q (w 0x12f41c8460b8c16 0x22d413c86c2923f 0xbc450a498f863a 0x1f5e3eb838e93bb) (w 0xd543eb49ff86ca 0x27fc31382f1118e 0x27ac2d28761123e 0x8f4312874b0ac6)))) (q (q (q (w 0x1f5e30582550472 0x27741c8837313d5 0x1d2c313871d0aba 0xe441b285630c4a) (w 0x14f248fc60b032e 0x23041ad803d023a 0x231c1a080a1014e 0xbc44b980cb0d36)) (q (w 0x1d842d38551064e 0x204c2bf40a18b4a 0x1064003800b001a 0x189c1b289ff0e8e) (w 0xeb41ec846d0142 0x1f3c193870f0b42 0x27b42e7874b13d6 0x8f44a386250ac6))) (q (q (w 0x7ec48f82230472 0x28630587d703c6 0xbc40cb88270e95 0xd941b9862713d6) (w 0x29e2b1839106aa 0x32c0cbc7410c4d 0x27ac4ba81571182 0x8e411e84110e96)) (q (w 0x28431280a70446 0x248a050c60b02e2 0x1dd4454823912b6 0x28630580a103fa) (w 0x98a053c1b912ed 0xfc409e82bd04c2 0x4f620381571236 0x25d440986cd1409)))))) (q (q (q (q (q (w 0xf5c1ec8473027a 0x1d0c2be83ad07b6 0xc9c4c6870f0b42 0x18944f685cf0e96) (w 0x2840e784f7128e 0x21e209ec1fb03c6 0x5b2131c3931176 0x62409e435b880e)) (q (w 0x28412b8255014e 0x98e3e782628823 0x118e231884503c1 0x118c497805d0b81) (w 0x15443a1812f0e42 0x169c2d488f308d2 0x25d419381570b42 0x251c4ac86250e96))) (q (q (w 0x78c0fd81890b9e 0x280c42f825504ae 0x104605084110a12 0x1d2c231c9011135) (w 0x5c40508411049e 0x22f40ab89748a7b 0x88c29e857f8992 0x14f6208824f0312)) (q (w 0x2312305c9d90d1d 0x1a6e145839106aa 0x169c17585511145 0x1b343b882790e72) (w 0x18943a5892f0c42 0x204c3ff880d034e 0x5c412784630a7a 0x118e20882230142)))) (q (q (q (w 0x118c12c80a70e95 0x29c09e453d8142 0x4f6050846304b2 0x1c8c04383ab0369) (w 0x10740ab820f1236 0x13c42cd8975080e 0x1c8e2d2879d0e66 0x107410781c91199)) (q (w 0x1bb450485ed0f6e 0x251c39186dd0d7a 0x113c0e7818d0316 0x16440fd81e30446) (w 0x29c2d2873309e2 0x27b4050841104b2 0x29e231853d027a 0x1b3234dc69b10f1))) (q (q (w 0x173c50283270efe 0x1c8e12c81fb03c6 0x1c8c311868f0d35 0x7ec11184f10b36) (w 0x6344a384f704b2 0x204c2088463027a 0x29e4f680a1014e 0x9640c482230afd)) (q (w 0x14f405385090822 0x10740d38976827b 0x284284822312ea 0x104409e853d014e) (w 0x2c0068916814f 0x1bea09ec625000e 0x10461c887df06d6 0x24bc00687490611))))) (q (q (q (q (w 0x2844ac84110772 0x203c3a34411814e 0x1caa20ec3b904de 0x1074497845f0b2e) (w 0x284266841112b2 0x10bc1f240a1814e 0x40d940a78282 0xd6e1ad89448367)) (q (w 0xf9605089310c21 0xff2208c959014d 0x28430843fd8856 0x18440ce898088c7) (w 0x4f6366813c8a7b 0x9640c4835b12e9 0x4f60f1813c86b7 0x78c09e881d0efd))) (q (q (w 0x13dc278858106b6 0x15fe4a985e6827b 0x1844492813d128d 0xd6a09ec9ed0142) (w 0x27b44a3898d0b06 0x104409e81fb09ee 0xf940508611124a 0x4f6385814a8143)) (q (w 0x11220a5c22d1065 0xd6e1c983910342 0x282208c771125d 0x41c2fa46238b5a) (w 0x88c0a7820a8d37 0xd9448e86268e47 0x8f41c889eb06aa 0x1c740f1855d04aa)))) (q (q (q (w 0x1cce3a585630efe 0x343bf81e3024d 0x1ccc20e80070016 0x251440e89590c4a) (w 0x188c05089ed128e 0x24ac23140a187ca 0x51c3e640a18142 0xac603682b0824f)) (q (w 0x23821f2c0e70999 0x118e16f829b0e3e 0x1a0c33d89490ced 0x1c7e0dd88968c47) (w 0x1cce08f812108b1 0x274a37fc04d0dfd 0x7dc3db47d785e2 0x1f7e48286768f6f))) (q (q (w 0xb82049c09312d5 0xa9c3d7480d80e6 0x50c2168816901f 0xdfe1bf8624902f) (w 0x1762182c30505f9 0x20e40c34827821e 0xd2e1a582da830f 0x159600480e10ac9)) (q (w 0x1632419c8f906a5 0xacc1a6458d9416 0x1df42ba404b8096 0x1b142938664869b) (w 0x1df619385d88a4f 0x1fa422c4231141 0x8cc323405780ae 0x221e1ee8886912f))))))))) (q (q (q (q (q (q (q (q (w 0x9c244dc20304b1 0x7c42f348a38da6 0x13c61bf84f09153 0x1bca45dc78f0c95) (w 0x179245ec4d5099e 0x134437848c583e2 0x42c2d848cd899e 0x35419e45b18222)) (q (w 0xdfc38e48e186fe 0x18e61bf86388e3b 0xdfc15080d50a5d 0x17dc08385d491f3) (w 0x241608785cc9203 0x8861bf82210965 0x24da259c15711f1 0x4d41a448f98766))) (q (q (w 0x32c110434986fe 0x22f437a4221845a 0x24160858904917b 0x183a48bc2a10fdd) (w 0x26643424115822a 0x64412647678ece 0x247e21088a0923b 0x1d9437a84d70d15)) (q (w 0x240648289008ecb 0x248e307810b0d15 0x176245ec8cd1179 0x1772466c5fb020e) (w 0x215c2fd4937820e 0x170c09a85b69293 0x13e02781668b6f 0x254e06c80d70251)))) (q (q (q (w 0x23ba4b5c15d0249 0xdfc2d34977872e 0x17fc085867a8b4f 0x1f9e1bf87e6931b) (w 0x84e10983b3117d 0x12644c80490e35 0xc62357c6af0d61 0xdfc082431986fe)) (q (w 0xcfe1bf833e820b 0xcea19ec37f0679 0xdfc18e433b86fe 0xc7e1bf831e863b) (w 0xd0218dc37f0635 0xdfc16a434186fe 0x1f961bf87e485ab 0x1682401c37f1005))) (q (q (w 0xdfc31545a186fe 0x13261bf84c88c57 0x16a22d2c37f0b49 0xdfc2a645a986fe) (w 0x8461bf82108a9b 0x223a44cc37f118d 0xdfc388488f86fe 0x19161bf86448e23)) (q (w 0x1ce22cec37f0b39 0xdfc297473986fe 0x231e1bf89ac8a5f 0x26ea0bec37f02f9) (w 0xdfc479499986fe 0xfd61bf83f491e7 0x2702460c37f1181 0xdfc3bf49ad86fe))))) (q (q (q (q (w 0x26ee1bf8a128eff 0x1c3a4c7c37f131d 0xdfc305470f86fe 0x2861bf80a08c17) (w 0xd021bfc37f0c45 0x18e43fb4623818a 0xcc4435838e8fef 0x32c29449c18402)) (q (w 0x206c20b82708a53 0x154c18e49d38e8e 0x1c54142812293b3 0xf7444389890796) (w 0x203a1eec3830842 0xe0c211880b1142 0x1906320831a8e2b 0x221e2ea84d30bd9))) (q (q (w 0x26264ac87290df5 0x277636f84d30cfd 0x16ea4ffc4d309ed 0xc22500c5d5021a) (w 0x34497895907ba 0xc721eec9890772 0x1d3605481350e9a 0x184416e80610c26)) (q (w 0x674007812304f2 0x2c49786210342 0x1c4a285cf001a 0x27fc0c4879f0c4a) (w 0xc8422588af12ce 0x274c1ee872b0662 0x262424a83b9065a 0x26241dc84950826)))) (q (q (q (w 0x265c49c400f872a 0x3c19483948247 0xe24091400f8ac6 0xf7600785630706) (w 0x13344ee890d13e1 0xf744d4856307ba 0x48a1eec00f13ba 0xd9437d83b30f5e)) (q (w 0xdae23c836b06de 0x224c2f881230ac5 0x1bec1dc89f08247 0xca42b184cd121a) (w 0x104e00781230712 0x1902225c3890999 0xbac0d388d30152 0x178422f81e303fa))) (q (q (w 0xee43ba87710d72 0x104c225890d0ef2 0xf7409183210662 0x48e2b1800f06d6) (w 0x6843a680610b81 0x113413c86550312 0x1ae42f086a708fe 0xf8c1da83b70d9a)) (q (w 0x108c190832d0f4a 0xe0c1f189c10842 0x10943088123089e 0xe0c1c883830726) (w 0x1843a6436b8be2 0xbc44a4441384f2 0x112e35086b30d46 0x24f413c88570c09)))))) (q (q (q (q (q (w 0x13da23fc2f10896 0x184e4f685f189a2 0xf4a320c36d0729 0x50c1428813073e) (w 0x1a8621087f0850b 0x414395c4f90991 0x1dc6278859a8e9b 0x166c43b4779896a)) (q (w 0x89c26484f10a72 0x55c10847a589a6 0x1e9e14a87a68fe3 0x19ea37cc1930df1) (w 0x6dc0464877916a 0x224e08685d4811b 0x1f9a457c7610681 0xbc41a0494985e2))) (q (q (w 0x262608485ba92cf 0x26a63cf84d913d9 0x105c4a387af0729 0x1d1c3cf84d71352) (w 0x115a20bc373098a 0x110c3cc434d869a 0xa842c2849d0c22 0x132c31089750f5e)) (q (w 0x3544a38405070a 0x220c25f874b0c4e 0x26a43a383830f2e 0x189a221c79f09ae) (w 0x125c4ef45858706 0x3541a6844511a6 0x132c0078585142e 0x11a411183730e8e)))) (q (q (q (w 0x26a422189470972 0x105c111823b0c4a 0x3e1b9879f09ae 0x18821a6c10b0c19) (w 0x42c4f54417870a 0x3e00784438f3e 0x183a24bc10b0c11 0x3c3cf84d30216)) (q (w 0x16163d986408973 0xcc4320c10f0bd9 0x113c4ee84b90b0a 0x1d9426c86f307ba) (w 0x3e3cf84d3001e 0x4544ee8765138a 0x1a2c3b28331110e 0x41c4e285f6822b))) (q (q (w 0x1d941988887001e 0x45608a84d313ba 0xf76211800f0999 0xe4a15ac2c50569) (w 0x59a08ac00f022a 0x5fe37f82b902fe 0x12e63b080c50679 0x11a2c2c00f0725)) (q (w 0xcb43b346ff91f6 0x251c26b879e8ecb 0x3c3d6876489af 0x19fc13847b38b0a) (w 0x22fa441c8a309b2 0xca4441888784da 0x45400783dd0ece 0x22fa1eec7b30b0a))))) (q (q (q (q (w 0x15741bc4585801e 0x59c02685648f67 0x159619484d682cf 0x5be0b7816b041d) (w 0x21ea32ec65d1175 0x1ebc26b487b86ca 0xcec3b188749177 0xd5415082f10d9a)) (q (w 0x1ae436786c1105e 0x22ec1db86a70e8e 0xf7408a800f10f6 0x135c2b185650642) (w 0x135c08a800f110e 0x125439f879687bb 0x4541ee8727076a 0x135a1eec4d7065a))) (q (q (w 0xf761ee844f0246 0xca4441826d0b09 0x4541ee87650ece 0xca60878684822b) (w 0x3e00781150725 0x20b208ac1ad03b1 0x216419e43dd86ca 0x135e081831e892b)) (q (w 0x5922b2c06b0c21 0xfd4324416582ce 0xcf20b3c1990cd6 0xbc418f419985e2) (w 0xf0613b83c08b0b 0x192619380a50635 0x16f2393c5530e39 0xd7411045bd8212)))) (q (q (q (w 0x1d9641386768443 0x12c23b3c553063d 0x3c38e47718ee2 0x21d608585fa8f2f) (w 0x1524082831705a9 0xd0415289e490f7 0x9d43b0835906ae 0xe042d2863b04f6)) (q (w 0x1fdc4ba42758542 0x1ff431389f913d6 0x1b5a3fbc383070a 0x1b3c37d827505e2) (w 0xea4314869311f2 0x220e1dc826d04de 0x150429a82f104e9 0x158c163858f0232))) (q (q (w 0x20e4006800b000e 0x132c44181199272 0x13444ac8625094e 0x462163c62713da) (w 0x13444ac8625094e 0x1344441862713da 0x27b4313862512b2 0xec41d5888e8233)) (q (w 0x47409083f28a83 0x150412d82748b1f 0x1e742c782f10702 0x41213ac2a10b4a) (w 0xb4c18f454180d6 0x16a2169c341020a 0xdc407a458f8f76 0x1eee11b821e81eb))))))) (q (q (q (q (q (q (w 0x1dc2441c57d0b51 0x1ee23b8c40709a2 0x22923dcc5130a46 0x13c42c84887870e) (w 0x22ee0f885a0914b 0xbea2c7c2a10b1d 0xc1e1838347012a 0xd021bfc76f06fd)) (q (w 0x23e6178876f8542 0xfdc421848908ad 0x15442af85230162 0x156617885590b12) (w 0x1a0247dc2c505b1 0x11241c849a99022 0x1c724e9c3931383 0x277e13c89dd93b2))) (q (q (w 0x19123bcc2270ef1 0x1fcc18c49e588d6 0xb8414a87a893e3 0x12ec1ca47a985be) (w 0x3c4e6888b0662 0x22761c2889c9117 0x159a4e6c4970d09 0x259a4fcc0d701b2)) (q (w 0x44434249ff8aba 0xca42f34a038b8e 0x281613a86c68653 0x20d2505c00f0b49) (w 0x10c403987a98f52 0x28361c28391070a 0x1a0a441c88307e5 0x24fa509c6070216)))) (q (q (q (w 0x28561c2893f865e 0x286e2ff88210be9 0x20d250aca151069 0xaa246ec38511ba) (w 0xe1441a87f51026 0x158c1bb8624943b 0x1c743b08553131a 0xd540078a1f8b4a)) (q (w 0x4cc14787f29443 0x17cc38785ab07ee 0x42c2fa887d13aa 0x46c097871d0aa6) (w 0xa3e2d3859313c6 0x21f408280b10c95 0x21f62fb865f0192 0x21f4085828f0c19))) (q (q (w 0x5e4390812f02b2 0x132428984f902f6 0xd34344428f801e 0x18941478a12869b) (w 0xcc4190828f931a 0x62450e8a210c22 0xaec19088e511ba 0xe141c888350fea)) (q (w 0x196a43eca0d00b2 0x27c41ec89f51346 0x46c00b815905d6 0x5e418c831d088a) (w 0x154c1d883d502f6 0x1c742d0870f0a26 0x18941a685ab0992 0xe1416c8273131a))))) (q (q (q (q (w 0x18441988321001e 0xe8c37d40179426 0xc845108017085a 0xaa44318a1e802f) (w 0xc840078385002e 0x120416582bb06aa 0x1cf402c887d03c6 0x237450a8a0d0312)) (q (w 0x1fd4198882911ca 0x5e1c28391106a 0xb6c216803111f9 0x5c03fc2df00fe) (w 0x20d41c887f5059a 0x59a00bca15070a 0xaa4264851301c6 0x22f405086110fea))) (q (q (w 0x16428c8331070a 0x20d43fa82cd00fe 0x239400b88b90342 0x6245068a1511ba) (w 0x19ba00bc73d070a 0x106a03fc6c701aa 0x20242644159897a 0x8460d6821082cf)) (q (w 0x1722222c19102ed 0x16ba25ec5af03e2 0x1cd40824809821e 0x1a5a0a5c14b018e) (w 0x1cd612e826107da 0x24ba43ec06b05a9 0x18dc4b048bd8eea 0x9e42c248dd86da)))) (q (q (q (w 0x21de43b86788b0b 0x1dd445f48e58d0e 0x8ee11d890091fb 0x1a8a4b0c9d90f2d) (w 0x1444356498f931e 0x57e0af83fc8a23 0xff6265819d088d 0x96217ec30b05f9)) (q (w 0x2a418e430b8336 0x268e4a08620888f 0x9e26680270f45 0x28416e81fd1179) (w 0x11e623c891285bb 0x772013c02705b9 0x9c05081fd117a 0x251a013c9a30c42))) (q (q (w 0x227c0fec9ed09aa 0x133c27b4027804e 0x1eb401342dd928e 0x51c5088718804f) (w 0x20d43a487688e33 0x18823a4c4231142 0x282013c417004e 0x27142cb476983fa)) (q (w 0x117c1c887870fb2 0x24c4211890d0d4e 0x6e401384cd0a12 0xac01487cc8f47) (w 0x8601180208f9b 0x6e43e985031071 0x1c6c04781248047 0x2441fc87e2811f)))))) (q (q (q (q (q (w 0x49a046c009011a 0x8c04983a70792 0x6e4002808d03c2 0x1f8c1a58308811b) (w 0x117c1dc80068123 0xee40f0895d0372 0x49e0dc895908be 0x15a21a5c8750ced)) (q (w 0xc2406e83c98216 0x6e4013861b0252 0xecc39d43f9811a 0x36407082430612) (w 0x23401380b707f2 0x3660dc84cd024e 0xe8c22f83b91071 0x3643e9812502c2))) (q (q (w 0x3660dc84cd011a 0x133406c842d0c41 0x496013876481b3 0x10b41d18091108d) (w 0x2340dc81250852 0x8601087cd0006 0x5c4218882701cd 0x36405a8021011b)) (q (w 0x8609384cd004e 0x2d426680270119 0x49c0108049011e 0x1e1c3ff86208093) (w 0x860dc80210092 0x19e434387d70cf5 0x221a024c6830d02 0x26242fb408d86d2)))) (q (q (q (w 0x109c483408f8b62 0x3661b5800e8123 0x12a092c3b30839 0xe143a4404b8ed6) (w 0x58611c82dc824f 0x12aa1b4c4d11375 0x584007436b89aa 0xfe626a877e82c3)) (q (w 0x1de220ec4cf13c9 0x3c1bd44ab89a6 0xcd619a847e86f7 0xe0c050836505b9) (w 0x7f223fc3830722 0x134e013806b0a7a 0x9c02fc05f130d 0x1b3419383f88ad3))) (q (q (w 0x27b431281410bc2 0x78c0fd89470a7a 0x66c18581850f32 0x284265805902e2) (w 0x9c2b2856909a6 0x24bc05b81e08283 0x2284006895b000e 0x12cc4ba40b78996)) (q (w 0x5841aa874b0a12 0x9c05b80a10722 0x189c0fd885f0446 0x14f423f81a104b2) (w 0x19c4267867282c3 0x9043fb84f68967 0x28450c885b03f6 0x25d2267c2dd004e))))) (q (q (q (q (w 0x58c0c4874b0a52 0x95412c82230472 0x173a269c95902e2 0x27ac26981fb0226) (w 0x11fc26789870c4e 0x50629e81610282 0x88c11e82dd1181 0x216c08685ce83f7)) (q (w 0x261c29e815703f6 0x2a0b0c14102c2 0x2840fdc7851276 0xb3c20f816305ba) (w 0x14f40b8847f004e 0x3540b044cf92b2 0x189c3a584cf12ea 0x2dc050416188fe))) (q (q (w 0x8dc2d6885b05ba 0x28205bc14102c2 0x16b40fe84f7058e 0x2dc23f8027059e) (w 0x50608485fe8143 0x11fc01382cf0231 0x7ea08cc4cb016e 0x11fc49c41618996)) (q (w 0x4244c341fb824a 0x27fc2b142c793d6 0x3540fd871d0542 0x1d2c31384f712ea) (w 0x4640fe862502c2 0x2dc23f8027059e 0x9e05b87690142 0x28630784d10c11)))) (q (q (q (w 0x3ea013c89f004d 0xfe07480e5007e 0x198a05bc23f01ed 0x1dba074c6a301aa) (w 0x248436540fb81aa 0x7ee11e87c68233 0x1ab2187c30f0901 0x8cc339447f80d6)) (q (w 0x3da119c76d0bea 0x9e418c403f807e 0x11640d3874e81ef 0x12062278397074a) (w 0x1ab2267c8a11365 0x2c432b44d38dc6 0xc6c18c83f7121e 0x1a044ef86768a53))) (q (q (w 0x8e411d4565801e 0x1c0449f88348477 0xe0c4e34569870a 0x1b8e0138a0a8caf) (w 0x26aa380c9b71201 0x108c405474983fe 0x1e64265873a8e9f 0x4244f547698336)) (q (w 0x1db61b982c68ed7 0x110a3b7c27912c9 0x42c33f477986e6 0x17c310477f8c06) (w 0x1e1633f873e80bf 0x1f661b986030e7d 0x283a092c1250dad 0x1fde2d686d792f6)))))))) (q (q (q (q (q (q (q (w 0x222c0fe83fd0ed1 0x1d8403585a50c22 0xa841bc898709ea 0x25d43b580b10e96) (w 0x188446986270b5a 0x18941aa838502c2 0xdcc3bc87f7004e 0xdcc50c43fd8706)) (q (w 0x18e41bf43fd87fa 0x13b443d437f801e 0x18e608589d489eb 0xff43a383831271) (w 0x1f5c42c80fa8ed3 0xa1c2a281ad05e2 0x234c3a5862712ea 0x584005800d000e))) (q (q (w 0x158c4ad89590c42 0xff43a383850996 0x1da422180270c4a 0x41c2f940fb8706) (w 0x1e7c01388d28a8b 0x223a3b5c5cf021e 0x9c0fd47798736 0x211e08785ea8fef)) (q (w 0x43c34348598d12 0x200c0d6885b8bd2 0x260c3c7885f801e 0x3ec0fd87690ed6) (w 0xe520fdc76b039e 0x8f412a84c30932 0x78c42f478f87fa 0x7a42f448759306)))) (q (q (q (w 0x17740f4867a8bd3 0x7a422b885a83d3 0x260c505885f0b0e 0x1dac312838308d2) (w 0x3ec0fd878f0ed2 0x239445a85e890b7 0x1c7442f855303d2 0x216c43a84a10642)) (q (w 0x1da40fd878f001e 0x18941c1876b1306 0x43c32f41e981f6 0x1fda0f4c1e90ba6) (w 0x7a607d81e90f1e 0x3423e809d007d 0x1e3c01fc4c31272 0xff43a38383047a))) (q (q (w 0x212204ec0fb03d2 0xe0c01f41fb80a6 0x3ec0f483fd0e8e 0x19ec08885be807f) (w 0x35447c897488fb 0x18840b08a170ac6 0xe1450587610c4e 0xe0c07d803f013a)) (q (w 0xff442586250ed2 0x285c10d403f83d2 0x1d1c071892f1072 0xfc1fe8383040a) (w 0x1b243db85dc807f 0x27600786b50cf6 0x22ba07dc5470b51 0xa84505879709ea))))) (q (q (q (q (w 0xfc1c941e980d6 0x1ad43b786c287fb 0xe4a250c6c90d8a 0x9c2fb44c39186) (w 0x13d60f881f70be6 0x4de13e8137078d 0xbc445a87631131 0x13d627a85cc8bd3)) (q (w 0xfb2056c0ad0a39 0xf0a15ec2bd0586 0x24a1f6c14d0292 0xe6433540938742) (w 0x19fc415451d8cda 0x1c44234828b0d16 0x23aa35ac407080a 0x1ad428b853f1326))) (q (q (w 0x15cc2c986750cfa 0xfe41eb800f0b4e 0x1024203840b0e22 0x1fec3d881388813) (w 0x13cc441864b0a0a 0x3c0a483bf03a2 0x6600c86190cfa 0xf94007843b11e5)) (q (w 0xe1c00c83c307d2 0x3dc18c831b0cee 0xcec343867b0cf2 0x102417f830308da) (w 0x15442d287610816 0xf5c00785a70ae6 0xfe438881cd08d2 0x1e9c13840198d02)))) (q (q (q (w 0x152416a41398e12 0xfac2b9879083a3 0x3ec16a83490b4e 0x109c48140fb84f2) (w 0xefe49781e085ff 0x19fc2dd89b31125 0x16bc2e089b287cb 0x23c1f2810f0222)) (q (w 0xbc42ac88e087d3 0x236c381827087d7 0x10dc3c582da8813 0xac386812f11d6) (w 0xe6400785a90afa 0x9c34186850d0e 0xd9442a402b80e2 0x1a2c04f88e5011a))) (q (q (w 0x78c234846b03be 0x10b434083f90e0a 0x13c42c884230d0a 0x9c00786870852) (w 0x9c33f83be811b 0x203c3f787248817 0x22d447282db0536 0x1a24205809f0052)) (q (w 0x15f401589b5011a 0xe6438e85a90aa6 0x108c34186810d0a 0x1a1c3af8429085a) (w 0xe14038867f001e 0xae01386790c36 0x8a434483270031 0x41c14d85f707e2)))))) (q (q (q (q (q (w 0x2d401485d505b6 0x1a141d180710cfe 0x197c34181570846 0x10a42d4857d01ce) (w 0x66013800f059e 0x31c33d892d0bed 0x7840d387f106f6 0x10a407386830032)) (q (w 0x9c32f800f059e 0x19ec41d82308033 0x18443f880c506f6 0x3c1f381690746) (w 0xb3c010865f0cfe 0x2360f081a7004e 0xa404687ff0d05 0x8400c82e10506))) (q (q (w 0xe1403885a3059e 0x20a00cc0270cf2 0x1a0c0ab88f30312 0x7c30887190852) (w 0x168c00c812f027e 0x8432f8071001e 0xac01382cf070a 0xd0200cc0270c36)) (q (w 0x1dc476402981aa 0x108c37c86848057 0x16a43a181570b76 0x197c3af8027001e) (w 0xaa046c0270d06 0xb3c046861101ce 0xae42980270c36 0x23a046c0dd011d)))) (q (q (q (w 0xbac1a7802706ce 0x2343e281a708b2 0xe6400785a50b0e 0x186c1cf88170d02) (w 0xac1c280210d0e 0x214c34182cf0032 0x2ac082408d804e 0x17415281b3010e)) (q (w 0x19ec178888f0392 0x1a041cc808d0092 0x13b42ae8587102e 0x1a1c1cf87970b4a) (w 0xb3c30883850042 0x186433a800f039e 0x8142dd861b0022 0x1a0c33c80190056))) (q (q (w 0x61a008c02710a6 0x1dc21880270cfe 0x9c30d8011027e 0xae06e85b08023) (w 0xd9c1a782fd00a9 0xac41982a7011e 0xe1c01080270022 0xe1c4a6402b859e)) (q (w 0xc144df40498852 0x8406e8367071a 0x15a02ac2cf070e 0x154480886f0062) (w 0xe1c0108071004e 0x14001802b059e 0x8421682848057 0x114c35b4055859e))))) (q (q (q (q (w 0xec41d586bf0daa 0x17244eb85ca811b 0xf5c1b540e78b7e 0x4442e485c30b96) (w 0x61e08785e082d3 0xe420d9c1ff138a 0x23c0d981690eda 0x16042c8824d1406)) (q (w 0x63c26484f10a72 0x140088027001e 0x5a60f180550006 0x1dc09f81a50309) (w 0x9c0b486110862 0x170c3eb85c480ef 0x44312847d0222 0x16942c38003000a))) (q (q (w 0xac02a8027001e 0x15616780210ac6 0x1dc02a81a71061 0x1561c287ad0ffe) (w 0x1de16783850041 0x9dc161846d0aad 0x5a63ee87530e0a 0xc8c3a982c30aad)) (q (w 0x176c2eb85e7064a 0x17742eb85e702d2 0x158c4cf8847021e 0x16442c3808d0c4a) (w 0x13c42d285530b02 0x44013800f0f2e 0x15403d8003000a 0xac03b82cf0c22)))) (q (q (q (w 0xe1445988788023 0x46008805500e2 0x166426782c900ad 0x1c40018423070a) (w 0xe02a80110062 0x1c401881a30105 0x4402a8003004e 0xc1c285a28007)) (q (w 0xefa001c05500e2 0xe140bf878304da 0x4fc0c2806f13b6 0x15401580710862) (w 0xcc406140038006 0x7fc05a80550062 0x8a448040118006 0x1560088003004e))) (q (q (w 0x154c4cb832112c5 0x17843fd85630f2e 0xecc1dc86b90d82 0xc015802700aa) (w 0xb1401240118022 0xae2a9831a804b 0x1562f081070c05 0x1f8c18480950045)) (q (w 0x1cbc48040578372 0x1b5c24a406f804e 0x1de0d381b709ba 0xb3404280bf03b9) (w 0x2cc0dd83930fea 0x1dfc480808f002e 0x1ddc07240b5804e 0x2f405f80770132))))))) (q (q (q (q (q (q (w 0xd344c6808505e2 0xcc43da82cd05f2 0xe4c03787f50656 0x248c00b80b30c4a) (w 0x23c480877f0e76 0x2d42b18355004e 0xf2400c406f8722 0xc400b80828033)) (q (w 0x144493403180e2 0x6403680170102 0x23c480806f0062 0x1fd200cc0270efe) (w 0x1461c98391059a 0x22d2037c03f0e75 0x195c19085ff0e4e 0x158c2fd8603106a))) (q (q (w 0xa3c048860480e3 0x1641fc84c3028a 0x18e415d8191017e 0x18440428081069a) (w 0x14419083310fea 0xc441a86570ad2 0x241430185b1002e 0x10d412284170032)) (q (w 0x17cc05880710bf6 0x241426c84170032 0xc0425740518bf6 0x8bc2a184730b42) (w 0x13c42cd8537049a 0x13c42c0843f07b2 0x93421c84b080e3 0x7d4245813c80ef)))) (q (q (q (w 0x79c2f9409183e6 0x8cc11585f7004e 0x129c2f786010bea 0x232c0e3846e8133) (w 0x1354247896907b6 0x8d205ac40f08d6 0x2440e58099040a 0x150c29f8533016a)) (q (w 0x166c2c4840f081a 0x169c2ce841d0b02 0x17e42f7860109e2 0x246235836909aa) (w 0xe6c44782ef0bf9 0x103c46584e70ada 0x18042ce841d0396 0xda426a85f90bde))) (q (q (w 0x1244246814d08d6 0x2294235871109aa 0x17f204cc60d09aa 0x164414880910646) (w 0x183426a809909e2 0xd5c1ac85428123 0x8bc1c883830bfe 0x12b431583d907b6)) (q (w 0xd542fc85ef0c02 0x9cc40c83348133 0x200414d82650702 0xbc4447839707f6) (w 0x105c1c185ff0bfa 0x10d430184cb070a 0x183426a871d0aba 0x17fc1ab88ca816b))))) (q (q (q (q (w 0x1f94246887103e6 0x2d41c783210fea 0x1dc42588607080a 0x17e42f786030132) (w 0x16441aa844f094e 0x24426a84f10b36 0x219204cc60d08d6 0xc7c447861d04f2)) (q (w 0xd6413a82f1116a 0xe0c2ff85fd0162 0x9c2f9881f082e 0x17e430080990bee) (w 0x1c742a9809108d6 0x17f2048c60d09aa 0x13d43f285cd064e 0xcf2048c60d0122))) (q (q (w 0x1c5c4e440998ec6 0x4b205ac1570e42 0x4ac27e89950692 0x2d40c5818d09c2) (w 0xe4205ac1571236 0xfc45f40bd807e 0x15ac2388778817f 0xa8c15084e30fd6)) (q (w 0x3962ae833a8187 0x474090894b0c61 0x4f61b980bc8257 0x4fe1ab82ed0c75) (w 0x270a0a6c8390f75 0x270441a41698706 0x20d400b844882ff 0x75a0c5c3850722)))) (q (q (q (w 0xc9c223418d83e2 0x68e1c287a8831f 0x13320d2c03f1249 0x2ac16941b3807e) (w 0x10c440641b785e6 0x71e013879e8377 0x25820e4c0d50209 0x3b429841cb864e)) (q (w 0x8b42ce41cf81de 0x79e235877083bb 0x18420ffc4250c21 0xe6448b422f9282) (w 0x8ce202879a8463 0x130211ac2ff0ac5 0x156c111857d0466 0x55c15083790a5e))) (q (q (w 0xa0e20284aa8467 0x2d20bec15702f9 0x15f40d681a90356 0x13242d4817d0a26) (w 0x5f601387c6816b 0x6ae1b2803f0dfd 0xbc42ee83270d91 0x3a142c31d063e)) (q (w 0xdcc34d428f8b5a 0x2f41b787f50ba6 0x55c334803f0726 0xa4600785ad12ea) (w 0x15542a784b90f71 0x36431382f1116a 0x173c4a280a9026a 0x9c09188d3105e)))))) (q (q (q (q (q (w 0xa960c48355001e 0xc8412c841b0c26 0xb74198800f0c4a 0x44c05042a78522) (w 0xb2c15285e70b8e 0xcc4312832106e2 0x3c4f9829105ba 0x1e0422082a48143)) (q (w 0x189419080a11146 0x126c1968331061a 0x17c414882dd054e 0x113430940a18522) (w 0x126c050825702b2 0xa4416e800f054e 0x188438a86268143 0x1c342a98791116a))) (q (q (w 0xe640eb851f0a42 0x22540548945026a 0x48c4ac85cf11a6 0xc840b8800f004e) (w 0x78c16e86130662 0x44e148862512ea 0x251420988b90c41 0x25642e78987112a)) (q (w 0xcc4309886711a6 0x1894050832102e2 0x9640c48291004e 0xa4416e800f0226) (w 0x2a427587908143 0x25142e78399026a 0x9c0f1820111a6 0x21ac1ca4113801e)))) (q (q (q (w 0x48c227811302b3 0x113c1cf88950c42 0x5c401382dd0246 0x20d4007829112ea) (w 0xa4430986250142 0x22d44da86628143 0x148438685530f22 0x742bb42a58a3e)) (q (w 0x16c017813704fa 0x6bc43381530b72 0x7640f181e503da 0x3c05482a503ae) (w 0x4d40ab86610cce 0x8041988158803b 0x1994007801d0ba6 0x48c227866902d2))) (q (q (w 0x18940ab866b0966 0x113c1cf88950a3a 0x12cc268866f0246 0xa4405089851412) (w 0x55c0b8800f004e 0x1bf44f7401d92ea 0x1332017c7d10e2e 0x24ba02dc03f0f1a)) (q (w 0x16e02d80a18772 0xb7444a81d31289 0x9c0f188d312b2 0x6240d3801d02e2) (w 0x3c02d8255001e 0x70209bc61300b7 0x7f4007802708f2 0x3c2d6813700b6))))) (q (q (q (q (w 0x95c007405b826e 0xe7a02dc05b026f 0x54e44a849f08b6 0x6fc0e080970821) (w 0x9c30980978472 0x25a0acc05b001e 0x222450c4097804e 0x48c22781c1046e)) (q (w 0x56402d800f004e 0xbc4a241af85ba 0x25d4050812302a6 0x62412788d305ba) (w 0x5c40078027035e 0x25c0ac805b003a 0x23d2017c05b001e 0x1d0c2748717100a))) (q (q (w 0x6b4105852d0a56 0x5fa02dc135001e 0x251204bc3850846 0x48c227839f112a) (w 0x5fa050c00f004e 0x44c3124153870a 0x25c35082590c42 0x3c16e89750246)) (q (w 0x2860b880a0812f 0x9c050813511a5 0x252c3134113801e 0x9cc3de80d90c42) (w 0xe641f983c70536 0x15cc286879d0246 0x25d405081770a1e 0x7404b81890226)))) (q (q (q (w 0x2862338562812f 0x49c04bc09705b9 0x243425b845e8227 0x16f2091c449089a) (w 0x17a42b181230342 0x18942d680a90cc6 0x17641fe83210532 0x44c32786a30bf6)) (q (w 0x3c013873f124e 0xdbc1aa803f005e 0x44e04b837306ca 0x2f408988450d4d) (w 0x6841634113812e 0x3c2628373026e 0x15ec15081968247 0x25d44c3874b00c2))) (q (q (w 0x56649387f880c3 0x6240d0828f00c1 0x44c0918405001e 0x8ca030c137012e) (w 0x1bc2e741238196 0x1ac06389990146 0x3c01388d30e8e 0x189a051c9eb0e96)) (q (w 0xd541b285970246 0x25d43a589eb0146 0x1841118239047a 0x3c04b83e3003a) (w 0x8040fe40618226 0x18400782551432 0x184a04bc4cb137a 0x25e04b80a380c2)))))))))) (q (q (q (q (q (w 0x14b43a1843d02f1 0x1d6c2b181ad0416 0x1d2c4f6895911a6 0x184017801d004e) (w 0x25c05182390446 0x25e03081fd001e 0x16a051c06103f9 0x273c4a287550446)) (q (w 0x1ac2b18621085a 0x1d2c46989590eb6 0x7400780270b5a 0x184c0518097005e) (w 0x18430981b300c2 0x3c0138212803b 0x2fc309402f807e 0x1d640f1877480b7))) (q (q (w 0x4d411181ad0196 0x1b343ec85ad0e96 0x19543a387550d82 0xbc2b1805b04d2) (w 0x9c309803f1026 0x12fa017c01d001e 0xee41db861306ca 0xbe01783831386)) (q (w 0x36400e838502c1 0xbe00e802f0a12 0x16b40b1405b83fa 0x740b8800f12b2) (w 0x7601782dd00b6 0x7f2017c06b0391 0x743088137033a 0x16e3aa80bf001e)))) (q (q (q (w 0x18600e81a50c21 0x93c0fe803f11f9 0x16c00e8611033a 0x69c4854097801e) (w 0x13bc2ba820d0ac6 0x189c06583790abe 0x88c1aa84bb06ca 0x1844ba823d13d6)) (q (w 0x7430884310c42 0x2fa030c00f00b6 0x1860d980610e8e 0x74308898103f9) (w 0x9c469809700c2 0x16c11c874b001e 0x25fa02dc613001e 0x10940078061833a))) (q (q (w 0x3e02d801d0c22 0x236441b401d8e56 0x79c342405b904a 0x6aa04bc68b0d06) (w 0x1dfc32b40a386de 0x88433d40cb9202 0x1dfc037868b0196 0x36600785f71202)) (q (w 0x1ce43f3859b1099 0x19ec1ae800f09e2 0x1a2c11680c70cae 0x17dc480877f00de) (w 0x121a06cc0d90ac6 0x9340f981f50e16 0x44e2a18195001e 0x247206cc0d90cbd))))) (q (w 0x9d44ba4123801e 0xe140b084f70c4e 0x4de007803f0706 0x3c3748a050de5) (w 0x2c3 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(1,1117006519592214663),(3,1867911),(5,1867915),(6,1867923),(7,129),(8,113812004331655),(11,1026934526373470353),(12,122059683717276),(14,287),(16,1094496767792570446),(17,133603213631642),(18,8781650099712950902919),(19,1581239),(20,1558295504352788539),(21,1932092624492707862),(22,8523328107792261324935),(23,10551947481162623344662),(24,1026934524762792071),(31,2072799),(34,8670987648569691291822),(35,71939720343215909902057670),(36,129207314800775),(37,8191345281055680200843),(39,8633859946850014077069),(40,5755893105589263802396),(42,15369207960),(43,1094498968896233655),(45,76171477315281167108948125),(47,13825605647),(48,132507124637871),(55,16980410521),(56,11693407059937574635498351071363698453276128509986),(59,63144820487807105766540395606845128760),(63,1080983769819512859),(68,990895282651816076),(70,203425893269605),(71,12886179984),(72,9150287690829002579996),(73,1094503917570711699),(75,623994323982949520452337795132),(76,1544785255830536218),(78,113648177610725984444514394),(80,124258908258418),(81,76473339794773702747070671),(83,9150666051479267631279),(86,11437373171306787553299),(90,21270183513565901759080624585122897954),(91,76170444067907463783071892),(94,2072796),(95,16980582628),(97,95792390568091402064855578647472985836203183930753030),(101,14698414236),(108,105565599793216),(113,125358956830876),(114,1932094823784398922),(115,7505115550092362133623752429551632),(116,981897980947316763),(122,923324245609709713),(123,12618036865563303231567),(125,316944992623153177490748727310),(130,157231907782670),(137,2329668621640077112017333238393589183991879524110379155490),(138,11437499272096353927190),(140,9298212975317508284491),(145,11806425149670160793647),(146,16980418674),(147,16980517071),(148,124804368777350),(149,1630431714076123171),(150,194621209362531),(155,122603264729167),(156,8670996655769617293516),(157,10847144907794660253702),(158,2072733),(159,38690238395621754725376079),(160,119857237147665),(162,100067236438150),(163,126455515504774),(165,4611951758295139794958),(166,1026926830463197338),(169,132507124752560),(172,1026942774522642576),(173,10994736881380184383498),(175,1062978719843836079),(176,623994323983066610743913406543),(178,8929278096048716628139),(179,576490992228941846),(180,16711975131),(182,13577348635934797389872),(183,1414190210337841178),(190,136352395395224),(195,15369175105),(197,8892402625597536411793),(198,11437526291493953937430),(199,12618117929805699014681),(204,12765664863547799822362),(209,1071982070472499342),(218,282280554095039643588122443794),(219,856757880895007686586643202067),(221,999912930018713745),(225,1089974476467519658),(226,8929260061856649109678),(227,1499200),(229,7084094707692833284118),(231,14020088512500851777563),(232,1932087675817869326),(237,16624574905800796888285198),(238,4612231017210392829981),(244,58032387354609374378450970),(253,8412706175851508670605),(255,16175194158),(259,91276150149420264703877134),(260,93693927983656080322551830),(264,4722884429266077171738),(276,136904500175005),(279,1695790),(280,896306371617738378730550288463),(282,1058472919313989746),(285,139100906021016),(291,7627097171416228316220263823319101),(297,106114683740217),(305,74962182520250467805159576),(314,38690238431659348105814095),(319,12027736546106405347334),(321,1067421837338091579),(322,846825948315481241548315213846),(323,8781690634858308878470),(331,1071983720075436198),(340,1058472371169124557),(344,1058467972115472523),(346,995415378242396298),(347,599233709365912279163365113994),(350,199018786078797),(362,1504245711217672206),(365,113813011087502),(387,14832787611),(388,1094498968896159890),(389,106115221545105),(391,138555110105305),(392,9335169527061636006076),(396,1540279456911474758),(397,1540279456911474710),(398,1540279456911376406),(399,1540278906820018198),(404,131954281480304),(413,1558296054712647754),(415,1558296054712582170),(416,1558295504352788506),(417,113259361722383),(420,4722830383870988599310),(421,113262583840846),(429,1085498366979743889),(438,125359158263965),(443,104584701487576381735501911),(444,12765628834750780792858),(446,12322888959833657655343),(447,599233709218279772077454524442),(448,38688983926947801589170246),(461,194620672491619),(462,194621209395299),(463,16242262243),(465,15705358563),(466,16242229475),(467,16040878255),(480,13208337187768711700553),(482,13208413754460270542886),(488,1071983718196101225),(494,16980336856),(495,1135039612953878729),(498,999904680929787968),(500,14899740816),(501,36574249208860685067837495),(502,1612345298024603689),(506,4722830383871055749134),(507,1540279456911474743),(508,544997684231733304),(513,71939757254709655643439238),(516,8966176092744169758924),(522,9335124487216131956941),(523,1826894),(524,131957302051020),(526,563016481593196636),(545,1573020),(546,11142342363015744405542),(549,104581381537576552160452686),(555,111829918476942290041921591),(561,4827763193613690719991444762411034),(571,7627107077052457967525339046019156),(575,1080977167783157775),(576,111834013960417611940257874),(579,63145794043468081231188187460934246448),(587,131951865233473),(592,7261716727097430491967127309467727),(593,38690090808156164995727385),(594,125907034644600),(606,9150269686871960772624),(612,3539072),(617,8855473096552094556231),(619,12617964804669589118991),(621,14351864145614343323654),(623,14499438098204019736582),(624,14315123789751604543522),(625,14942159955973048975366),(626,15089733908562725388294),(628,3449143),(630,3514655),(631,3547451),(632,3383424),(635,2064508),(636,3547423),(639,3187015),(640,14647165200672710262850),(641,16309330098),(644,16175161566),(645,3350827),(648,8855365002462174257199),(649,3547439),(650,96718677800186443045756969),(652,1892559),(653,3039543),(657,3547447),(659,38884340902553863061991737743418564634),(660,103371644007166285533864018),(666,80273610948675),(668,3547457),(669,3285347),(670,16174817326),(672,1288072927291588630),(673,15052993570294320398402),(674,100066027552793),(675,3481935),(676,3514703),(678,38690090862199362336251929),(680,3449175),(681,3514711),(683,30226244894692669781458960),(686,3514715),(689,1982578),(690,69520835551139058686623766),(691,1080944184179867760),(692,1026934526239252625),(695,3383655),(697,3449191),(700,14056981996249688064074),(702,3481963),(703,131951865561200),(705,3481969),(706,103367400792108542871592982),(707,3416435),(708,3449203),(710,74962256325246109492125894),(711,4722852930459380867114),(713,3449209),(714,999912930287149198),(715,136355885326525),(718,563016481593065532),(719,38689869442725882091987023),(720,576527280542253112),(722,3408000),(723,3440768),(724,3473536),(725,576509136654090295),(726,16980123835),(729,130855776919750),(730,196819561537603),(731,8486322008206566809616),(756,284754017687192385712879280150),(773,22951780374),(776,1425454),(779,837749804301860922),(782,122408203798455938494070850),(784,1687630),(785,1558330689328922698),(786,86),(787,1785946),(789,37783396497502685851615297),(791,129207314825421),(793,15302287506),(795,14899847325),(797,4722848418613416312911),(799,14315123807345938333762),(800,138548666662977),(802,576529479565672540),(803,14020088508102268911676),(804,1540297598853333017),(808,12215058455),(809,8486484158686758821927),(811,15302615193),(814,1116998272919207993),(855,9298276038911934242894),(875,119859250954267),(881,3408055),(887,9298249016208954138736),(891,196819561537571),(892,1360149213027319825),(893,1099011914909565140),(896,136903090765980),(898,13872496542763753201752),(899,1035947773545725979),(902,3481959),(903,576527279736946744),(904,544999334170386520),(905,1071978770998050887),(909,1094478076094898346),(910,3506304),(911,1094498968963309715),(912,11142315338119512449038),(913,1414234198319259698),(916,1802459),(918,1044962122311065775),(919,14899814553),(920,16711925913),(921,203417369329699),(922,199027308986435),(923,1135013221453201564),(924,576493741612089370),(926,139103523430553),(928,2072795),(929,3481903),(930,1914056233065955342),(931,16980418780),(932,136905573720217),(933,1523770),(934,70370489188366),(935,8892366593502654095562),(936,3416445),(939,14899863727),(941,1139547611231699122),(942,1094504467595583658),(943,1949903),(944,3416411),(946,113262583808078),(947,1932092074401251350),(951,886401642377635721902182555727),(953,1035930179346415643),(954,16711983288),(957,8966135548799832473746),(958,7600743172038122463310),(959,15369502876),(962,1139532215182950464),(963,1053945679448522926),(964,9150639008432972570679),(969,1071985919098314891),(970,8892375605650314936494),(972,130857185968303),(974,3416427),(975,1572928),(976,9150404794861318774800),(977,8966203109391379914830),(978,20771641885506027784754795814830170146),(981,1080969473349509184),(983,136904500256972),(985,15827788350986566361114),(986,125359158419656),(990,132505044336838),(991,1914056233065988110),(992,8486326530506415587462),(993,12953518129),(996,9298280542513307254996),(997,1080983767000760399),(998,1094484123408851079),(999,136354341691544),(1001,1094477526070542490),(1002,132506990739505),(1004,139103053611036),(1005,8966135555399117086874),(1006,12618090910408166268998),(1007,1035941176878358592),(1008,71032730812578761746538634),(1009,1094498968359362743),(1010,563016481593032760),(1011,576511335945879578),(1012,1053958323832209555),(1013,2028466290842674116885172300431366),(1014,1099011915513651410),(1015,13356005721448725102666),(1017,2028466291749516060052333485178886),(1018,125358889861273),(1020,10470228112),(1021,1099011914909311159),(1022,106115422945437),(1023,15772401871),(1025,576491542320398358),(1027,14899970137),(1028,83572547919888),(1029,8781686129060396785866),(1032,13208413754460270772294),(1033,15772475614),(1034,8781695141208057823432),(1036,614090803816416130059610947782),(1037,1139547611231781084),(1038,1818713),(1040,1558296054712582203),(1041,1769565),(1042,9298276039463033012434),(1043,113259898847297),(1044,1818837),(1046,14765744344),(1050,1769679),(1052,1867947),(1053,1071983169849909453),(1054,16175128798),(1055,15503941839),(1056,16617114724944771795730637837180223498),(1057,11437499272096421175318),(1058,16175112399),(1063,76171182131347190535807180),(1064,12952510521),(1065,1925327),(1067,1558314196654506013),(1068,136352327991416),(1070,114852565094406983399596124),(1072,623996742166823858302160109778),(1073,1094504467595583690),(1076,8929066404872709161106),(1078,1396214296614469687),(1080,133056679338189),(1081,16617195862012337906097615701350211602),(1083,103371201222221288081719318),(1084,136354341650584),(1086,1504245711217672239),(1087,76171182144862937690120394),(1088,8781695141208057626798),(1089,576519582752784426),(1090,1121523315976560841),(1094,599234314308468964192217809034),(1095,576524531696156754),(1096,15906570445),(1099,114852565058373786924490781),(1101,1116998822675218584),(1102,16711803081),(1107,100067236438159),(1108,8855121769051915231287),(1109,1396217601323360294),(1110,8966176086144348250251),(1112,4722776353871411855374),(1114,12618090910408166268950),(1115,8929066404873044705419),(1116,1802447),(1117,4722911482202137485337),(1119,139104932888798),(1120,576493741612023834),(1122,8633760840166997958711),(1123,563012083009732650),(1124,1360181098931675150),(1126,113260167888974),(1127,15089733922307694616582),(1128,14942272563556993163270),(1129,1490998),(1130,986394433816969373),(1131,1053928081825685531),(1132,133605831155925),(1134,1121521666440626333),(1135,999920078253801619),(1137,13208332681419566997542),(1139,73450914551760238665121996),(1140,999912930018713742),(1143,71939757254709658328088714),(1144,15369437304),(1145,576487143736950822),(1146,11437499272096421175334),(1147,1040453573606457486),(1149,8781650099712950902982),(1151,824256600088977543),(1152,12886179992),(1156,121510666330258),(1160,2028466291749516073564784185065478),(1161,1139544862251368636),(1162,7969898747490334834833),(1164,8191345281055680061597),(1165,109412398870107956040917039),(1167,16175128805),(1169,138551351279740),(1170,15772401839),(1171,125359225405593),(1172,589330189051624733917454647434),(1173,15503966383),(1174,1794205),(1176,16175055023),(1177,129207314800782),(1178,224308023345251),(1179,119856968712221),(1180,16309321946),(1182,9298194954321929101383),(1184,1695919),(1185,9150639029324163661929),(1186,1884262),(1188,4722884447410435317786),(1191,15503941807),(1192,120960977551514),(1193,1022419930287661190),(1194,9298276039463032807607),(1195,139104060399804),(1196,227),(1197,1867943),(1199,119856969154650),(1203,12765664862997775466522),(1205,842269349062525062),(1206,8191345281055143190685),(1207,125356876316826),(1208,125356675096726),(1209,103367622207080622914215958),(1210,1917034),(1211,71939757146614470372573283),(1212,8486430115490425069607),(1214,8486484121854260568154),(1217,10200997911),(1219,1179664),(1221,2028471242602572963435951522136070),(1222,119859653607514),(1223,6937153602761000305435512970862614),(1224,1396163716999208998),(1225,1819518574713471015),(1226,14942159963120948363279),(1229,995414824928854044),(1230,8855301942176283476108),(1231,126454038577217),(1232,106115489980561),(1234,1914089222441812010),(1235,8670969634721743102099),(1236,886434588447054839993682411584),(1238,4722884429816101527578),(1239,136904500297932),(1240,761945),(1241,125359225020569),(1242,1695833),(1244,14899962013),(1250,136904500297885),(1253,16980312221),(1254,131954281513072),(1255,139104932888783),(1256,11585037196439035723823),(1257,132507124875440),(1262,576509136654090262),(1263,4722830402015615115286),(1264,1080983767806246939),(1265,1693423836756484184),(1267,8855491110951476633678),(1268,136351656190009),(1270,1966192),(1271,108203104088588605979025455),(1275,927843781712404495),(1276,8855279414832968810608),(1277,138548935098393),(1278,9298240005716868702286),(1280,105563317993536),(1281,131954281414768),(1283,1135026965348057115),(1285,3408064),(1289,128655746629738),(1292,1278104),(1293,104580127014836859749089308)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573638,get4 s2573638 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573638 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a9a0b1c1111011 0x1bea0bbc385026e 0x5fe1c183b30772 0x47408f811b03b5) (w 0x6564a186e8823f 0x3c178846b111d 0x354113820c832f 0xd642068644834b)) (q (w 0xa8c1a041ab801e 0x33c0db41af81a6 0x6ce4d48684819f 0x8440d6817502cd) (w 0x1d742b14167801e 0x6de22e856282eb 0x158a0dfc4610ac5 0xe842b141c188ca))) (q (q (w 0x74e227839e8393 0x158a0edc00f0499 0x3c24841e588f6 0x7b6007849283cf) (w 0x158a0fac00f091d 0xbdc2b141fd85ea 0x84600784b48403 0x12c2109c00f087d)) (q (w 0x6e42b14221801e 0x6f60de85628373 0x1f22116c44f0749 0x1f8c2b14233889e) (w 0x9363ed85628473 0x200a127c8250ac5 0x206c2b14257801e 0xa3e00785aa84fb)))) (q (q (q (w 0xe02148c8610ac5 0x3c2784299801e 0xa9e00785a0854b 0x169a15dc00f0991) (w 0x3c2d242c7801e 0xb2e007871c8593 0x18ea166c00f0b51 0x3c23b42d3801e)) (q (w 0xbd6007854c85bb 0x158a17bc8630ac5 0x113c43842f98df6 0xbfe007859e85fb) (w 0x22da180c8d90ac5 0x239c2b14305889e 0xcae007888e861b 0x158a19ac75b0ac5))) (q (q (w 0x113c377433d92aa 0xda63fd8562869b 0x128a1b5c71b0ac5 0x113c188436f801e) (w 0xdc63bd85628623 0x22c21bdc00f0e71 0xc242b14381801e 0xe3600788f28613)) (q (w 0xfd21c7c00f13c5 0x3c460439f801e 0x70e22781c28743 0x7121d2c00f1359) (w 0x1fb42b141c5889e 0xefe227888c8757 0x158a1e4c00f0e1d 0x3c1a443d98e3e))))) (q (q (q (q (w 0xf6e00787e68693 0x25221f1c44f0d5d 0x1f4c2b143f1801e 0x596227816487e7) (w 0x158a15bc44f056d 0x3c4ef43f59272 0x9d6007827487f7 0x163a1fec00f1105)) (q (w 0x3c3a6440b801e 0x103e00789dc881b 0x158a010c0210ac5 0x8c2b144118f46) (w 0x104e22788688047 0x158a20dc5030ac5 0x113c1bf44358f9a 0x10de00788ba86ff))) (q (q (w 0x158a049c0930ac5 0x3c07d44098812 0x236227808c81f7 0x158a03bc00f00ed) (w 0x3c0384439915a 0x30e00780c280e3 0x4fa02bc0570ac5 0x3c243413f801e)) (q (w 0x3e00780b48877 0x158a02dc05b0ac5 0x1e842dd40b582fe 0x10f627482c682ff) (w 0x10fe1ae87b30595 0x7d2220c7610591 0x6b412b444788d6 0xb341cc89a48893)))) (q (q (q (w 0x113e35486ab089b 0x15f4205897d07dd 0xa9429b43ef859a 0x114e03481048817) (w 0xb1a22dc65500dd 0x117e45a845d8aa2 0x116c2e883730a89 0x3d43fa40bd817a)) (q (w 0x3ce079839481eb 0x7ee019836d03f5 0x14c3fa80f30181 0x3060d381be80a7) (w 0xb32079c2ab12d9 0x1f64263445b8e1a 0x11960b3840c88c3 0x17fc2fa83eb0c19))) (q (q (w 0x174c2f485dc88cf 0x22fc1908467020e 0x2f44c1803f0726 0x24042d68625004e) (w 0xdcc02a836506aa 0x117c0d6866480ab 0xfac312446784ae 0x129436085ad0e96)) (q (w 0x2f41b2835500de 0x1f640858785004e 0x15601f80550e5e 0x26617880991169) (w 0x2f61cd899308a9 0xcaa060c4690181 0xf02177c2ef0606 0xed440a42938526)))))) (q (q (q (q (q (w 0x11ac17a430384d2 0xf062c482c685eb 0xb2a1f5c32108bd 0x102c0ed446d8ece) (w 0x25e04b86888817 0x8ce13383e10465 0xb22133c35d0331 0x1d1a1f0c6470ea2)) (q (w 0x101c226446f86ca 0xd5416986a6889b 0x57c36787471282 0x1b7a169c3b70766) (w 0x88c113822508c2 0x8961db83b904d2 0x1f52091c1e30245 0x64436983b7076a))) (q (q (w 0xee43a4818684d3 0xe640cb41878f3e 0x57c16986cf09ee 0xee41b482f1076e) (w 0xef40f6415f8766 0x69c0ef845903c6 0x27c3ee87c1028e 0xbfc353800308be)) (q (w 0xee41b482f10db6 0x15442c986250766 0xe4a282c70b12 0xd403188c9077d) (w 0xd61db826d0766 0xba20a3c16b02b5 0x51c37c817900d6 0x1404285854b006a)))) (q (q (q (w 0x1b4c0b682c30a86 0x1a4c1d486cf0a12 0xecc1dc8369040a 0x130411181da806b) (w 0x65c19586df0912 0xc8c19280350732 0x57c30882690006 0xa942c187430a6e)) (q (w 0xda40bb82f1059a 0x1e7c1db83b90766 0x25140c386db0d82 0x78c0e240038c4a) (w 0x14dc0b8826903b6 0x1e7c3348225054a 0x51e21583fe806b 0xe640cb87470dbd))) (q (q (w 0xd430881470d9e 0x53c1aa89670536 0xb241d083f10ec2 0x1e7c1128945076e) (w 0xd6312866901aa 0x2543018355016d 0xbec045885707b6 0x4940e084f705d6)) (q (w 0xdec01a8761034e 0x19a411280d50592 0x9bc1dc83b30006 0x61c36d86c10f3e) (w 0x1b3c150887c8007 0xf341e7842704e6 0xecc035817b025e 0x135c4b34035876a))))) (q (q (q (q (w 0x10415c817505e2 0xb7c4c3829b133a 0x5ec0a7805900ba 0x18940978273071a) (w 0x105c21683cd0796 0x1d0c2a380350d4e 0xb2416685510ec2 0x1844134891f058e)) (q (w 0x9b41d980030e5a 0x1b043cf83b7076a 0xd62a382cc8007 0x1060f1877513d1) (w 0x10421e89910d71 0x10600186550f3e 0x1a9c045c7570c21 0xf3c4a28279026a))) (q (q (w 0x5dc178831f04e6 0x154409783b50766 0x9bc1dc83b305f2 0xb1c31280b10d82) (w 0xe02080030caa 0x1061c183671231 0xa04ac3670729 0xc3bf83670e52)) (q (w 0xecc21388808007 0x22ac12a40b7876a 0xd541f082230f0e 0x3c29186691172) (w 0x10b44a281350576 0x18a41d481710ebe 0x1b4c01386550d26 0x2114253884f0d9e)))) (q (q (q (w 0x22c1d9826d0006 0x1ff4301408b870a 0x78c478841d06ba 0x10b444041478006) (w 0xc01383b50766 0x69c0a3841a82b7 0x9c32a81d903ae 0x3ac4cd41478006)) (q (w 0x51c1ba89830162 0x251409a88b9106a 0x148c007866902b6 0x101c4a082bb0c22) (w 0x18a41d4826f04da 0x1b4c01386550d26 0x1b042538003108a 0x214c367408b8116))) (q (q (w 0x154263408b8116 0x35409283a50446 0x16b423786690d82 0xedc1dc808b0dbe) (w 0x22e00180270caa 0x100414d837d0d71 0xb342a383b70766 0x2dc4a28349029e)) (q (w 0x184404586a700d6 0x2de00180270caa 0x1ac32a80fb0d71 0x1a9c00180270c22) (w 0x2de05b86cf0116 0x6240c98083130d 0x514453801f02f6 0xaec289806b025e))))))) (q (q (q (q (q (q (w 0x1b4c04586a70c22 0xed405b86cd0f2a 0x7e00180270766 0xe4c190828f0d71) (w 0x132c00f83cf04e6 0xecc05b86cd1102 0xc0138655076a 0xecc2178302803f)) (q (w 0xa3a00fc01f0116 0x9e432a83930642 0x1a9c312801f128a 0xe0458003004e) (w 0x1a9c13781370169 0xe00186250116 0xe1c4dc401f82b2 0x2d6001814c8117))) (q (q (w 0x2de2ea81cb0d11 0x9c2092c3451211 0xc39e41458006 0x5360018838828f) (w 0x1eba0acc0031031 0xc3fa415b8006 0x5ae001829082bf 0x2a006c0030019)) (q (w 0xc003400b8006 0x5d60018632800f 0x1e620bbc0030619 0xc4b7417b8006) (w 0x64e0018970830f 0x26ca0e0c0031389 0xc07141c58006 0x72e00187b481c7)))) (q (q (q (w 0xfd20edc00306d9 0xc00b41df8006 0x1be001806e802f 0x256a102c00311b9) (w 0xc4e742258006 0x9b6001856884d3 0x10220d1c0030345 0xc0c5426f8006)) (q (w 0xc600180308317 0x5a2138c0030cad 0xc09c41698006 0x2fe00180be8273) (w 0x28a148c003135d 0xc49340a38006 0x3d600180f48573 0x14a0fdc00303f5))) (q (q (w 0xc11440538006 0x636054818c8007 0x9540c482230875 0x872114c1e304b2) (w 0x876111824910da 0x154c34780b10c15 0x11ac19542c38596 0xff2169c25f04c2)) (q (w 0x98412e861102ae 0xa6434841578cc2 0xe141c1868d0d1e 0xd601a887c8533) (w 0xa612f825d0051 0xba612e825b0069 0x96c23642f98d1a 0x2ec2eb42fb84be))))) (q (q (q (q (w 0xc0e22d88108177 0xa2022c1c90089 0x1162014c2cb0aba 0x89c1bd430d8782) (w 0xa5c0a281e50d3e 0x69c06285350286 0x2841a7804b0cc2 0x19d41d5862f0472)) (q (w 0xf642138383004e 0x12e161864d0392 0x10d40a282ab11dd 0x14d40a18235052e) (w 0x19340e483d9084e 0x1e4c4a841438586 0x12c0fe81430566 0xbda025c1c9084e))) (q (q (w 0x10e415986610506 0xd941b0869f0286 0x9c33a804b06aa 0x225a025c2c30c9a) (w 0xf7c2fc86990af2 0x72c1b283670d3e 0x19d4130825d06aa 0x1a5c161864d004e)) (q (w 0x96c22e83188287 0x50c416832104be 0xe0c495868f0096 0x1bc0fb85d68097) (w 0x1a7c1ee832103da 0x15bc3ce85910fde 0x96c40883d70ae2 0x9c33a826104ba)))) (q (q (q (w 0x19341c189310d32 0x101439a41438586 0x1fbc34f836504fa 0x51634b826104ba) (w 0x1e7416186e30c99 0x50c0a2c69d028a 0xe0c49886990d2e 0xe0c492804b0d2a)) (q (w 0x98412d83028287 0xd434641e58d2a 0x190c1c1825d0ffe 0x104201ac14304b6) (w 0x19341c1815705d2 0x1a5c0a186430586 0x7940a24143806a 0x12c01a81430d32))) (q (q (w 0xa60148660806b 0xb243b086230045 0xb0c326825f04ba 0x1a4401480350d22) (w 0x9841864029806a 0x48a01ac02904be 0xc440c986990446 0xbec29c883d013e)) (q (w 0xb4c34f88130576 0x193401386750906 0xa4321868f0586 0xc643a480ba8097) (w 0xcac17d855308d2 0x96c025869d0596 0xb0c326825f04c2 0xbe2025c0290d1e)))))) (q (q (q (q (q (w 0x12e321804b070a 0x12141ea849d0d39 0x15cc18c85b50642 0xcac163855308d2) (w 0x97c130825b0596 0x1a3c02586950052 0x97412d82991256 0x27c305402984be)) (q (w 0x15cc1e3812f03c2 0xd41638553034e 0x96c01486950596 0xa6161864d04c2) (w 0x37406b89530611 0x19e201ac0070372 0x58c500404b86fe 0x48e1fd899e8177))) (q (q (w 0x50e139828f0c49 0x117a0a2c3831249 0x7b20abc6bb0162 0xdc4c5416387ae) (w 0x1fac1c0833b0682 0xa417883250646 0x484471862c806f 0x9d437341938236)) (q (w 0x796014884083c3 0x14a0f6c2710afd 0x24b40f6405383f6 0x8d6111820a83ef) (w 0x6060c0872304a1 0x179a11cc1350319 0x7ec040425b838a 0xe42040c0170106)))) (q (q (q (w 0x7dc0ef40838346 0x96e087825a83f7 0x76a12ec0270d0a 0x8fa12fc395122a) (w 0xe2407a808913f2 0x1bc029825d04be 0x43c2f3809b0166 0x1401386851406)) (q (w 0x19bc2c384568113 0x1bc44fc854f069a 0xc8419880f507ee 0x26c044865b000a) (w 0x1b1c0fd82f100de 0x65c378400583ee 0x21fc1cb822d0466 0x141ca81db056a))) (q (q (w 0x105c1c286bb02c2 0x7dc36380090996 0x71403786f303f6 0x1b1c1908156800b) (w 0x7ec044865b03ee 0x35c05a8a028137 0xd541f84005800a 0x1fc36381fb016b)) (q (w 0x26c1ca81f7000a 0x260c1f540058d76 0x7ec00280890cb6 0x8b204dc1f70d8e) (w 0xbd443f86f10466 0xe5437981db056a 0x1ab4265803f02c2 0xbc404d88350726))))) (q (q (q (q (w 0x7ec0fb86c70012 0x142f380890cb6 0x26435d40058d76 0x11fc206403f8642) (w 0x10ac0cd817a8113 0x10fc04486e90c22 0xd7401f88350d5a 0x1a142e3806f0de6)) (q (w 0x1b1c24b857f0212 0x7dc00289e10c12 0xfc05886ba807f 0x196c01389cc807f) (w 0x16ca002c005007e 0x140fd409b84e6 0x3d6014861c800b 0x138a000c0290001))) (q (q (w 0xa427241578052 0x7de014863e82f7 0x137a0fdc02909b5 0xa446842338052) (w 0x97601488ce847f 0x1e9212fc0291329 0xa42ab42618052 0x1c6014807084fb)) (q (w 0x3a061c0290185 0xa4089400f8052 0xd601a83f28053 0x95a089c44110ad) (w 0x62a060c2a70182 0xe14414418b8846 0x28e21680a28507 0x110a14bc0271135)))) (q (q (q (w 0x110a14cc02701b6 0xabc1a8802706ce 0x165214cc299070e 0x1d6157838700ea) (w 0x9b6047826d1201 0x1894139865108d9 0xbac1b182db0572 0xabc1c3835306a2)) (q (w 0xd8c00f42a78532 0xace1c383670557 0xa9c03683870722 0xa9c0218932854f) (w 0x154c40383f6856b 0xdc416582eb068e 0xe8c00483870c4a 0xa9c07082b511a6))) (q (q (w 0x9c42e940098532 0x119415ac5f5020e 0x31446986250162 0x36c14c80750c22) (w 0x23dc15380e10012 0xe1c15782a70086 0xe1c4d384028013 0x237c00481290012)) (q (w 0x76c1ca4009870e 0x1b2c22f81de8087 0x29437a8327125a 0x17b44fd86bd0382) (w 0x114401540758572 0x2a421b82570596 0x11440ea402b83e2 0x20a054c1eb03ce)))))))) (q (q (q (q (q (q (q (w 0x742a04083870a 0x82c01d820c803b 0x1a1412d84968077 0x8ac0b7821081b7) (w 0x1ac40f885d881c3 0x5be0e483708253 0xb2a0eac38511d1 0x197a0e8c27903a2)) (q (w 0x70a0f3c67b01aa 0x68414b41c3829a 0xe944288256841b 0xec42704211835a) (w 0x5440aa845503f6 0xfe20aac11d035a 0x112402d422b83e2 0x244304405b874e))) (q (q (w 0x88c0e1425b8c1e 0x172c0ee859d0b72 0x70e01381090b92 0x77623289f70819) (w 0x112201fc03f0acd 0x1842124c3a50492 0x67c308429980e6 0x1de03b81f4833f)) (q (w 0xe7a0bfc11102fd 0x13fc13f41f58f86 0xfc433d41f783ee 0xe0c0ef427f83ce) (w 0xabe45a86c8854f 0x48e3b281230ac9 0x1bac37a82750d61 0x24d414942c38d92)))) (q (q (q (w 0xc6a149c91102f6 0x164c27485510152 0xb4e22f898e8153 0xba609d81570a0d) (w 0x8cc03280d10819 0x7640f7813b0a0a 0xaec29181ad1086 0x154405482ae8277)) (q (w 0x7be2a888770153 0x189208ac0b10229 0xe5209bc417026e 0x11b419080fd016a) (w 0xbc416585530fba 0x1c1128286816b 0x10f44c8400792b2 0xe740bd856c844b))) (q (q (w 0x4de09b82a68467 0xa1e361802f0cd5 0x1b12153c38f0db1 0x4dc41e42af801e) (w 0xbde09b892485eb 0x177217cc1371261 0x263408782fb838a 0x1842181c1370cf6)) (q (w 0x4dc40942f985f2 0xc3609b84628613 0xc6609b88fb008d 0x4dc3b281c50695) (w 0xd160e285d28657 0x36a1a3c3731171 0x1f721a6c13705ea 0x15ac07a815704f6))))) (q (q (q (q (w 0x6ac06781af0736 0x15742358275032e 0xb2c33984f90aa6 0x19c42e9806f0576) (w 0xbc433386150cc6 0x65c177835e86a3 0x5ec2b0856d0736 0x79405a417b83f6)) (q (w 0x6bc03786f506ae 0x13e43588859019e 0xb2c2ae85530576 0xbc450585870e66) (w 0xe40fd43538c4a 0x11b40828561002a 0x116404f835f0362 0xe5c240819705de))) (q (q (w 0x1ccc15d84f9014e 0xb2c2ae8341057e 0xe606a83f105e2 0xa3400a832303ed) (w 0x1504236845f020a 0xd0415f82bb09f2 0xfc417882cb0aba 0x1c8401e817a802b)) (q (w 0x40405780ab02f2 0xe43088191002a 0x23439982bf06a6 0x144c2ae85870682) (w 0xaec1658a0b07e2 0x354178810b05ea 0x1894087834d06a2 0xbec4c640158776)))) (q (q (q (w 0x4dc08780150073 0xd4406a8248802b 0xf631280b1021e 0x199436481eb0891) (w 0x5446980b1007a 0x5631283bb069a 0x56201ec06d0acd 0x14c13980850066)) (q (w 0x65c05980b5072e 0x5c03686730c2e 0x174c040802d00de 0x10b431286710b72) (w 0x2d200bc1370032 0x15741a0829b0e26 0x1894178842d0596 0x43c00a801701aa))) (q (q (w 0x5e09b82f50222 0x204018806d007d 0x6650184970bce 0x39a016c1370689) (w 0x5fc0a388430a36 0x234c0d686250176 0xc8414080428067 0xcc039830d05c2)) (q (w 0xb406a84650c22 0x234c058801900a2 0x189417a82f1002e 0xb3c087810b0222) (w 0xe409b8015085a 0x45a00ac137021e 0x2bc00084fb05ce 0x33c17881af005e)))))) (q (q (q (q (q (w 0x18942ae82bb09f2 0x4ea000c2cb0aa6 0x71c46980b108a6 0x157406786490002) (w 0xaec16584f90aa6 0x79c30c83bb0cee 0x19ec31282f10cbe 0x22e2000c0d901d6)) (q (w 0x189413f801786aa 0xbd434280010033 0x24aa000c0150d12 0x4dc06d4015826e) (w 0xce0e28858805f 0x77a01cc1c50bc9 0x4dc01c40018002 0xfe0c785d48073))) (q (q (w 0x1842021c1370999 0x9bc1c5405185ee 0x7242138365082a 0x21fc092816a80a7) (w 0x1b60e4842706c2 0x9340fe809302dd 0x14a042c1370392 0x24b40654053826e)) (q (w 0x5600a86108127 0x27e08d84450c69 0x1bac378891b0de9 0x60498000814f) (w 0xfdc175830f037d 0xb2c12b8553034e 0x113a055c3210162 0x4dc0dd40b387de)))) (q (q (q (w 0x18140e285e281cf 0x4dc1c840eb826e 0x49609b8508822f 0x88209dc1c50be9) (w 0xda0acc3b1075e 0x9e40678585015e 0x15742a984ed05fe 0x9e405a40378596)) (q (w 0x189437286c90d62 0x18140e2899e82df 0x5ee09b80010216 0x64c0bd80370605) (w 0x162404685730c4a 0xcac000816f058e 0x1b5c087802c82ff 0x6c406a83028363))) (q (q (w 0x189400b83f08363 0x5fe0bf81b10606 0x62e09b818b07d1 0x1941fd83250fe5) (w 0xd040e8810100d2 0xc9443940658c4a 0x19419b80f708da 0x154c067835906ae)) (q (w 0x9e4165855d09da 0x3d416e40698c4a 0xf6c19f82ed053a 0xb2c2ae82a50b22) (w 0x40629d858b0ad6 0x19407a833701ed 0x154c2b581010582 0x3de31282cb0aba))))) (q (q (q (q (w 0xde415082c100c9 0xb8402c810480cb 0x40609b8273062e 0x9cc408807312ed) (w 0x4dc21482d905be 0x1fcc00983c48363 0xc541928313020a 0x12a4125816c8027)) (q (w 0x9f2082c70507f2 0xd641ab8105064a 0x7cc23a807682db 0x4dc019844280ef) (w 0x74419c831e8067 0x35401641bb84f2 0xa4a0e3c443021e 0x1941fd82a3015e))) (q (q (w 0x15cc165855d0326 0x64e31282f3058e 0xa6c0c9874f0655 0xc841ed833f054e) (w 0x164408b839306aa 0x4dc165855d054a 0x174c03786728393 0x19407b839c83a3)) (q (w 0x15cc37b82cb0aba 0x204436e8065858e 0xf5c09e86b3127a 0x15cc2218625005e) (w 0x72406d40f7858e 0x5fc0bd8033038e 0x64a06dc1370002 0x189417182a30026)))) (q (q (q (w 0x15cc1eb86f709da 0x157419f83db058e 0x71441340138596 0xcc0e384430026) (w 0x36c000817f02f6 0x1dc0144193826e 0x4143318325044e 0x64c1ac835700d2)) (q (w 0x16442c085370c4a 0x72407b82a50b36 0xf5c37b817f038e 0x15cc0bd803301b6) (w 0x562014c001058e 0x4161d883af048e 0x160407b80db0052 0x724152859b0b22))) (q (q (w 0x5fc0bd8033038e 0xaa401c40298002 0x18440c8872100ea 0x17b4040805900e6) (w 0xbc0e8813d0b96 0x144c221810f0222 0xcc0e381c90576 0xa4000817f02f6)) (q (w 0xf4040402f826e 0xca450180050062 0xa3c0da40058886 0x38403b8277064a) (w 0x89c28a81a504c2 0x14dc1ed82f3005a 0x13bc152859b0b22 0x15cc1eb86f70576))))))) (q (q (q (q (q (q (w 0x444312816d058e 0xa942c88581021e 0xbc0028105059e 0xcc0e381c90052) (w 0x16040bd817f0886 0x4152859b0b22 0x4dc221810f05f6 0xa61908094800b)) (q (w 0xc6a002c0930009 0x3f41a782eb0052 0x4dc1b38625018a 0x19403480128053) (w 0x15cc34281b307ae 0x79c01b82c70392 0x19f430c86250cf6 0x1f7c33b86810d12))) (q (q (w 0x3644968001000a 0x1400c8013800a 0x141f280d88033 0xc04127402d826e) (w 0xd540d98395072e 0xd0419f82eb0202 0xd1c15881b10536 0x3643128429005a)) (q (w 0xb2c2ae84ed0026 0x72434282c70ae6 0x1a040f386890032 0x4dc00280010cf6) (w 0x101c03e8212805b 0x2ec2dd81470d16 0xbb414f827c805f 0x76c1ed833f0516)))) (q (q (q (w 0x22e4165855d06aa 0xb4341802f00f6 0x640e4868507ae 0x19ec0f382a50b02) (w 0x364344867d0c4a 0xb3c00080050d02 0x364009808b0026 0x231c31e4001800a)) (q (w 0x1608e81210c62 0x4e0a4811b05d1 0x76200cc1370725 0x6b442180cd0026) (w 0xb60a182e08027 0x1cc2017c32f0395 0x10b40164031826e 0xf441e4402d826e))) (q (q (w 0x23143754033825e 0xf63be86b08073 0x19609b81c504c5 0xf4c41a83210285) (w 0x74c08a812f085a 0x234c31282c709d2 0x5c42e4069804e 0x19c4337866d0ce6)) (q (w 0xa942cd874100d2 0x1b1c29386ca80d3 0xbc41aa86d704b6 0x11b445c8147038a) (w 0x154c0588273050a 0x9c46986250596 0x16cc0234077826e 0x1844216806900ee))))) (q (q (q (q (w 0x4e441a4047826e 0x11e023806985fa 0x2c410880d50c4d 0x1de01388d30c4a) (w 0x199403dc81d08bd 0x234c058807700fb 0x11c09b8625004e 0x4dc0e58390808f)) (q (w 0x11c040c89d00ef 0x19cc13385f4812b 0x10342ae81670cca 0xc36b80b10596) (w 0x1844023809504d2 0x11e01388d30c4a 0x24b4394805504b5 0x234c0588211018e))) (q (q (w 0x1f9204ac625004e 0x16042cd84070452 0x1d0419082a50ce6 0x19bc03488350cda) (w 0x1a40e940bb8ce2 0x25604a80ba818f 0x31c04a888500ed 0xc2c0e2895e80ef)) (q (w 0x8440f186d701aa 0x13a402380b11086 0x234c3128077058e 0x2c403e8137004e) (w 0x1dc312802711a6 0x1cc0414047826e 0x714084825a80e7 0x4dc4af85bf028e)))) (q (q (q (w 0x1f609b81c480ef 0x434084813b0ba5 0x1b5a04ac1370b72 0xe6c0aa40bb8006) (w 0xb1c2c481790e42 0x942063c2bb0a26 0x3660c48173046a 0x31c1cd81cd08a9)) (q (w 0x9742b680d90e42 0x47c08a81330262 0x162428984ef03c6 0x95c07f80cd09d2) (w 0x6b40ee82c70576 0x9c46980b10776 0x174a063c0470c4a 0x6413883210056))) (q (q (w 0x31c01388d30c4a 0x19944b983508057 0xeec16585530056 0x189401388d30162) (w 0x31c33880470cde 0x7040b486d68057 0x234c058802b03ba 0x4dc0238625004e)) (q (w 0x6c40e840e8057 0x13a406881150026 0x189405882c70422 0xeec09b802711a6) (w 0x2f2009c74b0056 0x9740a881570ada 0x274401d820b019a 0xb1c2c481ad074a)))))) (q (q (q (q (q (w 0x4cc08d82bb09de 0x119407f82068037 0x13bc28980d90036 0x2c412b81e30576) (w 0xb1c2748115035a 0x6e01388d30c4a 0x6c308819d0301 0x13bc0f18115025e)) (q (w 0xb1c15d825709d2 0x234c0d686250162 0x35404c402b804e 0x52c0e285fe8077) (w 0x16401d86cb12be 0xc840d083550346 0x20d409381530722 0x234c0d686250162))) (q (q (w 0xaa01dc137004e 0x4e00984210776 0x174c083892d0be9 0x2c403d402b84e2) (w 0xac332802711a6 0x4e09b86250026 0x11e04a81a102a5 0x281c08f86bf055d)) (q (w 0x2c407f80d500fe 0x3c359407b8c4a 0x2242a080050d4a 0xb2c27680b100f6) (w 0x4bc0c0407f8c4a 0x13a412b81d903c6 0x2f615d84ef058e 0x53c0eb8253041d)))) (q (q (q (w 0x1640c28183025e 0xb1c27480b1081a 0x234c31282bb09de 0x22a405340c7804e) (w 0x1d401c83971236 0x57c0ad80ab0b1a 0x20d419081430b66 0xb243ce86110e82)) (q (w 0x9c21688d30c4a 0x26d401640a7826e 0x2c403d840d00b2 0xb6308862511a6) (w 0x29c01680a30721 0xb609b80270026 0x142a0800f11ad 0x7b446682a700ea))) (q (q (w 0xd8c1b283670642 0x1ca40b4801904e2 0xa942c886110162 0x234c31282cb09da) (w 0x1609b802d004e 0x1ec03f85410d55 0x189416584ed0162 0x1b5c2a088cc801f)) (q (w 0x3c037813d00eb 0xb2c276802d000a 0x189446980b10c22 0x1640d14005804e) (w 0x1f436b840d1172 0x9c31288d30162 0xfda016c42f129e 0x64190828f0202))))) (q (q (q (q (w 0x154c016895f01aa 0x189446982cb09da 0x10bc039894f004e 0x10bc003402d800a) (w 0xe42002c005005a 0xc40b5820100da 0x77c013808500a6 0x1f3c0bb4007826e)) (q (w 0x11400381690032 0x4c002892503be 0x1d2c09b883d026e 0x6c09a8114800b) (w 0x1e013862511a6 0x842009c2c709d2 0x78c0fa401b8162 0x194c0ec88f50206))) (q (q (w 0x184401380d50e0e 0x6b400282c709d2 0x1160908232805b 0xd22009c0130c21) (w 0x7e2029c1350412 0x14941e183ed07ae 0x2b40d4825f008a 0x187c4bc81d903ae)) (q (w 0x9c12280890d52 0x1504163857309d2 0x18c03382cb09da 0x14a022c0b1081a) (w 0x14e31280b101fe 0x4bc1d0825303ad 0x13a40c18185029e 0x67405e4063858e)))) (q (q (q (w 0x9c46986250162 0x9c46981ad0026 0x4a401e816280cf 0xf635686a90d62) (w 0x189433289b508bd 0xb4039807680db 0x1b421480d50176 0x9c46986250162)) (q (w 0x2c4034806d0422 0xb601388d30c4a 0xfec036c3210031 0x1894058866b0cc6) (w 0x1de002802711a6 0x1dc00381450c21 0x1de01682bb0a46 0x19ac33285850cc5))) (q (q (w 0x3543e580e880f7 0x78c308801b0616 0x1dc03d8843000e 0xb2c15d85530a46) (w 0x18940588005005a 0x11a00dc02711a6 0xb620f80690076 0x6c01589310025)) (q (w 0x117403d4013826e 0x107c016801300ce 0x189405880050036 0x4e2009c02711a6) (w 0x6e21488351076 0x4d42e9818d0ce1 0x184415482b90522 0x25415d80730a46))))))))) (q (q (q (q (q (q (q (w 0x9c46986250cd6 0xae09b8429000a 0x257c2df81c50281 0x14c361402d826e) (w 0xc7418d88210202 0x202c19083550536 0x189405888351172 0x184409b802711a6)) (q (w 0x154c2ae852305ee 0x10a416582bb09da 0x6e002802b0036 0xfec2a080290ee5) (w 0x640b4803d0642 0x234c31280b104e2 0x1644165855309da 0x1440028027054a))) (q (q (w 0x4dc1ad402b8036 0xec49687f88077 0xae015841f04e2 0xf419083fb050d) (w 0x13b405881c50726 0x4dc15285910596 0x103402289f6808f 0xf9c03a86d70172)) (q (w 0x4c46986250162 0x6c16584ed0056 0x11a009c005004e 0x4c022c1370382) (w 0x6c01588d30c4a 0x4e0288005004e 0x11e009841f00c1 0x3a40dd80530cc9)))) (q (q (q (w 0x10342a985230e0e 0x18441a182cb0576 0x4c20f803b008e 0x2c4002801b0056) (w 0x4e01388d30c4a 0x9c40b4819b052d 0x1cdc24c824e8037 0x1c3a081b70602)) (q (w 0xfdc175808b056a 0x189446988350642 0xb2c2a984310c22 0x4c1d182bb0a46) (w 0xae0218005004e 0x10c015801b0865 0x45a00dc0050026 0x4dc496801b0556))) (q (q (w 0x1fe40b4820c8037 0x6e00d8271125a 0x19bc2e9822b0ce1 0x1c127402b8cd6) (w 0xd1c14180e70c22 0x16dc25e81d6800f 0x1640ea861100ba 0x1c01680d5081a)) (q (w 0x9cc1fb82eb0056 0xaec14785530a46 0x260c19086250596 0x234c00181c50726) (w 0x1400d80270746 0x24da003c1370026 0xb1419f8a1b02be 0xa3c13982db0536))))) (q (q (q (q (w 0x20d445c832106aa 0x6c36b840d00b2 0x157431288d30162 0x1e00380270596) (w 0x78c11e805b018d 0x26840cd82eb0e0e 0x14a41fd802b0616 0x11401e83210c22)) (q (w 0x6c0e281c10726 0x16441658553000e 0x18940588005054a 0xae09b802711a6) (w 0x261c4f682e70c41 0x2682015c0070056 0x3c4fb402d8482 0x2c4206802d0c22))) (q (q (w 0x9c46986d70c4a 0x80c185400f8026 0x2fc03780750c22 0xb2c2768007001e) (w 0x6c01586250162 0x103402f802711a6 0x1b5c31288d30162 0x6c01380070056)) (q (w 0x7040e2820c800f 0x108c032400f826e 0x3a2015c1370382 0x189407f87070376) (w 0x674031874a805b 0xf61a18611084a 0x257c016840d00b2 0x3c01582cb0aa6)))) (q (q (q (w 0x1446981c51306 0x1c00d80270026 0xb5c405400f826e 0x20d41c883190346) (w 0x77a015c1370846 0x96419081e308ce 0xf409b81a10726 0x234c058840d00b2)) (q (w 0x4c002802b0c4a 0x3c36b8007004e 0x148c11c40058036 0x4dc31b40078aaa) (w 0x4e09b8928801f 0x21e200dc1370381 0x4dc4b6402b826e 0xf609b8164805b))) (q (q (w 0x82022c137056d 0x4dc1024021826e 0x9609b8024808f 0x274a029c13707d1) (w 0x4dc00f405b826e 0x17609b80f2803f 0x179a02fc3d706dd 0x22e2030c23907ae)) (q (w 0xd5408b402f805e 0x196215861080c7 0x1842033c17100f1 0x10c4308406982ba) (w 0x1d61d3861080e7 0x184203bc1710fd1 0x1f843084079860a 0x1fe47f861080f7)))))) (q (q (q (q (q (w 0x13a042c9a10c21 0x5c401e404f82e2 0x2260ea8610807b 0x1842045c1710f0d) (w 0x25ac30840958616 0x29e13686108147 0xbc01c87e50dd5 0x1bb441a80810642)) (q (w 0xce13980328073 0x110a000c0050001 0x1f7c01f40ab9396 0x56c0078900807f) (w 0x22007c0ab0662 0x26156804910fe 0x84a024c0e50595 0xc05340ad8322))) (q (q (w 0x2e600d8a12814f 0x27a05dc01b1245 0xcc0c740bd823a 0x2fe09e84428067) (w 0x16a063c07d0bb9 0x63202dc1ff033e 0xaec29181f10066 0xa22019c2cb0aa6)) (q (w 0x4e03980890026 0x22609e81471201 0x18aa001c0030e01 0x1dbc1f186b313ce) (w 0x336166870d07ae 0x1400d80311201 0x154c16940018002 0x1e2422340058596)))) (q (q (q (w 0x196437586ed032a 0x2018c2a50b22 0x37c00040d191aa 0x36606e800081ab) (w 0x206dc2190001 0x8dc00040dd842a 0x35e06b800081bf 0x2070c21b0001)) (q (w 0x6e400040e5843e 0x1a6034800081cf 0x2074c1bd0001 0x1dc00040f3842e) (w 0x1e603c800080ef 0x203dc07b0001 0xdac00040f7830e 0x40619e800081ff))) (q (q (w 0x2016c02d0001 0x22c00040e381c6 0x8601080008117 0x2011c0230001) (w 0x8ec00041038826 0x15e02b8000820b 0x2008c0110001 0x28c00041098b5a)) (q (w 0x10602080008147 0x202ec05d0001 0xd4000410d843a 0x1943c9807a8003) (w 0x1a8c25086c6806b 0xd611682f1006a 0x1b12032c9fd089d 0x1b1c36186cb089a))))) (q (q (q (q (w 0x226084808880f7 0x3603c800d0089 0x3403cc06d0009 0x8bc46986250162) (w 0x16c029400d80a2 0x16e037810480a7 0x25604a82710405 0x96c04a80630385)) (q (w 0x34084853d01b2 0x234c31280b100f2 0x3640654063845e 0x33416886a8812b) (w 0xc8426980ab0062 0x5bc294846d081a 0x2541bf80350162 0x34062806300a6))) (q (q (w 0xb2c16685530e1a 0x14411788d30c4a 0xc60a680f6801b 0x6403e83210245) (w 0x234c31280b10c4a 0x3740df40358886 0x1ca404283070b2e 0x45c1b1801e80a7)) (q (w 0xc406c800d00a6 0x37c0ba80e0801b 0x340a680e301ae 0x3611780350062) (w 0xd619085290c49 0x1942c281e10dc1 0x1cc04d405380f6 0x56c3288005081e)))) (q (q (q (w 0x640b483210662 0x2402002c625001a 0x3a40ba400d8036 0x6401a82eb0142) (w 0x8bc03a82cb0aa6 0x1a22002c0050086 0x8c427b4035807e 0x25144ba89ed0c42)) (q (w 0x1fc199403f8c4e 0x18e01380928087 0xdc0614073800a 0xd040b782e50232) (w 0x14c17880fd015e 0xb2c2ae85530c4a 0x194166857d0256 0xb1c2c4808d00f6))) (q (q (w 0x19403d8625019e 0xb2c2ae855309da 0xcc402385cc806f 0x64087810b065a) (w 0x9ac0218890808f 0x255c051841904ca 0x36c028800501aa 0x1c42021c03101e6)) (q (w 0x224437586e10642 0x14e20284190166 0x8bc02980550989 0x244c23489ed029e) (w 0x10c01880f300a2 0xe8c002804300ae 0x35c047404380a2 0x4400980a30532))))))) (q (q (q (q (q (q (w 0xc40288005004e 0x53c039803700d2 0x404021805113da 0x1441d180050086) (w 0x374188401185f2 0x4c02d80e08027 0x4e02880110062 0x9c00980010885)) (q (w 0xfa008c0050022 0x44039822f00a2 0x4408082cd0afa 0xbe402883a3000a) (w 0x4e023804a8023 0x1401380a702d2 0x4401880c500a2 0xcd40008242806f))) (q (q (w 0xe8c013803701fe 0x534002801100a2 0x8bc0398012806f 0x144013803701ce) (w 0x140088031018a 0x9d433b4005802a 0x4634586830cf6 0x3aa004c4290011)) (q (w 0x4e340810b021e 0x186200ac7bf0599 0x39201bc11d013e 0x3c404880f9009e) (w 0x25c42e822306aa 0x1a2434186850f56 0x2b4368403f818a 0x32a021c3ad075e)))) (q (q (q (w 0x6c4c640478036 0x13e13885ec8097 0x792028c2710bd5 0x34c236805385c6) (w 0x150419182f1019e 0x1a2434281ef0cf6 0x13b405886770c32 0x234165855d0aa6)) (q (w 0x14a02ac2c70b12 0x33c23681af0646 0x1acc31e82f108be 0x13b436586f30dea) (w 0x14e165855d0aa6 0x6440f5810d0815 0x189400286c70d92 0xcea02bc2bb0a46))) (q (q (w 0xa3413d80c31046 0x15c17880cf08da 0x154c2768541018a 0x144c05e82cb0aba) (w 0xa942c080430576 0xb1c0548321000a 0x1a2a02bc6250162 0x19dc3a08541007e)) (q (w 0xb2c27688d30162 0x1431282a50b36 0xf601e80d0807f 0x73c2a082711199) (w 0x96c083804f00a2 0x5a401f8109007a 0xb2c27688d30162 0x189418482a50b36))))) (q (q (q (q (w 0x3c008403d800a 0x324307403f8c4a 0x9d42ff404f8d96 0x191c36240518c0e) (w 0x14406480ed01de 0x112c0b08541009e 0x166c165855d09da 0x6c027c625054a)) (q (w 0x2c401f810900a3 0x14312830911a6 0x69c045403f807a 0x37c12a81e304ae) (w 0xfc02a8109009e 0x189446980b1007a 0x11a01ec309000a 0x40a01fc03d048a))) (q (q (w 0x1dc0168045009a 0x96c06c804106ce 0xc240028741007e 0x142016c03d0216) (w 0x1431280b1001e 0x6ac038403f848a 0x144435686a313fa 0x11ac4c8813100ae)) (q (w 0x2ac161805303d6 0xb401f80a90642 0xf412280bd0086 0xb1c28985230b02) (w 0x1418482bb054a 0xeec31288d30162 0x74466402d85ea 0x234c05880d904e2)))) (q (q (q (w 0x1e406280050c4a 0x234c058802d0062 0xf6031802d8c4a 0x17dc03788570d15) (w 0xc24008403f9202 0x460138625001e 0x55c07a80af08bd 0x65c1cd81ab0ad6)) (q (w 0x4f4345827508d6 0x6bc01f80110d12 0x1a1433d82f1019e 0x154c27683bb0cee) (w 0x144c01b82cb0aba 0x23401680270576 0x189400282c70b12 0x6c1a54011807a))) (q (q (w 0xc2405d80b904ea 0x1894013804b001e 0x96a007c02d007a 0xde085890100de) (w 0x189404e82750bc9 0x190201fc46b00fa 0xc24161803f00fa 0x43c31282a50b22)) (q (w 0x9c0078037027a 0xfe016803d0022 0xdc01f807d0ec9 0xb40088027001e) (w 0x2d4181400f85ea 0x4c1958279007a 0x18940168027001e 0x27ba008c83f001f)))))) (q (q (q (q (q (w 0x41c2f185eb00c2 0x20d401c825b005e 0xb1c29185730102 0xc400480d90576) (w 0x4244698011045a 0x18940028093004e 0xbc40894009801e 0x18944c6892304b6)) (q (w 0x3c00180890012 0x19ec08780c68023 0xc8400b83768027 0xb2c2ae85530032) (w 0x3c00880130c4a 0x26c40cc40118012 0x2c4062862708be 0x4401388d30062))) (q (q (w 0x189400482cb0aba 0xbc414d80488013 0xd9c14a83030f7a 0x45c480802b06aa) (w 0x18940c588350006 0x19a001c00f0012 0x1400f80250016 0x314018400b822e)) (q (w 0x2c03e895f0132 0x2c419083550566 0x20c41a803b022e 0x108c001802711a6) (w 0xe312800f0012 0xe52004c1910029 0x110c1b3805d04de 0xd2005c00303be)))) (q (q (q (w 0x1e2ea8681000e 0x14842a9806d0639 0x267c09a827903ae 0x6c32e8859000e) (w 0x110c46987650ca2 0x1e002800b0c4a 0x17543ef80a5016d 0x110c00d86250612)) (q (w 0x43c00485e68017 0x53c002802100d6 0x110c00580030002 0x1922000c007024a) (w 0xb2c060855305d6 0x1e00185d5064e 0x15ac0f2812d0579 0xa8411f80d305aa))) (q (q (w 0x26442ee8133027e 0x148c3ce80870052 0x103412b85490aa6 0xb2c15d8a0b01f6) (w 0x43c2ef85ed0bca 0x2fc42c811f000e 0x194400d806b0cba 0x189422188d30eca)) (q (w 0x1e00280010006 0x72004c0030045 0x142ea8679014a 0x2406280030042) (w 0x7a42ee400b800e 0x189408780950bca 0x3140018021000a 0x2c00080070012))))) (q (q (q (w 0x1a2409a805e8003 0x175432586850d02 0x2628c8000800f 0x84469842d0065) (w 0xc9c0018001059e 0x189400688590baa 0x62402c87448017 0x108c0a980830a3e)) (q (w 0x1a0400381350472 0x189400285d50016 0x4167802111a6 0x1e00688590006) (w 0x244cf81350449 0x19744698625000a 0x41678021001a 0x77a000c0070006))) (w 0x5f2001c00302d2 0xc0008a1901be 0x38a001c2710003 0x1800100fa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h40 h55 h59 h61 h79 h84 h86 h90 h95 h97 h107 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2573638 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1439,(R Z2751 u125 125),Z3953⟩,⟨(R (R Z403 u80 80) u104 104),Z1778,(R Z3017 u90 90),Z4073⟩,⟨(R u16 (R u15 Z729 15) 16),(R u34 Z2128 34),Z3495,(R u16 (R u15 Z729 15) 16)⟩,⟨(R Z1177 u95 95),(R u63 (R u15 Z2402 15) 63),Z3826,(R Z1177 u95 95)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1499 u95 95) u125 125),(R u127 Z2837 127),Z3994⟩,⟨Z516,Z1866,(R (R Z3120 u123 123) u128 128),(R Z4103 u107 107)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2223,Z3578,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1228,Z2525,Z3880,Z1228⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1551 u86 86) u90 90),Z2889,Z4019⟩,⟨(R Z613 u80 80),(R u40 (R u34 Z1916 34) 40),(R (R Z3225 u125 125) u128 128),Z4126⟩,⟨Z961,(R Z2302 u61 61),Z3639,Z961⟩,⟨(R Z1283 u90 90),(R (R Z2615 u55 55) u59 59),Z3911,(R Z1283 u90 90)⟩⟩,⟨⟨Z310,(R u34 (R u1 Z1669 1) 34),(R (R Z2961 u123 123) u125 125),Z4051⟩,⟨Z664,(R Z2009 u104 104),Z3323,Z4153⟩,⟨Z1069,(R u112 Z2356 112),Z3742,Z1069⟩,⟨(R (R Z1393 u95 95) u123 123),Z2681,Z3933,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1464,Z2756,Z3957⟩,⟨(R u65 Z437 65),(R (R Z1796 u97 97) u107 107),Z3087,Z4077⟩,⟨(R u16 (R u15 Z779 15) 16),(R u98 Z2151 98),Z3506,(R u16 (R u15 Z779 15) 16)⟩,⟨Z1182,(R u112 Z2462 112),Z3837,Z1182⟩⟩,⟨⟨(R u65 Z129 65),Z1507,(R u127 Z2846 127),Z4002⟩,⟨Z522,Z1881,Z3194,Z4108⟩,⟨(R u82 (R u65 Z866 65) 82),(R u112 Z2261 112),Z3591,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1236,Z2541,Z3884,Z1236⟩⟩,⟨⟨(R u65 Z237 65),(R u16 Z1618 16),(R (R Z2909 u104 104) u128 128),Z4034⟩,⟨(R u15 Z622 15),(R u98 Z1938 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4131⟩,⟨(R u18 Z972 18),Z2313,Z3686,(R u18 Z972 18)⟩,⟨(R u18 Z1297 18),Z2633,Z3916,(R u18 Z1297 18)⟩⟩,⟨⟨(R u15 Z318 15),(R u98 Z1737 98),Z2965,Z4058⟩,⟨(R Z670 u79 79),(R (R u40 Z2033 40) u48 48),Z3333,Z4158⟩,⟨(R Z1074 u86 86),Z2363,Z3771,(R Z1074 u86 86)⟩,⟨Z1400,Z2707,Z3937,Z1400⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1473 u31 31) u61 61),Z2781,Z3982⟩,⟨(R u65 Z447 65),(R u40 (R u34 Z1810 34) 40),(R Z3094 u59 59),Z4083⟩,⟨(R u16 (R u15 Z785 15) 16),(R u98 Z2160 98),Z3540,(R u16 (R u15 Z785 15) 16)⟩,⟨Z1191,(R (R u112 (R (R Z2485 u80 80) u104 104) 112) u128 128),Z3858,Z1191⟩⟩,⟨⟨Z172,Z1515,(R u127 Z2852 127),Z4007⟩,⟨(R u15 Z531 15),Z1894,(R Z3199 u61 61),Z4112⟩,⟨Z922,(R u112 Z2268 112),Z3596,Z922⟩,⟨Z1254,(R u34 (R u18 Z2561 18) 34),Z3896,Z1254⟩⟩,⟨⟨Z277,(R (R Z1653 u80 80) u95 95),Z2922,(R Z4039 u107 107)⟩,⟨(R u15 Z632 15),(R u40 Z1965 40),(R u63 Z3266 63),Z4145⟩,⟨Z1025,(R Z2326 u125 125),Z3719,Z1025⟩,⟨Z1349,(R Z2645 u123 123),Z3923,Z1349⟩⟩,⟨⟨Z333,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2971,Z4063⟩,⟨Z681,Z2076,Z3341,Z4163⟩,⟨Z1129,(R u112 Z2370 112),Z3786,Z1129⟩,⟨Z1404,(R (R Z2724 u55 55) u61 61),Z3942,Z1404⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1490,(R Z2802 u86 86),Z3987⟩,⟨Z455,(R u98 Z1839 98),Z3113,Z4095⟩,⟨Z830,(R Z2191 u59 59),Z3572,Z830⟩,⟨Z1202,Z2499,Z3868,Z1202⟩⟩,⟨⟨(R u1 Z207 1),Z1530,Z2872,Z4012⟩,⟨Z565,(R Z1903 u97 97),Z3221,(R Z4117 u107 107)⟩,⟨Z938,Z2294,Z3619,Z938⟩,⟨Z1274,(R u98 (R u82 Z2587 82) 98),Z3902,Z1274⟩⟩,⟨⟨Z300,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R Z2938 u59 59) u61 61),Z4045⟩,⟨Z652,(R Z2005 u104 104),(R u63 Z3273 63),Z4149⟩,⟨Z1039,Z2337,Z3737,Z1039⟩,⟨(R (R Z1367 u31 31) u59 59),Z2664,Z3928,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R Z347 u79 79),Z1763,Z2992,(R Z4068 u107 107)⟩,⟨(R Z721 u80 80),(R (R Z2111 u97 97) u107 107),Z3467,(R Z721 u80 80)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u63 Z2396 63),Z3801,(R (R Z1153 u31 31) u55 55)⟩,⟨Z1420,Z2739,Z3947,Z1420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1444 u84 84) u90 90),(R Z2752 u125 125),Z3954⟩,⟨(R (R Z404 u80 80) u104 104),Z1779,Z3071,Z4074⟩,⟨(R u15 Z735 15),(R u34 Z2134 34),Z3496,(R u15 Z735 15)⟩,⟨(R Z1179 u95 95),(R u127 (R u112 Z2411 112) 127),Z3829,(R Z1179 u95 95)⟩⟩,⟨⟨(R u65 Z126 65),Z1500,(R u127 Z2840 127),(R Z3995 u107 107)⟩,⟨(R u15 Z518 15),Z1867,(R (R Z3122 u123 123) u128 128),Z4104⟩,⟨(R u82 (R u65 Z859 65) 82),Z2226,Z3579,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1230 u84 84) u86 86),(R Z2537 u97 97),Z3881,(R (R Z1230 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1552 u86 86) u90 90),Z2898,Z4020⟩,⟨(R Z616 u80 80),(R u40 (R u34 Z1917 34) 40),(R (R Z3226 u125 125) u128 128),Z4127⟩,⟨Z963,Z2303,Z3641,Z963⟩,⟨(R Z1285 u90 90),(R (R Z2616 u55 55) u59 59),Z3912,(R Z1285 u90 90)⟩⟩,⟨⟨(R u15 Z314 15),(R u34 (R Z1729 u2 2) 34),(R Z2962 u123 123),Z4053⟩,⟨(R Z666 u79 79),(R u40 Z2014 40),Z3325,Z4154⟩,⟨(R Z1070 u86 86),(R u112 Z2357 112),Z3756,(R Z1070 u86 86)⟩,⟨Z1394,Z2690,Z3934,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1469 u31 31) u61 61),Z2757,Z3958⟩,⟨(R u65 Z441 65),Z1799,Z3091,Z4078⟩,⟨(R u16 (R u15 Z780 15) 16),(R u98 Z2152 98),Z3525,(R u16 (R u15 Z780 15) 16)⟩,⟨Z1186,(R (R u112 (R Z2482 u104 104) 112) u128 128),Z3847,Z1186⟩⟩,⟨⟨(R u65 Z130 65),Z1509,(R u127 Z2847 127),Z4003⟩,⟨(R u15 Z525 15),Z1886,Z3195,Z4109⟩,⟨(R u18 (R Z900 u2 2) 18),(R u112 Z2262 112),Z3593,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1247,(R u34 (R u18 Z2551 18) 34),Z3885,Z1247⟩⟩,⟨⟨(R u65 Z238 65),(R u16 Z1623 16),(R (R Z2910 u104 104) u128 128),Z4035⟩,⟨Z628,(R u98 Z1948 98),(R u127 Z3260 127),Z4132⟩,⟨(R u18 Z981 18),Z2320,Z3691,(R u18 Z981 18)⟩,⟨(R u18 Z1299 18),(R Z2641 u123 123),Z3917,(R u18 Z1299 18)⟩⟩,⟨⟨(R u15 Z320 15),(R u98 Z1739 98),Z2966,Z4059⟩,⟨Z671,Z2064,Z3335,Z4160⟩,⟨(R u18 Z1083 18),(R u112 Z2367 112),Z3773,(R u18 Z1083 18)⟩,⟨Z1401,Z2719,Z3938,Z1401⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1478,Z2782,Z3984⟩,⟨(R u65 Z449 65),(R u40 (R u34 Z1811 34) 40),(R Z3096 u59 59),Z4088⟩,⟨(R u16 Z788 16),Z2172,Z3543,(R u16 Z788 16)⟩,⟨Z1192,(R (R u112 (R (R Z2486 u80 80) u104 104) 112) u128 128),Z3860,Z1192⟩⟩,⟨⟨Z185,Z1516,Z2855,Z4008⟩,⟨Z541,Z1898,(R Z3200 u61 61),Z4113⟩,⟨Z934,(R Z2273 u107 107),Z3604,Z934⟩,⟨Z1256,(R u98 (R u82 Z2577 82) 98),Z3899,Z1256⟩⟩,⟨⟨Z288,(R (R Z1654 u95 95) u128 128),(R (R Z2933 u59 59) u61 61),Z4040⟩,⟨(R u15 Z633 15),Z1971,(R u63 Z3268 63),Z4146⟩,⟨Z1027,(R Z2328 u125 125),Z3722,Z1027⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z2646 u123 123),Z3924,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z336,Z1746,Z2977,Z4064⟩,⟨Z715,Z2077,Z3349,Z4164⟩,⟨Z1130,(R u112 Z2371 112),Z3787,Z1130⟩,⟨Z1407,(R (R Z2726 u55 55) u61 61),Z3944,Z1407⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1495 u95 95) u125 125),(R Z2804 u86 86),Z3988⟩,⟨Z486,Z1852,Z3117,Z4097⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2193 u59 59),Z3574,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1216,Z2511,Z3873,Z1216⟩⟩,⟨⟨(R u1 Z211 1),Z1536,(R u40 Z2875 40),Z4014⟩,⟨(R u16 Z572 16),Z1905,Z3222,(R Z4120 u107 107)⟩,⟨Z940,(R Z2297 u61 61),Z3620,Z940⟩,⟨Z1277,Z2594,Z3903,Z1277⟩⟩,⟨⟨Z306,(R u34 (R u1 Z1663 1) 34),Z2947,Z4046⟩,⟨Z653,(R Z2006 u104 104),Z3317,Z4150⟩,⟨Z1048,Z2338,Z3738,Z1048⟩,⟨(R (R Z1389 u95 95) u123 123),Z2665,(R Z3929 u107 107),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z353,Z1764,Z2997,Z4069⟩,⟨(R Z723 u80 80),(R (R Z2112 u97 97) u107 107),Z3472,(R Z723 u80 80)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u63 (R u15 Z2398 15) 63),Z3803,(R (R Z1154 u31 31) u55 55)⟩,⟨Z1426,(R Z2747 u125 125),Z3949,Z1426⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1447,Z2753,Z3955⟩,⟨(R (R Z405 u80 80) u104 104),Z1791,Z3085,Z4075⟩,⟨(R (R u15 Z750 15) u31 31),(R u98 Z2145 98),Z3500,(R (R u15 Z750 15) u31 31)⟩,⟨(R Z1180 u95 95),(R u127 (R u112 Z2416 112) 127),Z3830,(R Z1180 u95 95)⟩⟩,⟨⟨(R u65 Z127 65),Z1503,(R u127 Z2841 127),(R Z3996 u107 107)⟩,⟨(R u15 Z519 15),Z1872,(R Z3123 u128 128),Z4106⟩,⟨(R u82 (R u65 Z862 65) 82),Z2231,Z3586,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1234 u84 84) u86 86),(R Z2538 u97 97),Z3882,(R (R Z1234 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z232 65),Z1606,(R (R Z2906 u104 104) u128 128),Z4027⟩,⟨Z618,(R u98 Z1936 98),(R (R Z3227 u125 125) u128 128),Z4128⟩,⟨(R Z964 u84 84),Z2307,Z3642,(R Z964 u84 84)⟩,⟨(R Z1286 u90 90),(R (R Z2619 u55 55) u59 59),Z3913,(R Z1286 u90 90)⟩⟩,⟨⟨(R u15 Z315 15),(R u98 Z1735 98),(R Z2963 u125 125),Z4055⟩,⟨(R Z667 u79 79),(R u40 Z2017 40),Z3327,Z4156⟩,⟨(R Z1071 u86 86),(R u112 Z2358 112),Z3763,(R Z1071 u86 86)⟩,⟨Z1397,(R Z2699 u84 84),Z3935,Z1397⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1470 u31 31) u61 61),Z2767,Z3959⟩,⟨(R u65 Z443 65),(R u34 Z1801 34),(R Z3092 u59 59),Z4079⟩,⟨(R u16 (R u15 Z782 15) 16),(R u98 Z2154 98),Z3538,(R u16 (R u15 Z782 15) 16)⟩,⟨Z1189,(R u112 (R (R Z2483 u80 80) u104 104) 112),Z3848,Z1189⟩⟩,⟨⟨Z139,Z1510,(R u127 Z2849 127),Z4005⟩,⟨Z528,Z1892,Z3197,Z4110⟩,⟨(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90),(R u112 Z2266 112),Z3594,(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90)⟩,⟨Z1248,(R u34 (R u18 Z2557 18) 34),Z3886,Z1248⟩⟩,⟨⟨(R u65 Z239 65),(R Z1628 u31 31),(R (R Z2911 u104 104) u128 128),Z4036⟩,⟨(R u15 Z630 15),(R u98 Z1949 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4142⟩,⟨(R u18 Z985 18),(R Z2323 u125 125),Z3716,(R u18 Z985 18)⟩,⟨(R u18 Z1303 18),(R Z2642 u123 123),Z3918,(R u18 Z1303 18)⟩⟩,⟨⟨Z330,(R u98 Z1740 98),Z2968,Z4060⟩,⟨(R u16 Z674 16),Z2065,Z3337,Z4161⟩,⟨(R u18 Z1087 18),(R u112 Z2368 112),Z3774,(R u18 Z1087 18)⟩,⟨Z1402,(R (R Z2721 u55 55) u61 61),Z3939,Z1402⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1479,Z2787,Z3985⟩,⟨(R u65 Z450 65),(R u98 Z1827 98),Z3111,Z4091⟩,⟨(R u16 Z789 16),Z2174,Z3553,(R u16 Z789 16)⟩,⟨Z1197,(R (R u112 (R (R Z2487 u80 80) u104 104) 112) u128 128),Z3861,Z1197⟩⟩,⟨⟨Z194,Z1521,Z2859,Z4009⟩,⟨Z546,(R Z1900 u97 97),(R Z3201 u61 61),(R Z4114 u107 107)⟩,⟨Z935,Z2276,Z3613,Z935⟩,⟨Z1259,(R u98 (R u82 Z2583 82) 98),Z3900,Z1259⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R Z2934 u59 59) u61 61),Z4043⟩,⟨(R u15 Z634 15),(R Z1984 u55 55),(R u63 Z3269 63),Z4147⟩,⟨Z1037,Z2329,Z3724,Z1037⟩,⟨(R (R Z1364 u31 31) u59 59),Z2647,Z3925,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z342,Z1751,Z2978,Z4065⟩,⟨(R Z719 u80 80),Z2096,Z3462,Z4167⟩,⟨Z1141,Z2380,Z3789,Z1141⟩,⟨Z1412,Z2729,Z3945,Z1412⟩⟩⟩,⟨⟨⟨Z113,(R (R Z1496 u95 95) u125 125),(R Z2805 u86 86),Z3991⟩,⟨Z498,Z1854,(R (R Z3118 u123 123) u128 128),Z4099⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2195 u59 59),Z3575,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1217,Z2512,Z3874,Z1217⟩⟩,⟨⟨(R u1 Z213 1),Z1542,(R u40 Z2879 40),Z4015⟩,⟨Z606,(R u40 (R u34 Z1906 34) 40),Z3223,(R Z4123 u107 107)⟩,⟨Z941,(R Z2299 u61 61),Z3632,Z941⟩,⟨Z1280,Z2597,Z3906,Z1280⟩⟩,⟨⟨(R u15 Z308 15),(R u34 (R u1 Z1666 1) 34),(R (R Z2959 u123 123) u125 125),Z4048⟩,⟨Z654,(R Z2007 u104 104),Z3318,Z4151⟩,⟨Z1063,Z2339,Z3739,Z1063⟩,⟨(R (R Z1390 u95 95) u123 123),Z2678,Z3930,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u40 (R u16 Z373 16) 40),Z1766,(R Z3015 u90 90),Z4071⟩,⟨(R u16 (R u15 Z725 15) 16),(R (R Z2114 u97 97) u107 107),Z3488,(R u16 (R u15 Z725 15) 16)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u63 Z2399 63),Z3806,(R (R Z1155 u31 31) u55 55)⟩,⟨Z1427,(R Z2748 u125 125),(R Z3950 u107 107),Z1427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1455,Z2755,Z3956⟩,⟨(R u1 Z423 1),(R (R Z1794 u97 97) u107 107),Z3086,Z4076⟩,⟨(R u16 (R u15 Z778 15) 16),(R u98 Z2148 98),Z3505,(R u16 (R u15 Z778 15) 16)⟩,⟨(R Z1181 u95 95),(R u127 Z2422 127),Z3835,(R Z1181 u95 95)⟩⟩,⟨⟨(R u65 Z128 65),Z1504,(R u127 Z2843 127),Z3998⟩,⟨Z521,Z1880,Z3177,Z4107⟩,⟨(R u82 (R u65 Z864 65) 82),Z2233,Z3589,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1235,(R Z2539 u97 97),Z3883,Z1235⟩⟩,⟨⟨(R u65 Z233 65),Z1617,(R Z2907 u128 128),Z4030⟩,⟨(R u15 Z621 15),(R u98 Z1937 98),(R Z3229 u128 128),Z4129⟩,⟨(R Z966 u84 84),Z2309,Z3684,(R Z966 u84 84)⟩,⟨(R u18 Z1293 18),(R (R Z2620 u55 55) u59 59),Z3914,(R u18 Z1293 18)⟩⟩,⟨⟨(R u15 Z317 15),(R u98 Z1736 98),(R (R Z2964 u123 123) u125 125),Z4057⟩,⟨(R Z668 u79 79),(R u40 Z2021 40),Z3328,Z4157⟩,⟨(R Z1072 u86 86),(R u112 Z2359 112),Z3765,(R Z1072 u86 86)⟩,⟨Z1398,Z2700,Z3936,Z1398⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1471 u31 31) u61 61),Z2768,Z3960⟩,⟨(R u65 Z446 65),(R u34 Z1802 34),(R Z3093 u59 59),(R Z4081 u107 107)⟩,⟨(R u16 (R u15 Z783 15) 16),(R u98 Z2157 98),Z3539,(R u16 (R u15 Z783 15) 16)⟩,⟨Z1190,(R (R u112 (R Z2484 u80 80) 112) u128 128),Z3854,Z1190⟩⟩,⟨⟨Z146,Z1513,(R u127 Z2850 127),Z4006⟩,⟨(R u15 Z530 15),Z1893,(R Z3198 u61 61),Z4111⟩,⟨Z917,(R u112 Z2267 112),Z3595,Z917⟩,⟨Z1251,(R u34 (R u18 Z2560 18) 34),Z3895,Z1251⟩⟩,⟨⟨Z275,Z1643,Z2912,Z4038⟩,⟨(R u15 Z631 15),Z1958,(R u63 Z3265 63),Z4144⟩,⟨Z1023,(R Z2325 u125 125),Z3718,Z1023⟩,⟨Z1341,(R Z2644 u123 123),Z3921,Z1341⟩⟩,⟨⟨Z332,(R u98 Z1742 98),Z2969,Z4061⟩,⟨(R u16 Z675 16),Z2067,Z3339,Z4162⟩,⟨(R u18 Z1094 18),(R u112 Z2369 112),Z3784,(R u18 Z1094 18)⟩,⟨Z1403,(R (R Z2722 u55 55) u61 61),Z3941,Z1403⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1481,Z2793,Z3986⟩,⟨(R u65 Z452 65),(R u98 Z1828 98),Z3112,Z4093⟩,⟨(R (R u16 Z803 16) u48 48),Z2185,Z3559,(R (R u16 Z803 16) u48 48)⟩,⟨Z1200,Z2488,Z3866,Z1200⟩⟩,⟨⟨(R u1 Z205 1),Z1529,(R u40 Z2871 40),Z4010⟩,⟨(R (R Z560 u79 79) u107 107),(R Z1901 u97 97),Z3220,(R Z4116 u107 107)⟩,⟨Z937,Z2281,Z3614,Z937⟩,⟨Z1273,(R u98 (R u82 Z2586 82) 98),Z3901,Z1273⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R Z2935 u59 59) u61 61),Z4044⟩,⟨Z650,Z1997,(R u63 Z3271 63),Z4148⟩,⟨Z1038,Z2335,Z3735,Z1038⟩,⟨(R (R Z1366 u31 31) u59 59),Z2652,Z3926,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z345,Z1754,Z2990,Z4067⟩,⟨(R Z720 u80 80),Z2109,Z3465,(R Z720 u80 80)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u63 Z2394 63),Z3792,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1413,Z2730,Z3946,Z1413⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1497 u95 95) u125 125),(R u127 Z2834 127),Z3993⟩,⟨Z512,Z1860,(R (R Z3119 u123 123) u128 128),Z4101⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2196 u59 59),Z3577,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1218,Z2513,Z3875,Z1218⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1548 u86 86) u90 90),(R Z2881 u55 55),Z4016⟩,⟨Z611,(R u34 Z1910 34),(R (R Z3224 u125 125) u128 128),Z4125⟩,⟨Z960,(R Z2300 u61 61),Z3635,Z960⟩,⟨(R Z1282 u90 90),Z2610,Z3908,(R Z1282 u90 90)⟩⟩,⟨⟨(R u15 Z309 15),(R u34 (R u1 Z1668 1) 34),(R (R Z2960 u123 123) u125 125),Z4050⟩,⟨Z663,(R Z2008 u104 104),Z3319,Z4152⟩,⟨Z1064,(R Z2355 u48 48),Z3741,Z1064⟩,⟨(R (R Z1392 u95 95) u123 123),Z2679,Z3932,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z1769,(R Z3016 u90 90),Z4072⟩,⟨(R u16 (R u15 Z726 15) 16),(R u34 Z2125 34),Z3489,(R u16 (R u15 Z726 15) 16)⟩,⟨Z1158,(R u63 (R u15 Z2401 15) 63),Z3823,Z1158⟩,⟨Z1430,(R Z2750 u125 125),Z3951,Z1430⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
