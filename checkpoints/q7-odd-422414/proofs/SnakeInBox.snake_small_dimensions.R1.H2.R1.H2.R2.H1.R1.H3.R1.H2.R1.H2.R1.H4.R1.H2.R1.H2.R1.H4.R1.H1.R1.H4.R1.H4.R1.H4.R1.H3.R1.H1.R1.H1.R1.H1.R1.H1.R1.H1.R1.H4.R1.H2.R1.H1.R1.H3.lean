import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2082629 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 15435874405) (lf 286731) (lf 286731)) (lf 7315365933) (lf 7583965201) (lf 66528305946681)) (node (lf 3154255887) (lf 7852204085) (lf 5973401685) (lf 3211577)) (node (lf 963853893275631750) (lf 35738222026781) (lf 753744) (lf 10200834072)) (node (lf 12953264273) (lf 7047094345) (lf 62129722712109) (lf 117659958689846))) (node (node (node (lf 2617434119) (lf 136355548954736) (lf 2617434119) (lf 2617434119)) (lf 96768768688270) (lf 102158438002440724053245970) (lf 68727329366077)) (node (lf 9731956873) (lf 828762948696850582) (lf 119311441666201) (lf 3342667)) (node (lf 3959660571) (lf 139101174472861) (lf 57731273482311) (lf 10469269532)) (node (lf 56628003266567) (lf 7181393995) (lf 1974385) (lf 128655343566906))) (node (node (lf 10268778631) (lf 16174686383) (lf 7852466261) (lf 3195139)) (node (lf 14161207443) (lf 11511308769138242387992) (lf 14832853147) (lf 3342697)) (node (lf 120407060603019) (lf 680003) (lf 13282160193960349040712) (lf 11677319203)) (node (lf 1450151) (lf 7315529805) (lf 63779392733266) (lf 14362001475))) (node (node (lf 10403045515) (lf 92484965266054652776169490) (lf 47834326425623) (lf 3309861)) (node (lf 5838675991) (lf 32439015923739) (lf 139103053766869) (lf 95667175669776)) (node (lf 121508719730843) (lf 1630279) (lf 59380809351242) (lf 105564793733166)) (node (lf 58827831861259) (lf 5436399631) (lf 68727329415253) (lf 16913031292)))) (node (node (node (node (lf 1204359) (lf 16643981413) (lf 1204359) (lf 1204359)) (lf 26941189316623) (lf 114912656949392) (lf 66528238829624)) (node (lf 122887) (lf 31339772796967) (lf 5973401625) (lf 3350935)) (node (lf 396347555212083220) (lf 68723570860077) (lf 106993846205060452603936802) (lf 105563317338136)) (node (lf 12886147216) (lf 14027399367) (lf 68727060930605) (lf 128655075131446))) (node (node (node (lf 10134560903) (lf 138555109113976) (lf 10134560903) (lf 10134560903)) (lf 35737416622125) (lf 133605361377491) (lf 68727262117948)) (node (lf 1204243) (lf 100617260679318) (lf 977398781112287384) (lf 3342675)) (node (lf 50031738724379) (lf 138551351550108) (lf 57181517430822) (lf 105563585773596)) (node (lf 10847144912192639614982) (lf 99740291233316286277107722) (lf 62129655578704) (lf 138550948364346))) (node (node (lf 13490135177) (lf 12953460881) (lf 14832804051) (lf 3293443)) (node (lf 7748434236364146507923) (lf 12416639129) (lf 1810525) (lf 3309933)) (node (lf 837755303000948874) (lf 1728707) (lf 132506789404873) (lf 1597475)) (node (lf 1515697) (lf 14027432139) (lf 134706483716307) (lf 1597541))) (node (node (lf 13624369291) (lf 133603213631667) (lf 47834259308566) (lf 3309863)) (node (lf 3691175943) (lf 32438948806682) (lf 139103053717661) (lf 9664225296)) (node (lf 121508719730837) (lf 5839052807) (lf 130307900334283) (lf 119858445107246)) (node (lf 129205167055019) (lf 5369282574) (lf 112434676543674628493180980) (lf 128657222615126)))) (node (node (node (node (lf 1597587) (lf 133056342933606) (lf 1597587) (lf 1597587)) (lf 26391433527310) (lf 50033618231379) (lf 136905641107641)) (node (lf 96216999387271) (lf 30790016974886) (lf 5973385241) (lf 3260741)) (node (lf 14563877013) (lf 35738221912093) (lf 128658297348290) (lf 119856968712216)) (node (lf 811043) (lf 14564335817) (lf 139104396091627) (lf 138550679928886))) (node (node (lf 11208351879) (lf 62126769446959) (lf 8043744303020015894674) (lf 139104664395965)) (node (lf 5570224147) (lf 66524279136309) (lf 51133398278171) (lf 3318163)) (node (lf 6107127819) (lf 4362567736) (lf 127558852821158) (lf 119857237147676)) (node (lf 12282290311) (lf 981896882577490058) (lf 132507057856721) (lf 119859653066816))) (node (node (lf 5033287691) (lf 1466419) (lf 16443449557) (lf 3326217)) (node (lf 116558434312338) (lf 16711688377) (lf 6241869853) (lf 3309941)) (node (lf 981886983751221386) (lf 11953940565911115726914) (lf 15638257865) (lf 15435874339)) (node (lf 1908921) (lf 14832771277) (lf 134156727894226) (lf 15705071722))) (node (node (lf 112710479126669) (lf 133053390700723) (lf 14564384967) (lf 3326251)) (node (lf 100615582834835) (lf 102816351084699) (lf 1135028616763703452) (lf 9664503824)) (node (lf 1745010702) (lf 118210990497927) (lf 129758144512202) (lf 131953073193006)) (node (lf 128654538793098) (lf 7583965261) (lf 139104664576213) (lf 138552827412566)))) (node (node (node (node (lf 4764803079) (lf 133056611369066) (lf 4764803079) (lf 4764803079)) (lf 97318524510351) (lf 50033618214931) (lf 136904768684216)) (node (lf 1187857) (lf 101717107957927) (lf 103972048106303450790821912) (lf 3211591)) (node (lf 7969822186296669536392) (lf 95509714830349899516968988) (lf 860261) (lf 131951596797976)) (node (lf 1315106070263595042) (lf 8560262142083443769480) (lf 138554573168874) (lf 117660227125306))) (node (node (lf 13356032135) (lf 62126769446929) (lf 5973385299) (lf 139104597278908)) (node (lf 10403094675) (lf 35737953542169) (lf 50583642456090) (lf 3342691)) (node (lf 85232590957988797898440714) (lf 106115490054320) (lf 1908841) (lf 131951865233436)) (node (lf 127005875364007) (lf 5436448843) (lf 132506990543024) (lf 131954281152576))) (node (node (lf 9597722763) (lf 32439284424723) (lf 1761367) (lf 3178789)) (node (lf 1677910035) (lf 1531963) (lf 8389369933) (lf 3219847)) (node (lf 414364153013288972) (lf 1679561) (lf 16712016073) (lf 16643981347)) (node (lf 32438747504683) (lf 15906480269) (lf 2007157) (lf 16241942642))) (node (node (lf 1171471) (lf 4094074931) (lf 14430134423) (lf 3162419)) (node (lf 118209782161559) (lf 102816283967642) (lf 1786070) (lf 133050571571216)) (node (lf 1745010702) (lf 1646665) (lf 129207784521898) (lf 102266795671606)) (node (lf 7315234859) (lf 7583965201) (lf 138555110105300) (lf 131956025983066))))) (node (node (node (node (node (lf 286739) (lf 15704342629) (lf 286739) (lf 286739)) (lf 1433647) (lf 132505178579089) (lf 66527500640313)) (node (lf 3154239499) (lf 4094074901) (lf 66526426882133) (lf 3277113)) (node (lf 963870385950048390) (lf 68723839311931) (lf 720976) (lf 95667712540696)) (node (lf 10470228112) (lf 7047159881) (lf 68726792478797) (lf 119858981978166))) (node (node (node (lf 4764917767) (lf 138554572243056) (lf 4764917767) (lf 4764917767)) (lf 96768768655502) (lf 102158438020455122562727954) (lf 68727329235005)) (node (lf 14026940559) (lf 101167352135846) (lf 136903762043033) (lf 3162451)) (node (lf 6107144219) (lf 105565801365660) (lf 57731273482279) (lf 95667980976156)) (node (lf 56628540137479) (lf 6107521035) (lf 62129722695729) (lf 131953878499386))) (node (node (lf 13490004103) (lf 106114751783057) (lf 5973385237) (lf 3227907)) (node (lf 12013756563) (lf 12953526455) (lf 14698569931) (lf 3178861)) (node (lf 120409073885339) (lf 811075) (lf 13282196222757368004680) (lf 12214255651)) (node (lf 1515687) (lf 5436448781) (lf 63779392733234) (lf 14362894422))) (node (node (lf 11476787339) (lf 92487031301390908245950482) (lf 48384350765126) (lf 3326245)) (node (lf 47832447000599) (lf 32989308665898) (lf 121510733455517) (lf 100065222246416)) (node (lf 10537312397) (lf 5839069255) (lf 59380809351210) (lf 11677491246)) (node (lf 90067113590792198824411146) (lf 5033746447) (lf 68727329415221) (lf 119861129461846)))) (node (node (node (node (lf 1597575) (lf 16912449637) (lf 1597575) (lf 1597575)) (lf 25841409253391) (lf 131955422757008) (lf 66527433523256)) (node (lf 3154239495) (lf 31339772796951) (lf 66526426882121) (lf 3178821)) (node (lf 396347555212083208) (lf 68723570860061) (lf 106994141352965631956762658) (lf 10201096216)) (node (lf 319523) (lf 14564270279) (lf 110016382146554406048989228) (lf 131953610063926))) (node (node (lf 11208302727) (lf 26941189365777) (lf 120410953375891) (lf 68726725247036)) (node (lf 1812111379) (lf 1515577) (lf 1117012018828214424) (lf 3211609)) (node (lf 3959644179) (lf 1581121) (lf 56631426072614) (lf 10469531676)) (node (lf 12282355879) (lf 129207314784459) (lf 62129655578672) (lf 12885450816))) (node (node (lf 1138699) (lf 16174817457) (lf 16443416787) (lf 3326211)) (node (lf 86321931657363) (lf 16711622839) (lf 6241869909) (lf 3342701)) (node (lf 981870491076804746) (lf 1859779) (lf 16175145191) (lf 14362001443)) (node (lf 1450121) (lf 14832738507) (lf 134706483716275) (lf 15435874371))) (node (node (lf 13624500363) (lf 133602945163411) (lf 14564384979) (lf 3162411)) (node (lf 5838659591) (lf 103916399648939) (lf 139103053652125) (lf 13087408144)) (node (lf 8117414155484147122316) (lf 6912794631) (lf 130307900334251) (lf 11677769774)) (node (lf 129204361715851) (lf 4966629390) (lf 112434676557187076642734132) (lf 131955757547606)))) (node (node (node (node (lf 106662426919046) (lf 136354877866086) (lf 106662426919046) (lf 106662426919046)) (lf 26391433494542) (lf 63227757764691) (lf 136905574121688)) (node (lf 79174434898054) (lf 30790016974870) (lf 8120901705) (lf 3293509)) (node (lf 119309428007061) (lf 68723839311917) (lf 133056343859394) (lf 10201374744)) (node (lf 434221) (lf 15638077641) (lf 132507057873101) (lf 105565599039546))) (node (node (lf 13355835527) (lf 62125695688721) (lf 8929188018558074372242) (lf 139104127525053)) (node (lf 3422773267) (lf 35737953558553) (lf 51133398212635) (lf 3162467)) (node (lf 6107389979) (lf 4362567728) (lf 1044962122311188646) (lf 10469810204)) (node (lf 15503646887) (lf 1053954476615417994) (lf 132507057856689) (lf 12885729344))) (node (node (lf 2885902347) (lf 32439284441139) (lf 16443482325) (lf 3211543)) (node (lf 116558702747794) (lf 136902151184537) (lf 68725718605853) (lf 3342709)) (node (lf 1286173) (lf 1646787) (lf 136905372803273) (lf 15704342563)) (node (lf 1908873) (lf 15906513101) (lf 134156727894194) (lf 16107044931))) (node (node (lf 85771571798154) (lf 133053122240658) (lf 14564384919) (lf 3178801)) (node (lf 118207768879251) (lf 103366643826858) (lf 1135028616763637916) (lf 126453501706256)) (node (lf 213014) (lf 127008023044231) (lf 129758144512170) (lf 133052584837166)) (node (lf 128655344099466) (lf 663625) (lf 139104933028053) (lf 14630559834)))) (node (node (node (node (lf 1543626759) (lf 136355146301546) (lf 1543626759) (lf 1543626759)) (lf 96218744414351) (lf 63227757748243) (lf 1121530463204868280)) (node (lf 360297316978098184) (lf 101717107957911) (lf 136903762043093) (lf 3342663)) (node (lf 1269787) (lf 106115557187741) (lf 893029) (lf 133051108442136)) (node (lf 1368103) (lf 1663051) (lf 131957302051020) (lf 119859250413626))) (node (node (lf 7305658333200028598407) (lf 11216124826914795126800) (lf 6241820755) (lf 139104060407996)) (node (lf 12013707411) (lf 66524816023605) (lf 50583642390554) (lf 3178857)) (node (lf 102814874558611) (lf 1597507) (lf 66528037642343) (lf 133051376877596)) (node (lf 127005338427527) (lf 6241755211) (lf 132506722107568) (lf 133053792796736))) (node (node (lf 10403029131) (lf 63225878470707) (lf 48934106587207) (lf 3195173)) (node (lf 30238247673875) (lf 33539064487979) (lf 6241755165) (lf 83572547584016)) (node (lf 10537361557) (lf 1745097) (lf 1117024664621465800) (lf 16912449571)) (node (lf 58827831877675) (lf 8707854109071898132620) (lf 68727597867123) (lf 16643981379))) (node (node (lf 1140973575) (lf 7852171315) (lf 14430036119) (lf 3277107)) (node (lf 118209782145171) (lf 1548349) (lf 6241853521) (lf 136349106503696)) (node (lf 10537345169) (lf 5973286983) (lf 1941613) (lf 105565330604086)) (node (lf 4094042157) (lf 7583965261) (lf 2039929) (lf 133055537627226))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16107044965) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 26941189349415) (lf 132505178546321) (lf 66528238960728)) (node (lf 122891) (lf 7852236853) (lf 5973401673) (lf 3326265)) (node (lf 1253401) (lf 68723570860085) (lf 1859683) (lf 100065759117336)) (node (lf 12886179992) (lf 5973286921) (lf 68726792478765) (lf 12214640694))) (node (node (node (lf 4765048839) (lf 136355683172466) (lf 4765048839) (lf 4765048839)) (lf 96218677297294) (lf 133605092925651) (lf 68727262249052)) (node (lf 14026940557) (lf 101167352135830) (lf 136903762026649) (lf 3277139)) (node (lf 32437539397651) (lf 138551351550138) (lf 57181517660230) (lf 100066027552796)) (node (lf 10846928735012479320070) (lf 7181262859) (lf 62129722499121) (lf 133053390143546))) (node (node (lf 10268844169) (lf 132504104607919) (lf 7852499029) (lf 3260675)) (node (lf 14161240211) (lf 106115288719513) (lf 14698504347) (lf 3195245)) (node (lf 120409073868947) (lf 1630403) (lf 13282196226605860028488) (lf 12482723875)) (node (lf 1368201) (lf 7315628109) (lf 63779392602162) (lf 14630469699))) (node (node (lf 13624270987) (lf 92487031319405306755432466) (lf 48384350765078) (lf 3162407)) (node (lf 3691175955) (lf 32989308665882) (lf 139103053766861) (lf 102264245534736)) (node (lf 12684861589) (lf 6912811079) (lf 59380809154602) (lf 13087653934)) (node (lf 90068884478223274941366282) (lf 5369315398) (lf 68727597867061) (lf 14362124374)))) (node (node (node (node (lf 1204363) (lf 128658296356966) (lf 1204363) (lf 1204363)) (lf 216198623455920142) (lf 131955422724240) (lf 136905641238745)) (node (lf 385039) (lf 31339772698647) (lf 66526426882073) (lf 3195205)) (node (lf 14563877015) (lf 35738221977629) (lf 106994141370980030466244642) (lf 13087473688)) (node (lf 352291) (lf 15638012103) (lf 110016824868412175078228012) (lf 133053121708086))) (node (node (lf 13355786375) (lf 62125695688749) (lf 133605092909203) (lf 139104664527069)) (node (lf 1812127763) (lf 35737953558581) (lf 1794139) (lf 3244381)) (node (lf 6107127827) (lf 35738222010417) (lf 128108608643271) (lf 13087506460)) (node (lf 11745419399) (lf 129206375243915) (lf 62129655382064) (lf 13087801408))) (node (node (lf 1812062219) (lf 16174686353) (lf 14295916693) (lf 3350935)) (node (lf 117108525670547) (lf 136901614297241) (lf 6241869901) (lf 3285391)) (node (lf 981886983818403986) (lf 827465) (lf 136904835915977) (lf 14630469667)) (node (lf 1908913) (lf 15906480331) (lf 134706483585203) (lf 15436636262))) (node (node (lf 7453250302387237781643) (lf 133603213598867) (lf 119311441748167) (lf 3244331)) (node (lf 5838921751) (lf 103916399648923) (lf 1135028616763703500) (lf 117657408552976)) (node (lf 1812127759) (lf 98531217821732469624815622) (lf 130307900137643) (lf 126455514972206)) (node (lf 129205167022219) (lf 1712209) (lf 139104933028083) (lf 133055269191766)))) (node (node (node (node (lf 1105927) (lf 138553901154406) (lf 1105927) (lf 1105927)) (lf 25841342136334) (lf 63228026200147) (lf 136905574121656)) (node (lf 95667176464522) (lf 30790016876566) (lf 5973286937) (lf 3342661)) (node (lf 14563877001) (lf 68723839311901) (lf 133056612294850) (lf 126454038577176)) (node (lf 827437) (lf 15638143177) (lf 139104127639757) (lf 12482797626))) (node (node (lf 11208417415) (lf 35737416605713) (lf 8929206032956583854226) (lf 139104597410012)) (node (lf 5570256915) (lf 66524816023607) (lf 50033349713947) (lf 3260771)) (node (lf 50031738707987) (lf 4362534960) (lf 127558852591782) (lf 126454307012636)) (node (lf 15503515783) (lf 1053962173196812426) (lf 132506990739664) (lf 126456722931776))) (node (node (lf 5033385995) (lf 63225610018867) (lf 16443416725) (lf 3244315)) (node (lf 116558702772373) (lf 16711622809) (lf 8389369941) (lf 3252619)) (node (lf 51131384569883) (lf 1679555) (lf 16712081641) (lf 16107044899)) (node (lf 1044936280432230536) (lf 14027432077) (lf 134156727763122) (lf 16107724912))) (node (node (lf 112159850864778) (lf 133053390676114) (lf 119311441649815) (lf 3211569)) (node (lf 100615582834823) (lf 103366643826842) (lf 1135028616360984732) (lf 128652524994576)) (node (lf 213006) (lf 963880284776317062) (lf 129758144315562) (lf 136351119769646)) (node (lf 3288703019) (lf 925777) (lf 136355885498580) (lf 126458467762266)))) (node (node (node (node (lf 2617368583) (lf 138554169589866) (lf 2617368583) (lf 2617368583)) (lf 792729753094504590) (lf 63228026183699) (lf 2072701)) (node (lf 360314359609671692) (lf 101717107859607) (lf 119311441764505) (lf 3162443)) (node (lf 1946378259) (lf 139101174472891) (lf 958565) (lf 136349643374616)) (node (lf 30239724199943) (lf 6107537483) (lf 138554371817676) (lf 12483076154))) (node (node (lf 1188989885655097350) (lf 12953460911) (lf 7852433491) (lf 3162371)) (node (lf 10403111059) (lf 66524816023577) (lf 50033282596890) (lf 3211625)) (node (lf 120407060603027) (lf 581699) (lf 62129454243913) (lf 136349911810076)) (node (lf 127005875298439) (lf 7315497035) (lf 1085497268139327664) (lf 136352327729216))) (node (node (lf 11476770955) (lf 63225610002451) (lf 48934106587159) (lf 3227941)) (node (lf 1677910023) (lf 33539064487963) (lf 8389369885) (lf 85771570872336)) (node (lf 12684861595) (lf 1745101) (lf 1925227) (lf 100067235512366)) (node (lf 32438747488267) (lf 5436432455) (lf 66528306159701) (lf 16644595832))) (node (node (lf 3154255887) (lf 4094107701) (lf 972895731106496662) (lf 3309875)) (node (lf 118209782145159) (lf 35738222026805) (lf 6174736464) (lf 138548129792016)) (node (lf 12953297049) (lf 7047028807) (lf 68727060930667) (lf 12214362166)) (node (lf 3288702989) (lf 7583965257) (lf 66528306077785) (lf 136354072559706))))) (node (node (node (node (node (lf 1138823) (lf 16241279077) (lf 1138823) (lf 1138823)) (lf 26941189349391) (lf 131955422757064) (lf 66528238960696)) (node (lf 3154239495) (lf 1499191) (lf 8120901719) (lf 3277117)) (node (lf 48932092846103) (lf 33539064438813) (lf 63229100089443) (lf 102264782405656)) (node (lf 12886179984) (lf 3837319128084159971336) (lf 68727060930637) (lf 126456051843126))) (node (node (node (lf 9597689991) (lf 138554706460786) (lf 9597689991) (lf 9597689991)) (lf 1450033) (lf 133605361361107) (lf 68727262249020)) (node (lf 7674638247921714299016) (lf 101167352037526) (lf 136903761928345) (lf 3293523)) (node (lf 32437539397643) (lf 138551150198940) (lf 57181517660198) (lf 102265050841116)) (node (lf 10847144907794593103878) (lf 58829979607051) (lf 62129454063665) (lf 136351925076026))) (node (node (lf 13490069641) (lf 132503030849681) (lf 14564368595) (lf 3285391)) (node (lf 14161436819) (lf 136902151184567) (lf 990912328639266970) (lf 3244397)) (node (lf 120409073868939) (lf 1663171) (lf 136905372803303) (lf 12885426211)) (node (lf 1908903) (lf 6241755149) (lf 63228495937586) (lf 14631329882))) (node (node (lf 11476885643) (lf 102816619585683) (lf 48384350666774) (lf 3260711)) (node (lf 5838659603) (lf 32989308600346) (lf 139103053766813) (lf 105562780467216)) (node (lf 14832607389) (lf 6912925767) (lf 58830449360938) (lf 117659421818926)) (node (lf 102816082649227) (lf 5369315342) (lf 112434528969722038816768052) (lf 126458199326806)))) (node (node (node (node (lf 1597579) (lf 131956831289446) (lf 1597579) (lf 1597579)) (lf 26391433527334) (lf 1728595) (lf 136905641238713)) (node (lf 96216999387275) (lf 30239992635415) (lf 8120901717) (lf 3227973)) (node (lf 12416393365) (lf 68723839311925) (lf 133606435250403) (lf 117657945423896)) (node (lf 417827) (lf 13490512009) (lf 110016824881924623227781164) (lf 136351656640566))) (node (node (lf 10134610055) (lf 35737416622097) (lf 133605361344659) (lf 139104664527037)) (node (lf 3422740499) (lf 31339772813337) (lf 51133398278219) (lf 3293533)) (node (lf 3959644171) (lf 35738154893360) (lf 127558852821190) (lf 117658213859356)) (node (lf 15503581351) (lf 129207314768011) (lf 62129386946608) (lf 117660629778496))) (node (node (lf 2885804043) (lf 132504104607889) (lf 14832836821) (lf 3211529)) (node (lf 117108525703317) (lf 12953526425) (lf 8389369947) (lf 3277173)) (node (lf 981886983818403978) (lf 827469) (lf 16712016103) (lf 827427)) (node (lf 1515657) (lf 13758980237) (lf 133605898215603) (lf 15704342595))) (node (node (lf 86321394720907) (lf 102266796662930) (lf 119311441748119) (lf 3309867)) (node (lf 84023517546404981246148614) (lf 103916399583387) (lf 995415378645057692) (lf 119856431841296)) (node (lf 1745010702) (lf 127008023060679) (lf 129207851638955) (lf 128654538260526)) (node (lf 102266259726474) (lf 663629) (lf 136905641320661) (lf 136353804124246)))) (node (node (node (node (lf 1006706695) (lf 131957099724906) (lf 1006706695) (lf 1006706695)) (lf 97318524510375) (lf 63228026216531) (lf 136905573990584)) (node (lf 95667176464518) (lf 30239925518358) (lf 8120901657) (lf 3162439)) (node (lf 14564139161) (lf 95509714816837451367415836) (lf 827491) (lf 128653061865496)) (node (lf 827445) (lf 14564270217) (lf 139104396091597) (lf 13087752250))) (node (node (lf 13355901063) (lf 62126769446957) (lf 1744981) (lf 139104597409980)) (node (lf 5570453523) (lf 66524279136281) (lf 50583642456138) (lf 3309923)) (node (lf 50031738707979) (lf 12953526449) (lf 127008761233574) (lf 128653330300956)) (node (lf 100617059360903) (lf 1679437) (lf 132506990739632) (lf 128655746220096))) (node (node (lf 5033517067) (lf 63225878454323) (lf 9003002018649834406036) (lf 3326235)) (node (lf 1237015) (lf 1116998273120780440) (lf 6241820701) (lf 3187075)) (node (lf 414364153013288980) (lf 1745091) (lf 16175145161) (lf 16241279011)) (node (lf 1400875) (lf 15906611405) (lf 133605831098546) (lf 16241279043))) (node (node (lf 112160656171146) (lf 3825639475) (lf 14430134471) (lf 3244337)) (node (lf 118207768879239) (lf 103366643761306) (lf 1794263) (lf 131951059927056)) (node (lf 180238) (lf 1035937878814244998) (lf 1062978719843958954) (lf 138550143057966)) (node (lf 4094009387) (lf 663569) (lf 138554908754132) (lf 128657491050586)))) (node (node (node (node (lf 4764852231) (lf 133057014022256) (lf 4764852231) (lf 4764852231)) (lf 96768768688294) (lf 102157552558725185994768402) (lf 68727329366109)) (node (lf 360314359609671688) (lf 100617327796375) (lf 136903762043081) (lf 3244363)) (node (lf 1946378251) (lf 139100906021021) (lf 1892455) (lf 138548666662936)) (node (lf 56628540203047) (lf 7181279307) (lf 138554573168844) (lf 126456320278586))) (node (node (lf 84122371432583) (lf 11879702673) (lf 6241853525) (lf 3187075)) (node (lf 12013723795) (lf 11511308765289750364184) (lf 14832853203) (lf 3309929)) (node (lf 102814874558603) (lf 614467) (lf 66527500755017) (lf 138548935098396)) (node (lf 1035927981531652230) (lf 6241787981) (lf 1990771) (lf 138551351017536))) (node (node (lf 13624254603) (lf 63225878437907) (lf 48934106488855) (lf 3260709)) (node (lf 3691192343) (lf 33539064422427) (lf 105181121517887267174711324) (lf 9663963152)) (node (lf 14832345243) (lf 116561924391106) (lf 59930565173291) (lf 102266258800686)) (node (lf 58827831894059) (lf 5436432399) (lf 66528306159669) (lf 16912449603))) (node (node (lf 139279) (lf 3825639445) (lf 1777753) (lf 3326259)) (node (lf 819738705199775878) (lf 35738222026797) (lf 753752) (lf 85772107743256)) (node (lf 12953297041) (lf 5973352521) (lf 62129722712141) (lf 13087719478)) (node (lf 7315267629) (lf 5436416017) (lf 66528306077753) (lf 138553095848026))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d82415c51b0b19 0x1b9a416c2330472 0x20b641686e10462 0x1492417c3f507c9) (w 0xd7a418c33d0686 0xd8429248338722 0x20de03e8210906b 0x14ec41cc4970e29)) (q (w 0x208424b87189077 0x20fe0998172907b 0xbd2420c7fd0f4e 0x20e44094843817a) (w 0x21161c884aa9073 0xd7a423c50f0a5d 0x14ec30248498942 0x203c20086f29097))) (q (q (w 0x1a4c3588660909b 0x21461a8884f8332 0xaa4429c1c30549 0xd1c1a5857090ab) (w 0x216615582a490af 0xd7a42dc3c91065 0x4cc0ba485d87b6 0x218636a86c690bf)) (q (w 0x218e0cc858d0cba 0xd442c688610d1d 0x21860f482248b1b 0xa9a432c1d705ed) (w 0x15c2433c0f5036e 0x9a417948698b92 0x21b6118833490d7 0x21be3fc84d10e71)))) (q (q (q (w 0x842438c4010a05 0x121c281487383be 0x21de30185ae90eb 0x21ee19a88798a06) (w 0x19e243ec26d0025 0x66413186590dae 0x21fe15a82908cf3 0x15d2440c38906ed)) (q (w 0x5da441c22100ca 0xc0c198488581be 0x22262c885b4910f 0x1862445c1b90a61) (w 0x17b42ea488d8946 0x22462c88570911f 0x224e3df831b0f51 0x224c190831f0f25))) (q (q (w 0x22562a986129127 0x4a44bc7c30025 0x1e6c0a0c13d0282 0x1f1c00948998f2e) (w 0x50c09d813f1137 0x1f8400948999132 0x227e3d68012913b 0x2122450c7970025)) (q (w 0x340a64849893a 0x944172414d829e 0x40e05e8102829f 0x1fba451c77f0025) (w 0x22963d78781056a 0xd7a453c1b90551 0x121c3c748a989ca 0x128c30b48ab8f02))))) (q (q (q (q (w 0x1a0436c865a915b 0xb3415246818332 0x22c611e8766915f 0x197c13286470cf5) (w 0x22ce34583508c8f 0x19360cc864d0cc5 0x9fe1a8827f109d 0x185a331c0610449)) (q (w 0x71c30c484f8bda 0x22de18e82f4916b 0x22e617a806705e5 0x15d245dc1e9043d) (w 0x91419c48bd83d2 0x23062f685d2917f 0x175a461c50f0ae5 0x151c41148c58a1e))) (q (q (w 0x17b430948c7902a 0x1fac2a387e69193 0x23362cb85b89197 0x233e0d7854b0a69) (w 0x892468c1b90a69 0xc0439f48d38372 0xc5419948d58606 0x1cec18087a491af)) (q (w 0x236e0f3822491b3 0x237639183150eed 0x237e1a2834b0a6d 0x1a064048681057d) (w 0x198e0f3866305ed 0x882470c7650025 0x22042dd48e383ce 0x23960e385ba9103)))) (q (q (q (w 0x6ac473c23d0445 0x3c413382a491d3 0xe441ca85ba91d7 0x1d9c243877491db) (w 0x23c6117833491df 0xbe2479c2f50f31 0x1b5c31e48f583e2 0x664002865911ef)) (q (w 0x23ee29c860691f3 0x85247ec4970c11 0xbec31348ff83be 0x18fc31e80049203) (w 0x18fe2ec86268c7b 0xcc227ac16709e9 0xad438e490385f6 0xc9c19c49058566))) (q (q (w 0xad43b049078496 0x176c31449098eba 0x243615b88fc9217 0x15e2487c19f0a55) (w 0x15ca488c06700d2 0x189c0eb89138af6 0x245e2918290922b 0x246603180650af1)) (q (w 0x16ba48dc2b50669 0x15ca48ec4010466 0x75c112491f8b22 0x248e22984ee9243) (w 0x24962ec82fb0c71 0x14ec493c4010b5d 0x24ae2c886349253 0x24b63d682b50fb9)))))) (q (q (q (q (q (w 0x22a2497c25b0b8d 0x11442fa48a989c2 0x1a8c36b86589263 0x176431c49338332) (w 0xb9249bc4c9126b 0x77c2b2493984b6 0x24f622584329277 0x88a49fc2c30671)) (q (w 0x141c2b34941847e 0x25162bd863a9287 0xe5c0ea494785f6 0x252e2a485b49293) (w 0xa424a6c19b0a65 0x15ec2da494f833e 0x1a8e36b86a292a3 0x14e429249538d16))) (q (q (w 0x255e36b869c92ab 0x18e24acc31d0c71 0x89c2d6495b8be6 0xe3c1c681d492bb) (w 0x25862dd87b892bf 0x258e3b8822f0ded 0x258a4b2c2030462 0x15f43154963905a)) (q (w 0x25a615b87bc92cf 0x16e24b5c57d0b59 0xaa24b6c5b5039a 0x17dc309496f84a2) (w 0x25ce29c861892e3 0x25d630981d10c2d 0x1a2a4bbc70d0025 0x23de1a8800511ee)))) (q (q (q (w 0x25e6129825911f1 0xaa24bdc6310bf1 0x9a417c497d84d2 0x260611385bc92ff) (w 0x18d24c1c2fb0c75 0x67c3f3498588a2 0x11e023835e930f 0x13ca4c4c38b06e9)) (q (w 0x2152278c4f106ba 0x114c2e844f384d2 0x156424f86129317 0x263e31c8776931b) (w 0x4a323c6470331 0x5ca4c8c0fb01fa 0x3840b949938236 0x265e13485d6932b))) (q (q (w 0x18224ccc30305c9 0x133c25b499b8bb6 0xe741d188f6933b 0xe4c1c48534933f) (w 0x268e18a83309343 0x16724d2c5cd0be9 0xb842e349a787ae 0x92c2db49a98ace)) (q (w 0x26b62be85609357 0x12ea4d7c5470b75 0x104447b49b18266 0x69429549b38832) (w 0x26de29c85ba936b 0xaf419a860b044e 0xe8409184ba9373 0x269e4d385b49377))))) (q (q (q (q (w 0x5d24dec3a10acd 0x4840b949bf80fe 0x14ec24b860a9383 0x271626784ba9387) (w 0x15c24e3c08d02e9 0x9a42e949c98b2a 0x14f41fe85a89397 0x16ec317859e939b)) (q (w 0x6cc13781c105ee 0x10c429885d10bae 0xdd41ad838d0712 0x16a24e7c50f0ae6) (w 0x71c29b49d187ea 0x275628789d38a5e 0x1ddc4ebc4cf0c49 0xd7c4ecc5d90be2))) (q (q (w 0x273c23b836f0ba2 0x1a42bd876913aa 0x15e42b983af075a 0x273e006850f0eca) (w 0x273c2eb81ed04dd 0x1c0a4e7c00d0a1e 0x35c06f847d093a 0x1754128829293ab)) (q (w 0x276e06f847d08a2 0xd9c4eec48d08cd 0x3fc06f89db0ece 0xadc4e7876d001a) (w 0x5ca4edc75d0e06 0x277e0bd87230246 0x1b844f0c07f02ed 0x276c3ae89d513be)))) (q (q (q (w 0x1d944e783770ed2 0x38c38149db89f2 0x277e1b38467094a 0x25d423f849b0ece) (w 0x278e3b6875d0bde 0x23bc4f2c0ed08cd 0x13dc4f3c76706ce 0x1db44f1877513b6)) (q (w 0x1d7a4e7c75d139e 0x11fc28149db85f2 0x17bc24d897493c7 0x27ae076817293d3) (w 0x1e4391806f00d9 0x26fc0ba84d10dc2 0x1744099856b09fe 0x11f427984510ebe))) (q (q (w 0x25fa037c4f70ed2 0x11fc03749ed83da 0x4cc0b980d708fa 0x13dc3b489ed0ebe) (w 0x1be4e7876506ee 0x6cc4f7c54b0a61 0x17442f8859f13e3 0x140a4f9c35d0a1e)) (q (w 0x1a541a889f587e6 0x192c27f8689099a 0x1c0c06e80d9000a 0x35c23e847f093a) (w 0x10dc3b587410ec6 0x13fa24ec4f70ed2 0x12740b949f7892e 0x1d941bb806f0236))))))) (q (q (q (q (q (q (w 0x1be4e789f30096 0x127628183f50ee1 0x13fc26787770b22 0x131c4fdc76913f3) (w 0x17bc4ba847f089e 0x27fe25684f893fb 0x131c500c4c909fd 0x23bc4ff8a038ed2)) (q (w 0x1c0a4fec06f13fa 0x25d42528a05932a 0x118a503c11b0bde 0x192c34486a90846) (w 0x1d8c07580e7000a 0x13e425681730e82 0x1d9c1b3811b0096 0x1db421b85bf11de))) (q (q (w 0x1d9c4fe8a0713e6 0x20fa037c9cf00de 0x1c8a4e7c47d01ae 0x189c26982fb02d6) (w 0x115422987770c4a 0x1da42e885d90be2 0xebc02f80690ad2 0x5da037c57b00de)) (q (w 0xd9c23349f380f2 0x1db423f89de93fb 0x17443b3850f12ea 0xbe24efc5ef13d2) (w 0x46c43e85d70ad6 0x275441f81730ebe 0x1bc27b83770ed2 0x27e450149d58eca)))) (q (q (q (w 0x13fa503c8ef1407 0x5043918a0989ba 0x1d9447789ff0ed2 0x30c2ea85f10eee) (w 0x1bc00989d5140e 0x7ba0a0c9df0eca 0x277e2eb857910fa 0x281e4c8837708f9)) (q (w 0x35c07889dd0e05 0x1d94009826b0192 0x277405e885493bb 0x1dd4503876706ce) (w 0x175422885ef08aa 0x1db40a0875d04d6 0x1bc00989df0a1e 0x27544f341418eca))) (q (q (w 0x4c135875d0eda 0x15a42e885d70bde 0x275603781410eca 0x275427b837513a5) (w 0x1bc0a085690762 0x1c8a037c35d0eca 0x13443bb8141863e 0x133c4c789d5899e)) (q (w 0x131c08d8994931f 0x1c0c3b389ff0ed2 0x27a44ba84a5089e 0xb2415349dd8bde) (w 0x133c27f49df8362 0x263e264898e93cf 0x27ec24b89df0e05 0x1bc00387651322))))) (q (q (q (q (w 0x5ec03b499189ee 0x1dc4370824d014e 0x14041f683f507ee 0x27642ea826f131e) (w 0x3dc23e802d0066 0x27e423f84970e06 0x15ec27b87691322 0x1bc004800706ba)) (q (w 0x27660d8897c9323 0xfbc34ac69506a1 0x50c161832893f3 0xbcc17c85f10546) (w 0x27642b585d5006a 0xa9a4fdc99704d2 0x119c15580d70362 0x1b82503c5d90c12))) (q (q (w 0x26544df870302f6 0x1c501811b0292 0x1d7427c89fb0012 0xd9c47789e50ece) (w 0x27743ba89910ece 0xec20a4c76d00de 0x1dd24c8c35d0eca 0x27762e885ef140e)) (q (w 0x23bc4ee89e50eb9 0x264427b876706ce 0x5242b485d10bde 0x52603780070eda) (w 0x17c42cf81b513dd 0x5241ae850f0ba2 0x14ec292406f80de 0x264607681768293)))) (q (q (q (w 0x14024eec0e308cd 0x7b443e49fb899e 0x281e1b389e49407 0x282e137800d03dd) (w 0xa4a506c3ed07c9 0x1d82071c0e3056e 0xbc40f74a0f9372 0x284e12583389423)) (q (w 0x140250ac47f0c31 0x11fc27f4a1787ea 0x286e1fa85ac9433 0x174450ec5d90c49) (w 0x28644ba4a1f8eee 0x288e23f84fc9443 0x14ec2d44a2592ea 0xfd45128a278eea))) (q (q (w 0x1db43b88a1f0b96 0x164c2bd8777099e 0x1d94037835f0b2a 0x287c50e85d4943f) (w 0x16543bb857b099e 0x28763b2806f06be 0x14aa50fc13305d1 0x289616582a30336)) (q (w 0x175c2bc80671421 0x28a608d89ea9423 0x1d7416689550c29 0x172c4ba84a91452) (w 0x28ae282876d0ece 0x1d72516c9550c31 0x1dd45158a251452 0xd9c50885050292)))))) (q (q (q (q (q (w 0x1da426384f70ece 0x1dc41eb83cd143a 0x1bc1af85930eda 0x280c5054a118eca) (w 0x14bc29880390366 0x175c2bc85f90a9e 0x1654508850f0ba2 0x1d94037835f079a)) (q (w 0x2846200850080df 0x274250ec57b13a1 0x14344aa4a2f8a76 0x1ac416a86b70c32) (w 0x120438183510d26 0x289a518c4850912 0x133c31285d912ea 0xd7c1fa85950eee))) (q (q (w 0x13dc212846b0ed2 0x1db4037857b0eca 0x28c44774a278ee2 0xedc1b3846308fe) (w 0x16fc3b587410ec6 0x1db4037840f0aba 0x1b42518ca270ece 0xd442f486930d62)) (q (w 0x181430583fb0502 0x279c29d89cd0b52 0x1da44ba877511de 0x10dc21384470896) (w 0x1d8c5138a3106be 0x15ec2df87650ed6 0x289e3b8876d00de 0x1492518c1c9054d)))) (q (q (q (w 0x5b425e4a338a0a 0x3ac073899f07d6 0x1dd4231848b08d2 0x1d043b1836712ea) (w 0x111c21b840f0ed6 0x1d9c21387690896 0x289c2c9835f084a 0x289e3b6806f0eca)) (q (w 0x186251ac0c10549 0x153c2988a378386 0x28ee0d985309473 0x111c4ba4a3d8a9e) (w 0x28fe2ca85ed06be 0x12da347c68f06a1 0x279c3bb4a418736 0x28fe3b2806f147e))) (q (q (w 0x28e2521c0ed0525 0x143c51f8a4588fe 0x153c2974a3f944e 0x143c207846306c2) (w 0x1d9c522806f144e 0x1bc51f87690852 0xdd251fca270a1e 0x291629785310072)) (q (w 0x11dc3b388ef08c5 0x274c1b0806f081e 0x1be513850f147e 0x18d2513c5470c25) (w 0xfd45114a3f8bda 0x29261638760948f 0x22d2525c36108f9 0x132450c4a4d88e6))))) (q (q (q (q (w 0x28fc528c975149f 0xfd44fd87770bda 0x1dc403784f70ed2 0x29562648a1694a7) (w 0x14344da801d0a55 0x1a4c35886b70cd2 0xfa4242848106a2 0x1dac3a0876309fa)) (q (w 0x13f24dac3f506ce 0x13245234a5787ea 0x1ddc2f68a3f12ea 0x29660708702948f) (w 0xea24ffca5313fd 0x20bc1f4869d00a2 0x12041a8868b0dae 0x1d8c1fa89e5090a))) (q (q (w 0xd9c3b8855d0ed6 0x9a4512468b8eda 0xa8c1818a488d3b 0x46c515819b05ce) (w 0x26d426484c70a56 0x1a2c3ae869d0ebe 0x15d428281d706ce 0x27fc3b483ab0ae2)) (q (w 0xd7c1db855d0b7e 0x1dc452987670eca 0x1bc523876d00de 0x1a4c1a8468b8ee2) (w 0x26d628285d08d3b 0x14ec42585250bb2 0x28962fc85d093ff 0x28ae29d83670a49)))) (q (q (q (w 0x27ea523c3f513c5 0x7fc2c64a4987ea 0x16bc249848f14a7 0x1dac3b185030b52) (w 0xedc3b883f50a76 0x1da4524855d0eda 0x296e3b8877509ee 0x1ac435b850d0a49)) (q (w 0x122c24183510d26 0x1d043b1836713fe 0xedc2ae85bf0ed6 0x1db43b887750a76) (w 0xd7c3458a5b0ece 0x100c2dc44838eca 0x1a2e2a285248917 0xfdc349c07f07cd))) (q (q (w 0x48c0a0875e93ff 0x1ddc31d81750266 0x100c370807f13f6 0x1bc4b683ed07a2) (w 0x506241876506be 0xfa252dc9550b69 0xfb420186e100fe 0x13dc3b3836714b6)) (q (w 0x296e1d585710a0a 0x1da24a9c95306a1 0xd7c241814114b6 0x5063b6806f0eca) (w 0x27ea241c3330ec1 0x17bc5104a5b87da 0x12ea510c141099e 0x113c4ba4a5d8252)))))))) (q (q (q (q (q (q (q (w 0x1bc5108777147e 0x119a510c1410bde 0x11fc252870301c2 0x25564aa861294bf) (w 0x13dc3b3836714be 0x17442828a210ed2 0x28860a0876d0bde 0x25b452fc3ed0a05)) (q (w 0x1386270863494c3 0x15cc2b8806b0761 0x133c31a877694c7 0xe6c2b84a658992) (w 0xd9c515882f0a0a 0x28ac53087709457 0x1dd43b388ef0eda 0x1dc2510ca2100de))) (q (q (w 0x35c23e4a2b9492 0x299e264850094c3 0x28ac534c7770c6a 0x29a2535c77107ea) (w 0x29ac4b683ed13f6 0x28ac52d896c94d3 0x1da453485f10eee 0x1bc0a08a2109ee)) (q (w 0x288618d82f48283 0xf9252dc1d10671 0xd9c4174a6986ce 0x29b617581ee94d7) (w 0x291447785390c09 0x13dc537c7750eca 0x17bc03587650762 0x230c2e885d906ba)))) (q (q (q (w 0x504037850f0ae2 0x29ce18182e294e3 0x14bc52284711471 0x29b431d8a250a9e) (w 0xf2c46185d700d6 0x15c43b28a7106be 0x5060a0806f0a1e 0xfa2538c5470b69)) (q (w 0xacc19a4a7586c2 0xa9401a82a294ef 0x29ee173875e94f3 0x144a53ec2c70c2d) (w 0x2ec06945138696 0x10c61a4843094ff 0x10d21bac34506e9 0xd1c1d844358692))) (q (q (w 0x10ce1a484328763 0xeca1bbc34506ed 0xd1c1da43b3868e 0x216e1a3885a876b) (w 0x24f24b1c32b12c5 0xd144c4493d8692 0x25ee229897a9313 0x15020f2c18d03c9)) (q (w 0x14742f445418a32 0xdb619e836c8bd3 0x150a1d4c33f0751 0x14642a245438a32) (w 0x17ae28e85ea8a8b 0x9922f3c51d0bcd 0x63c1314265831e 0x9860c7826084c7))))) (q (q (q (q (w 0x163a0d2c18b0349 0x146c2c5458f8a36 0x108e1a084228b17 0x108220fc341083d) (w 0x6340f144218682 0x6a60c581a883c7 0x142a0d3c18b034d 0x644284450b8322)) (q (w 0x14360c8850c8a13 0x19e24efc0f513bd 0x1d643404679831e 0x267e19f899e8d03) (w 0x22024d9c3411365 0x12244ee4881868a 0x1926324800493bb 0x12325c64b0009))) (q (q (w 0x190c00246418c82 0x1632280048c87 0x662322c6590331 0x19740cc46598cb6) (w 0x197632f81988cb7 0xd420ccc6610331 0x1a441a8465f8d1a 0x198636b86b286a3)) (q (w 0x1992346c6d70d2d 0x1b5c33546658dae 0x1a4636c86c48cd7 0x1962320c6d90c81) (w 0x1b6432f46598db2 0x190e36a86428cbf 0x1a3a32dc6d50cb5 0x1b3435a468f8daa)))) (q (q (q (w 0x199e36686668d2f 0x1972002c6cd0009 0x1b341a8465d8d9a 0x1a9e35886a686a3) (w 0x1922357c6b10d5d 0x1ac434e46498d62 0x194634486508d3b 0x19c232bc6890cad)) (q (w 0x1a2433f46718d12 0x1a1634486848cff 0x142a325c6890c95 0xd0c284450b8686) (w 0x14361a1850c8a13 0x1422285c5170a15 0x145c28645098a2e 0x1a261a585108a1b))) (q (q (w 0x4a358c44b1349 0x1d2400946b38696 0x1b163e480128d6b 0x4a366c7cd0025) (w 0x1f5400946d58fb2 0x1b6639680128daf 0x4a396c7dd0025 0x1bac00947498fa2)) (q (w 0x11a40b683ea8f93 0xe8453447cd897a 0x29a62ce896c934b 0x12f2540c0df0525) (w 0x2a160998a838742 0x12da543c3010661 0x31c2e94a898742 0xf5c2dc4a8b8862)))))) (q (q (q (q (q (w 0x2a3e29f8850951b 0x52a548c06703e1 0x2a5617a8a9380ce 0xb9233ec6490cf9) (w 0xd9c2314a978242 0x2a6e2cb896c9533 0x175a4c5c4491315 0x78a54ec5d30896)) (q (w 0x16742da4a9f826a 0x1dbc4d687709543 0x19bc54f863c9547 0x7e41e2869d1166) (w 0x12f4027836906c6 0xf942b08567096e 0x1d043b1876b07ce 0x39c3254a9f8742))) (q (q (w 0x1932552c17701d6 0xd8c47b4aa78626 0x103c4da4aa986d2 0x2aae2828560936b) (w 0x1ae2556c0c10861 0xcca557c50b0c96 0x89c19a4ab1844e 0x20fa55ac5b91567)) (q (w 0x192c3544ab781be 0x2aee20785d49573 0x182255ec1b312f9 0x151c4d34abf856e) (w 0x216612888589583 0x151c561cab10b75 0x2b1e18e863a958b 0xa8a564c07f1321)))) (q (q (q (w 0x10744cf4acb8382 0x2b3e25c84bb159b 0x5ca568c57b0c49 0x15ec4ae4ad381be) (w 0x2b5606b817292bb 0x18e256bc2fb0665 0xaac19c4ad9863e 0x2b76018801295b7)) (q (w 0x5d256fc69d0d7d 0x1a743644ae18246 0x2b961008ae38b16 0x150632c86bd0a81) (w 0x2142573c11b137d 0xfa2574c5890b0e 0x15f42d44aeb86ce 0x2bbe2f9897495db))) (q (q (w 0x2bc62f9859b0c69 0x185a579c5471489 0xc0c1994af58bb2 0x2be62fa863495ef) (w 0xf9c1b4804f1365 0xe8454f8567105e 0x2a7e1fa87410ed6 0xfaa57dcab10b6d)) (q (w 0x4d45544afd80f2 0x94420782e508c6 0x7842828a9d0ba2 0xbec2b2856106be) (w 0x18e42bd85970ebe 0x13342228a65131e 0x1d8c3b587650992 0x263e1d085d90e82))))) (q (q (q (q (w 0x2bfe2b081f90b1d 0x1a3c28286c70ace 0x10441f983ef0ba2 0x263c25b84fd081e) (w 0x1ddc3b1876b0742 0x2bea4c7c5d90b42 0xbec19087610a96 0x1c8c26485970c76)) (q (w 0x15ec5554afb89a2 0x17c42128a650ba2 0x2aae3b28afb06be 0x18ea580c9530841) (w 0x13f24eac4c913aa 0x2c0e23184b707ba 0x20bc1b6c01f06d9 0x23da582c3f507ce))) (q (q (w 0x141c2b04b078112 0x15ec2c8876f0742 0x2c2e19887609613 0x2c3627484eb06bd) (w 0x29042b84b0f8c76 0x504287840f1483 0x20bc29085a89623 0x1dbc1d08561160a)) (q (w 0x121c249857b00de 0x2c4e32686ca960b 0x12f24c2c44f1309 0x1a641b649a99352) (w 0x13ec32f83e707ca 0x11dc4e94b158926 0x2c662be8624962f 0x5ec3b0882d10f5)))) (q (q (q (w 0x125c391870302fa 0xfd4280850309a2 0x162a58ec7751637 0x2c7e31286290402) (w 0x5cc0ba801b159d 0x1b840bd87230246 0x1d043b5850107ee 0x162e363858a959f)) (q (w 0x2c861b785490a5d 0x1c0a591c0890c95 0x124c2478497159e 0x2c52567c4ff0eea) (w 0x1644584876f0742 0x132c26687630ed6 0x2c2624384cf0eee 0x1b84592c07f10bd))) (q (q (w 0x1ddc4ea817b0ebe 0x1c0c2688723099e 0x1dd45848775092e 0x2c2658e8771159e) (w 0x5ec0bf8a0f0e05 0x140c1f683f70dc2 0x2b3c26887230eea 0x283e5848b1d0ee2)) (q (w 0x2b3e3ba8b1b0ee1 0x298a584ca170ee1 0x1a942104b1b86b2 0xfbc25d8351025a) (w 0x1dac1d08a890a02 0x143c5904b1d8ec6 0x271405a8420964f 0x143429283dd133a))))))) (q (q (q (q (q (q (w 0xd4434e86a50d6e 0x18942fe850107de 0x1ddc2bd87630ed6 0x1bc593876d0b22) (w 0x121c2478b1d0ede 0x16d2210c7730926 0x25b258ec38d0712 0x10842808b2987da)) (q (w 0x1dd450788ef159e 0x16e41c985b68843 0x2c9e593806e9657 0x89c12783350ec1) (w 0xf9c1b683e4965b 0x143c58d8b1086db 0x16ea588c4ad0eca 0x165c3bb4b1b849e))) (q (q (w 0x10dc21e835f0c4a 0x13fa597c57b0eca 0x1341f544218842 0x844cf863d0976) (w 0x1adc28684670a56 0x13f41f7869d1166 0xd9c58184110832 0x6c1f54b318eda)) (q (w 0x1dba1b4c36908ce 0xdbc1d08b33908e 0x14e429d876d162a 0x13ec2438b050b52) (w 0x1dac249865f0d32 0x15ec26584cd0ec6 0x12c405881728d33 0x2c1409684bc960b)))) (q (q (q (w 0xf9c1b5804f0c96 0xe842b28b1507ca 0x1a643b885910ede 0x133c3bb87410af6) (w 0x124c34a84fb090e 0x132c26687630ed6 0x2c1628785708d33 0xb9c171813504c5)) (q (w 0xaec15a819903ea 0x1d7c3b083310666 0x18ec4ea82fb0642 0x1c8c26487410d32) (w 0x23bc267877709a2 0x19ec34e8a0f0ee6 0x1dac3ba849306a2 0x108426584cd0ec6))) (q (q (w 0x182c14085e88d33 0x2cd621285d0962b 0x15842828b211555 0x15ec593876f0742) (w 0x14d2555c4cf0eee 0x24241b78b278366 0x17c4304835f0a96 0x18ec53283210bb2)) (q (w 0x1c8c26487651556 0x133c3bb8afb09a2 0x1a6450787730eea 0x2cd2555c421159e) (w 0x2c543024b358be2 0xa141908b0a962b 0x18242ec85e90c72 0x5ec3814b378eee))))) (q (q (q (q (w 0x2cdc0bf8761057a 0x14841f283f70dc2 0xde41a886cf162a 0xe842b08b3506be) (w 0x16442cb876f0a22 0x1d8c3b587650af6 0x132c26684c90ee6 0x133c3bb84d10e46)) (q (w 0xfb44c045218eda 0x181429c85030666 0xbec19085d90ec2 0x2aac290863b14ca) (w 0x1c8c2648775159e 0x1084267877709a2 0x20ba290c699141e 0x2cca4c0c463095e))) (q (q (w 0x1dcc3b6850b153e 0x1d8c3b5869d0d6e 0x1b3c58a853906ce 0x26041b0836306a2) (w 0x133c26687630ed6 0x263c53746cf8996 0x142c35b869d06f2 0x1dbc1d085610a0a)) (q (w 0x1d8c3b5857b0b22 0x133c3bb84cb099a 0x1b3c3b8876d0ee6 0x108434c85210ece) (w 0x2c9a4c7c775141e 0xd7c2a58909163a 0xc842ec85f10c12 0x1d944c7863b14ca)))) (q (q (q (w 0x2bec26887230992 0x1db426787770ee6 0x14843b386cf0ee2 0x1dd450784210d32) (w 0x16442b2876e9213 0xbec53d498f8af6 0x13c4c7863b13aa 0xf941f583f31366)) (q (w 0x118c25784b106d2 0x1b3c3b8890906ce 0x1d043b585210ece 0x1ddc26684c90eea) (w 0x1a645078421099e 0x14861b785348843 0xfaa34cc1b3054d 0x1a5432583a5010a))) (q (q (w 0x3ac28183f307de 0x1d8c3b585910ede 0xa340d246cf8e82 0xfa4294860b002e) (w 0xd441f9853f070e 0xe1e3b1876b0cce 0xc4c3b0817d14b1 0x14fc13e869d0332)) (q (w 0x176c4cd86050c4e 0x1c8c1c386a50846 0x1b3c3bb84dd09b2 0x1d043b1876b0af6) (w 0x118c23380b10876 0xeec1f2466786ce 0x93420446cf877e 0xd6c1ae85b50b6e)))))) (q (q (q (q (q (w 0x1764302853915f2 0x192a484c7750c6a 0xfa41f280510036 0x118c0588b29131f) (w 0x1d9c1b388ef08ce 0x14fc34a87630e82 0x24243bb85db0c0a 0xe1c35284230b7e)) (q (w 0x10ec05886670d9e 0x1dac1b3846308ce 0x132421087750ec6 0x16ea1c3c8ef0ece) (w 0x1b84126853f8a96 0x108a333c3ed0eda 0x1dd623184670162 0xe1e1c383f70ccd))) (q (q (w 0x2c4211898f0d51 0x211a333c46308ce 0x140a484c06f0a92 0x1dba1c3c8ef070e) (w 0xd841ee89090ac2 0x1adc351850b0eea 0x1dac1f9869d1166 0x1dcc2bd876d0ec6)) (q (w 0x26ce1e683b29213 0x199a507c3f30d39 0x1dd2537c3f306c6 0xde41a8495392a6) (w 0x1dd420786a50282 0x1dcc3b1876b08c6 0xd7c213814094f7 0x1ab426f4a9f8eca)))) (q (q (q (w 0x103c2e846ad8d1e 0x2b3e1fa85029557 0xe1e47783870939 0x2bee2c983ab0ae1) (w 0xfa41f280510751 0x2c9e27b8768962b 0x294a1c3c3870842 0x294e2d485af078a)) (q (w 0xeec2b04b338a76 0x19343604b37878a 0x2cee1d58a9e9673 0x2c7a1c3c38709fd) (w 0x140259ec69d0d92 0x13dc4774b3f87de 0xe1e1c384210ed2 0x10860a383af098d))) (q (q (w 0xf9a5a0ca7f0231 0xd642cf4b438736 0x14c25a2cb0500de 0x131a5a3c537071a) (w 0xc7417b4b499326 0x18e42e682f49697 0x1644434892a969b 0x2d3e04288f690d3)) (q (w 0x143c58283cb14c5 0x2d462e5863694c7 0xd7a5a9c27305f1 0xe544444b5586e2) (w 0x4fc17b4b578722 0x181a5adc1ed16b3 0x103c2314b5d8b46 0x2d86300862896bf))))) (q (q (q (q (w 0x15c25b1c8470ed9 0x161c2d44b658b3e 0x152455043f187e2 0x35c0bb4aa186b2) (w 0x2be62cb8af896cf 0xa8a5b4c5d90c11 0x15244444b6b84d2 0x2dbe492833096db)) (q (w 0x13742804b718c12 0x2dd6155833096e7 0x14025bbc5d90c29 0x2b165628b7987da) (w 0x2dee32d866d03c9 0x2cac4d582270905 0xbec1d5835f0aa6 0x24ac31d85710be6))) (q (q (w 0x22ca241c7650b22 0xeec5becb1512ae 0xfd4535848506ce 0x2b7c2a14b7f887e) (w 0xe0c26a84d915bf 0x2e062d485010a06 0x2bd25c1c2c70671 0x18aa5c2c6290556)) (q (w 0x9d41544b878616 0xfd456087709713 0x11fc30b4ac187da 0xcc427f82ab1717) (w 0xaac59685bc971b 0x154c30986190c5a 0xfdc23f87710dc2 0x140427f83ed07ea)))) (q (q (q (w 0x2cb645483870992 0x11a25c7c1c90b6d 0x2d3a5c8c41b01ce 0xfac20983f307de) (w 0xda45c8846307ca 0x126c1af4b4f86ce 0x116c2e0449b893e 0x19844ab8509162a)) (q (w 0x1204242861f1166 0x2e042c385030a02 0x46c502449f87ea 0x187e26382d50b0f) (w 0x112c5228b8f0ad2 0x289c4b8861906b6 0x255e3b387650a8e 0x281626a848109f9))) (q (q (w 0x1dac4ab849f0ee1 0x1ddc2ae85fb0ec6 0x13dc3b383870a3e 0x291224fc7730ed2) (w 0x16d24abc52f0716 0x11fc2b48b9394be 0x129c252835e972b 0x12942c384c6972f)) (q (w 0x17dc30a4587888e 0x3b4381875d059a 0x103c2324b9981c2 0x161c5cc8b499692) (w 0x151c23f84f70ece 0x1d942a38957172a 0x11fc24e84f7070e 0x2c1a24ec769093e))))))))) (q (q (q (q (q (q (q (q (w 0x2d3c1f58481010a 0xfbc1f983671722 0x2a9435083a8893f 0x127c1ef817500aa) (w 0x1d043b1876b07de 0x1da427b87670aba 0x2c5426c85008b0f 0x21404486430d3e)) (q (w 0x1d043b1858707d2 0x1d9c1b38b910aba 0x161e3b6876909ee 0x12763bb8773093a) (w 0x23742718a1912e1 0x1b841278761158a 0x13241f683f70b76 0x25c2271c3870a8e))) (q (q (w 0x23762a38a2708a6 0x20ce22783d11065 0x13242718a2311b9 0x154c4b844e3870e) (w 0x48417348dd86b6 0x13242718b0892e3 0x1dcc3bb849d0b0e 0x72430c449d8ed2)) (q (w 0x16442a384e38b6e 0x288e16a86188b0f 0x12143818a530a72 0x1404281843f0912) (w 0x2b1630e87630ed6 0xfd42ae84f70ece 0xe1c2c38b078ee2 0x2e562ca835e969f)))) (q (q (q (w 0x11fc2c885471725 0x2e6652387709727 0x2d3e1c38b4f1726 0x2c1a5cdc2d30c31) (w 0x291c1c387690906 0x2d3c28984830ee2 0x120e24e8769070e 0x120a583c1c91655)) (q (w 0x1da43b2849d165a 0x237427b8a448907 0x1dac5c0449d8a8e 0x15f428f85fb0ec6) (w 0x151c27b8956969f 0x2e7627b87669703 0x78c2f182570b85 0x1d043b586710c9a))) (q (q (w 0x2e862f08624973f 0x7d45cf869509aa 0xe7c4e685630b5a 0x2a8c1fa857d074a) (w 0x141c3b1876b0ee2 0x127c1f24aa38ede 0xe6c30f449f86ce 0x17642e0840f093e)) (q (w 0x149429c86190c26 0x1d043b1876b06ce 0x1db42838387173a 0x2e7e4c183308c3f) (w 0x2e8e22f80e7131d 0x1d9428a8a39070d 0x1dbc3b9861f0906 0x2e6230fc7690906))))) (q (q (q (q (w 0x2e061c387651702 0x840d286490cd1 0x2e444f28467074a 0x1dac1b3849f0a56) (w 0x2e6628387410ec6 0x11fc5c0876d173a 0x14543b487730c3e 0x187e241876f0eca)) (q (w 0x2b0424e8b4f0ee1 0x1dbc3b28515070e 0x1afc345449d8eee 0xe7c24284810d3a) (w 0x1dac1b3849f1732 0x2e7428387410ec6 0x12743b68aa30b42 0x1dbc3b983870bf6))) (q (q (w 0x2cb42648a190eee 0x1da43b284830c3e 0x12761d589c88907 0xb2c38189dd0eb9) (w 0x30c139449f85aa 0x18aa30fc2f305ee 0x192c35049c98b4a 0xfa458a80850112)) (q (w 0x78a4eec3671722 0x2e3a551c6450cd6 0x2b0630c85d915a2 0x133c3bb8547144e) (w 0x2cb61c384830eee 0x2cb43bb8a2b0905 0x2d3e2ec8974965b 0x1d8c3b58437167a)))) (q (q (q (w 0x2cf25c0c55d070e 0xcd420a82ab15ea 0x93c1cd8761133a 0x164c2dc8571044e) (w 0x1dac3b28b8106be 0xfb4267855d0ec6 0x1dc43b983ef07e6 0x27ec1fb86e107ea)) (q (w 0x1dc446e8483070e 0x2cb428989fb07ea 0x2bd62418777070e 0x1dc41fa855d1589) (w 0x2b1657a83870b0e 0x2e7a2c3c587070d 0x14d41b7835f0b2a 0xaac16881c30ec2))) (q (q (w 0x1324577854f0c32 0x161c3b88a170eca 0xe1c57a8ac50ece 0x2b1616586188b0f) (w 0x2cb62bd85a90a72 0x138a59ec54f1589 0x170a271c5910aaa 0xcc40cc8279122e)) (q (w 0xaac1688761046e 0x1d7434e85390c32 0x2cb44e685ad0b52 0x1d043b1876b0af6) (w 0xb9a48bc4e30ee2 0xe8c259866b03ca 0xd94415882f0d86 0x186429c8a530b52)))))) (q (q (q (q (q (w 0xcc419982ab046e 0x132c26687630ed6 0xbec190876107ea 0x245c4ea863b0ebe) (w 0x1764271877107ea 0x132c268872312ea 0x18742ae84c9099a 0x1dcc2418af5070e)) (q (w 0x2c222c3c5870eda 0xe1c57a858709c6 0x161e17d8b0a89c7 0x1dc4335c3f515d9) (w 0x160c47b49178ede 0x15841b5836500a6 0x1db428385250ace 0x10744e289170a8e))) (q (q (w 0x1d8c3b58a89082a 0xe843b983870e82 0x14e424184cf0ede 0x15f45c78770922f) (w 0x18642ec86250af6 0x133c3b783870c26 0x138c3bb89170906 0x2bd62a7838694a7)) (q (w 0x26a40f0841d0c95 0x132c4ea86950ebe 0x1d043b1876b099a 0x26a62b0857b0ace) (w 0x1924337813303c5 0x2a2425d841d00a6 0xdac1b281f91352 0x141c29285670ac2)))) (q (q (q (w 0x1d043b18af50eda 0x138c3b783a10ee6 0x2cb629c8a530906 0x96c3ae82c71615) (w 0x176415585c305b6 0x27543af86130c32 0x141c2b085670af6 0x14543b98a390eda)) (q (w 0x138c3b783a10eca 0x2cb41c38a530906 0x1d9428a8a388ebb 0x276a4eac38709c6) (w 0x17642e1825105c2 0x159c08d81d70c26 0x27543b685070976 0x1dcc1c38b2d0eba))) (q (q (w 0x120c271876f0742 0x105620a8acc89c7 0x138c3aec47f13cd 0x291c27149d58906) (w 0x276c5c9877093b7 0x27543bb84e3070e 0xfd4444877093b7 0xfb42dd4a5387da)) (q (w 0x20bc1f28771159b 0x14bc29883610382 0x2bd43b289db0a2a 0xe844ed876e9617) (w 0x26224edc4831616 0x11c42974b0b806e 0x165453284fe965b 0x120c23f87650936))))) (q (q (q (q (w 0x138c4ea87770c1a 0x105c54c4a65870e 0xd944d484fe9703 0x141c3bb852506d6) (w 0x29943b789170742 0x1db45c087670a72 0x1dcc241847f13b6 0x294c281491789c6)) (q (w 0x138c23f89d50eee 0x28642714917922e 0xdac1b289a889c7 0x26a2529c5070742) (w 0xfac29583f3003a 0x1ddc2718a5307ca 0x1dbc1d0850713aa 0x120c4ed876d122e))) (q (q (w 0x11b40a044838ee6 0x211c287838b12ae 0xfb42dc446d8eca 0x153459d8b4489c7) (w 0x26a621785d6922f 0x15340378a63147d 0x22a451f49d58eca 0x294e3b2806f13b7)) (q (w 0x140a532c3911541 0x9a417a4aa18912 0x11b41bc8b309677 0x1d8c3b5855d0282) (w 0x103c24185bf0e82 0x2c9a1bcc47f1606 0x2a643b64b038eba 0x2a7c20783ab160a)))) (q (q (q (w 0x2cc63b4814100de 0x14441b38b5f0ba1 0x1dc42a38b458eda 0x1834598876f0cd6) (w 0xe1c3b28539072a 0x1d9c241875d08fe 0x13543334b319606 0x2d7e1fa836714ae)) (q (w 0x103c0a084a714b1 0xd9c23f846308ce 0x120c1c3846d0eda 0x29665988b030ece) (w 0x281426c8a6f15bd 0xfd43358b5f14ae 0xf74597846294df 0x15ec484856109aa))) (q (q (w 0x278c1f683ef0b6a 0x1db453289570a0a 0x1d9c23f85bf0eca 0x199a532c76f0eee) (w 0x13544a94667940a 0x199c1f983ef09fe 0x29bc3b88a6506ce 0x1d9c5988a590ede)) (q (w 0x1dac3bb875d1606 0x16fc2fd87410ec6 0x199e23f83870906 0x126c2ca8a01147d) (w 0x199c1c3847f0eca 0x103c54c475d8906 0xe544ea81410eda 0xde24eac76708fe))))))) (q (q (q (q (q (q (w 0x1db41b3847f1302 0x199c25689d508da 0x1d743b38483070e 0x132449587709303) (w 0x17b44ea83791302 0x1d9c2418667070e 0x127a1bcc4ad0eba 0x1854236876d06ce)) (q (w 0xde43b48a53072a 0xe1c2f6875d0ece 0x161a1bcc4830cce 0x2864264863905a2) (w 0x17b457a86150556 0x11b62418667070e 0x11b4288846b0ba1 0x199c1c385ed0eca))) (q (q (w 0x2d1224fc3790906 0x1d9424f876708da 0x199c1c385ed08fe 0x25421bcc3790906) (w 0x133c27e862507da 0x151c51385d908db 0xde41c38a570ee2 0x15ec588449f899e)) (q (w 0xfd433585a90ede 0xe1c29c85470ee2 0x2c222c3c4cf0906 0xdec1f24667944e) (w 0x10e405a8b0107e6 0x2a242c1875d938a 0x15ec588876f0742 0x1dac33385d90c4a)))) (q (q (q (w 0xe1c24185bf0ec6 0x127e24f84cf06f2 0x1444333caab1511 0x28ac3bb45118ede) (w 0x14941ee850092a3 0x12dc1cd85710a0a 0x14440a0806f081e 0x120c3b289510aa6)) (q (w 0x127c3b684cf070e 0x2902037c5390eee 0x5060a0840f0b92 0x1dbc1d0875d1511) (w 0x154c1af83b70282 0x18942bd8a170ee2 0x1d9403785d90bde 0x120c2df87630ed6))) (q (q (w 0x1ddc4f384cf070e 0xf76524877680df 0x120c2678b070281 0x10e41bd8b00893f) (w 0x16f2288c4fd07ca 0x2d428883ed0392 0xe845448583138a 0xf743b8849f0ede)) (q (w 0x18642ec86250af6 0x1d8c3b5806f0c26 0xde41c384830b7e 0x1a72037c777099e) (w 0x12dc2428481073a 0x174435b840f08c6 0x14142df855d0a1a 0x13400e88f6873b))))) (q (q (q (q (w 0x104420c83f307de 0x2a244d289c507d6 0xf761b384cf0742 0x15ec58485530281) (w 0x1dbc1ce85d90c4a 0xd9c292852907ba 0x1dac29c85870eda 0xe1c24187410ec6)) (q (w 0x184c1c34141899e 0xc3c574439d86f2 0x122438182d30ec2 0xfd452b8a05090a) (w 0x1dac30c849f0ee2 0xde41c387410ec6 0x1764312857b0c52 0xf762678141073a))) (q (q (w 0x11b42da845b1419 0x1dc426786250af6 0x1dbc1d08a890afa 0xe742ec862507ba) (w 0x1ddc0378141099e 0x2bea0a0cb2700df 0x1db454f83671466 0xe7629c85470aa6)) (q (w 0x2c541b389170ed9 0x2814242868f0d3e 0x1dc41fa8a5707e2 0x1d8c3b5855d073a) (w 0x1bc3b48777070e 0x14e40a087670906 0xe7618783308283 0x19ac1eec5550ee1)))) (q (q (q (w 0xe1c29c81410ede 0xd9c5b141418eee 0x2b0430943f186c2 0xe1c0a08a170ee2) (w 0x2d7a0a0c77706f2 0x1dbc48b876d16fe 0x1d8c3b585a10cd6 0x1d9c3bb85bf0e82)) (q (w 0x1da41c3814109ee 0xf7429c848300de 0x121434743dd870e 0xfc458a8a7b0d3e) (w 0x16fc3b1876b0aba 0x7ec187864c87e3 0x176416986270ec2 0x1a5438186130c32))) (q (q (w 0x29bc1c185ad0912 0xfc43b7866b0afa 0x1d043b1876b07ea 0x136426a85bf0bf6) (w 0x50427b87670eee 0x120c0378769070e 0x1c0a1f8c3dd06f2 0x1864281848905aa)) (q (w 0x1da427b876707ba 0x1046037838706f2 0x1dd41b389090b69 0xfcc27d83510d4a) (w 0xfc43b8841107da 0x136427b876707ba 0x1d8c3b5814109aa 0x1bc3b487770b7e)))))) (q (q (q (q (q (w 0x165c51f406f8906 0x50621388a906be 0x1bc1eec5ed12e9 0x1be1c3848306f2) (w 0x19221bcca8b0ba1 0x164c1af4387815a 0x10462cb8b9687e3 0x19d222dc11b02e9)) (q (w 0x17aa236c23b0cb2 0x9ee2e085c704f6 0x2a92241caf106bd 0x13ba24fc175023e) (w 0x8dc326451186b6 0x196618e82f28b0f 0x179a33ac2770cf1 0x18e22f3c69d0da2))) (q (q (w 0x11042f3469f89ce 0x18941fd86d1850a 0x17bc2e847038c56 0x18923aec4250e83) (w 0xd7a368c62b0da2 0x1d962c88b57130a 0x26aa3b5c1c90b75 0x9b417c476d8a96)) (q (w 0x98633d82608edf 0x17123bbc4470869 0xd7457c49098bb2 0x25462a78a22922f) (w 0xcd24c0c35d0b35 0x169e281860b0b4e 0xbd24c2c41708c9 0x94415149a590fa)))) (q (q (q (w 0x18d4419861293ab 0x28362d88634940b 0x165c2da860d0c69 0x10ce06384329457) (w 0xce2519c2d10c31 0x11442fb4a41844e 0x1d252cc61514a7 0x25cc2d74a65879e)) (q (w 0x29be09484b892e7 0x29ee01a80c10025 0x13443c8831f0e49 0x79c17b4a8b899e) (w 0xf0c221827e953f 0x55e0ac815703fa 0x140a0acc3010665 0xaf43c741fd87ee))) (q (q (w 0xf0e0f482f884ff 0x15e2221ca090e49 0x75c1104aab8a1e 0x2b7e24b878e9583) (w 0x192a574c2bd0661 0xe72578c12b025e 0xa04314439d8576 0x191257ac30f0662)) (q (w 0xae41984af98452 0x100c4664b0385fa 0x2c1e1148198919b 0xbda584c3f70dc5) (w 0x111c2e84b118286 0x71c10f4b2788a2 0x2cc618f863a965f 0xbda5a2c0910445))))) (q (q (q (q (w 0x143c5934b5f83d2 0x2dfe0f9822496c7 0x14c25c7c0e102ed 0x15ec2714b93835e) (w 0x2ab62238aac89c7 0x15e42b983cd0761 0x2e7613682f49733 0x2d8c4ab839506bd)) (q (w 0x21f44d44b638a1e 0x26b24d4c77f1146 0x6bc10f49b5936a 0xbdc06182f2973f) (w 0x2e9e0cd8212974b 0x10225d4c25b0b85 0xacc1984bab8792 0x2ebe05f8012975b))) (q (q (w 0x23e25d8c26f0bad 0x79c5a94bb383ee 0x2ede11c8af6976b 0x23ca5dcc1b9054d) (w 0x83a479c2fb0606 0xdbc4e94bbb83be 0x2efe1eb859e977b 0x23e25e0c1ef0af1)) (q (w 0xf5c27741a18342 0x17125e1c6390c6e 0x11fc3094bc584b6 0x96c1484bc78bb2) (w 0x2f2e1188a769793 0x2f361a1851711f1 0x14da5e7c6310bed 0x16aa5e8c0310066)))) (q (q (q (w 0x17b42e84bd38a72 0x2f5e01b853697ab 0x14c24eac19b13a9 0x66c1074bd98a8e) (w 0x26de1f689b697b7 0x2f76129830505c5 0x25ba1f8c8ed07e1 0x15f4313496f8336)) (q (w 0x2f8628385c297bf 0xf2c2bb82eb04dd 0x15de2ca86350c6e 0x15e417584bf0c71) (w 0x126c1bc826f0986 0x174406385770692 0x25d459385ed0ba6 0xf342bc45778bda))) (q (q (w 0x67c10a4be38ae6 0x291c3c5880f17cb 0x75c0f4806f011a 0x174c2e880c704de) (w 0x2fa6046817697cf 0x67c1094beb81be 0x2fbe4f387b097db 0xd7a5f8c3f507cd)) (q (w 0xd24593839517c6 0x282439c4bf38ba2 0x3b42324bf59046 0x2f9e5f38bf297ef) (w 0x2fce1ac82d50951 0x10a45f984c316c9 0x2f9c30a8b270aee 0x2b3c3c544298ba2)))))))) (q (q (q (q (q (q (q (w 0x2fce567880e97cf 0x1744214846b06f1 0x48439c4429964e 0x2fdc4654bf98f46) (w 0x1e2a5fdc53913a2 0x15ec29c8bfb13a2 0xde42618b0512ae 0x103c1a4851f08d6)) (q (w 0x10a4593847f0ba2 0x130e0e486148853 0x2bec1af855911da 0x2c9c214846b06f2) (w 0x10a64ba85d10692 0x1ba5fdc9c700dd 0x35c5f44bfd97d2 0x30061b383ea97ff))) (q (q (w 0x300e5f1859f0ae5 0x19be0f186490cdd 0x301637c82430f75 0x301e2bd84c9158d) (w 0x88410f806115b9 0x302617b8ba515bb 0x18ec31b84530be9 0x6dc07a82a89817)) (q (w 0x174c54e85f8981b 0x16ec1e9859c981f 0xe843d84c118b6e 0x30561fb85009827) (w 0x2d1c1ba4c1789ba 0x306e28785369833 0x175260ec50f0a61 0x70c10f40c5818a)))) (q (q (q (w 0x70c10e4c1f8392 0x134439f4c218392 0x125c37f4c23899e 0x125c3884c258e7a) (w 0x13443934c278ffa 0x30ae2c885b69853 0xf92616c6b90a15 0xe841f34c2f8742)) (q (w 0x30ce1b083ea9863 0xbd261ac1b70551 0x13743ff4c3784e6 0x1be261ccc230e62) (w 0x18da61dc6fd0bb6 0xf5c2cd4c3d8bda 0x31060f48b98987f 0x2aea621c1e90af1))) (q (q (w 0xe544a44abb8bb2 0x31160f48c1e9293 0x18e2062c0c51739 0x2d12623c637187e) (w 0x24410e4c49835a 0x101a625c23f035a 0x16c61e983930b62 0x313601780350445)) (q (w 0xa9c1518c4f975e 0xf4445484ee98a3 0x1852629c453161a 0x114445a4c55838e) (w 0x103262bcc550bee 0x1022205c40b06b2 0x18c0f9440d86ba 0x70c60f8c598446))))) (q (q (q (q (w 0x14ec2d54c5b8392 0x317e2e5851298bb 0xce2588c31f1621 0x6401e4c61863a) (w 0x27c28183e9070a 0x314c31d401987ee 0x151c2db409f8c6e 0x314e1688c60870b)) (q (w 0x158a631c473054d 0xb4430a4c6583be 0x31a61d084ba98cf 0x14c2635c40506bd) (w 0x7341114c6d8a9e 0x141c2954c6f8a62 0x31ce163861898e3 0x31d624384890e39))) (q (q (w 0x9d263bc4970e1d 0x175a63cc5cd018e 0x31dc3f74c7b881e 0xe8440e4c7598ea) (w 0x31fe244871a98fb 0x9d2640c063043d 0x320e15382a3017e 0x321615882530525)) (q (w 0x88a441c1eb1105 0xf6403a4c819902 0x185422883f0990f 0x88a1f8c6191822) (w 0x3042228c1cd038e 0x8e42d64c898aaa 0x11fc30c8c749917 0x323e0d78688991b)))) (q (q (q (w 0xbd417b81e7175d 0x13244a285ac9923 0x32561fa8a571927 0x192a64bc3f50f15) (w 0x145264cc6950106 0xd2453d45158696 0x11be2378aac94f7 0x2992556c453179d)) (q (w 0x121c63b4a6580be 0x13862f884e0979f 0x2f3261ac0fd1869 0xd045804bcd8322) (w 0x179e28e85e69603 0x19ba0a0c3490281 0x62c0d0466f831a 0x2a3e28c8a8e8343))) (q (q (w 0x25604a8007012d 0x15c42b9806b0761 0x31613680c4812f 0x17e25dac00d1769) (w 0x271c3af4c77863a 0x326e0db8b888ebf 0x214264ec3150c51 0x141c2934c9f8402)) (q (w 0x9601281a49943 0x1b720d2c3f70df9 0x316410f4ca387ee 0x329e1b38528994b) (w 0x32a603c819b0445 0x2052655c3c90761 0xbc1534cad86ce 0x32c662a82a6995f)))))) (q (q (q (q (q (w 0xfa2659c06715b9 0x1ac0f74cb587ea 0x15cc65cc571196f 0x230c65b8b049977) (w 0x2ce659c8542960b 0x32de408853b1049 0x1fc260ccc190a6d 0x52a65ec7ed0bb6)) (q (w 0xf6403b4cbf817a 0x2a4654882f49983 0xa9249fc24b127d 0x15ac2db4cc381f2) (w 0x331e1348c0e998b 0x1cb2664c1c116d5 0x176c40f4ccb974a 0x85c19c4ccd9046))) (q (q (w 0x333e32e8686842f 0xb44668c23d0671 0xbdc034814a99a7 0x14ec3034069974a) (w 0x335e0f48c0899ab 0xd2c1a3835516c9 0x47c08e864a96cb 0x336e06e864a99b3)) (q (w 0x89266ec2470441 0x2f417c4cdf8122 0x2dac01a82a499c3 0xfe44b54ce384d2) (w 0x302c4c085f499cb 0xdcc29a4981988e 0x3d408c4ce78d12 0x32be0188cae99d3)))) (q (q (q (w 0xe4e1c983910c31 0x8922fbc2690bed 0x99c1794ceb836e 0x33be48c886099db) (w 0x25b25bbcb770b85 0x3ec1524cf18af6 0x33d60dc82a299e7 0x40267bc1b31831)) (q (w 0x31cc153810d08e6 0x2e0e5c181cd0382 0x2aee25c8abb0c51 0x2e7a67cca5918e5) (w 0x24640494cfb847a 0x33fe0a28adc99fb 0x1862680c48709fd 0x153c681c61514a6))) (q (q (w 0x7a467d4d0585a2 0x341e12d829299f7 0xdd2684c1c30a69 0x6ac1534d0b89ee) (w 0x87a687c2c91a1b 0x1022688c24b035a 0x344e2db85bb0b2e 0x1cc268ac09f0b71)) (q (w 0x5d442f8d178242 0x346e0ef82e29a33 0x155430a862f1355 0x17b430a4a139426) (w 0x347e28387f49a3b 0x345a690c40306bd 0xe844d84d178266 0x284e1688a129a47))))) (q (q (q (q (w 0x1c3a692c31d0c6d 0x1c1a693c0ed01be 0x27dc38d4d2993ee 0x1b64268889a9a57) (w 0x34be09187269a5b 0x349c38280e10f01 0x67c06f87149a4f 0x34ce61887889a63)) (q (w 0xfaa69ac07d10bd 0x3b414a4d37811a 0x83c0278bb29a73 0x4845694d3b8426) (w 0x34fe0e082249a7b 0xa5a6a0c2310665 0x7926a1c0ad04b2 0x79617182e500a6))) (q (q (w 0x4a6a2c3d90b3d 0x28ca6a3c0f301ee 0x20c3244d498a9e 0x2f1620b8bc49a97) (w 0x353630385231791 0x1fc43f1869f0e5d 0x13fc2ec8b8a8d3f 0x1ee25c5c4dd0c52)) (q (w 0x2032416c965105a 0x84c4398789033e 0xd241ab8a2492cb 0x9a42ea4d4f8696) (w 0x354e0d682229aa3 0x1a726aac07d02e9 0xc3c5534d5789aa 0x16ac1fd8c9e954f)))) (q (q (q (w 0x2ccc2804c9f8b5e 0x124c34a83fb1667 0x5f463a4d59891e 0x123c249869c9ab7) (w 0x88c048887c9abb 0x161c3694d5f9902 0x123c14285e91ac3 0x358e198860b0c0e)) (q (w 0x16a4281857f1ab9 0x27264e485009abb 0x136426a82810bcd 0x15f44b386270662) (w 0x136426a86949acb 0xfec22085e69acf 0x359c280862509fe 0x27346b2830f0b0e))) (q (q (w 0xebc2bc4d658afa 0x35ae24989f49ad3 0xa9a6abc4d91aad 0x320a6b6c1bd01ea) (w 0x22941984d6f8b7e 0x35ce1c086049ae3 0x222a6bac17b0dd9 0x740d44d77839a)) (q (w 0x69a0d4c20f0422 0x7e44154d798042 0x35ee2d785ab07f6 0xccc17f82fd0c99) (w 0xac43264d7d8462 0x36061d788969aff 0xd7a6c1c13b112d 0x19940d44d85968e))))))) (q (q (q (q (q (q (w 0x11144254d878c8a 0x123c33284ff0352 0x35f417f86950c8a 0x21b415d833303be) (w 0x1fb465e8ba88353 0x3626099841e9753 0x14ec0a480250a4d 0x191433281a6804b)) (q (w 0x16361e2858c8293 0x189a6c5c1eb0441 0x23c4714d8d8bca 0x363e0bf872e91c7) (w 0x30626c8c17d0e5d 0x192c6b34d9397a2 0x24ce499841e9b2b 0x259c6cbc4dd0e5d))) (q (q (w 0x13fa6ccc2fb0636 0x19346b38b6196c2 0x366e1ce83311ad6 0xb9a5b0cb610661) (w 0x4bc31e4d9d8266 0x36861138af69b3f 0x1eba6d1c5470c29 0x2b3c3f54da59ae2)) (q (w 0x185c2aa847f1b4f 0x221c15588a50c2a 0xc0c6b84da98f5e 0x6bc6364dab8f5e) (w 0x23e26d6c50f18db 0x5dc0ff812f0112 0x964145862705ce 0x1f943e08a7315ee)))) (q (q (q (w 0x221c15683030e96 0x36a42ec81d71b5f 0x162a6d4c7af0f02 0x484397458b8cb6) (w 0x36ce2be85629b63 0x1f8a6d4cda90f31 0x164c4f385750756 0x36d63e1847f172e)) (q (w 0x36d46dbc5550c31 0x221c15582b30e1e 0x36e61bd85249b6b 0x19b4293828903c9) (w 0x16242b9865b0a0a 0xab418186270af6 0x185c30c85d90a72 0x1fac44382ab148e))) (q (q (w 0x1d2c3f287e71b6a 0x10a22c4c7e90406 0x230c287857b0c7e 0x1e046d585890c7f) (w 0x16263f487af0606 0x1fbc6d5ccbd0c4d 0x36ee44387ae9b6b 0x7d432d866d03c9)) (q (w 0x1d2c3f28a7315ee 0x1ebc6dd82ad0606 0x16243c087ed04b6 0x36e428145898406) (w 0x16dc11d83ff0a72 0x157c3f586771ace 0x359432d864d0af6 0x76c3138629044e))))) (q (q (q (q (w 0x1f943e08daf15ee 0x1f9c18182030e96 0xad415685d30bb2 0x1ebc3c08689110e) (w 0x289a336c5bf0aba 0x1bb42ec83f713c6 0x16ec2bd82470c4e 0xe126b2c54714e2)) (q (w 0x1764313857b0482 0xfb4281847f144e 0x2f1c2814d659aca 0x19ac1fa86270a72) (w 0xc0c6b287eb0afa 0x1ebc3368887114a 0x1a9420f466d8b12 0x170c2e3865d0bc2))) (q (q (w 0xb940ed812b0266 0x5da5e3c30314e6 0x2f340748297003a 0x2f1c0f081db0256) (w 0x1d2c3f28a7305ca 0x36ec156825b0606 0x36a42c4866d0fda 0x16263cc87af0f02)) (q (w 0x19b6172828b02e5 0x35963f1813305c9 0x349a60bcc170e5d 0x1e45604da982fa) (w 0x88a560c17505ce 0x349c0bb4daf80f2 0x1bb403f817d1b73 0x5fc3764dbb8486)))) (q (q (q (w 0x2e7a6dfc07f1b7b 0x36fc0bb4c5998b2 0x484397817d1a4e 0x1bb26dfc5890f32) (w 0x370e6938dc18302 0x36fc6e2c173137e 0x66c10e45898b12 0x18226dfc29700f2)) (q (w 0x10045b94dc798ea 0x372e57886949b93 0x37363c08bad0e1d 0x5da6e7c0e90c79) (w 0x191431e80e900f6 0x2bdc1988235055a 0x2664095812f0606 0x1f943e0817b0dda))) (q (q (w 0x162412887810e96 0xc0c6e649998f32 0x374654b872e9b9b 0x16241288dcd1332) (w 0x26663cc87af0606 0x87254bc30b152d 0xa5c0eb819b1b76 0x1e040bb807905c6)) (q (w 0x2a5c397817d1a4e 0x1e642c482511332 0x1ec09588f89b77 0xc140bb8173009a) (w 0x5fc3768dbb0612 0x2a5c397817d1a4e 0x1d2c3cc858904a2 0x16264cc87c10fca)))))) (q (q (q (q (q (w 0x1faa4cccb010971 0x229411c8d1d0aaa 0x1ebc19883330556 0x37362a58c2a9b77) (w 0x185c61e84110fd5 0xaac45282390bda 0x1ebc3e183310666 0x347448d87ee8823)) (q (w 0x89c3f881cd0392 0x18e41eb8b969ba7 0x22942f68617187a 0x1e026eac3350556) (w 0x374e3d785891ba6 0x36ea6ebc5d911f5 0x36ee2c487f105f6 0x66c43f82dd137d))) (q (q (w 0x17b42c887ef194a 0x1e043cc86390c76 0x13e26ecc5890fe2 0x1fc42088dd909ce) (w 0x374c6dd87af0b12 0x3752208c17b0dda 0x36ec20887eb0472 0x1ebc3e1817b0dda)) (q (w 0x16ea208c5890fe2 0x5643d74b7996f2 0x89c3cc84110e5e 0x4841808ac09b77) (w 0x36ec3cc87af0e5e 0x2cac45444118822 0x374e0908ac09b77 0x1fba6eac9030f5d)))) (q (q (q (w 0x37662ec85ed1b8e 0x376e273883f0fc5 0x1e646ea8dd90c72 0xacc69385890fe2) (w 0x37563c087af0e1e 0x5cc6ecc2dd0525 0x37562088dd49bbb 0x1c3c6ea8d3d0e5d)) (q (w 0x10463c087990822 0x375611383330f5d 0x19126efc43d0bd5 0x11fc4384de18cca) (w 0x8fc3f586190dda 0x18f26f1c241039a 0xba407280e9009e 0x3796099883f10be))) (q (q (w 0x1fac37684011915 0x18ec2bd8241047e 0x37543d782fb0fe2 0x341c01081489bcf) (w 0xbf417f825b10fe 0x68c07482968293 0x2e7c32287e70c7a 0x4bc17181d703ea)) (q (w 0xcc417282ad0256 0x1d2c3f287c10666 0x1ebc6f387ed04b6 0x379e3cc87810b12) (w 0x1fbc4528d4d0291 0x170c3d7874b0fca 0x5263c087ed04b6 0x165c2aa8b970c31))))) (q (q (w 0x28542814d4d85aa 0x27441fa8a158a72 0x1f0c16a8d4d0fd6 0x18ec10181490af6) (w 0x1fc417d86390bb2 0x10446f387990b12 0x5ac0bd8c868293 0x2ec400680c30176)) (q (w 0x18e431d85cb18f2 0x10443f64c8784e2 0x10463c0879904b6 0x349c6f3c2b30525) (w 0x1ebc3c081490e1e 0x139c6b241498822 0xdd19ba2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(12,1188976691515629582),(18,88860512362704471371202606),(35,954875284208885897),(52,8043694750228364476572),(55,1425454),(74,11678122127),(75,1062978719844090060),(79,9335115465721481019580),(98,1099011912359174291),(113,544983387359035417),(129,963870386218524806),(160,76473745663681217957617864),(164,66498816150061547548696662),(166,119859250954395),(167,98410317701146),(171,1115162498626862568999740453831568170053509146),(172,35738087718941),(204,1819509228529090594),(208,2089335797133173826439968242941962),(210,138548129792081),(211,1324114368627269638),(212,11053866270076140232873250319093337630231622967330),(241,10994520702001000833034),(242,90068884541281916531621932),(254,720913),(267,7121289990348647784615),(304,14757656497436332810258),(305,11289920813158069854226),(306,11289920815357093109778),(317,112434676557185976996888658),(319,9150404751430072582169),(424,14794739153262386675778),(436,48384350699527),(438,12027736550504988753992),(442,117661167575174),(443,126457260597382),(444,9003105606939157643476),(450,1121528814205984944),(451,122406174359336165880971270),(457,136903225057464),(462,68727597441077),(468,12175328519691929477130),(472,119860459298954),(473,128656552321162),(474,128657491845258),(481,1058448728716075162),(494,139104933011672),(504,623997044324500793411344203952),(517,16107839632),(518,117112015749264),(520,64684615736876563308396595),(522,284756435538809090376894529542),(527,12470404365078758055954),(528,8670960626972128403595),(529,12470512453668838203410),(532,9187577560622870315190),(536,981902380739747986),(537,1089988771796639923),(538,1089990970819895442),(545,819740902477725750),(552,15637799054),(557,1269774),(566,277328793864097632646026510352),(567,119861331779735),(577,626472924366164548418442690754),(581,1085497266327126161),(589,1121515618656944322),(590,1139539913509396685),(591,15089828501748160110606),(609,136905574121649),(624,1139544312226996437),(625,132502963200081),(632,138553297944732),(633,133603213631638),(634,1135028616360984765),(644,194620672491619),(645,194621209362531),(646,194621209395299),(648,995415378108162204),(649,16242229475),(650,16242262243),(656,1044962121573015718),(671,132506654998704),(672,277330306866276256178634063906),(673,1621361843598311496),(674,1621361844068098120),(699,9335174031210683580598),(707,123616834470152191827386402),(708,7896044233145682206806),(709,277331515939669825596508438562),(710,2515288693821595332952751874785324),(711,13429788193594314162220),(723,544997683224911928),(728,15906709713),(755,297140974714950986839901093940),(756,13724936101522781667380),(757,13724936103172250435636),(763,9298262511619103187123),(783,1089974476467519658),(798,14351864145614343323654),(799,616567590478671111846506766396),(800,14499438098204019736582),(801,14647012050793696149510),(802,1747451634491162658),(803,282280554242613596177798807570),(804,14942159955973048975366),(805,15089733908562725388294),(806,1842027226665943074),(808,3350793),(811,3350811),(812,1139516821147631786),(813,1787984031137497122),(814,1805998429646979106),(815,14499591248083033849922),(816,3187043),(817,846779546028261515),(818,3186983),(819,9003105606931707560027),(821,68727060914280),(822,270248417060904986),(823,163425616307353245215308726278),(824,3350827),(826,34458075464566542386429970),(828,34458075451054643992690706),(830,11326598117525976858630),(831,3350835),(832,74957828291419568188260376),(834,3350841),(836,15705358563),(837,891353100192596835057327996998),(838,3187015),(839,14647165200672710262850),(840,3219821),(841,5369315345),(842,15052993570294320398402),(843,3285347),(844,127005942538390),(846,14942313105852063088706),(847,73752371049700833052246044),(849,3187027),(851,3318099),(854,2515266406971510306941989988876316),(855,3318109),(856,136355885244595),(857,124804368777350),(858,80273610948643),(866,80273610948709),(870,1035908187906162790),(871,6241755206),(872,20771621605574722358532351492748804162),(874,1089951383434608754),(875,1080944184179867760),(876,702641815480746012),(897,170161124192880507379636677883731208896578),(918,1116972981198831736),(928,1121529913046376658),(932,1053922586415644778),(942,1121529913046393045),(943,102266258800666),(946,9335137998014409965762),(949,132506722107577),(950,132506990731457),(951,1094477525197996179),(954,102158438020457321854566470),(955,1089990971155439762),(996,657604719695413264),(998,409875400350056518),(1045,13429788191944845393964),(1046,8855301942176215605295),(1047,7583907910),(1048,6980165699),(1049,121510599205058),(1050,109408387129442),(1051,26391433527313),(1052,1117019161626460249),(1053,8486186887577791701081),(1054,1117024659184681049),(1055,6107389974),(1056,1117012566838542358),(1057,846779546229465235),(1058,1117012018828288152),(1059,1094503917638443206),(1060,977399330331181209),(1061,544999334170386520),(1062,1080990364070625361),(1063,1139547611231617208),(1064,247613398103517356856889933858),(1065,100617260687510),(1066,12282380438),(1067,15839617219),(1068,100615380738099),(1069,119311240405195),(1070,584374197285134641396436189324),(1071,6107389966),(1072,1058448728514674830),(1073,307042076882518952194087419938),(1074,103366643630123),(1075,828762948495417479),(1076,76473524293741835720483018),(1077,1094478076094898346),(1078,62126769504303),(1079,1080983767806247005),(1080,7584022545),(1081,481917598943272974),(1082,8120885328),(1083,4464621021529240969264),(1084,544997682687975472),(1085,544997682688041008),(1086,8965991420966902775942),(1087,544971292731129894),(1088,8892375605098747134086),(1089,1062978716488294539),(1090,3691192334),(1091,68723839295544),(1092,1139543212648366288),(1093,1044962122311065775),(1094,1121523864993988761),(1095,1139547611231568050),(1096,1139543212648317130),(1097,851266649557827642),(1098,1121530463808848073),(1099,963850593868234838),(1100,707150362641645626),(1101,981864992377716826),(1102,1134987379708313724),(1103,864771402066083904),(1104,837749804301860922),(1105,819735405792378934),(1106,9150548936445525671993),(1107,1040432131183337622),(1108,1139532216458084546),(1109,1117010367546597430),(1110,1121530462063755417),(1111,1121496924475826326),(1112,963876435008340014),(1113,14315123807345938333762),(1114,136903694680231),(1115,1139516821147631770),(1116,103366643826827),(1117,1058448728581857446),(1118,1062978718233223343),(1119,1085473625686343855),(1120,1139547611231699122),(1121,1094504467595583658),(1122,1094503917571162290),(1123,9298280537558256320614),(1124,1139547611231748312),(1125,9187528005075795230806),(1126,1139543210634641553),(1127,132506654916783),(1128,1044962120432017583),(1129,1040432130981970062),(1130,1134992872366907451),(1131,68723839205405),(1132,8929061886975671803965),(1133,842269348726947979),(1134,9298280542513911234761),(1135,15503745190),(1136,783706608773414958),(1137,842269899086766219),(1138,132505111232679),(1139,106114617491598),(1140,106115154436238),(1141,842274297670213779),(1142,132505715417264),(1143,1117010367009726510),(1144,35737886384145),(1145,64684099083895969310842941),(1146,8633918497494601515146),(1147,2028448957264014187361744988487686),(1148,247607957051759257103510880262),(1149,128101225758776),(1150,66528238567449),(1151,481917598876090382),(1152,103912238383212),(1153,12684107832),(1154,1116976274834137143),(1155,9298244486775166140572),(1156,134697892593714),(1157,563016481593065532),(1158,66528238559257),(1159,463924642386993199),(1160,129207784136843),(1161,129207784259693),(1162,8670987596886536847403),(1163,9335169527061703000269),(1164,129207784038539),(1165,66524816007216),(1166,62129386676241),(1167,1139543212648317098),(1168,96218408665131),(1169,1103503419372044444),(1170,139102985822269),(1171,62129386684433),(1172,544997684231405585),(1173,1139544862318485724),(1174,1116999922856960055),(1175,517967838720778295),(1176,136355885498585),(1177,2028463815567242959390476758958098),(1178,139102986403957),(1179,139100838338653),(1180,517946946456313882),(1181,486447588594638895),(1182,1103514963975757970),(1183,132504104698039),(1184,96218408689806),(1185,517972787932512298),(1186,139102986403949),(1187,139102985756733),(1188,977391632407462054),(1189,1085497268072218825),(1190,1044962122311188519),(1191,463901551636135983),(1192,136904701575321),(1193,18943527403751223005433429638244778050),(1194,9187577545770603921478),(1195,8560329705974532849858),(1196,1139544860908855483),(1197,1139547609688088764),(1198,130304007086160),(1199,905332938857906342),(1200,8560226104488653357120),(1201,1080959577744744497),(1202,70730646769417284110114830),(1203,563012083009683516),(1204,9150449786876590481433),(1205,563012083009585200),(1206,16175169744),(1207,100615380688935),(1208,32989308600349),(1209,9187451427389522444336),(1210,16712106200),(1211,684627416971264024),(1212,2028404386284037923462672724082694),(1213,136355885326525),(1214,1094477526070509718),(1215,1094477526070542490),(1216,9335169527061636006076),(1217,139104060407869),(1218,517963990832963606),(1219,8486466091509342396455),(1220,119311374540934),(1221,133605831188693),(1222,136905573982409),(1223,123615616849935886723506194),(1224,5838921742),(1225,1269782),(1226,5838684185),(1227,1094498968359362743),(1228,18943527408703889820046173562302840850),(1229,563016481593032760),(1230,68725584314442),(1231,247615514018863101733507317766),(1232,127007620407462),(1233,68723839270941),(1234,73449401725068866288173190),(1235,9298244509318241820880),(1236,601707171482019217629267410998),(1237,132506990739649),(1238,563012083009732682),(1239,1121528813870252208),(1240,50583642390587),(1241,130307833028746),(1242,73753440677124285508771914),(1243,132502963167313),(1244,8892267458776856535065),(1245,58830046847005),(1246,58830449500202),(1247,213009),(1248,3959660566),(1249,544997684231471129),(1250,68725584248858),(1251,385050),(1252,563012082002788401),(1253,1099011914909311159),(1254,62129655570505),(1255,7969961829224420171835),(1256,7584186472),(1257,15503999174),(1258,101167351095335),(1259,68727262249051),(1260,1094477526070378631),(1261,76473745663678469178458306),(1262,2332739578841431260239334627360802),(1263,12282175623),(1264,180241),(1265,1777744),(1266,48384350666807),(1267,8389353560),(1268,136905506873557),(1269,5838921754),(1270,8966176068551893532811),(1271,132506655146150),(1272,132506655146167),(1273,1171478),(1274,720969),(1275,8120926233),(1276,15052993570294655942722),(1277,8389353552),(1278,56630755123222),(1279,606225),(1280,1810520),(1281,73450914385104509913620614),(1282,76473745668182069678317762),(1283,56630755123255),(1284,8389328925),(1285,837769598262952107),(1286,9335151512112900833489),(1287,14942313105852398665794),(1288,7584055313),(1289,139104932995265),(1290,136901546549328),(1291,925788),(1292,1777756),(1293,7584186416),(1294,15905726568),(1295,50031738896426),(1296,869297544366366874),(1297,136904768684185),(1298,9298276039463033012434),(1299,1121530463808970968),(1300,10402586679),(1301,76473745654662473696542925),(1302,9187451427388851503174),(1303,66528037666919),(1304,100617193570454),(1305,136904768684225),(1306,950360688727310483),(1307,136904768684199),(1308,136904701657304),(1309,127558852821175),(1310,136904701657271),(1311,1139547611231781084),(1312,106115490054193),(1313,47832514355250),(1314,8560329705974331408578),(1315,1777777),(1316,8389533787),(1317,972895731106103367),(1318,1121514517064638615),(1319,1810649),(1320,16712106205),(1321,138554908754137),(1322,1810545),(1323,7584055384),(1324,9298280542513307263160),(1325,128106058186928),(1326,414381198463688733),(1327,1712216),(1328,972895731106496535),(1329,73450951463264434129682626),(1330,13624279181),(1331,1810512),(1332,1135039612953690316),(1333,62129319895114),(1334,851278747542053002),(1335,414381199000559645),(1336,1121528814205984976),(1337,562985691509047338),(1338,13355319310),(1339,35737819283481),(1340,101167352135815),(1341,116009685147786),(1342,1121530462130938039),(1343,116560246309013),(1344,30790016974873),(1345,58829979664410),(1346,58829979664443),(1347,35738087784477),(1348,58830046847058),(1349,6973711533054328791094),(1350,1085489020191482032),(1351,2454431560583041301546289728946210),(1352,8633923006042299809963),(1353,981878737481195666),(1354,65893393987040003142942866),(1355,68723436568605),(1356,56630755123282),(1357,139104395854029),(1358,133605831123122),(1359,846779546028163211),(1360,5839126553),(1361,247605539200129040543652265994),(1362,15089828501748159987722),(1363,15089999657227778498594),(1364,2028456387322249135360833805762570),(1365,1094503917571096746),(1366,134706416558269),(1367,282281160218219458583758716934),(1368,11878801468),(1369,11878801464),(1370,1085497266527543352),(1371,50031738937369),(1372,12507189738243388162054),(1373,73448811145479500027363354),(1374,1094501715594895510),(1375,544999332492271641),(1376,792729745711652890),(1377,1085495067504287804),(1378,136904768684215),(1379,1139540462862344379),(1380,5838921745),(1381,101167352135857),(1382,132506721845329),(1383,925784),(1384,130300517449820),(1385,3691200537),(1386,1237018),(1387,12684107824),(1388,1139544860908806301),(1389,106115489988665),(1390,7158129430352400441490),(1391,1116992769119141913),(1392,6107144206),(1393,2271899778577775247328590166507564),(1394,2271899778577775247328590166507581),(1395,1269777),(1396,66524816048153),(1397,56630687957006),(1398,563012083009781840),(1399,139104932790485),(1400,15089733922307694616582),(1401,75264524642109967228797122),(1402,68725651284021),(1403,68723839295536),(1404,117269494144196338226946082),(1405,1085496717980950733),(1406,9597173830),(1407,901257829432717505183217172523),(1408,282280555275775397087943393298),(1409,35738087759897),(1410,8966180598543021457582),(1411,122105197422654854925770786),(1412,100065222467638),(1413,119311374540951),(1414,1139532215182966941),(1415,9335115460773275992221),(1416,1139531114798727325),(1417,1643868843061641250),(1418,12175328519692197920838),(1419,127008761372883),(1420,563013732679901276),(1421,1085495067505336465),(1422,132506990485703),(1423,110016861793428818826592332),(1424,1085494518957662409),(1425,15089733908562725429258),(1426,6107389969),(1427,133605831155925),(1428,16175169617),(1429,132506990485680),(1430,1044962122311344343),(1431,128104917229738),(1432,1139540462862295197),(1433,20605488386034727095325722183845085250),(1434,1139544311555875029),(1435,58830449516621),(1436,297137347494842340577020051490),(1437,1094478076094898330),(1438,136904701575351),(1439,753741),(1440,534854176828931903333271257224),(1441,13623754766),(1442,792729752825897095),(1443,127008761258150),(1444,8117553791807177547798),(1445,1139516821147566234),(1446,76473524199153047258488986),(1447,16711876725),(1448,9335147005764091478195),(1449,8929066404872709161106),(1450,7933054826979652026503),(1451,1139543212648243401),(1452,846779545692643467),(1453,1058449279075721355),(1454,4464634545524208762929),(1455,1058449279075868826),(1456,563016480049340476),(1457,73450914551754191149826242),(1458,138554573152451),(1459,1237006),(1460,134698295296056),(1461,1094477526137757862),(1462,9335137998015349522633),(1463,1139531659856060472),(1464,9335043359741414219832),(1465,8389263389),(1466,12415672380),(1467,9187523484983694737458),(1468,132506721845340),(1469,262473513392659557448776171530),(1470,2150183033198864495656684560629826),(1471,8633913992245169733770),(1472,517970588104065111),(1473,75262753561001015309910150),(1474,9187451394952519974969),(1475,563009333223710749),(1476,8929061901822569136274),(1477,1121497470674108445),(1478,1121530453808390204),(1479,5838675982),(1480,63227757641747),(1481,127558852821167),(1482,9335119983615564906690),(1483,1121515617918664857),(1484,1058470171877130378),(1485,1121523865061171353),(1486,1094478076094660755),(1487,127005405601962),(1488,563013182588420181),(1489,123615948967898105889701911),(1490,103366643761299),(1491,91812442529806),(1492,623994927707669796598669860919),(1493,114912589840528),(1494,35738154885145),(1495,873796744135131270),(1496,8966135548799832473746),(1497,2028404386888390116771249403281414),(1498,8929066404873044705419),(1499,563012080190840849),(1500,1040432681274695830),(1501,481917598943272998),(1502,127008761372873),(1503,138554573168861),(1504,8670987639222433071242),(1505,9335151499467107565724),(1506,4280162589091381600311),(1507,170160293283374085117801820665219033481250),(1508,517946396499173414),(1509,508942495712141337),(1510,3652689537965578338310),(1511,117657945710681),(1512,127008760782983),(1513,128100688822320),(1514,1139547611231699154),(1515,1040455769877831815),(1516,1121528813870399654),(1517,91812442529834),(1518,562982392705753130),(1519,563013732679901244),(1520,522480785875066930),(1521,129207784546474),(1522,463901001343385614),(1523,131953609867318),(1524,385046),(1525,3691372569),(1526,463901001410535438),(1527,981890280272363584),(1528,7583907854),(1529,131956831207512),(1530,1135039057962598488),(1531,48384350765111),(1532,1080966175620202523),(1533,1425434),(1534,1425430),(1535,1237039),(1536,56630687907854),(1537,1135039063265132714),(1538,8929021365024385925136),(1539,1139516821147066461),(1540,7158183480145401471146),(1541,1139547061408858300),(1542,824256600088977543),(1543,1135043461848514738),(1544,1135039612953886896),(1545,981890279064297536),(1546,753681),(1547,963856090553565201),(1548,1040455773099180166),(1549,1094503917571063974),(1550,1094503917638443174),(1551,12416573610),(1552,101716571013262),(1553,138548934844507),(1554,1116978479696125980),(1555,1117012564556595289),(1556,837755298839748666),(1557,1139543212648366256),(1558,224308023312483),(1559,58829979648070),(1560,58829979648014),(1561,13355270158),(1562,968374537145409671),(1563,8929070911221920907410),(1564,138553096110173),(1565,9298248963432396005392),(1566,1139547611231781052),(1567,131957302051037),(1568,8670987648018593210506),(1569,1058470170803527855),(1570,129205167136943),(1571,1139544862251368636),(1572,96768768483463),(1573,96218677125255),(1574,96768768532615),(1575,7158142941701373878410),(1576,58639691477384140665700490),(1577,1139547607875936432),(1578,136905573728423),(1579,1135044011536875687),(1580,8634116660276386717862),(1581,128655344214191),(1582,544997684567400496),(1583,134705611301043),(1584,1139516821147680944),(1585,977399328988913830),(1586,486447590205251631),(1587,136905574121665),(1588,58830046847002),(1589,8892285521561663324305),(1590,136904701657263),(1591,1040455770481934478),(1592,517972787932479526),(1593,1121523865061171383),(1594,136353804386393),(1595,9150688559029829476539),(1596,134704335896755),(1597,133605830836307),(1598,1135035757280059467),(1599,1089954680358510679),(1600,96768768655499),(1601,1089973376754573478),(1602,544967994196271126),(1603,626464157735294765016619917465),(1604,1135044011470176432),(1605,508966136890007569),(1606,1044952773643403353),(1607,128658095595687),(1608,58639839069350577686372486),(1609,9334899240155627520048),(1610,1139514067401769008),(1611,131953609809974),(1612,16617053857906804222925970537476907014),(1613,73146875099735434166681735),(1614,563013731270271005),(1615,18777455058674114434406745161263874082),(1616,517972787999858726),(1617,85771571306524),(1618,1053944579198673062),(1619,57181517570086),(1620,96768767614991),(1621,119860794843274),(1622,1135033558256771143),(1623,101167351849095),(1624,1121530459983372438),(1625,7158129430351393734795),(1626,7583875086),(1627,9150675058121249792105),(1628,8707921672960638042283),(1629,1062978719843827886),(1630,9298249001915302977622),(1631,981870491076845706),(1632,130302598029450),(1633,968375087236792473),(1634,8892389116999019921579),(1635,9298276039463032807607),(1636,1094477526137757873),(1637,74960337634145321691955320),(1638,9298249016208954138736),(1639,1427696060947857442),(1640,106115490054319),(1641,136902151209135),(1642,544999334170386488),(1643,8670843516337842946223),(1644,15089733908563463725062),(1645,123615100178949695544115210),(1646,1085463728873414798),(1647,788223404419457159),(1648,842270998262898835),(1649,1094477526137757831),(1650,563012083009323025),(1651,8634121186418619629703),(1652,65288783485251954930679943),(1653,824254950485901447),(1654,846779546565165203),(1655,8670987630975357599883),(1656,16174940269),(1657,968375087236792467),(1658,1040432681274720431),(1659,1040455773099319430),(1660,76171514204269011489194167),(1661,1058472918978617519),(1662,1058470166910853254),(1663,66195846802871445708161179),(1664,8120926295),(1665,1135044011537268920),(1666,1135044011537260737),(1667,517946396499173398),(1668,127558852591801),(1669,120409946644614),(1670,101167352111254),(1671,100617059246230),(1672,1085473624813813895),(1673,9335137996364001443984),(1674,76473450484228299546919088),(1675,119857236893723),(1676,119857236893710),(1677,481918149437308975),(1678,1139547611231748280),(1679,8486484121854260568154),(1680,8892285521561394888849),(1681,58830046847035),(1682,1139544861982597307),(1683,117659959230487),(1684,837753101695549498),(1685,1089954680828477532),(1686,8043483057952845250653),(1687,837755298705260571),(1688,8486186851289478258711),(1689,8633895931661399801870),(1690,50031738871825),(1691,4966629423),(1692,47832514355238),(1693,16616688737389692021116073640659664902),(1694,32439284244505),(1695,97318524502158),(1696,62126769537071),(1697,265742617134981139),(1698,138554573168781),(1699,968380582781444234),(1700,136904701575361),(1701,122406174417886808991981574),(1702,9335174030111305908377),(1703,138555110088899),(1704,1099011913835569335),(1705,96768768458887),(1706,3154329617),(1707,14942425704639981224002),(1708,8275530163993799792220036462747714),(1709,1117010368285352025),(1710,1002768005996647468200628977730),(1711,601697498894834647785387901073),(1712,112736502093620529255030818),(1713,20605488388512722830974286035146907682),(1714,8043744233740648800306),(1715,15053106169082238533698),(1716,1058470171944239243),(1717,991305),(1718,1040432681274515591),(1719,837770698042949747),(1720,74961296887361746305032252),(1721,544999332492484681),(1722,963856642188427280),(1723,1040455771018895535),(1724,1324114368627269655),(1725,110016824886426573855916075),(1726,123616834470152192297132066),(1727,123617129618052973334986786),(1728,71032472540145679284093014),(1729,64684431138816591129526358),(1730,8523413692131522920614),(1731,2069053383902744701677382698090530),(1732,102157404975764845696868370),(1733,1058442681200525451),(1734,563016481123041333),(1735,963876432860856348),(1736,963876433397727260),(1737,1040455773099180175),(1738,2535548816574497813491397035114502),(1739,963856090553622614),(1740,529896674458650665234094448726),(1741,309521583517034499312787488802),(1742,50031806079018),(1743,117570471193471488425607174),(1744,97315168198715),(1745,1121530463808970936),(1746,9150548936445525671996),(1747,131955757350998),(1748,963876435344465943),(1749,623994927707687823643039678524),(1750,1121529913650503855),(1751,96768768655375),(1752,963856087936098331),(1753,563012083009732650),(1754,623996742129835736280395857980),(1755,136905372663992),(1756,117659959230478),(1757,76473450484239846096781488),(1758,963876433666162704),(1759,53199193189111658608508943),(1760,963876433397727248),(1761,7896075758337100275728),(1762,963876435343884314),(1763,9150548914451199721528),(1764,68727060275217),(1765,2028448957264014187375489957715974),(1766,1139543212648358064),(1767,117570471175457089647689738),(1768,76472712515323478206275634),(1769,792729745711652893),(1770,963875885252526140),(1771,134705811759160),(1772,2250768520160596942870),(1773,76472712515362512613892118),(1774,274752016621166614),(1775,13724936103172250427444),(1776,1328616869145706530),(1777,9187442420194563448918),(1778,117571393562214117069439010),(1779,292764215704494102)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082629,get4 s2082629 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082629 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f943e08de50c89 0x1cbc27387e30e96 0x374417f830105fa 0x10440a487af0f02) (w 0x5262c487f10f32 0x16b2208c13705d1 0x17b431c4dd18802 0x5f463a88709bcb)) (q (w 0x90c37682450fd6 0x37ae26885009bd3 0x37b60e88c2b18b5 0xce415589351b8d) (w 0x16243f8832102fa 0x1e6249ac1490fde 0x31d427f4dc79ba6 0x2cac68a4dd38992))) (q (q (w 0x37be09089be9a2b 0x90c3768de90e5e 0x6044df86ec9bd3 0x37ce3cc8df18242) (w 0x37cc69ecd3d0e1d 0x37a43c089350e5e 0x299a49ac7990292 0x1bb412287eb0802)) (q (w 0x28443764de98486 0x1cbc17d8dc69be7 0xb3c19c4dc782fa 0x24d46f48dd31b8e) (w 0x37c439749358292 0x1e0469e87990642 0x16243f883210e5e 0x341a69ec7990292)))) (q (q (q (w 0xaac16987ed1a4e 0x1e0469e83391bca 0x1fc449a8799047a 0x37ca6e3c1490b12) (w 0x284c3f584c90486 0x376c4e0872e9ba7 0x34f419c82d31a4e 0x52449a87991ba6)) (q (w 0x5262c487f11b8e 0x18f404380e902ed 0x19b457c812b025e 0x2dd22c4c3310666) (w 0xab4198466d8606 0xfc41c245898b12 0x1f9c3e187eb1196 0x34f61188af6926b))) (q (q (w 0x1d2c3f287c10b11 0xc0c3b387810b13 0x5243cc87f10f5e 0x18a42ec8b8c9b8f) (w 0x14ac1be8544971b 0x350c1724dd38a4e 0x25c43974d4384b2 0xa340bb497182fa)) (q (w 0x5e407488f89bb7 0x23e26f4c25305c2 0xa5c14880e90562 0x7740cf8d431bd2) (w 0xd844e94de983b2 0x143c555839b07d6 0x25c40eb8de90fce 0x1f0404688850e1e))))) (q (q (q (q (w 0x1d9c3c0874b0fca 0x1f46de49718fde 0x1f9c0cf82151bd3 0x1c3c0be8dc69be3) (w 0xc2c397808d110a 0x5243b3878112e2 0x25c63cc87f11b8e 0x191428581ff18c9)) (q (w 0x674578863d0d72 0x147c0468873042a 0x484097872f1be2 0x1f943e082e70256) (w 0x77c5ee85bf0e96 0x1c3a6f8c7f10fd2 0xc2c397888502fa 0x4ac12c82e89be7))) (q (q (w 0x1cbc6f48df29beb 0x1e044b88df10616 0x1fc46e381490ece 0x5b414b49718f32) (w 0x6745e64df1842a 0xb8c09783091be2 0x37ce5ee8df505d2 0x2f32489c9130c4d)) (q (w 0x67c14b80e501d2 0x193435c4df784b6 0x244c1828df70a12 0x14143a587e50aba) (w 0x37cc0ec81dd03ae 0x77c3f4491384b6 0x2ea412d8df31226 0x1fbc4b887ed197a)))) (q (q (q (w 0x1e640a487670f02 0x8b449a49138fe2 0x674169863d0c8a 0x8543878227033e) (w 0x4bc04688850422 0x25c63a587e50f82 0x23410a828f02f1 0x5243b3897105d2)) (q (w 0x1e045ee8df51b8e 0x367a4b8c7990fe2 0xb840ba4ba98256 0x149c2d18dd29b3f) (w 0x1adc140850d0c4e 0x18f432486bb0c8a 0x367c14b829101d2 0x1d2c3f287c10426))) (q (q (w 0x7640ee81df0bf6 0x1f9c046819f1a86 0x75c2df87810c7e 0x271a31fc1df0fd2) (w 0x25c43f8863f05be 0x18fe0a487670f32 0x6744b8cba90c89 0xb8c5ee8df10612)) (q (w 0x4846c84bdd85d2 0x234442870f1272 0x1cbc6f481749b3f 0x2f746cf830b05be) (w 0x244c31f87ed04b6 0x1e043a587e50f82 0x1e643f881490ece 0x3946e7463f9b8e)))))) (q (q (q (q (q (w 0x2f7628685269227 0x7640ee819d12f1 0x13f624984fc9b3f 0x1eba6e3c4cf0c51) (w 0x346a2c4c7810b12 0x15dc46087e904a2 0x185429c85270a0a 0x373e3c0819f0bda)) (q (w 0x1e626f4cc2b0fd5 0x16260a487670b12 0x377e2e18ddf0b8d 0x19846f8c6d30a12) (w 0xab46f9c6450c9a 0x37de28785769beb 0x6c6fcc08312f1 0xa5416d82151bf7))) (q (q (w 0xbfc0cf8dfd90fe 0x1f943e08dfc9bff 0x14c26fec2ff0e96 0x375e28785d31bae) (w 0x1442c7823110e5 0x1fa42b38563077a 0x94416d89791bae 0x1f9432686cb0f82)) (q (w 0x380617e874b05fe 0x2c343058c8718e9 0x375c2988b470a72 0x1cbc17d87c30a1e) (w 0x1ebc3cc85890602 0x321e31f88a50fde 0x159c1748055070d 0xa4c64387e903be)))) (q (q (q (w 0x1914330850b1c02 0x37f40cd819d0332 0x1f9c17e82ff0b7e 0x16243f788a51bfe) (w 0x1d9c31f861d0f5e 0x1d2c3cc87810292 0x10421c3c7c10fca 0x2c420f864903ba)) (q (w 0x1a9c2e185c70bba 0x77c5d482e88823 0x191433084110a12 0xa4c5e4819d0332) (w 0x37fc1c387ed04b6 0x1e043a587e50f82 0xbf417f81490ece 0x1fbc3d787990b12))) (q (q (w 0x29dc3874387914a 0x1fac3098231172e 0x1a2429385910a72 0x13ac27383790a0a) (w 0x17b461e8de509d2 0x321e0cf851f0f86 0x17ac34f84450971 0x192405885c50bb2)) (q (w 0x1b4c0ee82df0036 0x664326820f0426 0x96c5e48297065a 0x1f040cf8c870fda) (w 0xbec30e874b0fca 0xc0439782fd05fe 0x31943f445eb8bf6 0x139c1bc85050a1e))))) (q (q (q (q (w 0x30f46f2857b09d2 0x37d2643c7e70bda 0xbfc148832d1776 0x139c4a24bbb84b6) (w 0x4dc02a87e30aca 0x2d4484869e826f 0xba409b8649026a 0x1b4c6ef850903be)) (q (w 0x664322864d0cc2 0x1fb412d8bbb033a 0x1f943e085eb190e 0xbfc17d861d0e96) (w 0x17ec180872f05fa 0x1e643d78589070e 0x18fc0a487670f02 0xce41908db0826b))) (q (q (w 0x5b414a82ab070f 0xb9c1078215044e 0x37a22f5c19f0b13 0x14a411385390a76) (w 0x1a7e00d80230426 0x1fac10982271855 0x14ac29c853b003e 0x35fc35c850d0a4e)) (q (w 0x7644bc869f052a 0x1f043f485eb03ba 0x17ae0cf874b0fca 0x23e24a2c1df0b11) (w 0x7740ec82b10d3e 0x1f041718291052e 0x1a7e0cf874b0fca 0x1fa434f825b0bd5)))) (q (q (q (w 0x17ae0cf8d43128a 0x1f8c0da842f1b01 0xe6c1af84bd168e 0x75c1708aab17c6) (w 0x175c54e840f0b12 0x1fa428787c304a2 0x16262f587e7128a 0x5b41098227070d)) (q (w 0xa441c3c2970556 0x252a2c4c58905ca 0x18ec3f58b0d1342 0x142c632857b0b02) (w 0x4dc32489790d6e 0xb9c3f48db10642 0x9641448d9f1bae 0x1d2c3f287c104a2))) (q (q (w 0x66c3f385bf0f86 0x16ac3f54581833a 0x14c448f857b0a72 0x81434fc50f1186) (w 0x346c17187e903ae 0x1f9c2c4819b0b02 0xe1c5e445818bd6 0x177c2e1438784b6)) (q (w 0x162635b81990a12 0x6742c4812b0c91 0xb8c0ee81d9070e 0x1fb412d89391a36) (w 0x1f943e085eb0b02 0x1d9c3c087990e96 0x1fbc09a863f0292 0x2cac2708d20870f))))))) (q (q (q (q (q (q (w 0x1fac37685910b72 0x89c3e1822d0456 0x1fac1258c2a845b 0xa522c0c5390a76) (w 0x1d2c3f287c11bf6 0x37e404587668bd7 0x1f0410a820f045a 0x1e043cc874b0fca)) (q (w 0x22e31f81490ece 0x2fc2116c2d11b9d 0x75c2bc89458736 0xb8c14b816d0fd2) (w 0x144c12d89391a36 0x147c0cf822d0fda 0x8b650987eb0f02 0x1f9c4a5c54f18cd))) (q (q (w 0x17b44a549a18bda 0xd744c584829297 0x8b44d0448386b6 0x5243b3863f026a) (w 0x24ca4d0c3870f32 0x170c2e38281087a 0x12b44a285790a0a 0x350c14b816d1aca)) (q (w 0xb943a587e51792 0x7640eb8d1b0fd2 0x319a21ec25b05c6 0x19243648d7b0a72) (w 0x170c2e385d9016a 0x18743a587c10a0a 0x2f4a364ca130fd6 0x1b242b985310af6)))) (q (q (q (w 0x10f40cd819d040a 0x1fa417181d703ba 0x1fb412d8d1b05ca 0x1e6411687e71342) (w 0x1fac0a487670f02 0x4d431f83871426 0xe1e0438d4a845b 0x10f60fd81d9041d)) (q (w 0x83c1138adb0bd5 0x10f417d82db042a 0x16045ee45eb833e 0x8522c0c5bf0aba) (w 0x77c364c2e902da 0x35fc35c85810fd2 0x10f42f58291052e 0x67c3a587e50fde))) (q (q (w 0x14e41688d1c8b03 0x17ae2bb85050a4e 0x166a499c0c704dd 0x30f46f283d70bd6) (w 0x18fc3cc85811426 0x67c11682fb026a 0x16060a487670f02 0x191436481dd1225)) (q (w 0x2f242f5c2970562 0x1f943e087ef087a 0xb024a2c25b0e96 0x197469d868301b6) (w 0x9f40cf82130036 0x2f2414b82ab1482 0x96c4a285fb087a 0x1f040cf85810fda))))) (q (q (q (q (w 0x1e043cc874b0fca 0x4d419581490ece 0x12f206dc22d05f6 0x22c4bc87e300a2) (w 0x1f0428785d7081e 0x6c128874b0fca 0x1d9c10a8781052a 0x25e2045c7990292)) (q (w 0x1ada160c56700a2 0x1fa4160850b070e 0x2b6c14a801b0116 0xb6c10a820f044e) (w 0x1f943e0825905ba 0x1fb421e82fb0e96 0x8b406d87e7128a 0x1e040a48767026a))) (q (q (w 0x17ac148408b8f32 0x1f943e0843d0116 0x5243b387810e96 0x22e3cc87ef045a) (w 0x15946328051155d 0xb060fd820110e6 0x163c43985d916b9 0x15ec1de80510c6e)) (q (w 0x1b2c2858c650ace 0x25e4322864d0cc2 0xa246eb87e90582 0x944129825905b6) (w 0x18743a587e50f82 0x6740cd87e705f6 0x17c431c42598b7e 0x1f8c24e88a906be)))) (q (q (q (w 0x1f0c2878b470266 0x181c2d1858e85b7 0x18dc32585d90d96 0x159c2bd83bd00aa) (w 0x1cba24ec61d18ca 0x1272093c127026e 0x21cc160864b185a 0x1f04149816d015a)) (q (w 0x4de17d81270e96 0xc62160c3071b21 0x18f4183c687024a 0x1c3c16086450cba) (w 0x4dc24ec2b70562 0xba416d87e9024e 0x18743a587e50f82 0x16fc3f382fb0656))) (q (q (w 0x81434f87e8826f 0x96409b81d703be 0x4de0ce819b0fce 0x7ec2c4812f0c91) (w 0x1f040b680ad0422 0x96c174874b0fca 0x4942ee841e84b3 0xc642e185c70252)) (q (w 0x1a9c35c86870a12 0xb042c48d7f0cba 0x376464282b70e1e 0x1d2c3f2855d04b2) (w 0x96c174832b0c3a 0x17142478d88824b 0x1aa432282850c12 0x21cc325863d03f6)))))) (q (q (q (q (q (w 0x1f04683816d015a 0x127412d874b0fca 0xba409287e9024e 0x18743a587e50f82) (w 0x1fb412d82fb0656 0x1ae42ef864c824b 0x104405885090b8a 0x162432481790b12)) (q (w 0x7740ec82df0416 0x1fb412d812503be 0x1fbc045819d026e 0x1e643a587e50f82) (w 0x18fc0a487670f02 0x22e06d822d026a 0x1e0412d894b0fd9 0x30f461f8de4824b))) (q (q (w 0x8b417d8df7026f 0x22c09a863f1426 0x37c20bcc0db0fce 0x77c6f9420b8d72) (w 0xa4414b827d0d92 0x9663a587e5087a 0x370a160c1811a4d 0xb6e0b682110466)) (q (w 0xc663a587c115e1 0x16b42d583810a85 0x2f32208c1fb0402 0x49c208865d060e) (w 0x1b04369820b1bbe 0xb6c6ec827d0632 0x1e043a587e505d2 0x17ec17d832b0c3a)))) (q (q (q (w 0x1f9c0928a130fd6 0x9f40588d06824f 0x171428486b90c96 0x7646f982850b86) (w 0x67409381df03ba 0x4940bc87ed04b2 0x1e643a587e50f82 0x1f9c116861d0f02)) (q (w 0x5243b380db0bf6 0x22e09a863f0116 0x361206dc5910b71 0xa4a092c50f0be2) (w 0x4cc55d41279a4e 0x2245784135899e 0x1fc20a4c17302ee 0x30620bcc799110e))) (q (q (w 0x19fc13141dd8a1e 0x2b045398d670256 0x366c11381f51ad6 0x1f041818b6115ee) (w 0x1e64143874b0fca 0x22c2df87ef0576 0x2bdc1148d9a8417 0x1f943e0822d8606)) (q (w 0x1fbc10587670e96 0x82e3f881790f32 0x359c2498d730a05 0x2bdc31381ff0c9a) (w 0x1f943e083031216 0x1fb43f787990e96 0x5e415d820b197a 0x4d2105c7f10fde))))) (q (q (q (q (w 0x16e209ac133029e 0x22d4628414f848e 0x9663e188830596 0x16ea131c17b0e1d) (w 0x278c6db42db8aaa 0x5e415582db07da 0x1e643f88af7044e 0x1aac24c43078416)) (q (w 0x15ec12c43198cbe 0x11fc30c85390b52 0x5e4155808b0a06 0x1fc41058af7044e) (w 0xc1c3f583f50f32 0x15f450a85a884b3 0x1fac1fa82590fd2 0x1fc40bc82ab060e))) (q (q (w 0x36843f841798416 0x2bdc3f842598f32 0x19b43f843078f32 0x100c63544118f32) (w 0x12666a087ea887b 0xd7c2f789e30c2d 0xccc11786ed0806 0xb6c1f684110726)) (q (w 0x82c0bc87670f86 0x9643cc87f10606 0xc0c0bc87670932 0x1bb20bcc7990fe2) (w 0x89c1088081049a 0xb8c05986748727 0xfcc1f2449985ce 0x1a8434a83a906ca)))) (q (q (q (w 0x9440c981e48753 0x35c06e82a5057e 0x19c4342814915e2 0x2e3426c84d50752) (w 0x24d4560812f0266 0x157412c83310556 0xa1c3a587e50f82 0x17ec3cc87f10606)) (q (w 0x168404587670416 0xdf46ab86be8293 0x141c63885271ba6 0xdf40cd8c8286fb) (w 0xcc41558935171a 0x1f040a487e904b2 0x1e643f883030fca 0x5e43f6820b0bf6))) (q (q (w 0x7920a4c5a10116 0xea4338858704ae 0x4bc09984d909aa 0x1f943e08ac11392) (w 0x1d9c3f683030e96 0x79611b82270aba 0x7943f381b91905 0x1e643f88411060e)) (q (w 0x1fac045876702f2 0x19b43cc41e58292 0xa8c6408c4e86fb 0x2f1a24ec1b91772) (w 0x2b0417086270bc6 0x12743f385071b66 0x1f0c3a587e506fa 0x1d9c3f687990606)))))))) (q (q (q (q (q (q (q (w 0x1fa42be81790116 0xc1c11387f103ca 0x1eba0a4c1490fd6 0x178c48a41e584b2) (w 0xea4128864d05c6 0x5d406b812f054a 0x1f943e0808d02ee 0x1e642ae808b0e96)) (q (w 0x2e3426784d909aa 0x147c2898af70452 0xc0c0f28411126a 0x1fb410587990fe2) (w 0x5e63d7814902f2 0x5240bc8231060d 0x89c64441798f5e 0x82c3f887eb15ee))) (q (q (w 0x1e640bc8d3d0f32 0x5263d781490fe2 0x26e20bcc2411bd9 0x1fbc3878c7514be) (w 0x82e6408c5083cb 0xb8612082598356 0x6ac64143078f86 0x22c0bc830686fb)) (q (w 0xc8c04f43078fd6 0xc1e18381488753 0xa92208c2cb0115 0x1554615454395aa) (w 0x162612087ea8b03 0x9ac47681410861 0x174c42785d1164e 0xaac55941418bda)))) (q (q (q (w 0x16a66b183348863 0x8dc17e864d1ab1 0x2b3a2f5c3310c16 0x18fe04582c918ea) (w 0x92330c0f1112d 0x141c11b82fd1bc2 0x14ec2d483350662 0xa1c3a587e50fce)) (q (w 0x963cc87ef0116 0x16a63b3863f060d 0xbf462e83fb10c5 0x18fe199887b05fe) (w 0x15743cc874b0fca 0x17ae29d85ea8ceb 0xaec2c38d59159d 0x1d2c3f287c10bd6))) (q (q (w 0x19d43f387ef0aba 0x17ae3f787990fce 0x89c33ac3f510f5 0x1d9c3e185eb093a) (w 0x17ae30e87ef0116 0x18dc24785d91095 0xbec1fe857b193e 0x14ec199887b18ba)) (q (w 0x6641fa8d5c8cff 0x1d2c3f287c1046e 0xaec33f82bb0a76 0x1f943e087e7004a) (w 0x963f7861d0e96 0x18e431b84eb0b35 0x564199872f05f6 0x35dc28a85cb044e))))) (q (q (q (q (w 0x1e643e1849d0546 0x9404581b90b42 0x1ebc2d485eb0fd2 0x963b383070292) (w 0x1402183cab3043d 0xbec1fa85a99926 0x73468e45eb8666 0x37941ca8b0c8cff)) (q (w 0x88a342c84f1a3a 0x315410546878356 0x299c31d469f8bda 0x1a7c1be808a8d4f) (w 0x104404587c31bc6 0x960a48767004a 0x104621881d11855 0x1d2c3f2863f0fcd))) (q (q (w 0x1a7e0e88a3a8c7f 0xaac208886d0fd5 0x1aae56b87ae8823 0x73444483ed0d4e) (w 0x1a9e11381490b22 0x100c376822f0d55 0x2c3449585f106be 0x36c595809f0646)) (q (w 0x16443d787c30d4e 0x247a353c0250292 0x1a9c355c5131972 0x5242c880250406) (w 0x2c340ac872e8d4f 0x164458246c98f86 0x10440e08c829097 0x3734101884b0116)))) (q (q (q (w 0x1ebc0a480250d4e 0xc040bd872e8823 0x187431f87988d4f 0x8c40a4855d0fde) (w 0x943d784110fd6 0x4962ca81248c7f 0x1cbc586863b0c72 0x2d1c19982fb0602)) (q (w 0x8c43cc87c30366 0x212e3f5808b0a1e 0x123c2e0843b09fd 0x1ae434a85090bba) (w 0x21ec6be83fb07fa 0x18fc28f884b0fda 0x157420887eb0462 0x1e643a587e50f82))) (q (q (w 0x1fbc01281490f5e 0xfb423f83988823 0x13fc58e85570092 0x18ec2648b0d0a02) (w 0x1f46ba40498f86 0x1e640ac88730e5e 0x126624c83308c7f 0x181c30584410bd1)) (q (w 0xe7c24784de8bd3 0xfb428085030742 0x15942f485390b76 0x12435786d30af6) (w 0xcb43978b070c9a 0x126417d830105fa 0x1f9431f82270452 0x187404582870e96)))))) (q (q (q (q (q (w 0x1262df879903be 0x163a24cc07d0dd9 0xbfc17e84df9626 0xd94347463f8666) (w 0xd7c3638525086e 0x1bb42c785390806 0x8a42db85b91656 0xef431f8227045e)) (q (w 0x141c63285670af6 0x16840f280490fda 0x1f0c3a587e50f82 0x1f9c0ef87ef0c3a) (w 0xff40d440498f32 0x1fac118887b07f6 0x1f943e080490353 0x1fbc04582870e96))) (q (q (w 0x361a024c7e90f32 0x1f9419982ff05fa 0x77c04582870e96 0x319231fc51f0f32) (w 0x16dc298857b0a0a 0x16ea347c54b0366 0x1e622a4c549080a 0xb9c0bd86af9b62)) (q (w 0x794353879903be 0x1fa431f822f0dda 0x1fa40d480490f32 0x1f943e087ef0822) (w 0x22c14387990e96 0x12601281490f5e 0x1aac2c88ad71879 0x89c2c041a98b22)))) (q (q (q (w 0x1a120d4c2030352 0x137a0f2c7c30596 0x10466328567077a 0x1cbc0f287ed0a0e) (w 0xbfc0f2c30105fa 0x1d2c3f2833305f6 0x77c2d0861d0116 0x2dd40a045818f32)) (q (w 0x95c20841418116 0x5043f685071a36 0x168430e874b0fca 0x8a4113879903be) (w 0xbec0f241418b02 0x77c2c082290282 0x1f9c0d487e90d12 0x22c3cc874b0fca))) (q (q (w 0x15d20a0c5a10c3a 0xb2c0eb861910b6 0x30ac50285f30726 0x151c3e185911112) (w 0x1a3a0d4c08b0282 0x22c3cc8333044e 0x145451e41e58fd2 0xbec180872f190e)) (q (w 0x50428f81a903ca 0x2b5a0a0c08b0f32 0x5043f581a98462 0x52401287af0092) (w 0x32ec2bd8a1a83cb 0xc0439786850a26 0x1e643e182cb0666 0x1fac11882030116))))) (q (q (q (q (w 0xe2c29a42578282 0x15340d98b3d0727 0x1e64045863b0d92 0x6cc1c984a88823) (w 0x185430c85f3172e 0x256a1c9c2cb0f86 0xe4c2a6835f161a 0xc0439784110b2a)) (q (w 0x22c3cc87c30666 0x104650c86188727 0x8c40f2839304ad 0x52402481410fd6) (w 0x377a0f2c0250f5e 0x684326825f0da6 0x159c439820f00a2 0x1f943e087ed0a0e))) (q (q (w 0xde20d0c1df0e96 0x17b42418de509ce 0xc0417e872f0342 0x1f9c344833305fe) (w 0x8c42fd861d0f86 0x14c20d0c7e90fd6 0x5043f5823117b6 0x95c2a68b0e84af)) (q (w 0x2f4c29842578f86 0x95c2bd820f0336 0xc043978c870a2a 0x6a40d0851f1a82) (w 0x8c40f287e903be 0x9402481410fd6 0x960a487af0f32 0x1263f582310bd5)))) (q (q (q (w 0xfd464a847f12e5 0x5260e885b68283 0x24ea0d0c08d10bd 0x35c15341a98742) (w 0x79610a81770336 0x16da12bc08d10e5 0x8bc41b437987e2 0xfc615a83308727)) (q (w 0x1efa241c7bf0f22 0x19f4132454d97de 0x20a426787fc8b03 0x18fe48182f48bd7) (w 0xcca015c02b0231 0x94414b467d8472 0x116427c46858336 0x1a9e117891a8d1f))) (q (q (w 0x22aa355c08d1321 0x1b1e22c81fd1592 0xa9c0eb819b0419 0xbec08d80d705ee) (w 0x836199817502ee 0x6dc10546c9845e 0x6ac64048378016 0x1bc03e86c89097)) (q (w 0x218e0f38b588d93 0x89c106487395ae 0x2d9c153491580de 0x1bc03e8914926b) (w 0x1b243ee8258922b 0x21cc39646c9890e 0x245411388eb10ce 0x1ef4364c6c90f7a))))))) (q (q (q (q (q (q (w 0x61c36381fd090e 0x26446548d388d8f 0x46c128863e922b 0xad407689eb0526) (w 0x1f2231fc6e70dc6 0x24d249dc8371096 0xfd437b85bb038e 0x1b84046850307da)) (q (w 0x21cc3e4493b9276 0x21ce11388eb10ce 0x24d604681c11269 0x61c49d88730dc2) (w 0x18fc439c8eb0dce 0x1b1e36386fb090e 0xaac111819b1a71 0x1e4218807d11de))) (q (q (w 0x11640fe88ab1322 0x1ef424381fc9277 0x1bea49dc6c71276 0xb2431fc93b0c7e) (w 0xad422146c78d8e 0x2b5c17a493b890e 0x3b4113829304a2 0x28a42438443122a)) (q (w 0x121c49d8a090e4a 0x251619482f49277 0x46c17a82fb0905 0x3b4149825102e6) (w 0x120e49d8791056a 0x88a49dca091051 0x8fc4a2868513e6 0x33644fc85008d0b)))) (q (q (q (w 0x1f6c4c889eb0112 0x1e3c26e87591012 0x24ec24084851052 0x1b1c0bd84830e7a) (w 0x1ca42438a089277 0x110a4a5c7bf0f7a 0x195409c4443890e 0x2cc4f386438c86)) (q (w 0x1cac390819d0106 0x34e4149817702e6 0x110c15a80ed1412 0x1aac3c8419d890e) (w 0x195616c819d0887 0x19544adc6ab0f1d 0x5ec4a5893b00de 0x6ac11246558d8e))) (q (q (w 0x1b6449dc1e7011e 0x25ce43388eb1412 0x22724d0cc3909fd 0x23ac24389731276) (w 0x2ac4110493b90ce 0x1cb418a81e7011e 0x219c49d88290e7a 0x297c053493b91d6)) (q (w 0x1b6417b805d00c6 0x25ce02289df0652 0x27260cd81d70429 0x25ca4fcc2a305f2) (w 0x46c4e3497391d6 0x89c046820c940b 0x24ec0378a0512e6 0x25ce2438a09090e))))) (q (q (q (q (w 0x35ac50ac49f0d29 0x13fc26b84db011a 0x121c49d806f1477 0x1cfc3ad880b0fbe) (w 0x2bd4340497392e6 0x41446b83310452 0x137449d806f050e 0x25cc414873d062a)) (q (w 0x31c440d468182f6 0x1a044a5493b86ce 0x1b1c0bd86558caa 0x1c8c21889148d03) (w 0x282416c819d0e4a 0x1cea218c2ab090e 0x28244a282691336 0x2141f98d948e47))) (q (q (w 0x3ac07384ff0a06 0x1c8c08d817302ea 0x1cac39987210862 0x10c624382ab1412) (w 0x121c2188a090e51 0x1c8e12889448863 0x3b40b982930236 0xb243c849158556)) (q (w 0x1cf2218c431122a 0x10c43de88291346 0x5ec34084318556 0x2344fc46818d8e) (w 0x24562aa878a8d8f 0x108c09c86570d51 0x1345fb8973816a 0x140c584899113d6)))) (q (q (q (w 0x1b8c11c891494e7 0xe00181389557 0x355c34a81990cae 0x1344b98469067a) (w 0x3b4156899113d6 0x189c28d81ff1556 0x121430b86190bb2 0x13542678a7308fe)) (q (w 0x4e61998b8d09b2 0x66432b80010005 0x135426c8d570d2a 0xd042344001899e) (w 0xf844f24003867a 0x195e2818b091322 0x41a183410b81 0x146c0ff82ad13d6))) (q (q (w 0x176419986271556 0x11fc24286170c32 0xcc409c8b8d0cae 0x824111806e8003) (w 0x4e611380790336 0x2ce0c780b30b01 0xb6417a82fb0001 0x1fc37a465782a6)) (q (w 0x25ce046806f03d2 0x5ec0a982d90001 0x15f464540018d02 0x16d43fc8a738802) (w 0x131c1ec83d50dde 0x17340b58a6500ea 0x185430c8a530222 0x25cc03781e708a2)))))) (q (q (q (q (q (w 0x5ec4c88079011a 0x67c037411185ee 0x25442aa8451109a 0x27ec23f82970c32) (w 0x4444c8807913ce 0x3b4128868102f6 0x1a040bd865705f6 0x7a464441118002)) (q (w 0x23c43c5806f07ab 0xafc19a82270472 0x17ec082865d0d06 0x140a15fc7430f0a) (w 0x197623f86579612 0xbdc08882bf0dc5 0x417d8313061e 0x12e2000c68102f6))) (q (q (w 0x10408c4111882e 0x228c32e817301ae 0x4fc09d815b1452 0xb540bd80010236) (w 0x333c18b40018d02 0x19765148790862f 0x5ec341cac90df9 0x1ba000c0010f22)) (q (w 0x5cc03e80d71a1a 0x2136166811b02ea 0x3d423f802b054d 0x23ac42687c910e6) (w 0x5ec09f815b059a 0x21360e382a68057 0x25ce30b8615021a 0x1740b54a29859a)))) (q (q (q (w 0x258c1994a6585ee 0x71c0e68555043e 0x4c53282fb05d6 0xd5c067861913be) (w 0x9a451485f714a6 0x33e16688eb02f6 0xa94151810d1169 0xb3401580cf14cb)) (q (w 0x1c92000c0010d02 0xae0b984dd01da 0x1c94067c3151719 0xde2015c02b13d6) (w 0x46c0154aab8aaa 0xae32e80010d02 0x1b6232ec32905ed 0x540378aaf83ce))) (q (q (w 0x19140cc863d070e 0xc3c39087330e56 0x19745c689910626 0x286430b438784da) (w 0x4c409683869583 0x19121c3c9450e62 0x33c1c34adb855a 0x17121c3c9eb1872)) (q (w 0x11fc30b85d90e46 0x1cec3988417130a 0x2c1609c82968e47 0xe1c07680cf0e45) (w 0x8fc6a943879872 0x2c3e0f386d90e47 0x264403c808d00de 0x33c5c682fb05ee))))) (q (q (q (q (w 0xbdc0f48bfc9627 0x9b45894b5985f6 0x190a5aec9451627 0x5dc5ddc0850112) (w 0xb644a282730152 0x27ac390872b01da 0x7a432e40cf819e 0x12b45ae80ce8cbb)) (q (w 0xca458782f696bb 0x264403c808d00de 0x1cd2587c94504da 0xd9c282819b0a6e) (w 0x2e442e3829706c2 0x5dc5dd80b504ba 0xb64587873b02e6 0x1c8439584ad01da))) (q (q (w 0x2f1e0f48cde961f 0xe1c5ae84dd161d 0x1a0400081870056 0xc5426e8b8c870f) (w 0xe1c5aec725161f 0x290a1c3c0010d02 0x268c3924bc984a2 0xe1c15589451792)) (q (w 0x18621c3c02b0002 0x2f342b345598ab2 0x4741ef8089103a 0x5dc2808b59023e) (w 0x75c186831102e6 0x2d6607682fb05ee 0x9440bb8b050665 0x1cfc0768b59128a)))) (q (q (q (w 0x2f260d2850096b3 0x1a541b1848513c9 0x47c08e80890c96 0x136c076817302ee) (w 0x202c3ef8b5909ae 0x14025acc73f0eb6 0x12142334bcd9872 0x2d643c8436386c6)) (q (w 0x4015838716b3 0x1b644338bfa8057 0x13e40a38b0f11d6 0xe1e08d82cd08b2) (w 0x2abe4758867155d 0x33a25e9c2691289 0xd5c22a8013007e 0xb3447586170bee))) (q (q (w 0x1bc04681e4807f 0xc5417b81d7155e 0x315c11241e585f6 0x1b64557c08f03ce) (w 0x2f6e16688eb10ce 0x190c0cd80530429 0x35c07580e7054e 0x1bc046817702ea)) (q (w 0x1374395872117b6 0x61c27c84ad171a 0xb3416c845903ca 0x1ffa0f2c38717a6) (w 0x9a4413811b0222 0xfe50c803e870f 0x22721c3c387028e 0x30e40a38bdb93be))))))))) (q (q (q (q (q (q (q (q (w 0xe1e16688eb070e 0x46c2a1c2cd0a85 0xe1e0f28187070e 0xfd423f8db71045) (w 0x2f6a5eec50109fe 0x27d25edc2cd11d6 0x2345528695090a 0x2f6c0258aaf00de)) (q (w 0x61c5ee84d709b6 0x1d6c40587df059a 0x7941c38bd30e7e 0x634080010056) (w 0x5ec3738ac90ef5 0x23da0f2c1870057 0x2241c3c3ef0902 0x140427f811f023a))) (q (q (w 0x1ecc1b1817302ee 0x1ca426e87ab0e8e 0x1ee24fac0ed0f7e 0xac4fa4bd38aaa) (w 0x28a2015c0010ef6 0x9a43dd84171212 0xb34532490984a2 0x2f4a484c90914cb)) (q (w 0x227c21087b715da 0xfdc30c89df0a72 0x1ec45148a53127a 0xb3447587bf1212) (w 0x1a0422c8a6504d2 0x108600086e70056 0x3ac07383f3070d 0x2abc5fe850109fe)))) (q (q (q (w 0x1ecc134803f0096 0x137416687ab0e8e 0xfe3df817b0e52 0xa944a280d71325) (w 0x10840bd82cd007e 0x634080010056 0x3372015c22f0665 0xfe0f485bb0146)) (q (w 0x3b43928b0916e5 0xe1e046844302ee 0x121c37d442180de 0x21d2221cc1509fe) (w 0x21d2340c73d1946 0x1a0426e8829034a 0x28645cd44438886 0x1a064c8807908a2))) (q (q (w 0x1a04484cb090a01 0x2b2436e46818302 0x1a0c3c84a298e4a 0x10843408a2909ba) (w 0x2aaa210c18102fa 0x108422146818496 0x1bda210c18102fa 0x2e6a341c3f707ea)) (q (w 0x13fc341847f0aaa 0x5da514c1810a02 0x1cac2428d671746 0x140c26e87210e66) (w 0x137436e8ca300fe 0x28a60c0817d1452 0x140c0bb845f07d1 0x694555c07f14cb))))) (q (q (q (q (w 0x40c08a290dfa 0x40c0817d0886 0x28a624388208003 0x1042557c1d70725) (w 0x2f4e03c8ba388a2 0x2644189830f057d 0x153c29a42bf971a 0x1bc5e982be97b7)) (q (w 0x1ba15fc4c9155e 0x1e45d18aaf811a 0xafc26486e31322 0xbdc26481e51792) (w 0x40c3816702be 0xafe15a829283cb 0x1e444148ba381da 0x79431f4bd38f7e))) (q (q (w 0x27d458980ce83cb 0x2d743bd40cf82f6 0x12b4264817b019e 0x7940bd84f10982) (w 0x2d643df40cf8002 0x5ec27884c1019e 0x1a12067c00103ca 0x7940bd84f10982)) (q (w 0x3b45fe80ed0002 0x674241806e8c7f 0x1e3a0cec94b05b2 0x33c5e9819d0c7e) (w 0x33e12881e502f6 0x6760b3815f05e9 0x67427884c11289 0x33e00080cf03cb)))) (q (q (q (w 0x22ac27f448385aa 0x426484591486 0x33c24182510556 0x17da067c00103ca) (w 0xb34560448388a6 0x406784830992 0x121c36486fa8bef 0x33c0fe88728c7f)) (q (w 0x18fc3de468582f6 0x33c0bd8685090e 0x33e06785f70592 0x17dc0678655030d) (w 0x7942fb80cf0862 0xb144b940cf8002 0x5f40c084830886 0x606784210002))) (q (q (w 0xa8c08688b50885 0x10841628001054a 0x6067817d0302 0x16ea067c3f713f5) (w 0x2fa20f2c555049a 0x10c603784219a4e 0x120e113808d0421 0x17de5c78a430e09)) (q (w 0x9fe482827f0e09 0x18fe48289690e11 0x2ff222ec45d0b89 0x3845f4465581c2) (w 0x1a1e11f86868d0b 0x1b260d58a310445 0x4ec0af8de504e5 0x165403a4873863e)))))) (q (q (q (q (q (w 0x3406581f102d6 0x1d66f2863b04e6 0x9cc53f80bf0231 0xb544ba884f0be6) (w 0x10ec35640cb808a 0x11416a8118920b 0x25a606981189297 0x18ea4faca5f0b75)) (q (w 0x244c4594ac18b2e 0x10e41dc80831627 0xdfc25c84bb15c2 0x13440b9850109fe) (w 0x21c64c4b598246 0x2b8420e84390772 0x13fc1bf84b90976 0x21e09184d10a02))) (q (q (w 0x23c25aec17b0e61 0x2f4e117820d0556 0x2f7641085911035 0x2fbe37b85910de9) (w 0x200c3e78753010d 0x1eea5fdc8190e6e 0x1eac3d88729010e 0x1cf2616c7b30e8e)) (q (w 0xb241524c3f96b2 0x5cc2588464989f 0xc545b04c5189fe 0x1d603a82f498bb) (w 0x2c44273831f0286 0x14e44e84c65830e 0x17b42bd861518cf 0x31ac5fb878a98d7)))) (q (q (q (w 0x155434485d1081e 0x11fc08b86150a9e 0x2fde0bd85ed0196 0x9cc00681f11749) (w 0xf3406384c698d7 0xbb4319859b04e6 0xd9c63843cd98d6 0x228c366819f0c67)) (q (w 0x443e889d30daa 0x2e5c0058345001e 0x14541e685970196 0x4037817b17ee) (w 0x4435588a2879b 0x32c5cb800b001e 0x13e40bd83cd0b2a 0xf36000806f08b2))) (q (q (w 0x32c2e8834b172d 0x17b451f84bf09ca 0x6fc55881d4897f 0x7c45d289d305f6) (w 0xeac00680090a2a 0x22a431a84c70c1a 0x45408b8989172e 0x51406380cb094e)) (q (w 0x12fc13980090022 0x13e4632817b079a 0xbca08ac00108b2 0x1aac3c541179522) (w 0x2dd42aa8614837f 0xbec3178d41037e 0x29a1e6c06f022e 0x40c01785b1039a))))) (q (q (q (q (w 0xb54022894b0c32 0x2c4f588a28207 0x17cc0698103172e 0x13040a28cc10c72) (w 0x13e417a88b90236 0x6fa081c59508b2 0x164408182fb1a82 0x13e4632817b079a)) (q (w 0x454000806f08b2 0x18ec26082f48207 0x155412685b6879b 0xbec6a081bf097f) (w 0x319408a8103079a 0x4037845909f2 0x456355877a8207 0x140a081c06f0206))) (q (q (w 0x1a0c28041bf8d06 0x2a466a684be8b63 0x2fde37d82b50dc5 0x131c035856d03e1) (w 0x18e417a863b0d62 0x2c44273831f0286 0x140c15a8c9698cb 0x31ae4ad84870c12)) (q (w 0xbec1f88d410f15 0x31ac2ec8639190b 0x8c433a4c6b8982 0xbd41288ba30f16) (w 0x256c33acc6b190a 0x31ae4ad806e9747 0x3216304893709fd 0x131a643c5570b75)))) (q (q (q (w 0x2804645c6390d62 0x116c17b81f100d6 0x121c0378117011a 0xfbc26b8a149403) (w 0x35ac50ac50309fe 0x1df451d8724992b 0xbec1f887850e86 0x164463584871402)) (q (w 0x2806632806f1746 0x285c19984c91305 0x19d633a88210462 0x121c1268a5f0b71) (w 0x1bc500867512b6 0x31940c3806f022a 0x40e00081030d1e 0x131c035856d1365))) (q (q (w 0x18e46f2863b127a 0x2c44273831f0286 0x15b61188a1a822b 0x311c272893d098d) (w 0x1b5c0f6806b0b36 0xbd413489df0ada 0xb344758a0505ee 0x18ca33ac4590af6)) (q (w 0x75436686d50336 0x9344f8800f0fa2 0x1144ef8a910aaa 0x164408b82690a2a) (w 0x1bc16688eb0cea 0x19d431789728ceb 0x15641af4675859a 0x24f61668b970ab3))))))) (q (q (q (q (q (q (w 0x1b545f4845d09fd 0x94449e800b001e 0x132427284530bb2 0x18ec31b8c3d079a) (w 0x15d222ec2cd11d6 0x29e436b44e5875e 0x1a2a49ec14705da 0xd9c283849f0d82)) (q (w 0x28f4532880f07e6 0x1d542fd88170a2a 0x139440f87d3100a 0x9a417589df0dae) (w 0x1ce4046893d13f2 0x350425f82cd11d6 0x45433a845d05f6 0x1bc22c82cd11d6))) (q (q (w 0x1ee41fa8a6488bb 0x117404687ad1522 0x23ac08a818700de 0x116427c8103059a) (w 0x23b44b441158002 0x4a22ecd1306b6 0x9a40d885f506ae 0x18e456a82a5054e)) (q (w 0x23ac08d84c1028e 0x7b42b686d6897f 0x19d6605857b1302 0x18c4548405014d) (w 0x1ac645824d00ba 0x19d42c881f1001e 0x9a4605804513be 0x1bc25f82f705ea)))) (q (q (q (w 0x2ffc152406391d6 0x9a4363406b85da 0x204c3198bdc85db 0x285439c44bf904a) (w 0x18ce3aa88050fa6 0x12fc2438d6b13ea 0x12fe2bd808d0ada 0x19d6412893b1025)) (q (w 0x35ac31982310419 0x12fc2db8675090e 0xebc00944bf811a 0x12fc2bc83af868e) (w 0x7040d981c70a26 0x23ac153819b13be 0x1b1c0008bff05d6 0x1bc031806b05da))) (q (q (w 0x3252031c00118ca 0x2343de8729090e 0x18c3d987470f56 0x454632818700de) (w 0x18e081868f0002 0x18a035c4871909 0x1ec2031c1030592 0x4563df810393f6)) (q (w 0x2712176c08d07d1 0x172c2bc44bf8742 0x19d641682108c67 0x1a3e37e84cf0ddd) (w 0x2b82363ca7508f9 0x1fe439c882d811a 0x29fa49eca171277 0x2b84394496988aa))))) (q (q (q (q (w 0x1cba4b9c7b1011a 0xc5441149839346 0x2d643bd49b38e72 0x1d1c3d587b10e52) (w 0x48c3fc49f58f66 0x27ec3fc4a018e72 0x28ee34188231437 0x14041f68ad10b71)) (q (w 0x29d631e86c2947b 0x28ee50b85551475 0x116c17b82fb0055 0x2b460eb82108057) (w 0x28ec347822f0056 0xae037888d011a 0x1efc3d880cf0dcd 0x13e416a802b1477))) (q (q (w 0x23c46ed82128057 0x1e043768b11845e 0x18c01584f70f5e 0x11f2015c06f011a) (w 0x155449e4b5986ee 0x13e461c82d5111a 0x1fc418a8b8a927b 0x13dc3d7872f05aa)) (q (w 0x18c015817b127a 0x1a74583402b80de 0x246c247830f127b 0x1bbc15a89e70662) (w 0x1ba436f86f10df6 0x14041fb83f307de 0x1b8c06787829717 0x1a9c37e4b8b9716)))) (q (q (q (w 0x2e2e5c588290f22 0x133c3fe891b0f05 0x246c3c84ba3845e 0x1a3c1178ba31052) (w 0x2c4251dca3b1716 0x1ebc3c086ed011a 0x260a51dca3b09ee 0x2e2e3d787f1114a)) (q (w 0x1ff439882b51345 0x20243ac8c3e9747 0x1c8449e4bdd8fb6 0x124c1f7872b0e66) (w 0x27ec18a830f091e 0x2f7448d8b6113ce 0x31743c74ba39746 0x1cfa5d1cba30e4a))) (q (q (w 0x2345d187ff15c2 0x2e2c27b8c3913ea 0x18c0158a3b02f6 0x26bc379402b80de) (w 0x84410a8227033e 0x5d408d82f703ae 0x16c4588850107da 0x7dc18b4a3b80de)) (q (w 0x23451d89089717 0x30543734a3b80de 0xbda51dca3b1747 0x19d203ac31f00ea) (w 0xbcc08b81d70b22 0x132431d807510e6 0x61c046831f1476 0x344a03ac02b00de)))))) (q (q (q (q (q (w 0x67c379854b0a42 0xc5c13c887f0336 0xcd419882270452 0x1b7c37886fb056a) (w 0x187416c89091622 0x1bc2d88ba302a6 0x1bc63284f9011a 0x19d63f986ac8a43)) (q (w 0xe8464284fb07cd 0xad44368bef10e7 0x18ec58886fb0dde 0xaec5c549098992) (w 0x8bc47883330422 0x1d0c371878f1477 0x242630e89090f0a 0x5d45c5c4b307cd))) (q (q (w 0x24243d886e707ee 0x54c18f8c650a42 0x1bc16c8187011a 0x2a4203ac02b00ea) (w 0x5540ba45218f86 0x2341998a1702ab 0x14843f589098462 0x252a548c7af0e5e)) (q (w 0xbd40a580f30172 0x128c27b80cb1172 0x32e26889ba8173 0x252e39487b10f6e) (w 0x1d544028087103d 0x2e8e39c87d30ff2 0x15545d18d411859 0xbec1ee82d5111a)))) (q (q (q (w 0x2a4427b84a30172 0x47c0ba40b982f6 0x94414986451226 0x2a46037808d022e) (w 0x2a445d1c30d0661 0x1e0448487eb0b22 0x8a43f287c10e96 0x18ea548c06f066a)) (q (w 0x1fac1268a911b76 0x2a4603787c31212 0x2f7626d84d70d29 0x13e439789031521) (w 0x1cf2548c7af114a 0x242643682b51212 0x30b63c18ae10e49 0x11f2484c08d1212))) (q (q (w 0x103c06b847f1866 0xe845448293190a 0x23408b873704a2 0xad427b873100de) (w 0x18dc20189229867 0x248e2c880db0c76 0x248c39b88731865 0x1cc415a8335044e)) (q (w 0x1bc04684f70e7a 0x30ce57087fc90e7 0x2e940a54c3d811a 0x19125d2c1f105ee) (w 0x14643034ba39746 0x18f45d14c3f8a3a 0x1f1454487ce9747 0x62c10a4c658682))))) (q (q (q (q (w 0x13446324c6b831a 0x30fc6358ba30f8a 0x3940748ba50096 0x248c08b82510526) (w 0xad419a82270452 0x1bc0468873187a 0x242449d8c2d09ee 0x21ce03784f7011a)) (q (w 0x27d2484c30d0c99 0x21ce03784f710e6 0x234491cc330e79 0x24ec1f88c2c9277) (w 0x21cc17d89f5011a 0x2e4548806f09ee 0x1bc015807502f6 0x3e4426402b80c6))) (q (q (w 0x2e61668075911a 0x1ebc376808117a5 0xac03180b910e7 0x2c3c3f849f580de) (w 0x2a460bd872f0f5e 0x1ebc54885210091 0x1d44fa806300de 0xa9a024c02b059a)) (q (w 0x21cc0154075974e 0x2d82290c06300de 0x1fbc3f8831509ba 0xcd4155820c90e7) (w 0x1a724fac08d041b 0x1404247849307de 0x1f041868b0709fe 0x2a46037874b0fca)))) (q (q (q (w 0x124c1f782bb1279 0x13fc2808331091e 0x1bc3a587e50f82 0x2c3e5ff82a6927b) (w 0x2e962dd8ba3838e 0x1cbc4fa8a911279 0x55249ec06f02f6 0x4620aac333011a)) (q (w 0xb244988a9197fe 0x45c1348969008a 0x1bc31d86390b22 0x28c5a1806c974f) (w 0xbac5d283ed014a 0x23ac44b814713f2 0x1fac5d382c913be 0x13240aa82270462))) (q (q (w 0x13e40468873127a 0x1fbc290817b0e5e 0x18c037802b0f5e 0x2f4c37d40638092) (w 0x21ac4e4897c814b 0x148461d8a3c8a43 0x8bc37e8b6105f6 0x3e44fa822712c6)) (q (w 0x1a3a439c06f011a 0x23427b887317a6 0x1bc04680a500de 0x148607c852090e7) (w 0x14e415d85df0c0d 0xfbc34a85bb0c9a 0x1404247849307da 0x1b7c37886f909fe)))))))) (q (q (q (q (q (w 0x89c114822f0dd2 0x23429085b1041a 0x6cc1bb420d80de 0x17d423e835b0072) (w 0x330c15386b11262 0x132431c82c901f2 0xc7c0468521041a 0xac43980a500de)) (q (w 0x18c04681870092 0x13dc08140a580de 0x313c35886c68207 0x140c264847f0c72) (w 0x40c3df88930a02 0x23405286e707ee 0x12403782d9030e 0x296015806301f2))) (q (q (w 0x330c081c2fb16e9 0x1ffa106c2690a42 0x1a52290c73118ba 0x124c1f785f5954e) (w 0x1c844f389fb091e 0x2d8418a872b0e66 0x1cfc04388268d63 0x1ac43ef880b0eb6)) (q (w 0x234491820d0a42 0x1ba043c4f71872 0x9a4627420d9276 0x71c566452181f2) (w 0x1fe416482a70a02 0x1ac64fa82270462 0x192c0eb80210429 0x46c056813105ee)))) (q (q (q (w 0x124c1f781750d2a 0x13fc2808177091e 0x23439587330e42 0x1ce2363c08d15c2) (w 0x71c0e08ae116f2 0xbec6a082c9054e 0x1ac604686b10d8e 0xd7c1bb844d08f9)) (q (w 0x16ec42484050232 0x1a6469681c7001e 0x11416489df054e 0x1fe448b8c4f04ce) (w 0x1cc40aa82270462 0x3e429086b10992 0x8c1f5415589ee 0x4c425986950c96))) (q (q (w 0x5dc0ba8d6b015a 0x132c39587330e42 0x1ac40aa84d1099a 0x83427b808d01f2) (w 0xa9a0aac06f09ee 0x836164824d11ca 0x1240378155010d 0x2940bd802b00c6)) (q (w 0x13dc052817b12e6 0x2992015c06f00c6 0x12604686ab1612 0x18e015806f004a) (w 0x5d2043c6ab0ef1 0x55604680a58242 0x1bc04386ab0e4a 0xac012806302f6))))) (q (q (q (q (w 0x5dc06b807480c7 0x8bc03e82cd010f 0xac03780630dca 0x28542408694889b) (w 0x47c1f983ef154a 0x1e543a2875f14ca 0x1486037808d0f3a 0x140c27f83f317b9)) (q (w 0x148439346b1893e 0xac012844d02f6 0x1b1e1668db6889b 0xccc18181a514c9) (w 0x372c0ba475f811a 0x135426c80eb07e6 0xc0c5c6817714ca 0x1b7c37886fd10e7))) (q (q (w 0x2343af822f0dd2 0x1c84439873e9247 0x5d4090872b0e66 0x1bc491817b011a) (w 0x248e046808690e7 0x1b1c25385551a25 0xb34491822712c6 0x18c226887300de)) (q (w 0x248a363c02b004a 0x2fe40ba4923859a 0x66c47f87369263 0x5d415380db0242) (w 0x5dc53280d707da 0x234166806f1262 0x5ec49182270462 0x9403788730d8e)))) (q (q (q (w 0x113622680630056 0x1b1e30482ab010d 0x1c9a439c1fd0dc9 0x234439817b0d62) (w 0x1d143ca879d090e 0x2992358c0250f4e 0x23fe37d887387ee 0x176447f84870d8d)) (q (w 0xccc04682fb0c72 0x3212363c75f09ce 0x2be23afc2fb065a 0x3ac15d81751752) (w 0x1d7c47fcbe90662 0x1bec243822d0dfa 0x8bc37486df0de2 0x940c3808d0d8e))) (q (q (w 0x18c22686b109f2 0x842031c02b00de 0xccc046817505be 0xcb4035873c845b) (w 0x1ae17d88d50602 0x23fa16fc0a50e79 0x48439587330e42 0x146430246c782ea)) (q (w 0x1b1c16f475f8a3a 0x5ec116806b011a 0x9403786b100c6 0x16da031c44d0056) (w 0x21cc373406b8382 0x5ec0528728845b 0x94037808d045a 0x18e01580630f26))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,138551015710807),(1,5839020054),(2,14794586003383372562438),(12,1188976691515629582),(18,117660630597718),(21,105565667049625),(31,72846451646433980965052561),(35,954875284208885897),(36,100065222516783),(49,117660630499481),(52,8043694750228364476572),(53,132506990739623),(55,1425454),(58,6789226060323517489166),(67,828762939971723278),(69,117660227911766),(74,11678122127),(75,1062978719844090060),(79,9335115465721481019580),(82,3959660558),(89,282270278373146871828672757766),(92,136903627563161),(98,1099011912359174291),(101,7181393949),(103,8389353489),(109,1139543212648169648),(113,544983387359035417),(129,12685090881),(136,517964540790104090),(138,1135026965750349888),(139,1053945679448522926),(146,626471715551038917278556504230),(147,7896026202246511779890),(154,1094443435035164731),(155,9335174031211019190460),(156,3288653839),(160,9335174000970690338864),(164,132506990354608),(166,119859250954395),(167,1085497266528444561),(170,3959808029),(171,1115162498626862568999740453831568170053509146),(172,35738087718941),(188,1139543209359646895),(204,1819509228529090594),(206,121508585685149),(208,6107389999),(210,138548129792081),(211,1324114368627269638),(212,486447589735489583),(223,16107307096),(238,8966176092743229816966),(241,10994520702001000833034),(242,136905372598417),(254,720913),(261,7158165463547868733606),(262,8892267492866079768721),(267,7121289990348647784615),(299,58827831902255),(300,873799495061995695),(304,14757656497436332810258),(305,963856641651556376),(306,11289920815357093109778),(317,112434676557185976996888658),(319,1116992773347090489),(351,544971292731129878),(352,963876435344367639),(365,136905372598448),(368,1085474175173714095),(374,5369282607),(387,788223404418801720),(395,307039355139028688265558638620),(396,2434136767347830231678982132613144),(424,14794739153262386675778),(433,5839069206),(436,48384350699527),(438,12027736550504988753992),(442,117661167575174),(443,126457260597382),(444,76171514199765411928932528),(446,1089973376754573487),(450,1121528814205984944),(451,9297978754053366800431),(457,35737282363409),(462,68727597441077),(468,626468994213399531621845516444),(471,1058466322579603590),(472,119860459298954),(473,128656552321162),(474,128657491845258),(481,1058448728716075162),(486,9335115471218233794738),(490,76171514199740671709274283),(494,139104933011672),(504,66524816048183),(517,16107839632),(518,117112015749264),(520,136904768421980),(522,284756435538809090376894529542),(527,12470404365078758055954),(528,117659959230511),(529,12470512453668838203410),(532,9187577560622870315190),(536,117659959410840),(537,1089988771796639923),(538,1089990970819895442),(542,1085484072456175761),(545,1135043456009371735),(552,15637799054),(557,1269774),(558,344405803023337388795743024533462777462920),(566,277328793864097632646026510352),(567,119861331779735),(577,11878653994),(581,1085497266327126161),(588,963849490866233359),(589,1121515618656944322),(590,8523269561548874842287),(591,15089828501748160110606),(607,68726658129946),(609,136905574121649),(623,307042983687564127608225759266),(624,1139544312226996437),(625,132502963200081),(626,1062978719373934731),(632,138553297944732),(633,133603213631638),(634,1135028616360984765),(638,66526628151369),(644,194620672491619),(645,194621209362531),(646,194621209395299),(648,995415378108162204),(649,16242229475),(650,16242262243),(656,837765194041475101),(671,132506654998704),(672,277330306866276256178634063906),(673,1121496924475826202),(674,1621361844068098120),(676,1085494517279621265),(678,1135026965750415424),(684,9187451442788793073848),(694,62129655259183),(699,9335174031210683580598),(704,2312358120432819174024336059219974),(707,123616834470152191827386402),(708,963867638781313110),(709,277331515939669825596508438562),(710,2515288693821595332952751874785324),(711,13429788193594314162220),(723,544997683224911928),(724,1139514067401703472),(728,16107307100),(755,297140974714950986839901093940),(756,112434676561689027270869044),(757,1135043460169924701),(762,2535548813854562320350264173240354),(763,6715299437806151417870),(783,1089974476467519658),(793,9039999100033305043114),(798,14351864145614343323654),(799,1116998270905163831),(800,14499438098204019736582),(801,1825580289944514897476308764278790),(802,1747451634491162658),(803,282280554242613596177798807570),(804,14942159955973048975366),(805,15089733908562725388294),(806,1842027226665943074),(808,3350793),(810,11677655065),(811,100065222524982),(812,1139516821147631786),(813,1787984031137497122),(814,76170997470230226033410202),(815,14499591248083033849922),(816,64684283546847403920375894),(817,846779546028261515),(818,3186983),(819,9003105606931707560027),(821,68727060914280),(822,101713214709819),(823,163425616307353245215308726278),(824,3350827),(826,4421872330836653025046226767724572),(828,34458075451054643992690706),(830,62126769537041),(831,1139547611231355057),(832,9298280541961001115832),(833,16107307089),(834,5838856217),(835,100617059180686),(836,15705358563),(837,891353100192596835057327996998),(838,3187015),(839,1135026962529230864),(840,3219821),(841,5369315345),(842,15052993570294320398402),(843,3285347),(844,127005942538390),(846,14942313105852063088706),(847,127008761127095),(849,3187027),(851,544971292731105297),(853,5838921775),(854,2515266406971510306941989988876316),(855,963872585308356635),(857,124804368777350),(858,80273610948643),(866,80273610948709),(868,100617059221646),(870,1035908187906162790),(871,6241755206),(872,20771621605574722358532351492748804162),(874,1089951383434608754),(875,1080944184179867760),(876,702641815480746012),(897,170161124192880507379636677883731208896578),(913,96216999379079),(918,1116972981198831736),(928,1121529913046376658),(932,1053922586415644778),(942,1121529913046393045),(943,8121000024),(946,9335137998014409965762),(949,132506722107577),(950,132506990731457),(951,1094477525197996179),(954,102158438020457321854566470),(955,1089990971155439762),(996,657604719695413264),(998,409875400350056518),(1045,13429788191944845393964),(1046,6107291677),(1047,7583907910),(1048,6980165699),(1049,121510599205058),(1050,109408387129442),(1051,828762948562706567),(1052,1117019161626460249),(1053,8486186887577791701081),(1054,1117024659184681049),(1055,6107389974),(1056,1117012566838542358),(1057,846779546229465235),(1058,1117012018828288152),(1059,1094503917638443206),(1060,977399330331181209),(1061,100617126535307),(1062,128105454166166),(1063,1139547611231617208),(1064,247613398103517356856889933858),(1065,100617260687510),(1066,12282380438),(1067,15839617219),(1068,100615380738099),(1069,119311240405195),(1070,584374197285134641396436189324),(1071,6107389966),(1072,1058448728514674830),(1073,846779546028187787),(1074,103366643630123),(1075,828762948495417479),(1076,76473524293741835720483018),(1077,1094478076094898346),(1078,62126769504303),(1079,1080983767806247005),(1080,7584022545),(1082,8120885328),(1083,4464621021529240969264),(1084,544997682687975472),(1085,544997682688041008),(1086,8965991420966902775942),(1087,544971292731129894),(1088,8892375605098747134086),(1089,1062978716488294539),(1090,3691192334),(1091,68723839295544),(1092,1139543212648366288),(1093,1044962122311065775),(1094,1121523864993988761),(1095,1139547611231568050),(1096,1139543212648317130),(1097,851266649557827642),(1098,1121530463808848073),(1099,963850593868234838),(1100,707150362641645626),(1101,981864992377716826),(1102,1134987379708313724),(1103,864771402066083904),(1104,837749804301860922),(1105,819735405792378934),(1106,9150548936445525671993),(1107,1040432131183337622),(1108,1139532216458084546),(1109,1117010367546597430),(1110,1121530462063755417),(1111,1121496924475826326),(1112,963876435008340014),(1113,14315123807345938333762),(1114,136903694680231),(1115,1139516821147631770),(1116,103366643826827),(1117,1058448728581857446),(1118,1062978718233223343),(1119,1085473625686343855),(1120,1139547611231699122),(1121,1094504467595583658),(1122,1094503917571162290),(1123,9298280537558256320614),(1124,1139547611231748312),(1125,9187528005075795230806),(1126,1139543210634641553),(1127,132506654916783),(1128,1044962120432017583),(1129,1040432130981970062),(1131,68723839205405),(1132,8929061886975671803965),(1133,842269348726947979),(1134,9298280542513911234761),(1135,15503745190),(1136,783706608773414958),(1137,842269899086766219),(1138,132505111232679),(1139,106114617491598),(1140,106115154436238),(1141,842274297670213779),(1142,132505715417264),(1143,1117010367009726510),(1144,35737886384145),(1145,64684099083895969310842941),(1146,8633918497494601515146),(1147,2028448957264014187361744988487686),(1148,247607957051759257103510880262),(1149,128101225758776),(1150,66528238567449),(1152,103912238383212),(1153,12684107832),(1154,2515266406971510302438390361505820),(1155,9298244486775166140572),(1156,123616354697178088860827677),(1157,563016481593065532),(1158,66528238559257),(1159,463924642386993199),(1160,129207784136843),(1161,14351864157160289263626),(1162,1121524412534620214),(1163,9335169527061703000269),(1164,129207784038539),(1165,66524816007216),(1166,62129386676241),(1167,1139543212648317098),(1168,96218408665131),(1170,139102985822269),(1171,62129386684433),(1172,544997684231405585),(1173,1139544862318485724),(1174,1116999922856960055),(1175,517967838720778295),(1177,116010960470195),(1178,101167352127535),(1179,139100838338653),(1180,517946946456313882),(1183,132504104698039),(1184,96218408689806),(1185,517972787932512298),(1186,9298023807094353002650),(1187,139102985756733),(1188,977391632407462054),(1189,1053962172458303552),(1190,1044962122311188519),(1191,463901551636135983),(1192,136904701575321),(1193,18943527403751223005433429638244778050),(1194,9187577545770603921478),(1195,8560329705974532849858),(1196,1139544860908855483),(1197,1116992771199787055),(1198,130304007086160),(1199,905332938857906342),(1200,8560226104488653357120),(1202,70730646769417284110114830),(1203,563012083009683516),(1204,134702188167317),(1205,563012083009585200),(1206,16175169744),(1207,100615380688935),(1208,247607957310049708431095586822),(1210,16712106200),(1211,684627416971264024),(1212,2028404386284037923462672724082694),(1213,136355885326525),(1214,1094477526070509718),(1215,1094477526070542490),(1216,9335169527061636006076),(1217,7895909093814806519864),(1218,517963990832963606),(1219,8486466091509342396455),(1220,119311374540934),(1221,133605831188693),(1222,136905573982409),(1223,123615616849935886723506194),(1224,5838921742),(1225,1269782),(1226,5838684185),(1227,1094498968359362743),(1228,18943527408703889820046173562302840850),(1229,563016481593032760),(1230,68725584314442),(1231,247615514018863101733507317766),(1232,138553096110168),(1233,68723839270941),(1234,73449401725068866288173190),(1235,9298244509318241820880),(1236,601707171482019217629267410998),(1237,132506990739649),(1238,563012083009732682),(1239,1121528813870252208),(1240,50583642390587),(1241,9298239962829606625341),(1242,73753440677124285508771914),(1243,132502963167313),(1244,8892267458776856535065),(1245,58830046847005),(1246,58830449500202),(1247,213009),(1248,3959660566),(1249,544997684231471129),(1250,68725584248858),(1251,385050),(1253,1099011914909311159),(1254,62129655570505),(1255,7969961829224420171835),(1256,7584186472),(1257,15503999174),(1258,101167351095335),(1259,68727262249051),(1260,1094477526070378631),(1261,76473745663678469178458306),(1262,2332739578841431260239334627360802),(1263,12282175623),(1264,180241),(1265,1777744),(1266,48384350666807),(1267,8389353560),(1268,136905506873557),(1269,5838921754),(1270,8966176068551893532811),(1271,132506655146150),(1272,132506655146167),(1273,1171478),(1275,8120926233),(1277,8389353552),(1278,56630755123222),(1279,606225),(1280,1080983767806246939),(1281,73450914385104509913620614),(1282,1269807),(1283,56630755123255),(1284,8389328925),(1285,837769598262952107),(1286,9335151512112900833489),(1287,14942313105852398665794),(1288,7584055313),(1289,139104932995265),(1291,925788),(1292,1777756),(1293,1080983765725872208),(1294,15905726568),(1295,50031738896426),(1296,869297544366366874),(1297,136904768684185),(1298,9298276039463033012434),(1299,1121530463808970968),(1300,1117024656500138071),(1301,76473745654662473696542925),(1302,9187451427388851503174),(1303,66528037666919),(1304,100617193570454),(1305,136904768684225),(1306,950360688727310483),(1307,136904768684199),(1308,136904701657304),(1309,20605488353835892923809100182036029454),(1311,1139547611231781084),(1312,106115490054193),(1313,47832514355250),(1314,8560329705974331408578),(1315,1777777),(1316,8389533787),(1317,972895731106103367),(1318,1121514517064638615),(1319,1810649),(1320,16712106205),(1321,138554908754137),(1322,1810545),(1323,7584055384),(1324,9298280542513307263160),(1325,128106058186928),(1326,414381198463688733),(1327,1712216),(1328,972895731106496535),(1329,73450951463264434129682626),(1330,5839126542),(1331,1810512),(1332,1135039612953690316),(1333,62129319895114),(1334,851278747542053002),(1335,414381199000559645),(1336,1121528814205984976),(1337,563012083009462289),(1338,13466420430076284846086),(1339,35737819283481),(1340,101167352135815),(1341,116009685147786),(1342,1121530462130938039),(1343,116560246309013),(1344,30790016974873),(1345,58829979664410),(1346,58829979664443),(1347,35738087784477),(1348,58830046847058),(1349,6973711533054328791094),(1350,1085489020191482032),(1351,2454431560583041301546289728946210),(1352,7969822186296535220271),(1353,981878737481195666),(1354,65893393987040003142942866),(1355,68723436568605),(1356,56630755123282),(1357,139104395854029),(1358,133605831123122),(1359,846779546028163211),(1360,5839126553),(1361,247605539200129040543652265994),(1362,15089828501748159987722),(1363,15089999657227778498594),(1364,2028456387322249135360833805762570),(1365,5839126545),(1366,134706416558269),(1367,1425423),(1368,11878801468),(1369,11878801464),(1370,1085497266527543352),(1371,50031738937369),(1372,12507189738243388162054),(1373,73448811145479500027363354),(1374,1094501715594895510),(1375,544999332492271641),(1376,1139543211641512124),(1377,1085495067504287804),(1378,136904768684215),(1379,1139540462862344379),(1380,5838921745),(1381,101167352135857),(1382,132506721845329),(1383,925784),(1384,94011465785358),(1385,3691200537),(1386,1237018),(1387,12684107824),(1388,1139544860908806301),(1389,117269494144199087408644130),(1390,7158129430352400441490),(1391,1116992769119141913),(1392,6107144206),(1393,2271899778577775247328590166507564),(1394,2271899778577775247328590166507581),(1395,1269777),(1396,66524816048153),(1397,56630687957006),(1398,563012083009781840),(1399,139104932790485),(1400,15089733922307694616582),(1401,75264524642109967228797122),(1402,68725651284021),(1403,68723839295536),(1405,1085496717980950733),(1406,9597173830),(1407,901257829432717505183217172523),(1408,282280555275775397087943393298),(1409,35738087759897),(1410,247725470584586255),(1411,122105197422654854925770786),(1412,100065222467638),(1413,119311374540951),(1414,1139532215182966941),(1415,101167352037423),(1416,292764215503101966),(1417,2028448957264014187373290934427658),(1418,12175328519692197920838),(1419,127008761372883),(1420,563013732679901276),(1421,1085495067505336465),(1422,132506990485703),(1423,110016861793428818826592332),(1424,1085494518957662409),(1425,15089733908562725429258),(1426,6107389969),(1427,133605831155925),(1428,16175169617),(1429,132506990485680),(1430,1044962122311344343),(1431,128104917229738),(1432,1139540462862295197),(1433,20605488386034727095325722183845085250),(1434,1139544311555875029),(1435,58830449516621),(1436,297137347494842340577020051490),(1437,1094478076094898330),(1438,136904701575351),(1439,753741),(1440,534854176828931903333271257224),(1441,13623754766),(1442,792729752825897095),(1443,127008761258150),(1444,8117553791807177547798),(1445,1139516821147566234),(1446,76473524199153047258488986),(1447,16711876725),(1448,9335147005764091478195),(1449,8929066404872709161106),(1450,7933054826979652026503),(1451,1139543212648243401),(1452,69521204589670402100478086),(1453,1058449279075721355),(1454,981868841137815580),(1455,1058449279075868826),(1456,563016480049340476),(1457,73450914551754191149826242),(1458,138554573152451),(1459,1237006),(1460,134698295296056),(1461,1094477526137757862),(1462,9335137998015349522633),(1463,1139531659856060472),(1464,9335043359741414219832),(1465,8389263389),(1467,9187523484983694737458),(1468,132506721845340),(1469,262473513392659557448776171530),(1470,2150183033198864495656684560629826),(1471,8633913992245169733770),(1472,517970588104065111),(1473,75262753561001015309910150),(1474,9187451394952519974969),(1475,563009333223710749),(1476,8929061901822569136274),(1477,418884798493450254),(1479,5838675982),(1480,63227757641747),(1481,127558852821167),(1482,9335119983615564906690),(1483,1121515617918664857),(1484,1058470171877130378),(1485,1121523865061171353),(1486,1094478076094660755),(1487,127005405601962),(1488,563013182588420181),(1489,128105454166063),(1490,8892267493417849061423),(1492,14351864159359312551942),(1493,114912589840528),(1494,35738154885145),(1495,873796744135131270),(1496,8966135548799832473746),(1497,2028404386888390116771249403281414),(1498,8929066404873044705419),(1499,563012080190840849),(1500,1040432681274695830),(1501,222849156487367541195838472207),(1502,127008761372873),(1503,138554573168861),(1504,8670987639222433071242),(1505,9335151499467107565724),(1506,4280162589091381600311),(1507,8670811983992216232071),(1508,138548129792092),(1509,508942495712141337),(1510,138553096110160),(1511,117657945710681),(1512,127008760782983),(1514,1139547611231699154),(1515,1040455769877831815),(1516,1121528813870399654),(1517,136904701427878),(1518,15052993575241854238749),(1519,563013732679901244),(1520,522480785875066930),(1521,129207784546474),(1522,463901001343385614),(1523,131953609867318),(1524,385046),(1525,3691372569),(1526,463901001410535438),(1527,9335119933581074186256),(1528,7583907854),(1529,131956831207512),(1530,1135039057962598488),(1531,9150404794861318774800),(1532,1080966175620202523),(1533,8929278059757248929839),(1534,1425430),(1535,1237039),(1536,56630687907854),(1537,1135039063265132714),(1538,8929021365024385925136),(1539,1139516821147066461),(1540,7158183480145401471146),(1541,1139547061408858300),(1542,824256600088977543),(1543,1135043461848514738),(1544,1135039612953886896),(1545,981890279064297536),(1546,753681),(1547,963856090553565201),(1548,1040455773099180166),(1549,1094503917571063974),(1550,1094503917638443174),(1551,12416573610),(1552,101716571013262),(1553,138548934844507),(1554,1116978479696125980),(1555,1117012564556595289),(1556,837755298839748666),(1557,1139543212648366256),(1558,981884784794320910),(1559,58829979648070),(1560,58829979648014),(1562,968374537145409671),(1563,8929070911221920907410),(1564,138553096110173),(1568,8670987648018593210506),(1569,1058470170803527855),(1570,129205167136943),(1571,1139544862251368636),(1572,96768768483463),(1573,96218677125255),(1574,96768768532615),(1575,100617260572822),(1576,50033685356566),(1577,1139547607875936432),(1578,136905573728423),(1579,1135044011536875687),(1580,8634116660276386717862),(1581,128655344214191),(1583,134705611301043),(1584,1139516821147680944),(1585,977399328988913830),(1586,128657490935875),(1587,15637291116),(1588,58830046847002),(1590,136904701657263),(1591,1040455770481934478),(1592,517972787932479526),(1593,1121523865061171383),(1594,136353804386393),(1595,9150688559029829476539),(1596,134704335896755),(1597,133605830836307),(1598,1135035757280059467),(1599,1089954680358510679),(1600,96768768655499),(1601,1089973376754573478),(1602,1139514067938639928),(1603,132505111437488),(1604,1135044011470176432),(1606,1044952773643403353),(1607,128658095595687),(1608,58639839069350577686372486),(1609,9334899240155627520048),(1613,73146875099735434166681735),(1614,563013731270271005),(1616,517972787999858726),(1617,85771571306524),(1618,1053944579198673062),(1619,57181517570086),(1620,96768767614991),(1621,119860794843274),(1622,1135033558256771143),(1623,101167351849095),(1624,1121530459983372438),(1625,7158129430351393734795),(1626,7583875086),(1627,9150675058121249792105),(1629,1062978719843827886),(1630,9298249001915302977622),(1631,981870491076845706),(1633,968375087236792473),(1634,8892389116999019921579),(1635,9298276039463032807607),(1636,1094477526137757873),(1637,74960337634145321691955320),(1638,9298249016208954138736),(1640,106115490054319),(1641,136902151209135),(1642,544999334170386488),(1643,8670843516337842946223),(1644,15089733908563463725062),(1645,123615100178949695544115210),(1648,842270998262898835),(1649,1094477526137757831),(1650,563012083009323025),(1651,8634121186418619629703),(1653,824254950485901447),(1654,846779546565165203),(1655,8670987630975357599883),(1656,16174940269),(1657,968375087236792467),(1658,1040432681274720431),(1659,1040455773099319430),(1660,76171514204269011489194167),(1661,1058472918978617519),(1662,1058470166910853254),(1663,66195846802871445708161179),(1664,8120926295),(1665,1135044011537268920),(1666,1135044011537260737),(1668,127558852591801),(1669,120409946644614),(1670,101167352111254),(1671,100617059246230),(1672,1085473624813813895),(1673,9335137996364001443984),(1674,9335137998562622144688),(1675,119857236893723),(1676,119857236893710),(1677,481918149437308975),(1678,1139547611231748280),(1679,8486484121854260568154),(1681,58830046847035),(1682,1139544861982597307),(1683,117659959230487),(1684,837753101695549498),(1685,1089954680828477532),(1687,837755298705260571),(1688,8486186851289478258711),(1689,8633895931661399801870),(1690,50031738871825),(1691,4966629423),(1692,47832514355238),(1695,97318524502158),(1696,62126769537071),(1698,138554573168781),(1699,968380582781444234),(1700,136904701575361),(1703,138555110088899),(1704,1099011913835569335),(1705,96768768458887),(1706,3154329617),(1707,14942425704639981224002),(1709,1117010368285352025),(1711,601697498894834647785387901073),(1712,112736502093620529255030818),(1715,15053106169082238533698),(1716,1058470171944239243),(1717,991305),(1718,1040432681274515591),(1719,837770698042949747),(1720,74961296887361746305032252),(1724,1324114368627269655),(1729,64684431138816591129526358),(1733,1058442681200525451),(1734,563016481123041333),(1735,963876432860856348),(1737,1040455773099180175),(1739,963856090553622614),(1740,529896674458650665234094448726),(1742,50031806079018),(1745,1121530463808970936),(1746,9150548936445525671996),(1747,131955757350998),(1748,963876435344465943),(1749,623994927707687823643039678524),(1750,1121529913650503855),(1751,96768768655375),(1754,623996742129835736280395857980),(1755,136905372663992),(1756,117659959230478),(1758,963876433666162704),(1759,53199193189111658608508943),(1760,963876433397727248),(1762,963876435343884314),(1763,68727262109756),(1764,68727060275217),(1766,1139543212648358064),(1768,62129655119889),(1769,13282196226605725794342),(1770,963875885252526140),(1773,31339772698638),(1774,274752016621166614),(1775,112434676557185976996626482),(1779,292764215704494102),(1781,6107562013),(1783,3959660561),(1787,9335174031210683621558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082629 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15d406d8b2b1755 0xb3403a422d8b22 0x8bc588877901f2 0x1e9c4fd8a3a85bf) (w 0x1e6c37283f705be 0x23427b87450f3a 0x1ffa16fc18702a6 0x1e0a226c22f15ee)) (q (w 0x1bba358cb110342 0x13dc35886c78342 0x2e603780b9011a 0xa9a358c48f0ce9) (w 0x1ac2439c19b0556 0x35ac2808503078e 0x18743e283f7013a 0x68411787fd089a))) (q (q (w 0x84c4398334813b 0x2e404e86c6889b 0x1bc04684f705be 0x18c0c381530056) (w 0x1e6c4168726813b 0xb7e0468d188173 0xac03780b98172 0x2740bd806309ee)) (q (w 0x23442f87b0813b 0x18c27b809d0f26 0x1862015c02b00de 0x3b43c140638a8e) (w 0xf04572409d8fc6 0x14ba358c6250c52 0x12ea363c34b068a 0x21ce26685010772)))) (q (q (q (w 0x52a46ac13f1b05 0x203a47fc0070012 0x67c0ea854f0aaa 0x2a9c6b349238336) (w 0x213c0e38c829263 0x194c077493b8c32 0x258e118891a927b 0x4a34cc2c90d31)) (q (w 0x189a4b9c8b914f2 0x275410a42818502 0xbca4e4c1df1a36 0x70c29849d58ad6) (w 0xfd44b549f583a2 0x13f61f984fc93f3 0x105625d84150971 0x122a50ac2d51b6d))) (q (q (w 0xd9c295448b8b26 0x28f602786489477 0x1fcc3a687c510a1 0x20143e9885094f3) (w 0x133c3fb4ae58eaa 0x24cc2e94af9903a 0xd1c5e049338ba2 0xbca588c34b001e)) (q (w 0x15840eb857b16a2 0x2d4628285150ace 0x2f8a5bac8930e51 0x104c47b4b8d9406) (w 0x287e0ef8a1e8827 0x1ca25d3c5cb0c29 0xe9c25e4bc189a2 0x96c50f43a78262))))) (q (q (q (q (w 0x2f4e0658726943f 0x30ce0be81a10f42 0x8440eb845b1695 0x2343418a649877) (w 0x187a532c08b0302 0x328261ec21103ae 0x26445844c3f833e 0x171a584c4870a06)) (q (w 0x6843d044b5896a 0x13dc355808a98bb 0x31763c48c5d0fee 0x5f40658a1f0e4d) (w 0x1bc62e806f0056 0x31ae0658724943f 0x1bc62e8a1f02fa 0x89c12b4a1f8056))) (q (q (w 0x96c68d82fb0672 0x13dc290808a84af 0x95a645c7270f36 0x31740be8c8b059e) (w 0x95e0378a1f0056 0x2340be80a50e49 0x1bc01582570ef2 0xf9c0658ca284af)) (q (w 0x2345fd8a1f8742 0x8441678a4097f7 0x116c18e8b4b03ae 0x95c037802b011a) (w 0x5f40c08bfa9483 0x1fc25fdc02b00de 0x1bba60bc6ed182e 0x13dc61c8c5d982a)))) (q (q (q (w 0x5f40c08001182e 0x95c5208bfb0056 0x1cec065881884af 0x1aac3f64a4182fa) (w 0x1bc52087fb09ee 0x95e01582570f1a 0x29063d08d350de9 0x287e520808d143d)) (q (w 0x29063d081550e6d 0x256a5fdc2df0f35 0x2fec27b808b1612 0x5f40c0895b811a) (w 0x335440d4b099866 0x1e9a619c80d102e 0x322e3cf87a319aa 0x2340658bf10e71))) (q (q (w 0x287c4ad4c958742 0x284c584806e943f 0x278c4274b098056 0x6043418a1f05a6) (w 0x1bc0158b0902fa 0x704298425784ae 0xb3c6304b09839a 0x2a4264cc24b192f)) (q (w 0x25a40e5850308fe 0x5f418e8117188e 0x3264630868300de 0xb3c01582570302) (w 0x282465142578056 0x241a548c503034a 0x22a64cc2d302fa 0x13dc5e64387870e)))))) (q (q (q (q (q (w 0xac12b8c98993f 0x32865708bfa9933 0x5f40c08c99143d 0x205a50fc06f0056) (w 0x2fea64cc7a303be 0x1ea264aca41192a 0x13dc64a4cb990be 0x287c0be8181070e)) (q (w 0xe1e12b806f0056 0x69450fccf10c55 0x13dc61c850107da 0xce417d8c95982e) (w 0x40c0817d059e 0xe1c12b802b0496 0x333e23f847c9983 0x43418c9f182d))) (q (q (w 0x330464fc17d0302 0x95e0158257070e 0x1e8437a8def0e6d 0x1c9c2908798870f) (w 0x330a290c06f1392 0x14844e4c0f91682 0x714689835b11da 0x2341c38c83038e)) (q (w 0xbec0be806f0302 0x95c01582c50672 0x71c0e2845c9683 0x3e466182a704d6) (w 0x2341c38b410a42 0xce417d817d0302 0x95c01582c500de 0x21e043806e870f)))) (q (q (q (w 0xb141c3845d844e 0xac0378257011a 0xac1628520870f 0x1bc04682fb1482) (w 0x148612b802b02fa 0x272405d8b3504e9 0x1a24281847f0232 0x330c15381b3038a)) (q (w 0xe1c341852101f2 0x95c162817d0302 0x117419c43878056 0xac162808d070e) (w 0x5f4193806f04ae 0xac12b82c50672 0x1bc0468086870f 0x95c1628387044e))) (q (q (w 0x92c63040878056 0xa9c07c8c16870f 0x5f40008c11038e 0xe1c12582c50302) (w 0x21c0158257058a 0xc7407a8b82870f 0x260222ec2c511d6 0x23ac4b9845d04d2)) (q (w 0x260222ec2c5063a 0x3c4cb86d70282 0x3d422e834b0692 0xc74630822711d6) (w 0x89c0468075058a 0x95c162806f18c2 0x1d61c380870056 0x327a0a0c4dd142d))))) (q (q (q (q (w 0xac043838700ea 0x19c2e484c680eb 0x10240f7892b122e 0x36c595856f1152) (w 0x32ec5098b11045a 0x95e12580878b22 0x1c9a1c3cd9d12b5 0x2fec046838715c2)) (q (w 0x8b419c81d705f6 0x2b442ba43879426 0x95c125838688bb 0x604024425780de) (w 0x126015808b00de 0x2342808ca11945 0x1bc02484f71872 0x1d40be818104ae))) (q (q (w 0x299403740498056 0x30a212bc02b0092 0xe1e2808bfb1a32 0x2340be825709ee) (w 0x604024868300de 0x12601582cf0056 0x1a0450a84a30f85 0xbec0c08c9484af)) (q (w 0x325c000817d0672 0x460b4521859e 0x1241258520922f 0x2b8437745218056) (w 0x256e2808ca307ee 0x25ce61c81810b61 0x604046817d12b5 0xc74037817d1872)))) (q (q (q (w 0x245a4adc0490056 0x13dc18e818102fa 0x256e015804912b6 0x2f340ba85a91401) (w 0x89c0be808d0d06 0x18cc31c45a98672 0x187c17984c1098a 0x1bc0468ad11696)) (q (w 0x5f448b8339044e 0x6044ad85a909ee 0x1bc0248521059e 0x2ff2024c02b00ea) (w 0x2d9c15244c181ae 0x1b9409086dc8a43 0xf9a2d4cbf90466 0x2fa44704633811a))) (q (q (w 0x1a0c1c348e181ae 0x5f41938c2b011a 0x3e415381c1038e 0x604162807509f2) (w 0xe1e015804900de 0x84c04685a902e9 0x21c0468b0f0336 0x5f41938181058a)) (q (w 0x1d4024806f070e 0x1bc16289350056 0xce2043c02b0092 0x1bc0438387926a) (w 0x21e0158049058a 0x21245d5835b1391 0x15e45f185bb068e 0x318419c82eb1806))))))) (q (q (q (q (q (q (w 0x7040e381c50a26 0x330c153869904d2 0xb140be818101f2 0x27b448587ec8b53) (w 0x95c26e81470fde 0x439787f1112e 0xb140be88eb13be 0xc7417d85a909f2)) (q (w 0x13946a2806c8003 0x2d94009814703da 0x13e41d7831d0002 0x277c16288eb0b52) (w 0x1b651487ea8003 0x1b843b888ef10e1 0x35c0868b9b17d2 0x92c0e681c1054e))) (q (q (w 0x21c2d480010672 0x1241628181012a 0x52a000c02b00ea 0x28e2015c2f51172) (w 0x3846284049965a 0x347464140758912 0x60a043c1b30a9e 0x60a086c3390492)) (q (w 0x1c1a12bc339049e 0x434286ff02aa 0x1abc4e341558406 0x4086831d02aa) (w 0xd9c40741558406 0x5561618154858b 0x4322d4c4f70171 0x43616182030002)))) (q (q (q (w 0x13dc086831d0171 0x6843fc40b982aa 0x55609987a6821b 0x1b6a357c4970f4d) (w 0x14041fb86fb092e 0xb0c1c346e189fe 0x258205cc0b90642 0x125c28183ed07ea)) (q (w 0xb2c0e481d10f7a 0x2e410180010e12 0x1e4c44988648ee3 0x1ec40cd885f042a) (w 0x35c08d84f7054e 0x1a140bb81750f5e 0x234384861d0ee2 0x61410180010172))) (q (q (w 0x2e610180010172 0x13fc1fb817f0d1d 0x1b6a3b8c4ad0a06 0x125c414486582fe) (w 0x5fc37048ef8e3e 0x1dc447784cf122f 0x1dc616382030002 0x1c1a49ac4ad1341)) (q (w 0x2b8c31546af8d5e 0xe8428e844103b2 0xb9c1bf83f5067e 0x140452e88731b8e) (w 0x23bc35781330616 0x30e41018001184a 0xb1c3b88935095a 0x1dc60bf86ee83b3))))) (q (q (q (q (w 0x7f43b884f71b79 0x256e342871e926b 0x140c1fb868510c9 0x80c00081d9126a) (w 0x31d427b8c2690cb 0x13dc6cb87f0926b 0x272627f89619872 0x256c26e86850dfd)) (q (w 0x272427f82030002 0x76449a88651393 0x76616382030002 0x140c27f84cf0349) (w 0x23bc26786e090cb 0x80c0008a0190ca 0x7660ec83869453 0xe1e41184dd0e71))) (q (q (w 0x290638f84890fe1 0x140a52ecd550dd9 0x28041018001126a 0x33e410180010d06) (w 0x92c0e081cd16d6 0x76416183390492 0x1bfc0a0871883b3 0x1fac4b08a168283)) (q (w 0x50652081410912 0xfb44b0c24b05b5 0x29960bf8503037e 0x1fe2568cb43098d) (w 0x1a0c56886ef123a 0xa8c0b3815d18f2 0x31cc29c81c70aaa 0xb0c532847f14fa)))) (q (q (q (w 0x5fc04681d90636 0x299659287a8923b 0x1a0c28084cf0d1e 0x219423f8c730aaa) (w 0xc6c0bf891d095a 0x92c5d241d983b2 0x24d428183ed0586 0x6fc101800103b2)) (q (w 0x40ec893502fe 0x5fc0ec8a290406 0xfb44b0838683b3 0x76427f850307ea) (w 0x32342aa814090cb 0x80c00084f710ca 0x1fe20a0c1d90586 0x1f1c3408865942e))) (q (q (w 0x76416181411872 0x11fc5d18c728283 0x76461182c309fe 0x20b439f41418282) (w 0x25860ec89c8923b 0x258449a882d1849 0x7640a082030002 0x14041fa883c8283)) (q (w 0x8cc10941d989fe 0x504342870892c3 0x272610180010172 0x1554514ca170f71) (w 0x11fc24b87bd158a 0x13dc3d884cf0a9a 0x1c243df89c90f5e 0x80c00080b90282)))))) (q (q (q (q (q (w 0x506017897c8173 0x7622a6c4c903b1 0x309c0fe49c99872 0x28063708a010d1e) (w 0x4cc25c4ad182fe 0x2c4665c87fe95c7 0x2cb63d481330ffd 0x1aca5a0c3d109d9)) (q (w 0x1be25c1c0fb01fa 0x26fc37d4ba387ee 0x2eae26e8d8e974b 0xfec1fe84910d29) (w 0x854029817497f3 0x305e567882097f7 0xbda041c08317f5 0xcac05c4a05940a))) (q (q (w 0x213c23785d097f7 0x17b462a4c238bda 0x31ce29d860a98a3 0x304263ccc290f35) (w 0x32561258c838a96 0x11d601b84751311 0x262639381230f35 0x207c40b8ccd17c1)) (q (w 0x270441f8730993f 0x32e60e685309943 0x7b40094cc18366 0x1c6424487ea999b) (w 0x337e4b387f899bb 0x33a638384890f31 0x122678cd290f4d 0x2fc42140498a9e)))) (q (q (q (w 0x2ce628c8b389087 0x162a551c18d1545 0x146c2c6458b8a36 0x24ee165893a8b1b) (w 0x21a33ac7c50ce9 0x146c26f40878596 0x25e60c7897889bf 0x2d42340ca130d01)) (q (w 0xfdc1f34b518aba 0x341e1fb8aea99f3 0x3332206c35b0819 0xd242e84ccd96ca) (w 0x1f603e8ae09a27 0x348637c87fb0e76 0x1fd2696c0030f81 0x22ea094c7350252))) (q (q (w 0x99c00948bb8356 0x1e6624387989a6b 0x34ee0f48b651811 0x1272002c00504c1) (w 0x1cba130c1b911be 0x121c3f84d3d9412 0x352e5fd806e9a87 0x2a8a4f9c9f30439)) (q (w 0x1fc37e405780ae 0xb0c11e849c9547 0x1ea4052873e9a9b 0x1c9c03e86e49aab) (w 0x262c512407d8f36 0x35763cc87a69ab3 0x1bea4b7c96f0a55 0x99c6794d6380fe))))) (q (q (q (q (w 0x4405e8c9099e7 0x23c6c54d658202 0x227c15e89769ae7 0x214e429897c9aeb) (w 0x1a0a6bbc30315d1 0x35f639c8d7b82f6 0x30ba6bfc4cf12cd 0x30845b54d8187ea)) (q (w 0x79c17c80610356 0x125c5674c2184d2 0x361669a82f49b07 0x17a2330c0f90cc1) (w 0x7ac6b445e99ac2 0x35a621285d49ac3 0xbe26c3c2bd0c11 0x1ec26c4c1e904ce))) (q (q (w 0x2a0c3d84bc19782 0x1b427f4d8b8f6e 0x364603c8b669b1f 0x5d40cc801b1479) (w 0xcc417382bb03ea 0x566180817302b2 0x2162140c2810661 0x5cc19882e501ae)) (q (w 0x4a51ec30110b3 0x36240f48579068e 0x2a6e54d835e9b13 0x1a743008b070669) (w 0x267428083b90d62 0x124c24784cf073a 0xee6120884a873b 0x904358c1ab043d)))) (q (q (q (w 0x36560bd86ee9097 0x69254fca9f1b09 0x31c51a4d9782f6 0x366e4ff86e4946b) (w 0xe3e1c5838f0231 0x11e2ab80470731 0x2412485c4dd1215 0x141c4de49058682)) (q (w 0x36864c584ec9b3f 0x31ea209c41b0825 0xc0c09a441b84a2 0x36c60e4822298f7) (w 0x35a26d9c1e705f1 0x10b42eb4d698be2 0xdda6ddc26b1b6f 0x349c14a438d871a))) (q (q (w 0xf2c1eb85709b7b 0x16ec0e583989b87 0x1fc418a89669b97 0x373e39787e90fd6) (w 0xd2c1a480111761 0x37662c880969baf 0x1fda31fc63f0ef5 0x1fc36e4cdf99be)) (q (w 0x5dc03f86ee9bc3 0x10345a04de3907e 0x20340468bec9683 0x348c3fc4de58f12) (w 0x37a603f88849a47 0x37b61ac835b09d9 0x4a6f7c40f1511 0x36826f8c09104d6)))))))) (q (q (q (q (q (q (q (w 0x3686531850f07ae 0xfbc1f98af50bcd 0x371c4f385010882 0x2bd633686168883) (w 0x217c6f9c3df1361 0x37e626489fb1beb 0x2a325c2cb850661 0x2e143fe4a8d87a2)) (q (w 0x37e43d8830316c2 0x14146ac4dfb8992 0x37f61eb896c9ab3 0xb0c45f4dff87a2) (w 0x13c45fd806f02ce 0x2405f8b589c03 0x31760bf8c5c9c07 0x37ec6fc84f10992))) (q (q (w 0x14046f98b109bf3 0x2b126f9c7ff05b2 0x13246f94dfb8aaa 0x380c1374df39bf2) (w 0x114c2ea8a7d1bf3 0x17f45764e058892 0x1fdc1fa8a571632 0x2bd22fec7f90ffa)) (q (w 0x174257ac6290bb2 0x37ca309c6130a5a 0xfd43fc4df3949e 0x348e69188169c0f) (w 0x2892704c3a11359 0x35c6504def9bde 0x206c4fb87169c17 0x309c27f4e0d9512)))) (q (q (q (w 0x309c1fb8d949c1f 0x3462613c4ff0a02 0x4cc25d850107be 0x91c1114d958992) (w 0x384e07c8d0e9c23 0xdbc4e74e158002 0x37cc571840f161a 0x273a70bc4c91b2a)) (q (w 0x1744586862d163a 0xfd45718d23081e 0x132470b86890a02 0xb924e7cd951be6) (w 0xc040ac8173015e 0x1f140acc7311a2e 0x309c3fe874d0fe6 0x1cc626489cf0f62))) (q (q (w 0x13ba4e7c5911655 0x298c28783d7166a 0x14461ac851094c7 0x1d343fe81590f61) (w 0x25b20acc7c50fe6 0x5621d4c5910752 0x37d428041599b2a 0x91c4e74b2b8992)) (q (w 0xfdc1fa86ef0ff2 0x2cac70785010002 0x56427584e906be 0x5663988df30992) (w 0x562274c61308f9 0x175a0accdf307ba 0x60438846139c06 0x30540b986ef01be))))) (q (q (q (q (w 0x13246ca87831a2e 0x5f4370473182b2 0x56439884c902fe 0x1cc612589ce8dc3) (w 0x1a222a6c17d0a99 0x2a34277898b1a9a 0xa9a595cd4b048a 0x30ac16181c71c16)) (q (w 0x25b4277840d049e 0x37cc5958dff0b22 0x132470981d89657 0x309c05c806e984f) (w 0x5643708b2b0656 0x1b84190893e9657 0x1b866f981591656 0x2caa398c7311619))) (q (q (w 0xf7437081590a9a 0x5662648a191be6 0x1d92370c27f0669 0xd5c27647659bfe) (w 0x31a43e8493f86aa 0x4cc49f862d0ae2 0xd241a387c70ba2 0x56626481590696)) (q (w 0x1ca2595c0df17f9 0x26d2613c7b71376 0xe8458c8a890bb2 0x1cfc4dd881c936b) (w 0x37ce0918ad29b2b 0x37d638e873d0f1e 0x2f92705c08d17c9 0x2f943bd4e0f8102)))) (q (q (q (w 0x8525f2c08d0f6a 0x27fa491c78b1246 0x152c4d34e178742 0x91c64149a79682) (w 0x218c4d24e19934e 0x386e0008188934b 0x320a70ec2270dc1 0x386670c8e1b049a)) (q (w 0x31a270fcbeb0e3d 0x124c1f78b01025a 0x279c2808a89091e 0x33c37a86fb0de2) (w 0x31244d24e2188b2 0x11065b084409893 0x17525a2c1bb1689 0x32041758013085a))) (q (q (w 0x2f22711c1af173e 0x21f447a4bc99c42 0xfac2078a4a9c43 0x2c02525c3a11512) (w 0x206c1ce8e25891e 0x4b452587531006 0xdfc1f780d702ea 0x14045f48c6508fe)) (q (w 0x2342df845909fe 0x6f407e897c873b 0x389e09d8012837b 0x38a64358b3b00ce) (w 0x1a244c58dff09d9 0x3a43214e199c32 0x20c5f4817501ca 0x1f140a9819f011a)))))) (q (q (q (q (q (w 0x5fc4d340838e9a 0x2a34276898b0d12 0x292c37a4643848a 0x2fa423f83f701ae) (w 0x2344d3c4ff0a02 0x5fc264806f1c57 0x386427886431c5b 0x13c42648e1918ba)) (q (w 0x103c6ac8e088c87 0x1e843d487a31512 0x9fc1974c5d8992 0x4ee09d86b2865f) (w 0x16c26acc863134a 0x6ec67384510122 0x2d1471145b19ab2 0x16c44bd8bc9047e))) (q (q (w 0x16c662e85bf0992 0x262c62ecb171449 0x26d43dc45b18b62 0x208a70cc7bf0f6e) (w 0x1bc70c8a17073a 0x6cc23c897c873b 0x13241ce4e199aa2 0x56427886430b62)) (q (w 0x2a241fa8816873b 0x25aa2d8c40f0a02 0x26b428586b90b0e 0xe844b383f5061e) (w 0x1e743d487930f46 0x388e28f87450f42 0x38be1b981bb17b5 0x11ec0f380c90d65)))) (q (q (q (w 0x186429a85cb183e 0x5a40d7854f12ea 0x5867178d5902c2 0x5860b085c912e9) (w 0x2f6a0b4c07902e9 0x5842388d59835e 0x58626485bf1c46 0x388e1b981bb0a6d)) (q (w 0x38be4318e271349 0x190c0ac816118d9 0x1e8a0b0c4f1073a 0x38c63d087a91c12) (w 0x13a209dc13f0275 0x3fc2e785cb1432 0x38a409d8b9d05ea 0x11f401a8bda89d3))) (q (q (w 0x173c08b4bdb86e6 0x5642828e3117b6 0x38c400084e91432 0x13c41ce81610a0a) (w 0x59c26481590c86 0x15f42b6416189e2 0x4fe09f8e2682cf 0x13a63c58beb0e31)) (q (w 0x5861ce81610091 0xdcc0dd8c670a69 0xbec66f439d9c5e 0x1fe43fb857d073a) (w 0xe742b68768873b 0x1ec43fb87f90afa 0x13240b087ff0f36 0x58632184f102b2))))) (q (q (q (q (w 0x19c4450804b03c5 0x289471186b9085a 0x141428581f71316 0x15f44b389ad0aca) (w 0x1e843d487a30742 0x80c28f85bf0992 0x14d411e8a5a83c7 0xc6c71783730376)) (q (w 0x5fc71541e383c6 0x56432181e300de 0x78e27881610992 0x78c1cec5fd0ffd) (w 0x366a0f1c6430992 0x17f63d083a102fe 0x19c6716831b19a5 0x5840f188650bfa))) (q (q (w 0x190c27881590992 0x3794118881682c3 0x38340bd8bc883c7 0x289420784c90b7e) (w 0x584344898b09e2 0xe7632184c9073a 0x1e8c3d084c91369 0x78c3db45fd8f52)) (q (w 0x259e524881683c7 0x46c37b823f1891 0x2e144e289ff05f6 0x27161d089b50f72) (w 0x259a524c1cd043d 0x285c4114967938a 0x271450c8966938b 0x190c1ce81590bfa)))) (q (q (q (w 0x13a24b3c4c909e2 0x44e281e3136a 0x584264896700de 0x9a40ce41e38c86) (w 0x13c432185fd03c6 0x5642fe867102b2 0x78e1ce864309e2 0x295c576853d0da1)) (q (w 0xfd42be87f30f8a 0x16fc26484ed076e 0x1fdc3ff85fb1316 0x78c3fa86430ff2) (w 0x5860b08689073a 0x13fc1f7848f0be9 0x1e4c2808d6b16c2 0x1e543ce87450992))) (q (q (w 0x78e0ac87a90f4e 0x113c7008df90ba9 0x37b46d0844908a6 0x78c1228a8d09da) (w 0x29543d141e382c2 0x34a20f1c15903c6 0x13240ac87a70002 0x221438341e383c6)) (q (w 0x89c17d8c08873b 0xad448d85f58662 0xf5c1e588bc8bfb 0x23c5a085ba8c87) (w 0x8840d68013038e 0x1e2a338c241043e 0x285c41087b90bfa 0x8f418d8c0892cf))))))) (q (q (q (q (q (q (w 0x1754136867112ce 0x13b422484531aa2 0x13c426481e90c86 0x246a4b3c1e302c2) (w 0x34c414849b5844e 0x2b7c27f4a558526 0x295613f8a550e0a 0x1ed43bd863f129d)) (q (w 0x17541288a5594aa 0x37fc276844908a6 0x259c264806f0002 0x25b252bc1611b42) (w 0x5fc17b8b410ad6 0x37fc276898b02be 0x78c2788a570636 0x285c3c54a5782c2))) (q (q (w 0x2dc1d1858094b7 0x12e425d80150682 0xc3c17a811b027e 0x9440c785bf05f6) (w 0x2714514827f0662 0x1324037800114aa 0x259c0f184f102b2 0x5652b81611b42)) (q (w 0x13c400a8a570a99 0x11242298d50802b 0x9a40ce84f0816f 0x560f18015027f) (w 0x1e2a0f1ca170f45 0x1b422a6c80f1c16 0xfcc18783130b16 0x14042208a1707de)))) (q (q (q (w 0x1e543d4879309fe 0x25d2220c7450f3a 0x13b424d858188a6 0x2a32368c6430b17) (w 0xf2c2ba81d70906 0x120e2c084ed07ae 0x160624d88331bf9 0x1104368806f0906)) (q (w 0x5842ae80150bf6 0x120e26485bf02b2 0x1bc0eb8a170a99 0xf5c1e586430aea) (w 0x132422084830b16 0x17ec2ae81590b7e 0x11060b08da1002a 0x54276849b1c09))) (q (q (w 0x11040b08da11bda 0x1b94707806e8907 0x78c546817f048a 0xf5c1e5857503ae) (w 0x13243cf87790906 0x5846d084f102b2 0x317c0ce44418882 0x15c427f847f12ea)) (q (w 0x11042c583d70796 0x368400a84f10992 0x16046fd444182c2 0x13240f18441002a) (w 0xb2c664448382b2 0x33cc6664581951a 0x16042ba82cb19c6 0x2dc27683d70796))))) (q (q (q (q (w 0x11040b080150906 0x11060f48670802b 0x11040008a810e21 0x114c2ea825104da) (w 0x1e0c6ff84ed0892 0x13243d882b510ca 0x1e0c0ac879b02c2 0x2a02220c0150ffa)) (q (w 0x5f419c87110556 0x114c2ea82510496 0x1e0c6ff84ed0892 0x132422088650636) (w 0x540ac879b09e2 0x190c04187688883 0x36843fa858b0f36 0x1e0c0ac816109e2))) (q (q (w 0x1e6c09f8441002a 0x389200ac01502b2 0x2d428084ff07de 0x1e9c54484fd18d2) (w 0x1e843ce84c908b2 0x1e8434486668107 0x293c51381e2827f 0x17b409f85ed0992)) (q (w 0x542df84c90106 0x1e6a041c1590f36 0x4fe0ac87a117a6 0x5642648dff03c5) (w 0x35a42278df882c3 0x298c0b084ef0892 0x58604180150a22 0x78c220cab3139d)))) (q (q (q (w 0x1e4c15a8161161a 0x1de404180150992 0x78a229c1590f4e 0x132422981610e62) (w 0x20e0418159002a 0x2c320b0c5ed14a1 0x5840414453931a 0x26ec40d4083802a)) (q (w 0x3944cc41618e7a 0x5cc439837f091e 0x192a241c50109fe 0x1a54042808901ca) (w 0x13c64da8a8c89db 0x824010804d0cdd 0x292c4de8c690622 0x35c058833110fe))) (q (q (w 0xad4544891b0526 0x19dc416823a8413 0xcc4188830d0cb6 0x1d4c4018c15066a) (w 0x113c28282510412 0x13c4277898b1ad2 0xad42648c650b42 0xfbc1f98e248413)) (q (w 0x120c28084ff025a 0x82439987371512 0x5842df84c908b2 0x13240ac8c270992) (w 0x320443e4161802a 0x89c2a58b788413 0x1ff43d882b5066a 0x1ce20b0c4c902c2)))))) (q (q (q (q (q (w 0xc4628083f51376 0x21941888a17102d 0x58626481610623 0x5843c48c6b0f05) (w 0xf442888a9a82c3 0x5843448b3509de 0x5862648311002a 0x1c22188ca630029)) (q (w 0x91c6b9448397d6 0x25b445e840d0762 0x40c244f18b22 0x546ff84ef09e2) (w 0x13f62fa833489e3 0x8822c0c1e90bf9 0x305403c86fb047e 0x16043fe873d15c2))) (q (q (w 0x1c622c0c4c903d2 0x285c3fc87391be6 0x296c26485810002 0x58404184c909e2) (w 0x13242788a288b03 0x5860b080830b02 0x6ec711855119cd 0x1bba0ddc31f1c5e)) (q (w 0x8bc2a4808d134e 0x76413f8335044e 0x6ee0dd806f0002 0x13242ab824116f1) (w 0x1546048803a89e3 0x128407b85b108f9 0x13c4432837103b2 0x5418f8b0d1c5e)))) (q (q (q (w 0x13c6264808302c2 0x29522c0cbeb0e2d 0x1c4220dca890836 0x1a242c0841b17d6) (w 0x1e0c20d87888b03 0x13c403780010b02 0x2c3426481bb0d12 0x6ee00a81610106)) (q (w 0x38bc278c0910e45 0x12843704581863e 0x7340e5840b0732 0xdc42c88227047e) (w 0x7a471788bd1812 0x38744e7458b863e 0xec42c5800103b2 0x13ac26481bb16b6))) (q (q (w 0x584041831f161a 0x2c840ec41bb802a 0x2d4403780010836 0xe844ff86e70b02) (w 0x28a220dc31f0f6e 0x120a2c0c8bd0b22 0xec42c0806f0002 0x1ec43bd841b16b6)) (q (w 0x13ac2648b0d0376 0x540418161063e 0xc7454a865882c3 0x88c176806e8377) (w 0x14d41f680a306c2 0xcdc2a581c31636 0x76418e82570306 0x5404181610992))))) (q (q (q (q (w 0xf4454d81d884af 0x95c3448b3509de 0x95e28880150992 0xcde18e82cf117d) (w 0x95c000823d192d 0x95e00a808302c2 0x58412b84c9122d 0x95e0b0825702fa)) (q (w 0xec62c8809f12d9 0xc740f4823d1811 0x10b44218b5887a3 0xbd40dd84ab11fe) (w 0x29a20dc31d1ad2 0x15d403083d7080e 0x2d2c034814b00b6 0x349202dc511063a))) (q (q (w 0x13ba034c5cb0ad6 0x16a2c0cb351b86 0x60c1248c61039e 0x144420d826d00d2) (w 0xec41e880010b02 0x58418e85110622 0x16e12b80150106 0x11e41cc81c70075)) (q (w 0x25c31685d108d6 0x2d2c205809500d2 0xdc4021815f02fe 0x2c34275819d10fa) (w 0xf4418e8b5b0e62 0x20c0b0825700b6 0x128c4ba4043802a 0x5402185ed030a)))) (q (q (q (w 0xf5c24d897480b7 0x17b4041805b1a4a 0x17b422980150086 0x832021c0150086) (w 0x1b942028d2901f2 0xe840f187a713fe 0x1e6c09f8b0d0f42 0x10c00a81590992)) (q (w 0x2cec549886a80b7 0x1a66dd89cb12f6 0x19e59d806710d5 0x25f423d8b8313a5) (w 0x3862041c1b91842 0x4fe13488b90c62 0x388455e80fb0295 0x20e0de8083027e))) (q (q (w 0x54041868900d1 0x7c2034c04300b6 0x38a44358067186a 0x16c1348069063e) (w 0x78a02dc043002a 0x5426485110752 0x11f2033c15900b6 0x1c1c07c8cc30b9e)) (q (w 0x2c7404b82ab057a 0x542c884410eca 0x78c0ac87a70086 0x1e4c03384eb161a) (w 0x16c00a81590992 0x7b45c184f280cf 0x13bc1eb83cb0aea 0x5402180b70b02))))))))) (q (q (q (q (q (q (q (q (w 0x20e07e89d880d3 0x19c034831f1c52 0x19e021801500b6 0x2e40378e1319e1) (w 0x56402180670656 0x12ac23e40678992 0x16c0ce8068816f 0x16e021806704d2)) (q (w 0x2f0a033c5ed08a5 0x19c4ba844f0646 0x19e00a805b0bda 0xb2c427846f0549) (w 0x1a62f682691aa2 0x308c5c188830d11 0x1bc6588d4d047a 0x29f424d83d717f6))) (q (q (w 0x17b40348067058e 0x5600a804300b6 0xa4c30480d7199d 0x228c1a2892d0087) (w 0x2c0078011132e 0x17442ec85d704a2 0x16e3ee834b0692 0xe844ff817f0f91)) (q (w 0x19c2b887d080cf 0x18b42f6805b09de 0x1f1c3cb893f0ba2 0x3c008834706aa) (w 0xd2c005834906ae 0x4a00ac159002a 0x16e1548c3501f6 0x1e32033c02f19d5)))) (q (q (q (w 0x36c40374069854a 0x566110806e827f 0xb4452c85551465 0x344a0afca130aaa) (w 0x165c1af81618696 0xa5a0ceca3f0bda 0x22540ce41bd833e 0x20fc69741e38bda)) (q (w 0x278437c420d82e6 0x16b41008b3884af 0x5ec37c43118b5e 0x124424a86948753) (w 0x106e265858c8797 0xaac113849d00dd 0x11061998d410662 0x16b2227c16b0309))) (q (q (w 0x114e1fd8501078a 0x11be1f784cd0a01 0x192a24ec0d90c95 0x14041f38d6700aa) (w 0x13be0e4837c89d7 0x2b402980211765 0x5dc0ba82130422 0x2a9c140402184fa)) (q (w 0x327213ecd670c9a 0x84199428189ba 0x2ac0b94021866a 0x32ca055c0d90212) (w 0xaf45b84511801a 0x160655383308aeb 0x6222c5c9850f61 0x99c67045b18122))))) (q (q (q (q (w 0x17f603f86e68beb 0x14da318c2cb0549 0x51427c46438372 0x1e4046813e8cb3) (w 0x155426185ba827f 0x196e5cb8a148987 0x199e099812316e9 0x163a337c079171d)) (q (w 0x96c3d1458f94ea 0x7840ed858e8ce3 0x163e2a386c683c3 0x1b9c33bc91b0df5) (w 0x9fe13f863e8d8f 0x1de231fca0d0c35 0x1b464b2879f17da 0x836650820d0f35))) (q (q (w 0x27e2c88857013d 0xf262b883c9012d 0x14ba12cc2cb04b1 0xcd2391ca450712) (w 0x364c637473190ee 0x1d961618cd08e6f 0x23a40d58c810125 0x6340c885668ed3)) (q (w 0x5c41f184688f93 0x2c2c30c4171897a 0x9045cf43e3854e 0xbda421c1e9105b) (w 0x11fc52f48658636 0x21ae2f688c90986 0xe2c43bc03306e9 0x6bc6ac8d4911ce)))) (q (q (q (w 0x1f0c4ab8a3891d3 0x75c5cf48ff8a9e 0x15f419982270ac6 0xe2c43b8db0922f) (w 0x245c3f888c91a3a 0x31b40d78d590a0a 0x1ebc17d87e90a9e 0x7a4601438b91d2)) (q (w 0xe2c2878df711d3 0x23fa1c5c5a10116 0x35043d748ff8a1e 0x1fc42ec8bde927f) (w 0xbec168831d0c2a 0x23fc3f4854f127e 0x22c17d838b0ece 0x4de09b87f08717))) (q (q (w 0xff42be831304f9 0x1fc423f850309fe 0xcd41558d1d0c32 0x8c447f87e91a82) (w 0x153c3e0874b0fca 0x26b402b8562927f 0x15f448b830f0626 0x1fa4282813700de)) (q (w 0x24fc0378dad18da 0x1ebc2d082d90fca 0x1bb202bc38b0116 0x9243f4813799ca) (w 0xce447f87f1044e 0x153c02b82d11a3a 0x33943f840578716 0x23fe4fc87e88717)))))) (q (q (q (q (q (w 0x1bb43978b451c5d 0x8c411c89a300de 0x22c3e187af114a 0x1cba48bc22700ae) (w 0x21c66e488711ab6 0x6040bf8c751a79 0x15c48b88710dda 0xbec6cc8da490e3)) (q (w 0x15c04588ff10e2 0x36e2438c7f10fd2 0x239c6308079059e 0x23fe04581af047a) (w 0xadc5408251022d 0xc743f787810e1e 0x8cc61d49178116 0x23448b81810dda))) (q (q (w 0x15c47f87670116 0x2d1437648ff90e2 0xcd432c8239112e 0x6bc39b85cb05ea) (w 0x4e414a465983ce 0xbec32c8c46922f 0x21ec19884fd044e 0xfd43f785a10f86)) (q (w 0x1fbc3d7896300de 0x2294438808b0f02 0x318232cc05711fe 0x21c628789f51612) (w 0x2a0443dc0010e1d 0x21c42878c0f04a2 0x21c44b187ae90e3 0x196402b87ef0f02)))) (q (q (q (w 0x21ea438c7670116 0x1e04438887b856e 0x2e7a02bc0570fde 0x7a4438c1af1972) (w 0x22c32c850f00ae 0x1ebc45284fc80af 0x300c2bb83d10cb3 0x168404587c303d2)) (q (w 0x24a649487ee91ff 0x1bb4494867f0715 0x1f9c113823f0392 0x1cbc6bd870e8717) (w 0xccc19a83150566 0x1ebc2d0878112d6 0x13fc38185008cff 0x19fc11b89cd04fa))) (q (q (w 0x1f043a587e50bf6 0x19fe3d7857d0b7e 0xbac3978c490dd9 0x13f44d182f10472) (w 0x1fbc4528c0f1236 0x1e043e187af0cfe 0x49a33fc7f10116 0x1c0e19c82ab059e)) (q (w 0x9440458d990f02 0x24fe3f880570716 0x174c66985d91201 0x15f433f893f181e) (w 0x1fa41c587e70fe2 0x335233fc05711fe 0xaac62387ef0bb2 0x22c630831d18a6))))) (q (q (q (q (w 0x314410f493f8b42 0x230462382eb183e 0x8e449448c18bda 0x176462349298f5e) (w 0x14ec198860705f6 0x1ebc46087ef114a 0x1fa41c5867f127e 0x15c3f385a111fe)) (q (w 0x574194438b8116 0x18542e583c305e6 0x8f40e689291a3a 0x1f9c11f86ed183e) (w 0x15c1c5868903d2 0x134c55d415d8116 0xf0c08d8cff0fc6 0x1f0c0f48c0905f6))) (q (q (w 0x134c46a872e89a7 0x1fbc62a85cb0786 0x14143f385270a76 0x1a240f4821f0336) (w 0xf44628865889a7 0x70c3e184d30fe2 0x7a40ae821f035a 0x15c045838b0d12)) (q (w 0xe2e046876682bb 0x84a269cbf90a01 0x67c3d786598462 0x36e233fc7670f02) (w 0x19fe1c5867f0302 0x67c33f89610dd9 0xe2e1c587670f02 0x349c0be8dc90e5d)))) (q (q (q (w 0x1d9c24c86ed02ee 0x1fc418e8c3c8cff 0x1bb424c82330cfe 0x1f9c04580570ece) (w 0x60421040578716 0x98a02bc76700ae 0x235c19a872f0566 0x1f9401042638f02)) (q (w 0x1ebc11887c10e96 0x1d9c046876700ae 0xe2e057864680af 0xcc41488295061e) (w 0xe2a187c335046e 0xcc4148829504f2 0x13f21c5c335046e 0x14e4335464783d2))) (q (q (w 0x15c0ae87ec8cff 0x16541d588bc9183 0x300c4a885128757 0x22c02b85a103d2) (w 0x1e04159870f114a 0xe046ab48d58f5e 0xc4c2d685ab0332 0x176458c8627065a)) (q (w 0x23543f4857d0c2e 0xaac3e0874b0fca 0x1ebc3c082ad114a 0x291c46085bf0fe2) (w 0x31c44a887e68b57 0x7fc2c386cb1056 0xe0c1bd89d10b5e 0x136c1fa85030632))))))) (q (q (q (q (q (q (w 0x1f043a587e509ae 0x291c30e82ad056a 0xacc38788c10b56 0x285c45287af0f02) (w 0x8046e844d78e5e 0x1bb411c8333062e 0x187426b815302f6 0xacc156870f0b56)) (q (w 0xb643c0874b0fca 0xa42100c7af0116 0xcd40fd831704f2 0x1d2c3f281530662) (w 0x244a26bc61d05b2 0x1f043a58175010a 0xa5412882f50236 0x7ec18686450522))) (q (q (w 0x1f94198833505f6 0x80426b872f0e96 0x135e04587810f5e 0x1bb414a817b1a4d) (w 0xcd44d182390e5e 0x1ebc10084d70fe2 0x37246e042018f02 0x284460385ac89af)) (q (w 0x89c12186ed0802 0x135c3f882cf18c2 0xa546d4872f1a4e 0x80402b87810116) (w 0xaac11e8c6089af 0x89c12181368b57 0x16ac3f88d990672 0x15c26b82ab0fd2)))) (q (q (q (w 0x2bb209bc2010116 0x57402b44d78a76 0x300c67d851282bb 0x2d7a2d5c1e9063a) (w 0x302412186ed15ce 0x5742d587c303d2 0x22c2d08057026e 0x22c410f41378402)) (q (w 0x22c02b820303d2 0x37120aec1370336 0x8f438142018236 0x80417a82510f02) (w 0x1fc2100c08b00ae 0x5743f4831d1b32 0x373a0aec08b0402 0x80639787f109ba))) (q (q (w 0x1fb43f385071bbd 0x1874523884f12a2 0x1bb4369817b0402 0xa2411c85870e1e) (w 0x229415982b5055a 0xbec19883330556 0x16843c0874b0fca 0x5742ae87af026e)) (q (w 0x1f9c2ec8be08b57 0x1b2e2ae8951188e 0x14dc11f88770445 0x1fb428387e7168e) (w 0x1402381c55d0a2a 0xa2426483350b4a 0x158c2bd86cb0c76 0x16843c0861f03ae))))) (q (q (q (q (w 0x291c04587af026e 0x15c38187ed02ba 0x213a2d2c1370336 0x169652385a505aa) (w 0x1a745ee83fb0a01 0x124c18681990c9a 0x169c1988237091e 0x1f943f788a51236)) (q (w 0x1ebc3c087c10e96 0x134c27f43fb82ba 0xff424a850289a7 0x19342698bdd07fb) (w 0x29dc1988237061a 0xfec2d2870f0566 0x1e043e0874b0fca 0xfee2d5815d0f5e))) (q (q (w 0x8dc18b8279024d 0x1c3c1598a770662 0x1f941fd872f02f6 0x22c16c87810e96) (w 0x49e30e815d0f5e 0x8e42008c931421 0x5743d781270dda 0xff413e41278b56)) (q (w 0x29dc2c0823709a6 0x1bb40bd870f0566 0x1fc4100857d14e6 0x1f043a587e5024e) (w 0x5743d785a10f02 0x376c19a41278aba 0x1e40f4821f044e 0x49c3f4819b10c2)))) (q (q (q (w 0x15c09b815d0f5e 0x1e0202bc7810116 0x7a448f41279236 0x140c4db860a826f) (w 0xaac19b8bcf02bb 0x80618e82450672 0x15c3f581270f5e 0x8043f541278116)) (q (w 0x21da100c08b00ae 0x14fc11185330712 0x1fac13ec54b035e 0xc5e093822700ae) (w 0x75c2b1857b1a29 0x141c19884fd05f6 0x1ebc45283170fce 0x17ec09382270402))) (q (q (w 0x4dc3f487ed0f86 0x49e04580570fd6 0x158c2bd85550b6d 0x2e5c30d420183ae) (w 0xacc2cb862f0e1e 0x2cbc27e8c1f0b6e 0x1e043e182011812 0x1fac50987af0116)) (q (w 0x1f9c283824100ae 0x31b402b87eb0fd2 0x1fb409b81270fde 0x49e02b87eb0116) (w 0x151c3e18957144d 0x237457942018fde 0xc5e3f787c30c22 0xc5c19bca5300c5)))))) (q (q (q (q (q (w 0x1fac3f781270402 0x229419a420180ae 0xc5e11382450f5e 0xc5a1fdc8a50c0d) (w 0xc5e02b87eb0bf6 0xff604581e9173e 0x320a1fdc5fb07f5 0x1fac10083fd062e)) (q (w 0x3042100c12700ae 0xc5e12281e911f6 0x30441fec0a319f9 0x2cbc1108d110b76) (w 0x242c3974401848a 0xaac19c82fb0636 0x22c1228401062e 0xc5e3f880570fd6))) (q (q (w 0x7a4608853907f5 0x100602b87eb0116 0x100459786471821 0x15c3f5808b0f86) (w 0x26d42fd88a50f5e 0x1fb43c083170f5e 0xa246e94317824e 0xccc55385c30d82)) (q (w 0x1f943f48507066a 0x2d0a144c7e70e96 0x16ec03c857907da 0x1fac59782211912) (w 0xa3c0bb44d380ae 0x14e429385c30272 0x1fa460882890a0e 0x1ebc2c484d303d2)))) (q (q (q (w 0x1fac04587ed0f02 0x1f9c09387f100ae 0xa2618b87ef0402 0x16ea1eac24507a9) (w 0x8846448d1107fa 0xa2412283d5165e 0x1fac04583170fde 0x1a52144c12700ae)) (q (w 0x16142c1864d06ca 0x141c29c85250ac6 0x75c0f487e91822 0x1d2c3f2808b09a6) (w 0x1f9c02b87eb0f82 0x176c3f785e10bc6 0x80414482410fe2 0x1fb402b87eb024e))) (q (q (w 0x14544218512824f 0x15c3f5808b024e 0x1db417d8dd4824f 0x22c289861f1b9a) (w 0x15c3f585150b22 0x9341c986ec8403 0x49c3b38dcd0f5e 0x75c28980570fd6)) (q (w 0x302a100c5150402 0x16441008a13063a 0x15c3f585150116 0xa2608d8a5c8403) (w 0x1fac30f856b0ed9 0x22c28a851300ae 0x34142bd8db4862f 0x1fac18b82fb0eda))))) (q (q (q (q (w 0x8043f8851300ae 0xe4e6d587f0862f 0x1f8c2238143098d 0xb5447684cf0952) (w 0x17646d18a270392 0x1fbc31586270992 0x15ec2b483290726 0xbec3f885130a2a)) (q (w 0xcde19b8da28727 0xfc43f783850392 0x1ebc28982fb0726 0xf5635386ec8727) (w 0x1d9c3048bcf02f6 0x1ebc3c082b5024e 0x1cbc1008cbd062e 0xc5c3d787f10502))) (q (q (w 0x22a140c201197a 0x7241c243fd8c3e 0xe4c28a83fd0ad6 0xcdc0458781062e) (w 0x144c10082810fde 0xf2a100c0570fd6 0x5ec38782b30b02 0x1f9426c84dd0e5e)) (q (w 0xa063c087c10e96 0x17cc31c81030c7d 0x1cbc4848bdc8207 0x31d46b5833102f6) (w 0x1fc408187ef114a 0x1d2c3f282290502 0x1f0c21e87670f82 0x11fc26480570fd6)))) (q (q (q (w 0x40c3f742818656 0xa04131891b0fe2 0x13243e1843d0f02 0x1fac281847f0a02) (w 0x40e09383ed00ae 0x318450982cf18e9 0xa045d587f08503 0x140c08187af049e)) (q (w 0x15c3f5808b0a02 0x10cc263410387da 0x1cbc18d814305ea 0x132426784dd0fc6) (w 0x1fc41f6840d0a02 0x1bb404083e70736 0x92c140431787da 0x1f9a140c7eb062e))) (q (q (w 0x29dc00c4317929a 0x1a543d78651045e 0x10fc1dd837b0502 0xf9c1f485010a06) (w 0x22c08186ed0102 0x15c3c087c10fca 0x40e1f681270ece 0xa0606d81cd1111)) (q (w 0x84219bc0570fd6 0x89c12783938932 0xce465e890087fb 0x1fc42aa81d10fde) (w 0x16e42bd85bb0867 0xfea254c3fd088f 0x15543f743fb997a 0x15c3f5853907f6)))))))) (q (q (q (q (q (q (w 0x89c131839287f7 0x12a43d783fb0b76 0x1fc402b87eb03ae 0x40c0938767066e) (w 0x98c24c8bec8727 0x134e04080208953 0x16ec11382630dda 0x1d2c3f287af07f6)) (q (w 0x1d9c19b87f10f82 0x15c3f58103024e 0x15ec2d9843287f7 0x84c5f683168867) (w 0x126218bc3eb06c2 0x16ec11383171636 0x15cc1cd83fb0866 0x1e0419b83930af2))) (q (q (w 0x40c10080570fd6 0x1faa18bc1270ece 0x1fac22380570496 0x318219bc10300ae) (w 0x2d2a1c9c5bb03a2 0x93c1fe81d70512 0x1fac04583370726 0x49c3b3810300ae)) (q (w 0x1f9c4658530849f 0x2041098bed0336 0x246c3f7824d0dda 0x1f9a040c7eb044e) (w 0x16ec29c8c3f0a7e 0x15c3f587810102 0x1fa408182010fda 0x1ebc0938767062e)))) (q (q (q (w 0x31d46424081849e 0x92c19c82ab059e 0x284c3f7808b063a 0x1592081c0570fd6) (w 0x139c0c341278742 0x354c04881270fc6 0x30240eb81e7112e 0x15ec2c887e90482)) (q (w 0x1f0c31c8637018a 0x93e5a684c68403 0x1f8c1278143030d 0x16ec21e83b3024e) (w 0x165c316835f0aae 0x79c0eb85f10af6 0x90460481e90fd2 0x8041208d150f86))) (q (q (w 0x40c04580810f86 0x130a100c0570fd6 0x21aa127c9751066 0x1fac0408d710aaa) (w 0x40c3d782fb00ae 0x10f41ea42018402 0x16ea18bc7c3156a 0x1bb41138337887a)) (q (w 0xd7c2ab86a7066a 0x229418b85970727 0x1f0c2f685f10fde 0x20402b87eb0f02) (w 0x8043b381030f5e 0xf5c3e18392862f 0xe4e3b386370c72 0x89c148853f130d))))) (q (q (q (q (w 0x944280891b07da 0x13241c984490baa 0x1fba1c9c7670c72 0xe4a127c7c3049e) (w 0x240c31c824f056a 0x1e0402b87eb0102 0x3472127c1030f5e 0x93c15588a50aaa)) (q (w 0x20402b87eb062e 0x35c2081c2010206 0x1ebc02b87eb0aaa 0x143434b867a8403) (w 0xa5429380af04ca 0x802127c19f0522 0x80c43d426585f6 0x15c3f585550fde))) (q (q (w 0x179412743178f02 0x31d4504424f8c0e 0xc5c12743938302 0x2042df82d90f02) (w 0x1fbc29c81030fe2 0x152c3f3808b0aaa 0x1912127c0570fd6 0x244c115855f1b1a)) (q (w 0x47c109821502ee 0x149c52e86ed0932 0x1f9c0cf824f0726 0x15542a5872f0fde) (w 0x1d2c3f282650636 0x40c3f887810f82 0x14e404580570fd6 0x152c3f3421585f6)))) (q (q (q (w 0x303a115c0570fd6 0x7a417586890aaa 0x8540378241165e 0x15c3f581030102) (w 0x856115851f0116 0x23c4376817b1305 0x244a115c1030fe2 0x24437689e1074a)) (q (w 0x188444b86450aca 0x179410080c50626 0x10043d787e90bb2 0x79c0f4845103ae) (w 0x1d2c3f28c09117e 0x2043c087c10f86 0x85404581030fe2 0x74402b87eb0fde))) (q (q (w 0xad41158dbc818b 0x3143b38781033e 0x1fac2a587e70fde 0x74419c87af00ae) (w 0x15c3f58555042a 0xffc6ab40c5839a 0x66423f84ff0a06 0xaac15683130c32)) (q (w 0xcd419986ed0fde 0x1d2c3f282631236 0x89c06287810f82 0x1eba100c1030fe2) (w 0x15c3f582010496 0x40c25487f08403 0x5ec69e42158f02 0xacc30c870f08fe)))))) (q (q (q (q (q (w 0x21fc14887ef0556 0x67c06281030fe2 0x85411786ed0f02 0xb0414b421584a2) (w 0xc6c19c422b8f02 0x1374148872f0556 0x16ec0cf83ed0a02 0x1fc412882150f5e)) (q (w 0x22c02b87eb0206 0x8563c08201018a 0x84a127c17b0841 0x93c376822f0932) (w 0x2292127c781033e 0x13744d182ab0822 0x1fc43d7824f0e5e 0x2fa2127c0c50206))) (q (q (w 0xb0414a42638516 0x1e040cf822b04c6 0x1cbc1448a20833f 0x16ec1f6850109ba) (w 0x40c3f8824f033e 0x31404580570fd6 0x1c8a0cfc2150402 0x16ec3e18c110a1e)) (q (w 0x314100819f0fce 0x15c3f580810206 0x31401f8c10833f 0x15c3f582010206) (w 0xfe045819f0ece 0x85611085110125 0x103427c84f5098d 0x21f448c80650b9e)))) (q (q (q (w 0x16ec1e982150786 0xc401f85b719ae 0x30440f4821f0442 0x1f0c0408103018a) (w 0x1d9c10080570fd6 0x23da01fc08b033e 0x26c4058843900a2 0x5d400d887314de)) (q (w 0x13fc1bf812102e6 0x76c47c40578a02 0x5d4173804f0036 0x121434a404f82e6) (w 0x75c17340818902 0x7ec14188f88117 0xcd40558109002e 0x18aa00bc1770216))) (q (q (w 0x176c31240ab8606 0x40e2878b98818b 0x205c34183a10d25 0x85c67641098dee) (w 0x34340f38c1e8217 0x8f4161820a833f 0xc1a0edc7d50356 0x1ee468681ab0556)) (q (w 0xef426f420183b6 0x159c30e85c3050a 0x327c28383310ac6 0x2f4419a880f046a) (w 0x75c0f488170a2a 0x36c404886f70402 0x1b5c128881f0eaa 0x76c3dc819f04ce))))) (q (q (q (w 0x25f44108d0d0556 0xaa468682cb0356 0x5c198419f8356 0x5dc0b9804d002f) (w 0x1ee440287550fa6 0x8740f3805a83b7 0x5dc24680790fd6 0xaac06b87d503b6)) (q (w 0x7240cf829b053a 0xb2438c88210586 0x264c17c42018596 0x85e0cf821581ae) (w 0x89c11e83330f71 0xbec10b829f043e 0x264c17b4217833e 0x85e0cf80d7042e))) (q (q (w 0xbac10081ab0545 0x1a244cb422b842e 0x7a45b581b914f6 0x3c46b2423583ce) (w 0xbc5d786d700b6 0x67c3ea81e70436 0x1ee415e81da8437 0x1c643f5848d03b7)) (q (w 0x8f407a80fd049f 0x35c11182a3175e 0x8043ea81e71042 0x85c115821b033e) (w 0x437 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425561),(1,5839020054),(2,1338782651207984607975840436797446),(10,133605495619799),(11,2028458857761755621914343507148810),(12,1188976691515629582),(16,30225580753343826241011726),(18,117660630597718),(21,8043627195683594010770),(31,14362787926),(33,532377692803698938757622718514),(35,4888595568657767060404891605811345),(36,136904701657303),(39,2170465435548075710088529840390162),(43,30226540101139145859285021),(45,64986920965243517535568010),(49,1121528813870317752),(51,824254950485975175),(52,8929052891873461289014),(53,132506990739623),(54,1117024663345430617),(55,1425454),(58,6107619353),(62,8043618171439626534959),(64,15052993573043837698114),(65,1094492919501873287),(67,1139547610426065079),(69,94012271190042),(74,11678122127),(75,1062978719844090060),(78,981902378725490711),(79,9335137998013873062076),(82,3959660558),(85,563009333223759931),(89,282270278373146871828672757766),(91,614083247070718255807155339414),(92,12281446447),(98,563016481593196636),(101,7181393949),(103,8389353489),(109,1139543212648169648),(113,544983387359035417),(129,8966176092743498285194),(132,1080992563093962843),(133,477901681577589720198140977299),(134,1080983764853022767),(136,517964540790104090),(138,1135026965750349888),(139,1053945679448522926),(146,626471715551038917278556504230),(147,59380809293866),(148,8486484144393913065499),(154,1094443435035164731),(155,9335137998015013806255),(156,3288653839),(157,1022419930287661190),(159,12416499727),(160,8965959893569615552647),(164,132506990354608),(166,119859250954395),(167,1085497266528444561),(170,1116994970223075355),(171,1115162498626862568999740453831568170053509146),(172,96768432914478),(174,1085464275340427320),(175,136905439977665),(176,16376553667),(179,563012083009462319),(180,1171482),(184,409875400349663254),(188,1139543209359646895),(204,1819509228529090594),(206,76473745663681218024734920),(207,8855279429127962280048),(208,6107389999),(210,138548129792081),(211,1324114368627269638),(212,486447589735489583),(221,76472601740338977031028882),(222,463901001544753174),(223,16107307096),(236,136355549216860),(237,72542633271599188418961430),(238,8966176092743229816966),(240,168798665395774055638519414805783537401862),(241,76473745663681218024767700),(242,136905372598417),(254,720913),(256,8855279430228010983536),(260,601697498894834647785387901062),(261,7158165463547868733606),(262,119859250954262),(266,102816283967639),(267,8855279429127962443888),(269,74962256095536136794194032),(277,8855288438526777352304),(278,9335137998011658223760),(282,73449143452635238231269527),(295,72543445248115997630398486),(299,133050571571222),(300,1121502972125511855),(304,1040432681274704047),(317,112434676557185976996888658),(318,8892371099301103141039),(319,1116998272919207993),(320,139104396075216),(351,544971292731129878),(354,1080990361923018823),(365,136905372598448),(367,119857236893743),(368,1085474175173714095),(374,5369282607),(391,20771499908638801226874592310742794274),(392,2434168957717639150333346605039650),(396,2434136767347830231678982132613144),(407,9150404799259365310512),(411,8892375595202806939793),(424,14794739153262386675778),(433,5839069206),(436,48384350699527),(438,12027736550504988753992),(442,117661167575174),(443,126457260597382),(444,76171514199765411928932528),(446,1089973376754573487),(450,1121528814205984944),(451,1135039057962598493),(453,2312474499490712752606993862410274),(454,128108541304966),(455,7416487435122425118868),(462,837753097467387918),(467,58829979664395),(468,1089957431755030544),(469,9335110967619747274927),(471,1058466322579603590),(472,9335137998013269033148),(473,128656552321162),(474,128657491845258),(476,132503433502859),(481,1058448728716075162),(484,1062978719844090065),(485,15052993573043099418649),(486,9335115471218233794738),(488,9335110953875046621359),(494,139104933011672),(497,75264192524140601371189414),(504,66524816048183),(517,16107839632),(518,14295900304),(521,19109680895795185690677187267669344262),(522,284756435575738605669514952710),(525,307042076882487435244375392300),(527,12470404365078758055954),(529,12470512453668838203410),(532,9187577560622870315190),(536,117659959410840),(538,1089990970819895442),(542,1085484072456175761),(544,8523269560994420498492),(545,1135043456009371735),(550,6752183906659150979086),(551,66498004475290311619412108),(552,15637799054),(553,7583932464),(557,1269774),(558,8707921659757236445198),(566,277328793864097632646026510352),(567,745549),(570,14564253847),(577,864774695634264111),(581,1085496716571312273),(589,1121515618656944322),(590,123615100178949695544049670),(591,15089828501748160110606),(602,4243192539749491818523),(607,68726658129946),(608,1425559),(617,30225580753343826241011729),(619,4612231016111888195664),(624,1139544312226996437),(625,132502963200081),(626,1062978719373934731),(628,1080963976328511535),(629,20771215873191845066701642312620032006),(630,2028448957264014187373290934427663),(631,1089973376687415471),(632,11745239175),(633,133603213631638),(638,7158178969948300779576),(644,194620672491619),(645,194621209362531),(649,16242229475),(650,16242262243),(656,101167352135694),(671,132506654998704),(672,277330306866276256178634063906),(673,1121496924475826202),(674,1621361844068098120),(676,1085494517279621265),(678,8855473083357954695210),(680,59848285179029953738506375),(684,9187451442788793073848),(694,62129655259183),(698,9335043359741414219801),(699,9335174031210683580598),(707,123616834470152191827386402),(709,65893541236683935987531798),(710,307042076882487431396084695084),(711,136905372786883),(724,118209983512623),(728,864787345924284551),(755,297140974714950986839901093940),(756,168800160878696225431341351199923669180450),(757,1135043460169924701),(762,842273747041968275),(763,6715299437806151417870),(766,105562780467215),(777,601708380666223871826343821459),(783,1089974476467519658),(792,136901480038550),(793,5369315375),(798,14351864145614343323654),(800,14499438098204019736582),(801,1040455772025577647),(802,1747451634491162658),(803,8670843515787280916536),(804,14942159955973048975366),(805,15089733908562725388294),(806,1842027226665943074),(808,3350793),(810,11677655065),(811,100065222524982),(812,508942495175196686),(813,1121528812058198169),(814,76170997470230226033410202),(815,14499591248083033849922),(816,6752197464743073595478),(817,846779546028261515),(818,3186983),(819,7084400972809869197339),(821,68727060914280),(822,101713214709819),(823,9597280281),(824,8855274888140710928435),(826,539779337260333621221463228444),(827,9150233614644098236432),(828,34458075451054643992690706),(830,62126769537041),(831,128101494169707),(832,1121528811387101368),(833,16107307089),(834,5838856217),(835,100617059180686),(836,15705358563),(837,891353100192596835057327996998),(838,3187015),(839,1135026962529230864),(840,3219821),(841,5369315345),(842,15052993570294320398402),(844,127005875183766),(847,127008761127095),(849,3187027),(853,5838921775),(854,2515266406971510306941989988876316),(855,1116994972370542650),(856,100617126535338),(857,124804368777350),(858,80273610948643),(866,80273610948709),(867,9150449830856921317392),(868,100617059221646),(870,1035908187906162790),(871,6241755206),(872,70730646787499302584705038),(874,1089951383434608754),(875,1080944184179867760),(876,702641815480746012),(880,1116992773347090480),(918,1116972981198831736),(920,4464621021529241034800),(923,1040455773099253926),(928,1121529913046376658),(932,1053922586415644778),(942,1121529913046393045),(943,8121000024),(946,106115490046127),(948,7121267467952464199814),(949,132506722107577),(951,1094477525197996179),(952,981890832175677456),(954,102158438020457321854566470),(955,1089990971155439762),(972,963872582959571002),(996,7181254691),(998,409875400350056518),(1046,132506654728362),(1047,7583907910),(1048,6980165699),(1050,109408387129442),(1051,828762948562706567),(1052,1117019161626460249),(1053,8486186887577791701081),(1054,1117024659184681049),(1055,6107389974),(1056,1117012566838542358),(1057,1085496718316232879),(1058,1117012018828288152),(1059,1094503917638443206),(1060,977399330331181209),(1061,132503433502890),(1062,128105454166166),(1064,247613398103517356856889933858),(1065,1094477526070608022),(1066,12282380438),(1067,15839617219),(1068,824194469963718682),(1069,119311240405195),(1070,584374197285134641396436189324),(1071,6107389966),(1072,1058448728514674830),(1073,846779546028187787),(1074,869297543829495962),(1075,828762948495417479),(1076,76473524293741835720483018),(1078,62126769504303),(1079,1080983767806247005),(1080,127008761045162),(1081,6107537434),(1082,8120885328),(1084,544997682687975472),(1086,8965991420966902775942),(1088,8892375605098747134086),(1089,1062978716488294539),(1090,3691192334),(1091,68723839295544),(1093,1044962122311065775),(1094,1121523864993988761),(1095,1139547611231568050),(1096,1139543212648317130),(1097,851266649557827642),(1098,1121530463808848073),(1099,963850593868234838),(1100,707150362641645626),(1101,981864992377716826),(1102,1134987379708313724),(1103,864771402066083904),(1104,837749804301860922),(1105,819735405792378934),(1107,1040432131183337622),(1108,1139532216458084546),(1109,1117010367546597430),(1110,1121530462063755417),(1111,1121496924475826326),(1113,14315123807345938333762),(1114,136903694680231),(1115,1139516821147631770),(1116,103366643826827),(1117,1058448729051627695),(1118,1062978718233223343),(1119,1085473625686343855),(1121,1094504467595583658),(1122,1094503917571162290),(1123,9298280537558256320614),(1124,1139547611231748312),(1126,1139543210634641553),(1127,132506654916783),(1128,1044962120432017583),(1129,1040432130981970062),(1132,8929061886975671803965),(1133,842269348726947979),(1135,15503745190),(1136,783709358089388166),(1137,842269899086766219),(1138,132505111232679),(1139,106114617491598),(1140,9298240006267967332527),(1141,842274297670213779),(1142,132505715417264),(1143,1135043455740772441),(1145,64684099083895969310842941),(1146,8633918497494601515146),(1150,66528238567449),(1153,12684107832),(1154,307039356319764441215623823388),(1155,9298244486775166140572),(1158,66528238559257),(1159,463924642386993199),(1160,129207784136843),(1161,14351864157160289263626),(1162,1121524412534620214),(1163,252231818991026191),(1164,129207784038539),(1165,66524816007216),(1166,1134992876326576175),(1167,1139543212648317098),(1168,96218408665131),(1169,41377089602727330020711613952751386638),(1170,139102985822269),(1171,62129386684433),(1173,1139544862318485724),(1174,1116999922856960055),(1175,517967838720778295),(1176,309515236398254127625542279202),(1177,1099011914909302966),(1178,136349643128921),(1179,139100838338653),(1180,517946946456313882),(1181,1139547609419432119),(1182,118477903405421912725274630),(1184,96218408689806),(1185,517972787932512298),(1186,9298023807094353002650),(1187,139102985756733),(1188,977391632407462054),(1189,1053962172458303552),(1191,463901551636135983),(1192,136904701575321),(1193,18943527403751223005433429638244778050),(1194,9187577545770603921478),(1196,1139544860908855483),(1197,1134990677303287855),(1198,130304007086160),(1199,905332938857906342),(1204,134702188167317),(1206,16175169744),(1207,6752183927553227538483),(1208,247607957310049708431095586822),(1209,9298239996919903649945),(1210,16712106200),(1211,684627416971264024),(1212,247607957310063223078939344902),(1213,136355885326525),(1214,1094477526070509718),(1215,1094477526070542490),(1216,9335169527061636006076),(1220,981886983817609243),(1222,136905573982409),(1223,123615616849935886723506194),(1224,5838921742),(1226,5838684185),(1227,1094498968359362743),(1229,563016481593032760),(1230,68725584314442),(1231,247615514018863101733507317766),(1232,138553096110168),(1234,601697498931764164178862096518),(1236,601707171482019217629267410998),(1237,132506990739649),(1239,1121528813870252208),(1241,9298239962829606625341),(1244,8892267458776856535065),(1246,58830449500202),(1247,213009),(1248,3959660566),(1249,544997684231471129),(1251,385050),(1252,9298276037813228241048),(1253,1099011914909311159),(1254,62129655570505),(1255,1139543212648112304),(1256,7584186472),(1257,15503999174),(1258,8744815161657947283634),(1259,68727262249051),(1261,76473745663678469178458306),(1262,2332739578841431260239334627360802),(1263,12282175623),(1264,180241),(1265,1777744),(1266,48384350666807),(1267,8389353560),(1268,136905506873557),(1269,5838921754),(1270,8966176068551893532811),(1271,132506655146150),(1272,132506655146167),(1273,792729753094504470),(1274,15503999161),(1275,8120926233),(1277,8389353552),(1278,56630755123222),(1279,606225),(1280,1135043460170186896),(1281,73450914385104509913620614),(1282,103366643761199),(1283,56630755123255),(1284,8389328925),(1285,837769598262952107),(1287,14942313105852398665794),(1289,139104932995265),(1290,136905372663961),(1291,925788),(1292,1777756),(1293,1080983765725872208),(1294,15905726568),(1295,1085481867794939964),(1297,136904768684185),(1298,9298276039463033012434),(1301,76473745654662473696542925),(1302,9187451427388851503174),(1303,66528037666919),(1304,100617193570454),(1306,116010826260627),(1307,136904768684199),(1309,56631426211878),(1310,824194469896364058),(1311,1139547611231781084),(1312,1135024764043100249),(1313,47832514355250),(1315,1777777),(1316,128104850079910),(1318,1121514517064638615),(1328,972895731106496535),(1330,1135009369000992785),(1331,1810512),(1332,1135039612953690316),(1333,62129319895114),(1334,851278747542053002),(1336,1121528814205984976),(1339,35737819283481),(1340,65889777961274712714018860),(1343,116560246309013),(1344,30790016974873),(1345,58829979664410),(1346,58829979664443),(1347,35738087784477),(1348,58830046847058),(1349,6973711533054328791094),(1351,2454431560583041301546289728946210),(1352,138548935262296),(1355,68723436568605),(1356,56630755123282),(1358,133605831123122),(1359,58639839069354977142194310),(1360,5839126553),(1361,138548129792015),(1362,15089828501748159987722),(1363,15089999657227778498594),(1364,2028456387322249135360833805762570),(1365,5839126545),(1366,134706416558269),(1367,1425423),(1368,11878801468),(1371,50031738937369),(1372,12507189738243388162054),(1375,544999332492271641),(1376,1139543211641512124),(1377,1085495067504287804),(1378,136904768684215),(1379,1139540462862344379),(1380,5838921745),(1381,101167352135857),(1382,132506721845329),(1383,925784),(1384,9298276025716922622104),(1385,3691200537),(1386,1237018),(1387,12684107824),(1388,1139544860908806301),(1389,117269494144199087408644130),(1390,7158129430352400441490),(1392,6107144206),(1393,50583642456123),(1394,72539681625894416395173932),(1396,66524816048153),(1397,56630687957006),(1399,139104932790485),(1400,15089733922307694616582),(1402,75263601827451043970515003),(1403,68723839295536),(1404,1135035763588415581),(1405,1085496717980950733),(1406,9597173830),(1407,901257829432717505183217172523),(1408,282280555275775397087943393298),(1409,35738087759897),(1410,247725470584586255),(1411,122105197422654854925770786),(1415,101167352037423),(1416,1135026965348057102),(1417,2028448957264014187373290934427658),(1418,12175328519692197920838),(1419,127008761372883),(1423,110016861793428818826592332),(1424,1085494518957662409),(1425,15089733908562725429258),(1426,6107389969),(1427,133605831155925),(1428,16175169617),(1429,11677392921),(1430,1135026965348057115),(1431,128104917229738),(1432,1139540462862295197),(1433,20605488386034727095325722183845085250),(1434,1139544311555875029),(1435,58830449516621),(1438,136904701575351),(1439,753741),(1442,1040428282691068039),(1444,8117553791807177547798),(1447,16711876725),(1449,8929066404872709161106),(1450,7933054826979652026503),(1451,1139543212648243401),(1454,981868841137815580),(1455,1058449279075868826),(1457,73450914551754191149826242),(1458,138554573152451),(1459,1237006),(1460,134698295296056),(1461,1094477526137757862),(1462,9335137998015349522633),(1463,1139531659856060472),(1464,9335043359741414219832),(1465,8389263389),(1467,9187523484983694737458),(1469,262473513392659557448776171530),(1470,2150183033198864495656684560629826),(1471,8633913992245169733770),(1472,517970588104065111),(1473,1022435325195247754),(1475,563009333223710749),(1476,8929061901822569136274),(1477,418884798493450254),(1478,601709891823448838970495361158),(1479,5838675982),(1480,63227757641747),(1481,127558852821167),(1482,9335119983615564906690),(1483,1121515617918664857),(1484,1058470171877130378),(1485,1121523865061171353),(1486,1094478076094660755),(1487,127005405601962),(1488,563013182588420181),(1489,133050571571281),(1490,136349106503706),(1491,9187573050975391776947),(1492,14351864159359312551942),(1494,35738154885145),(1495,873796744135131270),(1496,8966135548799832473746),(1498,8929066404873044705419),(1499,563012080190840849),(1500,1040432681274695830),(1501,222849156487367541195838472207),(1502,127008761372873),(1503,138554573168861),(1504,981890282352779328),(1506,4280162589091381600311),(1507,8670811983992216232071),(1509,508942495712141337),(1510,138553096110160),(1512,127008760782983),(1514,1139547611231699154),(1515,1040455769877831815),(1516,1121528813870399654),(1519,563013732679901244),(1520,522480785875066930),(1521,129207784546474),(1522,8486367065094702358570),(1523,131953609867318),(1524,385046),(1525,3691372569),(1526,463901001410535438),(1527,9335119933581074186256),(1528,7583907854),(1529,131956831207512),(1530,1135039057962598488),(1531,9150404794861318774800),(1533,12953509935),(1534,1425430),(1535,1237039),(1536,56630687907854),(1537,1135039063265132714),(1538,8929021365024385925136),(1540,7158183480145401471146),(1542,824256600088977543),(1543,1135043461848514738),(1544,1135039612953886896),(1545,981890279064297536),(1546,753681),(1547,136355548954712),(1548,1040455773099180166),(1549,1094503917571063974),(1550,1094503917638443174),(1551,12416573610),(1554,1116978479696125980),(1556,837755298839748666),(1557,1139543212648366256),(1558,981884784794320910),(1559,58829979648070),(1560,58829979648014),(1561,74962256307231153843945528),(1562,968374537145409671),(1563,8929070911221920907410),(1564,138553096110173),(1568,8670987648018593210506),(1569,1058470170803527855),(1570,129205167136943),(1573,96218677125255),(1574,96768768532615),(1575,100617260572822),(1577,1139547607875936432),(1578,136905573728423),(1579,1135044011536875687),(1580,8634116660276386717862),(1581,128655344214191),(1582,76171477315283916156494036),(1584,1139516821147680944),(1585,977399328988913830),(1586,128657490935875),(1588,58830046847002),(1590,136904701657263),(1591,1040455770481934478),(1592,517972787932479526),(1593,544997684231733304),(1594,136353804386393),(1595,9150688559029829476539),(1596,981886983817895994),(1597,1094443435035205691),(1598,1135035757280059467),(1599,1089954680358510679),(1600,96768768655499),(1601,1135039612953878704),(1603,132505111437488),(1604,1135044011470176432),(1605,74962256289192566078259256),(1606,1044952773643403353),(1607,128658095595687),(1608,58639839069350577686372486),(1610,1135039612953878721),(1612,8855491099955487432747),(1613,73146875099735434166681735),(1617,85771571306524),(1618,1053944579198673062),(1619,57181517570086),(1620,96768767614991),(1621,119860794843274),(1622,1135033558256771143),(1623,101167351849095),(1624,1121530459983372438),(1626,7583875086),(1627,9150675058121249792105),(1629,1062978719843827886),(1631,981870491076845706),(1632,127008761110705),(1634,8892389116999019921579),(1635,9298276039463032807607),(1637,74960337634145321691955320),(1640,106115490054319),(1642,544999334170386488),(1643,8670843516337842946223),(1644,15089733908563463725062),(1645,123615100178949695544115210),(1646,1080981568514555993),(1649,1094477526137757831),(1651,8634121186418619629703),(1652,963872585039945786),(1655,8670987630975357599883),(1657,968376736571383955),(1658,1040432681274720431),(1659,1040455773099319430),(1660,4966195214),(1661,1058472918978617519),(1663,66195846802871445708161179),(1664,8120926295),(1665,1135044011537268920),(1667,56630687440910),(1668,127558852591801),(1669,120409946644614),(1671,100617059246230),(1672,1085473624813813895),(1674,9335137998562622144688),(1675,119857236893723),(1676,119857236893710),(1677,481918149437308975),(1678,1139547611231748280),(1679,8486484121854260568154),(1680,8929206002165761327151),(1681,8855491117547673845819),(1682,1139544861982597307),(1683,117659959230487),(1685,1089954680828477532),(1686,14361845782),(1689,8633895931661399801870),(1690,7158178974346951868550),(1691,4966629423),(1692,47832514355238),(1693,76171182131326297667141807),(1695,97318524502158),(1696,62126769537071),(1697,1135024762164027481),(1698,138554573168781),(1699,968380582781444234),(1701,12953510062),(1703,138555110088899),(1704,1099011913835569335),(1705,96768768458887),(1706,1135009371148746766),(1707,14942425704639981224002),(1708,136904701427887),(1710,1117010367815032890),(1711,601697498894834647785387901073),(1712,1058470171944280203),(1713,136349106503695),(1715,15053106169082238533698),(1716,1139544310817661106),(1717,991305),(1718,1040432681274515591),(1719,837770698042949747),(1721,1058442681200550027),(1722,58034047809302028981575737),(1723,563016478237351961),(1724,1324114368627269655),(1726,1080948030725300252),(1727,563012083009675324),(1728,62129588363334),(1729,8121098265),(1730,58639839069354975732777094),(1731,544999332492353561),(1732,581900129672843494267743715462),(1733,8634058116773456642074),(1735,1117024663345430620),(1736,1237135),(1737,1040455773099180175),(1738,9298212941232647929947),(1739,1134993428028817489),(1742,50031806079018),(1743,517972787932651562),(1747,131955757350998),(1751,96768768655375),(1752,101716570980494),(1753,842270998598467723),(1755,1094498968694833299),(1757,1094498968694874259),(1759,53199193189111658608508943),(1763,68727262109756),(1765,8892375597402769924294),(1771,133603750527158),(1772,9335137998015014060236),(1774,274752016621166614),(1776,85771570872335),(1777,119856431587350),(1779,292764215704494102),(1780,3691192337),(1781,6107562013),(1783,623996742166783315452032155739),(1784,601697498747260694643942219914),(1785,50031470288921),(1786,9150404801464227528795),(1789,136905372663991),(1793,69521204589670402100715667),(1795,131956025802833),(1796,563012083009732699),(1797,56628540203050),(1800,1085463728604979342),(1801,118209782341785),(1802,14429905049),(1803,7181393937),(1805,12886327440),(1807,1134990677303025711),(1809,1040455773166362759),(1815,73449401725068867697614982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082629 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c40858cf3049d 0x8ac10d81b70dae 0x8040f3882101ae 0x28b2085c217033e) (w 0xd9c28389fd08fe 0x8d42fa86d6842f 0x86e100819f19c6 0x203c0dc8bd71831)) (q (w 0x8040cf80d7042e 0x207c28a84590216 0x1b5a10bc8170436 0x1faa07dc0fb01fa) (w 0x3ee0cf80fb042e 0x7a42fa80670dad 0x205a07dc0fb033e 0x203c2898cef17c2))) (q (q (w 0xa8c128881f01f6 0x85e1008b6b0bb2 0x86e59e84751ab1 0x85c30a81cd13e5) (w 0x79c0cf80d70436 0x42e100810b01f6 0xa7c07d81e70429 0x1e4a07dc10b033e)) (q (w 0x1e8a085c7a7056a 0xba20cfc7f90266 0x8c4107420184b6 0xd0c2b087ce842b) (w 0x10e42114217867e 0x66210dc46708d2 0x25e432482e505fa 0x5d407280e9010a)))) (q (q (q (w 0x25c40ba419982e6 0xccc07482ad05fe 0x1912115c177066a 0x5b448982e505fa) (w 0xa4c5d48ada846b 0x8d64bc823502e6 0x8ac17f80850112 0x7ec027422b8666)) (q (w 0x39411581990326 0x48439d404f82e6 0x93e3578ace8327 0x7a411081c110c1) (w 0x99607a866084c7 0x462141ccb70b5d 0x19465540a18142 0xa7613388e08513))) (q (q (w 0x1d2428381cd16ed 0x1b3414e8c430446 0xa7c14d825111be 0xd1c13486d50d66) (w 0xa766c882670026 0xa7c47386870311 0xa6c14e80f5195e 0xbec6e3429d8982)) (q (w 0xbf632580808583 0xc1e3dd858b0f5d 0x402189c1e71095 0x1302080c49b172e) (w 0x1862189c29d0626 0xc4c07d81cd148e 0xa740f3821d0536 0x112c21a4317853e))))) (q (q (q (q (w 0xa7414f86628727 0x73410e43d580de 0xa6c1348d031b22 0x87614e81e7053e) (w 0xc5c032805907b5 0x102c0808aad0c5e 0x73411f86190c2a 0x3c003826704d2)) (q (w 0xf5414e829b0626 0x35c4f9806f043a 0x1bc14e81e7053e 0x11ec29b405997fe) (w 0x1efa080cc1900cb 0x185a10ec8230462 0x300a14ec7770726 0xb2c153431383da))) (q (q (w 0xa6462b431780b2 0x1ba14cc269062e 0x1ac218bcbfb0eca 0xc5c1758d4b047a) (w 0xa8c0d584c0862f 0xc5e1618317054a 0x7ca00ac4f70029 0x320410f820b10ae)) (q (w 0xe4e11e81ab0586 0x58410543d5862e 0x8f40d582c306fa 0xf543b283d78c5e) (w 0x217c49a43d5862e 0x82a1fdc5030d5e 0x6ac161837d1a9e 0x3372161c3d5047a)))) (q (q (q (w 0x1e405243d587ea 0xffe4e1870687fb 0x6fa200c48713f9 0x5fc3b4441188fe) (w 0xe4c1eb8327106e 0xb0c1638765047a 0xfa2161cd4b062e 0x6ac65242c787f2)) (q (w 0x16602c82a6862f 0x182a018c0310281 0xd244cb4141891a 0x61a1c9c0130d66) (w 0x91c2dd43d78aa2 0x16602c82a287f3 0x162210c3f51665 0x20d8c1b10596))) (q (q (w 0xb44340443399ea 0x111e0c68b7a886b 0x1502063c0c71c05 0xd6c02344498a32) (w 0x9f6120827c808f 0x782209c3410825 0x7a411041e1831a 0x11e20280468897)) (q (w 0x156a202c54706f1 0x1e44a0447586b2 0x12a60a38db28933 0xea261c23f030d) (w 0x740594095812a 0x34e4521830d009a 0x76198899113d6 0x3472186c2271b5d)))))) (q (q (q (q (q (w 0x16226fc54f1a12 0x163c20244f58336 0x14361618e1a880b 0x1446620891904c5) (w 0x307a299c54b1725 0xd7a2a0c5b70ad6 0x32042cb887d1ad2 0x320c1b78373194a)) (q (w 0x90446781af0b6e 0xc4c62045518a96 0x16062cf80968abf 0xf262c983c912d9) (w 0xd8429f83ed05d9 0x152c60e88470382 0x1132176c53300de 0xbb42cf444d811a))) (q (q (w 0xd7427b8097166a 0x25c59a859e85db 0x11f2299c35d09ee 0x160e003837717fe) (w 0x7ba2c2c4f71732 0x160e10185850b06 0xa6c2c2c03308f9 0xee4111820b0026)) (q (w 0x160c03782410356 0x31c212835704d2 0x2c9c1ad8a9d05da 0x37c3c145338a66) (w 0x37c3c845838e22 0x160c4eb85898e3e 0x244417b458b97d2 0x15ec2c5458f9732)))) (q (q (q (w 0x25c288806f0002 0x167e07f847c8b17 0x31c299858b1761 0xd741ad84f705da) (w 0x176454e8b35164e 0x1e42176c4250ba2 0x14ce414871f121a 0x1c443fe890d0f05)) (q (w 0x14cc312858b899e 0xe46d881188b4b 0x3dc23e802d0066 0x198c0e08c08805b) (w 0xafc44945a783ce 0x246a15fc8290f22 0x5dc3d882970272 0xafc6e387fd0f06))) (q (q (w 0xafe17d82d90636 0x30e43148d950ffd 0x169c06b82fb057e 0xb41bb801308fa) (w 0x13dc06382510002 0x14ce2c58532857f 0x14040ec83ed14d1 0x2ec415f85330b17)) (q (w 0x17643ae835d06ae 0xbb421285d108aa 0x2a740638b3509ee 0x1ec215fcb2706b6) (w 0x16ae38889351b0e 0x1c7c4778d870f7d 0x162c2f585ab099e 0xe40038b7e8b17))))) (q (q (q (q (w 0x3e423e83770066 0xb0c134858b0002 0x2c9c1ae835b057e 0x17442ec8a9d0eba) (w 0x2cd427b82ed084a 0xafc07c8698857f 0x24c0e880a08b17 0x2fc0d7853116fe)) (q (w 0x388c2c58bb1001a 0x115454e8b270002 0xafc17684250ba2 0x1694271850088ab) (w 0x7640c48533049a 0x17442ec875d0a66 0x115459a84f7084a 0x162e22a818889c7))) (q (q (w 0x4c445808f08a1 0x6843d445a59c46 0xaf43d345ab8ffe 0x68449a45e18e0e) (w 0x169403784ff0d5e 0xafc3ae83570b16 0x162e2718dbb08aa 0x133c3888d770f35)) (q (w 0x32022d2c0b90b56 0x222c0dc8013039a 0x17ac2d2806f1c46 0x11542718dbb0b16) (w 0x1d7459a835709ee 0x32540ec4455857e 0x17442ec875d0a66 0x2cd415f84f705da)))) (q (q (q (w 0x138e21284550586 0x411e81f3173d 0xb0c5d8800d09c6 0xafc176842508aa) (w 0x138e0d7866288ab 0x162e43e8dc705f6 0x38bc17d83f11125 0x20a43c880cb0e7e)) (q (w 0x9a416c858b103a 0x2f7c2a887f88b17 0x1fdc3ff84e305f6 0xd5c711887d0b16) (w 0x10942e885d90eba 0x115415f84f705da 0x320a1abcb35153a 0x14cc0ec89ef0382))) (q (q (w 0x115413483570002 0x17442ec82ed057e 0x109459a8a9d0eba 0xbb662e82bf89ee) (w 0x2e4c0e688df0411 0x1ac2984357835e 0x76422ac5970a96 0x274c1a2836f06be)) (q (w 0xd7a1b7c2ed057e 0x138e15f8b8d177a 0x14ce24b8abf17cd 0x162e2998beb0f1d) (w 0x1c4438b8d810e31 0x179618f8e2e8b4b 0x14cc3fe84d10e7a 0x17642d2858b00de))))))) (q (q (q (q (q (q (w 0x274c1b084770ba2 0xd7a299c26909ee 0x138c2998b2108aa 0xbb61b782ed057e) (w 0xd4c1a48345016d 0x9a407f82bf05da 0x205bc04904da 0xbda05bc0b706ae)) (q (w 0x6d429b42ed88b6 0x175a05bc0b706e6 0x2de05b8357962e 0xac4247857f14f1) (w 0x1fe4303860513a2 0xac654287fd0f06 0x205c571841b13a1 0xdbe15887cf0fee))) (q (q (w 0x14da03ec2df00f9 0x11dc216826f0366 0xa9a16fc0b706ae 0x1964fa81b300ca) (w 0x21c4037858b0b49 0x93c3d1441b83e6 0xbec46181d705c6 0x106c092854b0c76)) (q (w 0x9442a581d30232 0x14c42f68dd70bb2 0x11c40e8853706c2 0x5427b85310a6e) (w 0x2ec405f80bb001a 0x17441ab80b700ca 0x152c035412585be 0x1ae590835f0b2e)))) (q (q (q (w 0x7bc1b081030835 0x71c0d7852f0002 0x13dc2f6812500d6 0x375c2e885d9057e) (w 0xb7c0328bb1001a 0x1245124065816e 0x12615f82df00ca 0x1e4032ca171245)) (q (w 0x10b423b80130076 0x2d9417585d708f2 0x61419c83270626 0x22d403780011872) (w 0x74c60181d70c1a 0x13dc214860f039a 0x1c46a2809680d7 0x1a3c119821080e3))) (q (q (w 0x160c267821c816f 0x2dc0bf81770422 0xe6c50e8570816f 0x248c05b80648207) (w 0x74c0e6806b011a 0x40378c0303ae 0x196214860f09ee 0x1ae1fa810307cd)) (q (w 0x1fe43d18ab70e31 0x13dc03580b78f16 0x34a035c4f70abe 0x2992081c9691b6e) (w 0x8e41154125899e 0x1fcc3c1879b0f62 0x1a3c092874d0f8a 0x217c3d14125942e))))) (q (q (q (q (w 0x5f409282338ff2 0x351c08c810302f6 0x375c21482bf00d6 0x320403c84f70abe) (w 0x7340e381d308a2 0x14e4306860f00ca 0xf3c2b840658852 0xfd405b406b87b2)) (q (w 0x223423f8503024b 0x74e27b855f0c32 0x2f32127c42d0c25 0x93c068815102d6) (w 0x4942c0835900d6 0x184416a82d1064a 0x157c60181eb03a6 0x12415f801509ee))) (q (q (w 0x21b42a641d38852 0x75c15582d117ca 0x5ac4d0424f9806 0x9b417582f101a2) (w 0x11fc23585d71416 0x1604035824f0c32 0xafc00a84f71806 0x74c03780010092)) (q (w 0x5ac4e4406580ca 0xbc4068858100d6 0x157c5cc8a6d0002 0x2894499842d0626) (w 0x13dc0328c0f0bf2 0x17e2032c2bf002a 0x272c00981d38362 0x113a127c31316ca)))) (q (q (q (w 0x7bc192806b1222 0x34416180150b02 0x1946dd824f0002 0x1ae60184f7057e) (w 0x93e68c898902e9 0xb7e06b80790d91 0x157c032820d049e 0x542189c4f700d6)) (q (w 0x1c40b541519222 0x5406883130312 0xc946dd8151057e 0xb0c03584f70abe) (w 0x1940358e1300ca 0x272c0e9839280cb 0x11c0c4406b9b76 0xd7c24d837100e3))) (q (q (w 0xafc000800b086a 0x54627b80650792 0x74e4518e0b0d99 0xc4e216826d0bad) (w 0xdc423580471401 0x2c0a8835f144a 0x75c035831303a6 0x12415f8b9903de)) (q (w 0x1bc00084f70792 0x10d4038406b80ca 0x2ec42fc846b08ee 0xf24007835f1266) (w 0x415f800d00ca 0x54627b806b03da 0x11ac23b804700f9 0x2b1203ec4f7008f)))))) (q (q (q (q (q (w 0x1f451281d38936 0x544161832502d6 0x1bc00a81ed00ba 0x400680d11222) (w 0x1ac007835f0aae 0x19427b83c9057e 0x74c0238a2480bb 0xb0c4f6832502d6)) (q (w 0x344488806f002a 0xd7c2ab8001001a 0x13dc1e482bf001e 0x1742bc805f00ca) (w 0xfb4319404780d6 0x1bc23584771b96 0xafc007835f0aae 0xe6c03284f70792))) (q (q (w 0x176035805d0af2 0x186423e81c91101 0x3fc02e8a250936 0x341af8557008e) (w 0x40358007001e 0x1941e48049057e 0x10f40c4404789ee 0x17e432d843505b6)) (q (w 0x90415f8dd71266 0x1941e480470a22 0xb242d8405d89ee 0xee46dd820b0026) (w 0x1740d582230586 0x17e03280470482 0x17c3cb885f0f8d 0x1740d5822300f2)))) (q (q (q (w 0x19402382410a22 0x704631404789ee 0x17664482cb1bf6 0x213202fc1c11461) (w 0x17c608806583a2 0x17602e8a2508f2 0x2dac15383170981 0x21b4119406b808e)) (q (w 0xc5c03780b9011a 0x1f615582cb198e 0x13dc04686590465 0x13ca068c06f0172) (w 0x6ac068899708f2 0xafc023805d0336 0x18640e6806a81a3 0x11e42eb8a250536))) (q (q (w 0x1ae06882bf08e6 0x1ac02f807d054d 0xafc27b805d01a2 0x3504119405d808e) (w 0x2172035c08d05f6 0x135c3fc407d8732 0x54626780d18fea 0x7be3fb885f0f41)) (q (w 0x149c1bd85170631 0x5da14dc8310a52 0x3404943278b06 0x31f43ff43578012) (w 0x1c64569878a879f 0x4640b180728837 0x1f60038c1f00fa 0xed403e82190075))))) (q (q (q (q (w 0x269203ec1cb000e 0x29fc0b1c16502b6 0x7240e5811900fa 0x734235847908ee) (w 0x546078a251a9e 0x166400084f7057e 0x223203ec40b008e 0x1f603e81cd0392)) (q (w 0x40c0b2815b05e9 0x11f44ba81190b9a 0x3dc15f84a305aa 0x208c1e78bf0876b) (w 0xe8406887fc8853 0x305437a40d187ce 0x10a4068844f95f2 0x9c01983b50d06))) (q (q (w 0x88c64080790126 0x13dc023804900fa 0xdac27540278002 0x1d343e287f30fea) (w 0x27ec1f480ad06f6 0x1fc4df89e103fa 0x1f4347850080fb 0xf3c4ff86fc80fb)) (q (w 0x90416d8dee81a3 0xfb41fb868f0dde 0x34622780d100fa 0x11c02482bf004e) (w 0x2982013c00109ee 0xd146a781770946 0x1e404880130692 0x411f82231902)))) (q (q (q (w 0x228a013c313004e 0x1e40488977110a 0xed611f82231902 0x103c38c8c891449) (w 0x1c5c1d0899d17e2 0x2fb411388850e22 0x9dc059442989ee 0x113e14b829504ef)) (q (w 0x1c52214c08d0851 0x10a670f842917d6 0x1e2c512824d1911 0xe844ce8bf1081e) (w 0x1e0c3c48791011a 0xed403784f70852 0x1740138313057e 0x1b8a1dac049008e))) (q (q (w 0x33e3c18791019e 0x33c03e8de90e3d 0x34434185010d1e 0xed4067842900de) (w 0x13dc0238049057e 0x20f2013c02700ba 0x11fc50b8181116a 0x304428084ff0d06)) (q (w 0x30e40e181c1038e 0x7040e183390636 0x346159831880fb 0x19ac29e830f02a2) (w 0x1e0c3d88acf07ea 0x85c3a687f30fea 0x15f426784d509b2 0xd9415a80d082a3)))))))) (q (q (q (q (q (q (q (w 0x11bc61784cb0716 0x1e443df8acf07ea 0x1ffc3ef875b1016 0x285c57c8151102a) (w 0x2d421c8b0081a3 0x27ec4ce84bb06fe 0xe8423784cf13ce 0x205c41188050ff2)) (q (w 0x704608807d01a2 0x66c16c85bf038e 0x12427b8459004e 0x1fd2013c05d008e) (w 0xc241828a79139a 0x13642be8bdf0f36 0x285c57c84cf09aa 0x1a3c0c087be80fb))) (q (q (w 0x1a4c02785010e3e 0x2cb41e783f5156e 0x202c3d48791103a 0x1f43ff87df0eb6) (w 0x1fe409984be80fb 0x1f43d188171046 0x234368407d89ee 0x3224113824100de)) (q (w 0x24cc2ec85f900fa 0xafc023805d004e 0x2241f340278092 0x2dc445984fb0c7a) (w 0x5f43c982b51ad6 0xe9c096890d0e0e 0x1e743bc87a718f2 0x12f43e481330f2a)))) (q (q (q (w 0xe8454484cb099a 0x2cbc19b8356808f 0x6a202ec2410442 0x1e9a03ecd1b128e) (w 0x1f43838779121a 0x7cc02e800100de 0x175c5d88251001a 0x11e6eb8047081e)) (q (w 0xe8c41f8d6b1625 0x2b8c25e84cb099a 0x4cc3a988030f9e 0x340f9805c80fb) (w 0x1f42078bb101a3 0x206c48687170002 0x375c02387890f42 0x244c1cf88b2808f))) (q (q (w 0x159403ecd6b087e 0x15ec28085031bc6 0x16ec2db83ed087a 0x7cc0258c81038e) (w 0xf9a0a8c24103ae 0x378c280850300fa 0x16ec025808f07da 0x2cbc0d6801300f2)) (q (w 0x3440a8821f0442 0x243438880010482 0x1fdc3c1879b0ffa 0x11c3a687c50fe6) (w 0xafc6eb84f7002a 0x11e01389330bda 0x1bc000808d07f5 0xfea03ec5b907da))))) (q (q (q (q (w 0x155c2dd808d07da 0x4317816106be 0xc5c03e859700de 0x321a068c027057e) (w 0x1f720a8c35f087a 0x544005800f1aea 0x23f43ee41618586 0x14340b081510e1a)) (q (w 0xc5c000807d0b2e 0x11c6dd8027057e 0x93407c818880fb 0x11c03e82c300be) (w 0x17b44c6819c808f 0x9c15f8015008e 0x78c02f80d0808f 0x24cc31c846b08f2))) (q (q (w 0x5402385d90ba2 0xb8a023c027057e 0xcc46a085e11932 0xc5c000806f0172) (w 0x94423c82fb00be 0x542e985d10c72 0x1c6203ec047004e 0x2e46a0882115d2)) (q (w 0x1e4c41f87b081a3 0x89c02f80d70666 0xb0c068806f062e 0x8c40868c8a81a3) (w 0x1bc05c844d065a 0x622086c05f062e 0x1bc18b8161847e 0x34408680d717d2)))) (q (q (q (w 0x13dc024807d0bb2 0x1f670a82c3008e 0x2f54068c46b1275 0x30c203ec02700fa) (w 0x1e6c3d087a307ea 0x182441d8606821b 0x1ff455b871c833b 0x322c05b819d0f1e)) (q (w 0x17640f1c27f0353 0x24cc2f684f70092 0xc1603e8047004e 0xc2658080a91761) (w 0xf142c682b1081e 0x27442d7851b03fe 0xac62df8a1707ea 0x7fc158834106dd))) (q (q (w 0x7fe1fa85af13a2 0xfa440981390535 0xf140ff837b1ad6 0x10fc1fa89d10b5e) (w 0xc620ffca17159e 0xa6e3ed87fd08de 0xc3e28c86030706 0xc3a085c10b0ef1)) (q (w 0x285c56781ff087e 0x1ee415a8820861f 0x42c18783378f16 0x1ee40cf804e86df) (w 0x1e2c40287550fa6 0x4cc027438b9916 0x1d443c387b5009f 0x146466a87f50f96)))))) (q (q (q (q (q (w 0x7fc28c83830536 0x2b3c21f8c8b1866 0xdbc619838b142e 0x187422c8305020a) (w 0x24cc2f680490bb2 0x13dc023802700fa 0x217c276883e8537 0x1f2c3a8878708de)) (q (w 0x123c28c83058fea 0x18243038cd50926 0xd94266830886df 0x30bc634840f0876) (w 0x20243fe8133150a 0x16fc1fa836f1026 0x21bc0bf81088613 0x322c18487f91a46))) (q (q (w 0x5f438c41099866 0x2084691890d10de 0xc3a184c7a30f16 0x424184861d020a) (w 0xc3e49985d90bda 0xd9631d895d0671 0xfd44e886030a05 0x285c0ff8c7886df)) (q (w 0x21e42d18605092e 0xfd41b2832106de 0xc2400a82ab0c3a 0x17642f684590212) (w 0xc846fa41ff89ee 0x1ff41fa830f06ca 0xc2400a81ff0f4e 0xa6c22c81090556)))) (q (q (q (w 0x24cc2ec85ed0092 0x13dc013804700fa 0x15e2688056808f 0xe6c6ce86930ddd) (w 0x18bc2b9857103ae 0x8f4341833905f6 0x5ca03ec0010302 0x309428141098b06)) (q (w 0x49468b81091bd6 0x9c023893300fa 0x604357407d89ee 0xfd460a85030dca) (w 0x1f43cd87a31852 0xd9405b407d89ee 0xc840be817f0d06 0x5427b807d0213))) (q (q (w 0xb3c0d4407d804e 0x24cc2ec807d0556 0x1ff203ec4f70092 0xc12092c7f519aa) (w 0x6a666a8d6b1002 0xcd40ffc2370469 0x1d643ed88090f7a 0x22404281a90f1e)) (q (w 0x140421f812510be 0x4961fa8c8b159e 0x124c247887309d9 0x67c42f883f0c12) (w 0x1d543fc87d31042 0x4943d1878b100a 0x124c24782b0824b 0x1eac3da8acf0a76))))) (q (q (q (q (w 0x124c2478420833f 0x1e1c3be8785159e 0xcdc085819f056a 0x2140ff822a833f) (w 0x1ff43de885f0112 0x1e3c3ac87db1012 0x4940858337033e 0x24cc2ec855d0c3a)) (q (w 0x9c27b845900fa 0x376203ec049008e 0xb7c03741258792 0x67e0d0885f107e) (w 0x31ca0d4ca2f0ff1 0x1e8c3c985e10d5e 0x67e16181a9033e 0x6a64078839159d))) (q (q (w 0x6a20ffc2bd1385 0xb7c42f419f833e 0x1ff40d0806f1082 0x15ec70a819f0f4e) (w 0x25e27b8125012e 0x12ac2e685850d91 0x4c70a8c3501fa 0x18d42b88cbb075a)) (q (w 0x25c1ac83550b2a 0xafc00a807d1b76 0x9c02381250092 0x3442bb407d89ee) (w 0x9c023807d17aa 0x2f542358974808f 0x1c7203ec0270bda 0x1e3c41087bd1796)))) (q (q (q (w 0x1dec5408708812f 0x413f80d18662 0x174c12884f70a22 0x18e417d807d1396) (w 0x9c023801512b2 0x1ec45e08a8881fb 0x13dc13f83310f6e 0x4640228186833f)) (q (w 0x3f40cf8001183e 0xbec18f82eb01a6 0x174c4e5863912b2 0xc4c01382bf002a) (w 0x11e4207807d008e 0x18469f8adc81fb 0xf5a030c2f90296 0x4c0cfc1ad0082))) (q (q (w 0xc4c27b806103ce 0x11dc23c8349008e 0x6a600080fd0b9a 0x46c11ac1690075) (w 0x38bc17a81ad0082 0xd2401381a9063e 0x11c000847708f2 0x6ea0d4c0fd0b9a)) (q (w 0x9c27b81a902fa 0x3f42e680470626 0x1ef448687088353 0xbd417d83310ef6) (w 0x9fc03081e70296 0xa6e1988be4846f 0x362a158c27f05f6 0x15cc17c811b0662))))))) (q (q (q (q (q (q (w 0xbec31782b103ae 0x9fc11b806f0056 0xc4c27b80270376 0x12403e85d9008e) (w 0x1c244e187b88057 0x106a0ddc7b50f7a 0x8de13f81bb10da 0x6742c18a831035)) (q (w 0x1bc28881730836 0xd7a0cec27f046e 0x674038c59700e2 0xc7c17a811b0c76) (w 0x182466a8838833b 0x1822158cba5046f 0xac61588821107a 0x8f40e081cb0129))) (q (q (w 0x70c0e78234812b 0x6740bf80950672 0xbd445c811b0026 0x540d4802b063e) (w 0x13dc0138049057e 0xd2403e80470626 0x176423b8479081e 0x173442980fd0b9a)) (q (w 0xae023847901fa 0x165c21e83890811 0x2561a285b70b76 0xf4c0008ac705ad) (w 0xe24051835f1b62 0x207ec3450816 0x2b1c17582d7183e 0xb4104419d8c76)))) (q (q (q (w 0x175c0238001021e 0x166c0f6858e821f 0x6a6003837706b2 0x60c432811b0561) (w 0x3f408782d7014e 0x1f402482bf002a 0xaac2e885d9132e 0x7c40238027068a)) (q (w 0xd7c6d883d90b2a 0x6a443e83710066 0x12415f8345012a 0x18bc02385d709ee) (w 0xac207ec5d1004e 0x43e08d8cbf02fe 0x5fc09f82931859 0x16541af83990816))) (q (q (w 0xafc08782f703e2 0x12402384f7004e 0x1f416b80d70556 0x7b60f88a04821f) (w 0x3134037810f024a 0x94427b800b01ee 0x11c4cb85d90bae 0x11f42e880270c5e)) (q (w 0xa4c451410f81fa 0x175c1288313021e 0x35c1558047132e 0x3fa087c0fd08fa) (w 0x43c00386630002 0x67431780fd08fa 0x7240e181d1039e 0x1f41898027002a))))) (q (q (q (q (w 0xac4cb85d10bae 0xc7426140fd808e 0x43318c81063e 0x8f463b8338821f) (w 0x228c021892d039f 0xc4c15f887d0e5a 0x944023899700fa 0x7c62e885d90bae)) (q (w 0x826110808f030d 0x169c0e0831f063a 0x7c400781e7021e 0xac013800101ee) (w 0x3de23d80fd008e 0x944068c2fb01a1 0x1c423a859a821f 0x1e2c540871880e3))) (q (q (w 0x1c409281bb10da 0x9fc037810f0c76 0x54630822303aa 0x175c12884f7004e) (w 0x11ec07e804900fa 0xbc01a800b057e 0x265c07b80ff0052 0xa602383130056)) (q (w 0x43a038c3350375 0x582087c31d04fe 0xbc01484c111ce 0xc4c07b80ff006a) (w 0xa6023802b132e 0xcc6a9822700e1 0x18ec1a281a910fa 0x155c04a407184fe)))) (q (q (q (w 0xd142cb824106be 0x3dc668807081ef 0x23f438440718c76 0xc7413f83310f7a) (w 0x9c00a807105f6 0x17442ec85d709ee 0x12403e8047132e 0xac014847d01fa)) (q (w 0x253c3824071857e 0x23f43c740ff8e2a 0x3fe13f80ff1502 0x163c2ca8b551405) (w 0xd1402384f7057e 0x58600a80270c76 0xce412581a903d9 0x43c31d816101fe))) (q (q (w 0x5427b807100de 0x17642eb8251004e 0x1f402389970ba2 0xa423e80fd0092) (w 0x246c41040718056 0x1a0c2d6878b0f72 0xcc1118227047e 0x3dc0d4887d0072)) (q (w 0x265c00a863b0af6 0x1c400081cf0092 0x3f4014847d068a 0x1f401585d70ba2) (w 0xafc27b8027008e 0xe3c01683768073 0x401c831f0206 0x3f4014847d00e2)))))) (q (q (q (q (q (w 0x12415f802b0ba2 0x7c2014c047004e 0x130c10f8209035a 0xbac18f831d08e2) (w 0x265c2e8862f033a 0x1f4014846b0bae 0xae00a8027008e 0xe542da83310375)) (q (w 0xb6255884504fe 0x18bc016802b0001 0x12415f82fb063a 0x265c2e8807d004e) (w 0xae014846b008e 0xb60a5800f0b4d 0x1cb445182ab0085 0x11c403e831303e2))) (q (q (w 0x175c1288047132e 0xe623585d10bb2 0x79c2388473033e 0xc4c014802d05ee) (w 0xb6023802b09ee 0xbb2021c2cf19a1 0x5aa038c0790432 0x30240ea82f10226)) (q (w 0x165c1ec855b00e2 0x1040d6803b1092 0xb443180390016 0x1f402484a10086) (w 0x11ac2eb847108e6 0x9c015863b0052 0x23b2016c047002a 0x12ac1ac859b0482)))) (q (q (q (w 0xafc27b8511005a 0x18ec014807d008e 0xb600a80270056 0x413f8609012d) (w 0x37c0de403980de 0x18243c788130e3a 0x23b401c83390556 0x17442ec825108fe)) (q (w 0xac0248047132e 0x12ac23585d700de 0x1f415f802d0002 0x1e410840398052) (w 0x163c0eb8a030076 0x704113806f0b36 0xec12580fe8077 0xd4c1ac83970072))) (q (q (w 0xb4000806f0956 0x9442ec802b0c76 0x11c42eb85d1132e 0x54014846b08e6) (w 0x13dc0138049057e 0x24d2013c07d008e 0x11f2014c50313f6 0x160c5f4402b95aa)) (q (w 0x217c1ce8778805b 0xee50c847c8073 0xb2021c17b049d 0x11e037808d0072) (w 0x23459580390e21 0x6843bc404980de 0x1f602480718f06 0x2340f781670465))))) (q (q (q (q (w 0x2e0c6f882a8812f 0x9c1a581ab0d0e 0x3f64af837681ef 0x3f423e89490955) (w 0x8fc278817b05ae 0x18d419185f116ce 0x15ac03c863b147e 0x5410f822303d2)) (q (w 0x4c21680f70a1e 0x35cc013834b09e2 0x240c31c40fd847e 0x78c5b781ba81ff) (w 0x15ac110410384fe 0x10c19180790c76 0x5427b810302f6 0x71c0e18d1d1856))) (q (q (w 0x3dc013850f01fa 0x1dba021c23f1ae6 0x112c0f4807908b6 0xd2c27880130086) (w 0x10e11f8d73004e 0x3f61948d3b049d 0x40e0f4813b0edd 0x1e6a087c85f064d)) (q (w 0x5ec27b810f0072 0x3dc27b80fd0206 0x9c1a584f10026 0xe6021823f1ae6) (w 0x23bc49a8c7b0d5d 0x22d413f8acf0376 0x3f60e1817b148e 0x30e41ac83770075)))) (q (q (q (w 0xe24203403b89ee 0x1dc42480a708fa 0x3f40c280f30076 0x1e42258223038a) (w 0x10b407b850f0072 0x9c1a584f10026 0xe6021823f1ae6 0x26cc69d81350f45)) (q (w 0xee3dc88230652 0xec081817b016d 0x3dc27b80390ff2 0x9c1a584f10026) (w 0xe6021823f1ae6 0x16e42dd856b165d 0x11fc596802a8077 0x9fa015c50313f6))) (q (q (w 0x115c44380f30bde 0x1ffc3cd87b108fa 0x54281802b08fe 0xddc27b80cd085a) (w 0xd2c11f815106b6 0xf0c5e684f1004e 0x13dc063847d017a 0xddc0218013085a)) (q (w 0xec1f684f106b6 0xe41a5848b02a2 0x35cc07b80270a1e 0xec1f689e3047e) (w 0xae11f80270072 0x28fc4f4898d1729 0x9c1a580150bda 0x10e5fb83308073))))))))) (q (q (q (q (q (q (q (q (w 0xcc203bc3330472 0x26fa03bc077066e 0x1dc3d886e70cce 0x1de30e863905f6) (w 0x1ec43738b250f25 0x42c11c8334814f 0x8e448d40c78f46 0x2c943c187f90ffa)) (q (w 0x3352063c0a7018e 0x1bec37986f717ee 0x18bc17980a7018e 0x172c2ec850f0ad6) (w 0x21bc18f87a2818f 0x1fe403f8c1510be 0x10e17d80430cfa 0x29c60a831f1781))) (q (q (w 0x31c31d80430dce 0x5427b803900ee 0x2d7a021c02b004e 0x1ea456b807788b6) (w 0x1bf403f823910be 0x31e01589fb1046 0x1e6c33e82fb00ed 0x1bbc03f823915ee)) (q (w 0x45406387ff0ff2 0x10e01584f70086 0x6ac45d81c916d5 0xa8c0e68ba680ef) (w 0x6ac1a582cb04b2 0x1c440ff87fc818f 0x7fc36d40cd8fea 0x33459286fb0de6)))) (q (q (q (w 0x3ce013850f09ee 0x1a0c079883d0a05 0x1e7c1ff87a281e7 0x29c07987a70bc2) (w 0x10c70a8077018e 0x9c28784f70d06 0x15ac0a440438056 0xd2c0d5884b0416)) (q (w 0x221c3cd40778482 0x17ac58882b513f6 0x11fc23e8869019e 0x5427b85030a02) (w 0x313401981e9018f 0x15bc0498079014e 0x87c640822303d2 0x35c14b40f389ee))) (q (q (w 0x3de12885cf08fa 0xf0c2ea8479018d 0x1e41c880cf01ee 0x174110840915ba) (w 0x17e42b585690b26 0x30ac2db8881022a 0x3cc0cd81c7035a 0xec206834b09ee)) (q (w 0x143c021824100ee 0xde2015c02b004e 0xd2c2aa80390a82 0xaa02ec241004e) (w 0x90401d805d07da 0x23ba015c0270086 0x4014c5030052 0x162202ecc2b0087))))) (q (q (q (q (w 0xa6a03bc58313f6 0x31e11681d704fe 0x17c4063843d0501 0x10c1d8892b05f6) (w 0xd2c00a805d0aae 0x1bc00080270a1e 0x172c49540438056 0x7445b582a3064a)) (q (w 0x20c09d405d838e 0xca4192856b12fe 0x5402e8c2b0b6e 0x30ac014405d804e) (w 0x155c1d880288107 0xd2c021805d0106 0x10e0158001004e 0x2b2c2e5892b0051))) (q (q (w 0x5da02ec1c90002 0x120c3bd407780ee 0x164431d82fb065e 0x89c046805d00ee) (w 0x9c00a84f70086 0x10e015806f0002 0x164c2da885b08b9 0x72430c808d0936)) (q (w 0x1554013834b044e 0x2d9c23e405d93d2 0xd7c4ba83890b92 0x16dc2c9808d0936) (w 0x9c1a5805d0b76 0x27a42aa802b00de 0x2ffc02f40438086 0x71c0e88b0e80bb)))) (q (q (q (w 0xac037805d0b76 0x11f202ec04307da 0x279c23f8839106a 0x2fa406b85830b12) (w 0x15542ab835f084a 0x14141a584f70a72 0xac000806f0a1e 0x1742c980270502)) (q (w 0x17602183ed12da 0x934500849b0c31 0x164c02e85bb0392 0x10c1f6828112da) (w 0x4013834b09ee 0x8c450d40438056 0x286a02ec115043a 0x221438f40778ada))) (q (q (w 0x27ec38840838f22 0x1d0c01040c7910a 0x1dc28d80c70efa 0x17608a805d0106) (w 0xfd438c88850f15 0x17604684f700ba 0x208441e80df03b5 0x6ec43687190f16)) (q (w 0x143c02e803904fe 0xac000806f004e 0x20f42ba405d8086 0x178203bc7191042) (w 0xaac29082690342 0x23403b80cd10da 0x143c05c801509ee 0x1740218001004e)))))) (q (q (q (q (q (w 0x1de01c802b00de 0x20e4ba8c5518c5 0x172c3188a4d0545 0x20e01382cb0106) (w 0x17442a802b0981 0x8cc1fa8028818f 0x20c0638269011a 0x1bc021805d00ee)) (q (w 0xae27b802b0002 0x3fc021c0970b55 0x115c0b2832280bb 0x17464180950c72) (w 0x74405c853508e2 0x173c18b806f0556 0xaa44be82a70b96 0x6cc00a84f700be))) (q (q (w 0x176013802b0d12 0x2e4021806b0c71 0xa8c5b5806f0b96 0x152c0e681d11902) (w 0x17423d8b830a6a 0x1a2400a84f70366 0x11c021c0270056 0x1e4a02ec4f70406)) (q (w 0x1dec3d88709156e 0x3564238861880d7 0xb7435740778a9e 0x140c19881730526) (w 0x1c5a041c2b301be 0x1c44380870b009e 0x20a027c7070e26 0x1e8a041c04f07ea)))) (q (q (q (w 0x13c04187f9156e 0x1c146c1878a809f 0x1dc035804f0f1e 0x13dc02e806f18b6) (w 0x10c013802b0d12 0x8fc33b86e2809f 0x1e403f8223044e 0xc0c59b867480bb)) (q (w 0x2b3c198843f0926 0x381c3fe8501056a 0x217c3c187f70ff2 0x1741278153021a) (w 0x217c24c80a680bb 0x1dc02e87b10f26 0x13c0008c5b035e 0xac344850509ee))) (q (q (w 0x21ba027c043004e 0x11f423f84ff159e 0x754216817b0a5a 0x13dc5a280450026) (w 0x6bc1a58c811a8e 0x176013802b0d12 0x56c2e7816505e9 0x6fc23f847d0232)) (q (w 0x24c1b98041030e 0x32041118d4700ba 0xac34481af009e 0x61a020c0270696) (w 0x11ec238811902c6 0x72c11f853519ce 0x13c1a58041039a 0x9c0158689035e))))) (q (q (q (q (w 0x76419a8bc08083 0x339c01485e504fe 0x10c27b8227039a 0xac34481af009e) (w 0x1a0c02080270696 0x3094570893480bb 0x1ac56c802880d7 0x313423e85c9037e)) (q (w 0x88c03c809306e6 0x54341805d1902 0xac34481af009e 0x1c2202ec041004e) (w 0x1ae0bb877b01be 0xd2c71782fb0662 0x116c17a408384fe 0x252c04bc33105f6))) (q (q (w 0x88c03c8083014f 0x13dc11f8b451abe 0xac34481af009e 0x10413f80270696) (w 0x104402e40418086 0x5ec05340418082 0x339c03c887d0126 0x74416b8db11902)) (q (w 0x13dc02082ab0392 0x6bc02780430696 0x106013802b0d12 0x153c464845b1289) (w 0x6bc03b8db100f2 0x11c44ba85cb009e 0x10401586891ab2 0x35fc449405d804e)))) (q (q (q (w 0xcc43d887b70f72 0xb6402e8e2f05f6 0x1dc27b834b0556 0x1042a78ce7009e) (w 0x9c0158689035e 0x13e65a84e88083 0x221438987010041 0x34cc3c1405d8462)) (q (w 0x13dc03583f500ba 0xac027833d09d2 0x10c020800100de 0x106020806f011a) (w 0xd2c0208551155d 0x13e01580270d12 0x2b6402ec5cb022d 0x18c500406b863e))) (q (q (w 0x704126853508e2 0x152c27b8c830392 0x72468e86e08107 0x4041854b044e) (w 0xd2c02085510086 0x29e01580270d12 0x25c2e7826d0b3d 0x14d4476827f036a)) (q (w 0x165c04a835f09be 0x29c2dd85b7081a 0x10c00080830a96 0x1a241a580410aa2) (w 0x18e204ac0270056 0x17c413f825101a2 0x23341af89e91ad2 0x252c04a824d0a92))))))) (q (q (q (q (q (q (w 0x13dc027808300d6 0x15440008043002a 0x9c344834b0082 0x1bc000807d0056) (w 0x10c1a580410aa2 0x13dc01580270d12 0x256418e805c8057 0x10416180468083)) (q (w 0x1a2464185510002 0xd2c125801509ee 0x27a021c02b004e 0x92c14089cf0642) (w 0x10d427b8ad0809f 0x176013834b0056 0x13fc1f68a1f11dd 0xbec02e8c390052))) (q (q (w 0xd2c015843509ee 0xfb4014405d804e 0x17419c81d10b76 0x9c1a584350496) (w 0x10f40c1405d8056 0xa04495804f0be2 0x9c1a5801500ba 0x11f2027c0430056)) (q (w 0x351c049803313c6 0x30ac44185c908a2 0xd2c00a85911256 0x401d83ed0302) (w 0x92c02780270086 0x3dc067405d8056 0x66c44085931092 0x87c68888bd00c2)))) (q (q (q (w 0x7a41448357165e 0xec02e890704c6 0x40c082cf02fa 0x92c021850f009e) (w 0xb0c013834b09ee 0x13dc4b9403b8056 0x10e015817d0076 0x13e3448c8f18b1)) (q (w 0x31e4295812905cd 0xd844af819b0a02 0x17c4424847d06be 0x1cc31a83db0b92) (w 0x7ac2b5856f1a8e 0xd2c00a84f703ae 0x1a0c205817d0a0a 0xec19c82fb0302))) (q (q (w 0x10c630804f0a1e 0x9c000823d059e 0x11e41c7405d8056 0x34c42485d50732) (w 0x35a42ca862f06be 0xd5c049826f1106 0x8840e381c5035a 0x3184027805d043e)) (q (w 0x5f420583390086 0x40c082cf047a 0xac16180270696 0x35c06440438076) (w 0x172c2f8820d01aa 0x1e4110856b0c6a 0x13c4009842d049e 0xc840c1814d1ae6))))) (q (q (q (q (w 0x10c00a84f70672 0x9c1a583d1047a 0xc84127405d8056 0x88c2b580790c76) (w 0xf4402e81c3183e 0xd2c00a84f7047a 0x160a02ec02b004e 0x2fa40ba823702aa)) (q (w 0x2dc04681090556 0x16a419086390bb2 0xec021801509ee 0x1bc013850f0072) (w 0xe602e802b0586 0x2b1c18e85cb13a9 0x9c00a803912b2 0x46c0b440398056))) (q (q (w 0x323c17a822300bb 0xc7402085cb047a 0xe4015801512b2 0x8f40274015804e) (w 0xe400a80470083 0xac161802709ee 0xb0c02440158086 0x10c27b807109ee)) (q (w 0x9c020806f0586 0x24743ff40398056 0xbec18d8c390c52 0x17642e5806f022e) (w 0x153c168861500ee 0xac00a80390d12 0xa201cc4f7004e 0xe44e4817f0d06)))) (q (q (q (w 0x13dc01580430076 0x17641604029802a 0x11fc12489750672 0x133c28089e70d06) (w 0xec26781d905a2 0x88a01cc02b0086 0x11fc03c823d116a 0xb4567817700de)) (q (w 0xb616882c30b06 0xce418d8c39142d 0x1061688619039a 0x1ff4023c2b71385) (w 0x1fd43fc8711005a 0x102016c2c30f06 0x1ea40238829148e 0x208c38f8815156e))) (q (q (w 0x13dc01680390f22 0xac16180430076 0x9c014850f002a 0x9e5478448802b) (w 0x144c2e38251114d 0x1e1a014c5bf0a0a 0x2e5c5cd402b81da 0x94161803e805b)) (q (w 0xeec19f8b7c804b 0x118c1b3802a8073 0x7d4223403b88ca 0x10617282e300a6) (w 0x2622021c37f02ad 0x2340ac40479a2e 0x26fc371404980f2 0x26e2030c17301da)))))) (q (q (q (q (q (w 0x6bc39b406b891a 0x24e44928bc480e3 0x1c4415987b080e7 0x1e4228806e80ef) (w 0x5da03ec17717d2 0x6cc02c4083827e 0x1bd409386ee812b 0xb0c42c87bc812f)) (q (w 0x48416187bd0602 0x1ff204fc73d0f4e 0x27ac01284f700ae 0x1d643ed809f0f1e) (w 0x1cf43d381211012 0xd2c1a3857880af 0x29e323809f83d2 0x2de1c283d3135d))) (q (q (w 0x1be2063caa50101 0x1c6a064c7d709a6 0x118a066c7ed132a 0x74415340cf890e) (w 0x34e26780c481a3 0x320206ac0091935 0x74429840f39562 0x35607a80d481ef)) (q (w 0x3f62aa876b0c31 0x6340c889bd0ea5 0x40e06587fa81ff 0x3482084cc7f03f9) (w 0x1fb438d817d09ee 0x1e345f480ed01be 0x1dca085c7730586 0x43638d80df17d2)))) (q (q (q (w 0x42c0c082c30f1a 0xe041f780268217 0x140c14281fb088a 0x34ac19a86090c16) (w 0xaf43eb87570662 0x9e38d84970f76 0x1dcc27b86850fd9 0x13d410a410f8e36)) (q (w 0x214417f81f70f4a 0x350415582b908a6 0x1f5c3ab823110da 0x42c3dd8773100e) (w 0x125c41284950922 0x15141028ca68227 0x74c35e81270fda 0x16f4560865f0af6))) (q (q (w 0x132426583f31022 0x13fc28189f1087a 0x11fc28a88190be6 0x15546fd8c2b0c2a) (w 0x11bc3ec88070fae 0x1dcc11388250b42 0x9c41282cb05f6 0x1fec086878d0b42)) (q (w 0x4560858827021e 0x13fc28184cb141d 0xae4583864d0796 0x1d5c11481150662) (w 0x1dcc23788070fae 0x43c3fd87bb0e36 0x13d410741158216 0x1dcc17f81f70f4a))))) (q (q (q (q (w 0x1a5208bc10b0f76 0x13fc28184cb07e6 0xcca08cc46f0796 0x1eec3b98229022e) (w 0x2a9c08a41178216 0x193415c83350662 0x1f5c40381190eae 0x20943fd82cb022e)) (q (w 0x4343c685a1004e 0x42c3dd871b021e 0x207c0898ace804f 0x1c6c086878d004e) (w 0x201c3ab80c8804f 0x42c3dd86f9045e 0x12f2013c0270ee6 0x2c609681730162))) (q (q (w 0xcc2013c001004d 0x13745048b730086 0x1d5c19685e88087 0x37c6ee40c9900e) (w 0x4365d783c28217 0xbe01a802f10c1 0xd601388e304ad 0xc2c013808b0441)) (q (w 0x1e94413873b0242 0x2bdc4df8c048117 0x22c0908227004e 0xff43d2873b104e) (w 0x53a045c7a50e76 0xc0c173410f8af6 0x5f4569871a8227 0xb6404582c30f1a)))) (q (q (q (w 0x44c3dd408b8c3a 0x26fc37c408b8116 0x1a2089c027048e 0xaac12880d70516) (w 0x4563ec8d1480d3 0x13dc06689bf0751 0x164440c81270ff6 0xb6446c81150af6)) (q (w 0x209c17382fb0226 0x42c38d40cd8116 0x1e3415582cf0217 0x3343dd82c3117e) (w 0x33601382e705f6 0x5ca089c1c71949 0x1eec174833500d2 0x1a6013823d044e))) (q (q (w 0xce415582d30215 0x662085c06905f6 0x1d5c08587bb05fe 0x19e2085c8070fae) (w 0x1c6c403817301b2 0xb0c3dd82ff0a86 0x94413c810b0f1a 0xa0a085c2e905ce)) (q (w 0xb9c13c80c907ea 0xba440f8825196e 0x1eec04580cd0216 0x42e1c18a1c8193) (w 0x45620c80e702e1 0x88c16181b90191 0x5d44f580790f1a 0x1a63d28069004e)))))))) (q (q (q (q (q (w 0x192c31d810b0d29 0x10fc00d80850992 0xbec439885f0a02 0x1fec1fa8acf015e) (w 0x13dc0b982e905ce 0x209c40f80690fda 0x1d5c3d2808b019a 0x209a00dc8070fae)) (q (w 0x1324267857b1662 0x40c63481270e76 0x1e32034c4f70ff6 0x384076871b1a1e) (w 0x5cc06b80690fda 0x75c00d81e91032 0x8fc37c401b804e 0x5d44df804900d3))) (q (q (w 0x20a00dc01b004e 0xb243c681c301da 0x48c3fd84f70fda 0x2cc14b40838036) (w 0x2240ea82ad0336 0x3b40bb807d003a 0x11436a88eb0f1a 0x238c08f87d709e2)) (q (w 0x1fec27b87ed004e 0x1e940c087bb0246 0x1cec041801b0242 0x113a00ec6f90752) (w 0x13403d82230336 0x9c3eb817700f2 0x33e42598c14808b 0x3b43f684f70ff6)))) (q (q (q (w 0x11600d804502da 0x20dc00980d70069 0x1e3416488eb1a1e 0x9c3ec82d9008a) (w 0x2aac3f64035803a 0x4cc3fd84f71746 0x26400d80350f4a 0xcd43dd401d803a)) (q (w 0xd630c8b9b0556 0x1cc4602807f0031 0x1a543288035104a 0x114c2d785390706) (w 0x41401388070fae 0x140c21f847f044e 0x90440f40198a02 0x6600e80270032))) (q (q (w 0x2e8c12383f5103d 0x6600c801d004e 0x1e3200ec32b0311 0x1c6c3dd82c31bd2) (w 0x1165d18500806b 0x6404c801d0069 0x1fb200ec02700d2 0x133c3fd84f70212)) (q (w 0x179a01ac6f9008a 0x18ac1bf84910782 0x140427f8d2b0c52 0x119a022c71b0fae) (w 0x1a6281817707c2 0x1fb463f807b81c2 0x11426787fb09ee 0x64c3d240458e36))))) (q (q (w 0x221403c88e68107 0xb0c19c878d0386 0x13245b8408b804e 0x34ac15e84970133) (w 0xacc48b40b38e36 0x1e3406f888514ee 0x1eec059882504b2 0x1c6c01387d90116)) (w 0x1e32064c01d0032 0x9c3ec8259175a 0x33600e80190e36 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1425561),(1,5839020054),(2,1338782651207984607975840436797446),(10,1990871),(11,2028458857761755621914343507148810),(12,16241598578),(13,16241279002),(14,16241795186),(16,30225580753343826241011726),(18,14362820694),(19,16241770610),(20,8375646064413279936594),(21,1035927976699158551),(22,9187523495984113393817),(23,1058448728514551943),(24,1094477526070321287),(26,1089954682372071538),(28,2150183034105780239313138690359366),(29,1035927975759634514),(31,14362787926),(32,262473513687866013821801209902),(33,2535548808413990249662267819008026),(34,8928908747545910935604),(35,119859250954267),(36,11812552719),(39,1053967119858139311),(43,136351925371000),(44,1121499123901980838),(45,64986920965243517535568010),(46,1269903),(47,12282372246),(48,100065222516762),(49,1121528813870317752),(50,15637864598),(51,824254950485975175),(52,5906292758),(53,8892267458776789426201),(54,1117024663345430617),(55,1425454),(56,127008761364655),(57,626464155041642236055568965658),(58,6107619353),(59,8043645190834743615543),(61,5906292761),(62,1908758),(64,15052993573043837698114),(65,1089973374874959899),(67,1139547610426065079),(69,8929093429769410592793),(74,1121523313359126711),(75,8634058090386922225680),(76,9334597487985141751864),(78,981902378725490711),(79,129205704024239),(80,65288783350142316842197135),(82,3959660558),(83,1058448728513847352),(85,563009333223759931),(88,6107512851),(89,9335142455977861595201),(91,1121528813870227632),(92,12281446447),(98,563016481593196636),(99,247614909666638259162269728778),(100,139104462798962),(101,7181393949),(102,1121529355773157436),(103,66526292623430),(104,128105386918038),(105,563016481593196635),(106,8929061901823173140615),(109,1139543212648169648),(113,544983387359035417),(121,788221203583606844),(123,127008761127078),(125,1080966727188471920),(126,136905372664016),(127,15704219683),(128,1040455769877831814),(134,581890458266250536892253683846),(135,1085481871150817389),(136,517964540790104090),(137,1053970418393022639),(138,50033617747987),(140,1837523629655998489),(146,1139543212648317146),(147,59380809293866),(155,9335137998015013806255),(156,3288653839),(160,544992735355404313),(174,1085464275340427320),(175,136905439977665),(188,1139543209359646895),(208,6107389999),(210,138548129792081),(211,1324114368627269638),(216,136901748514951),(238,8966176092743229816966),(240,20605305834445075151186452002658992134),(242,136905372598417),(254,720913),(256,517946396431958042),(262,119859250954262),(267,15704358979),(269,102158438020456770957393938),(277,30225580753349874091950114),(300,1121502972125511855),(304,1040432681274704047),(305,129205167054990),(306,824242854582894678),(315,282270278373169389826809610246),(317,112434676557185976996888658),(318,1085494518957654191),(320,139104396075216),(332,1135044007845879987),(334,9187568539678109270162),(353,1581239),(354,1080990361923018823),(355,62127104729102),(365,136905372598448),(368,1085474175173714095),(382,2028461339989100619057313886584838),(387,73148055830977081713885206),(390,96218407903247),(392,2434168957717639150333346605039650),(395,1053944579668443311),(396,2434136767347830231678982132613144),(411,9150666030035837517881),(424,14794739153262386675778),(427,9866182799),(433,5839069206),(436,48384350699527),(438,12027736550504988753992),(442,117661167575174),(446,1089973376754573487),(451,1135039057962598493),(454,128108541304966),(457,8965959893568273334406),(469,9335110967619747274927),(471,1058466322579603590),(473,128656552321162),(476,132503433502859),(481,1058448728716075162),(485,15052993573043099418649),(486,9335115471218233794738),(490,1080981568514367569),(494,139104933011672),(497,75264192524140601371189414),(504,66524816048183),(508,1085495067505189009),(512,66527366406166),(514,9298280541963484070064),(521,2332724718724998253256490438705158),(522,284756435575738605669514952710),(527,12470404365078758055954),(529,12470512453668838203410),(536,117659959410840),(537,1040432681274720409),(542,1085484072456175761),(544,8523269560994420498492),(545,1135043456009371735),(548,33853797224871843798024226),(552,15637799054),(557,1269774),(566,277328793864097632646026510352),(567,745549),(590,123615100178949695544049670),(591,15089828501748160110606),(596,986391134678147211),(602,4243192539749491818523),(624,1139544312226996437),(626,1062978719373934731),(628,1080963976328511535),(631,1089973376687415471),(632,11745239175),(633,133603213631638),(638,7158178969948300779576),(644,194620672491619),(645,194621209362531),(648,1058470171877269679),(649,16242229475),(650,16242262243),(671,132506654998704),(684,9187451442788793073848),(705,981884784526180375),(707,123616834470152191827386402),(763,6715299437806151417870),(766,105562780467215),(783,1089974476467519658),(798,14351864145614343323654),(800,14499438098204019736582),(801,1040455772025577647),(804,14942159955973048975366),(805,15089733908562725388294),(810,11677655065),(811,100065222524982),(813,1121528812058198169),(814,76170997470230226033410202),(817,846779546028261515),(818,3186983),(822,101713214709819),(823,9597280281),(824,8855274888140710928435),(831,128101494169707),(833,16107307089),(834,5838856217),(835,100617059180686),(836,15705358563),(837,891353100192596835057327996998),(838,3187015),(839,1135026962529230864),(840,3219821),(842,15052993570294320398402),(844,127005875183766),(847,127008761127095),(849,3187027),(853,5838921775),(854,2515266406971510306941989988876316),(857,124804368777350),(858,80273610948643),(866,80273610948709),(867,9150449830856921317392),(868,100617059221646),(870,1035908187906162790),(871,6241755206),(876,702641815480746012),(918,1116972981198831736),(920,4464621021529241034800),(923,1040455773099253926),(928,1121529913046376658),(932,1053922586415644778),(943,8121000024),(951,1094477525197996179),(952,981890832175677456),(954,102158438020457321854566470),(972,963872582959571002),(998,409875400350056518),(1046,132506654728362),(1047,7583907910),(1055,6107389974),(1057,1085496718316232879),(1059,1094503917638443206),(1061,132503433502890),(1064,247613398103517356856889933858),(1066,12282380438),(1068,824194469963718682),(1071,6107389966),(1072,1058448728514674830),(1074,869297543829495962),(1075,828762948495417479),(1079,1080983767806247005),(1080,127008761045162),(1082,8120885328),(1086,8965991420966902775942),(1090,3691192334),(1093,1044962122311065775),(1094,1121523864993988761),(1095,1139547611231568050),(1096,1139543212648317130),(1098,1121530463808848073),(1099,963850593868234838),(1100,707150362641645626),(1101,981864992377716826),(1102,1134987379708313724),(1103,864771402066083904),(1104,837749804301860922),(1107,1040432131183337622),(1108,1139532216458084546),(1109,1117010367546597430),(1110,1121530462063755417),(1111,1121496924475826326),(1113,14315123807345938333762),(1114,136903694680231),(1115,1139516821147631770),(1122,1094503917571162290),(1123,9298280537558256320614),(1128,1044962120432017583),(1129,1040432130981970062),(1133,842269348726947979),(1135,15503745190),(1137,842269899086766219),(1138,132505111232679),(1140,9298240006267967332527),(1141,842274297670213779),(1145,64684099083895969310842941),(1146,8633918497494601515146),(1154,307039356319764441215623823388),(1159,463924642386993199),(1160,129207784136843),(1161,14351864157160289263626),(1162,1121524412534620214),(1165,66524816007216),(1167,1139543212648317098),(1168,96218408665131),(1170,139102985822269),(1171,62129386684433),(1175,517967838720778295),(1176,309515236398254127625542279202),(1178,136349643128921),(1179,139100838338653),(1180,517946946456313882),(1181,1139547609419432119),(1182,118477903405421912725274630),(1184,96218408689806),(1185,517972787932512298),(1192,136904701575321),(1193,18943527403751223005433429638244778050),(1194,9187577545770603921478),(1197,1134990677303287855),(1207,6752183927553227538483),(1210,16712106200),(1211,684627416971264024),(1213,136355885326525),(1215,1094477526070542490),(1216,9335169527061636006076),(1223,123615616849935886723506194),(1224,5838921742),(1229,563016481593032760),(1231,247615514018863101733507317766),(1236,601707171482019217629267410998),(1237,132506990739649),(1239,1121528813870252208),(1244,8892267458776856535065),(1246,58830449500202),(1247,213009),(1248,3959660566),(1251,385050),(1256,7584186472),(1257,15503999174),(1261,76473745663678469178458306),(1262,2332739578841431260239334627360802),(1263,12282175623),(1264,180241),(1266,48384350666807),(1267,8389353560),(1269,5838921754),(1274,15503999161),(1275,8120926233),(1277,8389353552),(1278,56630755123222),(1283,56630755123255),(1284,8389328925),(1289,139104932995265),(1290,136905372663961),(1291,925788),(1297,136904768684185),(1301,76473745654662473696542925),(1306,116010826260627),(1307,136904768684199),(1309,56631426211878),(1310,824194469896364058),(1312,1135024764043100249),(1313,47832514355250),(1316,128104850079910),(1331,1810512),(1333,62129319895114),(1336,1121528814205984976),(1347,35738087784477),(1348,58830046847058),(1349,6973711533054328791094),(1352,138548935262296),(1355,68723436568605),(1356,56630755123282),(1359,58639839069354977142194310),(1360,5839126553),(1361,138548129792015),(1362,15089828501748159987722),(1364,2028456387322249135360833805762570),(1365,5839126545),(1366,134706416558269),(1372,12507189738243388162054),(1377,1085495067504287804),(1378,136904768684215),(1380,5838921745),(1382,132506721845329),(1383,925784),(1387,12684107824),(1392,6107144206),(1394,72539681625894416395173932),(1396,66524816048153),(1397,56630687957006),(1399,139104932790485),(1400,15089733922307694616582),(1402,75263601827451043970515003),(1405,1085496717980950733),(1406,9597173830),(1407,901257829432717505183217172523),(1409,35738087759897),(1410,247725470584586255),(1418,12175328519692197920838),(1423,110016861793428818826592332),(1425,15089733908562725429258),(1428,16175169617),(1431,128104917229738),(1439,753741),(1442,1040428282691068039),(1444,8117553791807177547798),(1447,16711876725),(1449,8929066404872709161106),(1451,1139543212648243401),(1454,981868841137815580),(1455,1058449279075868826),(1457,73450914551754191149826242),(1459,1237006),(1460,134698295296056),(1462,9335137998015349522633),(1465,8389263389),(1470,2150183033198864495656684560629826),(1471,8633913992245169733770),(1472,517970588104065111),(1475,563009333223710749),(1476,8929061901822569136274),(1477,418884798493450254),(1479,5838675982),(1480,63227757641747),(1481,127558852821167),(1483,1121515617918664857),(1486,1094478076094660755),(1487,127005405601962),(1488,563013182588420181),(1495,873796744135131270),(1498,8929066404873044705419),(1499,563012080190840849),(1500,1040432681274695830),(1501,222849156487367541195838472207),(1503,138554573168861),(1507,8670811983992216232071),(1512,127008760782983),(1514,1139547611231699154),(1516,1121528813870399654),(1520,522480785875066930),(1521,129207784546474),(1523,131953609867318),(1524,385046),(1525,3691372569),(1527,9335119933581074186256),(1529,131956831207512),(1530,1135039057962598488),(1531,9150404794861318774800),(1534,1425430),(1536,56630687907854),(1542,824256600088977543),(1545,981890279064297536),(1546,753681),(1547,136355548954712),(1548,1040455773099180166),(1549,1094503917571063974),(1550,1094503917638443174),(1551,12416573610),(1556,837755298839748666),(1559,58829979648070),(1560,58829979648014),(1562,968374537145409671),(1563,8929070911221920907410),(1564,138553096110173),(1568,8670987648018593210506),(1569,1058470170803527855),(1570,129205167136943),(1573,96218677125255),(1574,96768768532615),(1575,100617260572822),(1577,1139547607875936432),(1579,1135044011536875687),(1581,128655344214191),(1584,1139516821147680944),(1586,128657490935875),(1590,136904701657263),(1591,1040455770481934478),(1592,517972787932479526),(1594,136353804386393),(1599,1089954680358510679),(1600,96768768655499),(1606,1044952773643403353),(1608,58639839069350577686372486),(1610,1135039612953878721),(1612,8855491099955487432747),(1617,85771571306524),(1618,1053944579198673062),(1619,57181517570086),(1620,96768767614991),(1622,1135033558256771143),(1623,101167351849095),(1624,1121530459983372438),(1632,127008761110705),(1634,8892389116999019921579),(1637,74960337634145321691955320),(1642,544999334170386488),(1643,8670843516337842946223),(1644,15089733908563463725062),(1645,123615100178949695544115210),(1646,1080981568514555993),(1652,963872585039945786),(1658,1040432681274720431),(1659,1040455773099319430),(1661,1058472918978617519),(1663,66195846802871445708161179),(1664,8120926295),(1665,1135044011537268920),(1667,56630687440910),(1669,120409946644614),(1671,100617059246230),(1672,1085473624813813895),(1675,119857236893723),(1678,1139547611231748280),(1679,8486484121854260568154),(1682,1139544861982597307),(1683,117659959230487),(1686,14361845782),(1690,7158178974346951868550),(1691,4966629423),(1692,47832514355238),(1697,1135024762164027481),(1703,138555110088899),(1704,1099011913835569335),(1706,1135009371148746766),(1707,14942425704639981224002),(1708,136904701427887),(1710,1117010367815032890),(1712,1058470171944280203),(1713,136349106503695),(1715,15053106169082238533698),(1717,991305),(1718,1040432681274515591),(1719,837770698042949747),(1721,1058442681200550027),(1724,1324114368627269655),(1726,1080948030725300252),(1730,58639839069354975732777094),(1732,581900129672843494267743715462),(1735,1117024663345430620),(1737,1040455773099180175),(1739,1134993428028817489),(1743,517972787932651562),(1747,131955757350998),(1752,101716570980494),(1759,53199193189111658608508943),(1776,85771570872335),(1779,292764215704494102),(1780,3691192337),(1785,50031470288921),(1795,131956025802833),(1796,563012083009732699),(1800,1085463728604979342),(1802,14429905049),(1803,7181393937),(1807,1134990677303025711)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2082629 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6406680b31049 0x20a059c0c905f6 0x2cc3dd831d0642 0xa4a041c01b0192) (w 0x1e940228253055e 0x1c6c06f8083104e 0x31fc27f40b38032 0x13743fd84f70fda)) (q (w 0x2cc18d873b0246 0x20c413801b05f6 0x22c00c82c30f1a 0x7600e80190e36) (w 0x9443c680df1bcd 0x9c3ec82f5153e 0xc0c58180448117 0xd4278808b0f4a))) (q (q (w 0x1c6c00d811b004e 0x1eec04188270032 0x2ba4412401b803a 0x1eec00d82fb019a) (w 0x6600c871b003a 0x9f4416854b1989 0x12741e5401b8482 0x123c1428850803b)) (q (w 0x182c30381fb06fe 0x16cc59740278662 0x11660f8cf4806b 0x7a40dc81c9043d) (w 0x23c4f086e68107 0x2ee465780d70026 0x21843d682670106 0x7a402282c30372)))) (q (q (q (w 0x131c2648d008107 0x3064165856f0f7a 0x6e402d87af19ea 0x7ac44f80bd0182) (w 0xb0c45380450f5a 0x123416587bc8117 0xc1a059c2c30f5e 0x33d404580b3118a)) (q (w 0x3040dc805b01ae 0x227c07887090f5a 0xb0c453804503d6 0xb2c0a087bc808b) (w 0x14d438487af0a72 0x11401b80f5186a 0xb0c4538cf50556 0x20c13a80378372))) (q (q (w 0x17c3378222808b 0x11401b81b9017e 0x13ba022c2c30f5e 0xb0c3b0808b8106) (w 0x2cc16482608167 0xb0c3b080450e12 0x7340e88260808b 0x22c059c1b9183a)) (q (w 0xba425a83ea8117 0x234427b83610f62 0x1e434f81d10a0a 0x98410f822303ae) (w 0x2cc00c80450116 0x20c3c9803704a2 0xde16187610372 0x30641f584f71825))))) (q (q (q (q (w 0xd8401b87b70372 0x1e416187610c86 0x11601b851517a2 0xdc28a81b90201) (w 0x2e2400382c30ec2 0x6e40228b7f001a 0x1161618761006e 0x3446488cc11899)) (q (w 0x1eb402282eb05e2 0xdc28a888b0372 0x33d2022c2c30ec2 0xdc28a80450d3e) (w 0x145443882c30ec2 0x11616180370ec2 0x234401983b90125 0xce161876103a2))) (q (q (w 0x1d84019824104c1 0xc418b40338586 0x1d840dc8c81113e 0xc61618045006e) (w 0x1b9c3dc8539124d 0x23441b082c68107 0x1d8411380830117 0xb0c37380330f72)) (q (w 0x22a018c3570062 0x88c37387b9039a 0xb0c3b081b90062 0x6e401882230482) (w 0xb0c2fe82c30ec2 0xb0c11f87608063 0x12345b440338062 0xb2c62d87bd1aa2)))) (q (q (q (w 0x30407887af0e12 0x227c13588a700b6 0x9846408b450556 0xdc02280310066) (w 0xb0c3d687610372 0xce08985ba8063 0x382201bc30315e9 0x2bec5b140458a0e)) (q (w 0x306c00c405b8a1e 0x132c26688b28107 0x46c03c816e8117 0x2ce00a82c31a4e) (w 0x5401f82510bed 0xb0c18e83390556 0x88c03c80b3116e 0x2ce18e83390386))) (q (q (w 0x2ca05fc07f0dc5 0x8f418e8339059e 0xd5c0a18c368167 0x88c05184f90306) (w 0x26040e881c30b76 0x314c30f82cf03d2 0xc74161823d0672 0xb0c21840a38166)) (q (w 0x28e05180010146 0x2ce19e833f1a6d 0x62064c5d70031 0x5400c40cd911e) (w 0x1e45b3805e81a3 0x8f419987bc80bf 0xbdc17d821f044e 0x3b400a87ee8203)))))) (q (q (q (q (q (w 0x238c37d89e1002b 0x25fc3c781010382 0x206c61887fc8203 0x4266df81768207) (w 0x422085c227043d 0xbec1998227002a 0xbdc17c82510f1e 0x2dca00ac7bd12fe)) (q (w 0x20a46888c4b0d06 0x5418d831d0e7a 0xbe4080887d05ee 0x42c56b40158fba) (w 0x9cc16187bd036e 0x40617b8009002a 0x385c23641099996 0x20a419980450bc6))) (q (q (w 0x1cf4432831f0f7a 0x80c3ac88090196 0xe842b081f905f6 0x5400c8507137a) (w 0x141c2e181091026 0x94400a80191026 0x8940508092808b 0xaac0cd847f126a)) (q (w 0x290c0768c7108ce 0x1ff427b87ef06ce 0x64409881b008a 0x1f745d78251002a) (w 0x1cb4133878f0176 0x13dc3f740458202 0x98c03c83eb06ce 0x1146218c410736)))) (q (q (q (w 0x11600a85131026 0xbdc17d81ab01e5 0x1145da82c30f7a 0x9ca00ac2f9002a) (w 0x24c1ab802f1772 0x307460f826305f2 0x2e7c11f81af039a 0x2ed2017c1e9002a)) (q (w 0x73460e802f00be 0x541318b9f035e 0x11602e802f83d2 0x1e3c38e8267189d) (w 0x5dc06b80ed01c2 0x17603c84f70fde 0x17e048808f0e59 0x3843c78d0f0e39))) (q (q (w 0x1bec4f080d701da 0x13dc3f7805d00be 0x1e41fb810280bb 0x62047c05d008a) (w 0x10e427f40918ede 0x18f404588b31512 0xfac0ba80230262 0x40c0bb83f307de)) (q (w 0x1d6440487db00f2 0x206c02e87fd0742 0x1bec02f80a9008a 0x114430c4023811e) (w 0xef4312404585aa 0x192c3508b150d9e 0xf941f480510112 0x176096811480a3))))) (q (q (q (q (w 0x10612d82ad0081 0x6202fc2c905c1 0x143c00c408f8baa 0x2ee43e80188143) (w 0x62065c5bf0a29 0x17b400c40f38b96 0x40e21380188203 0x62084c42f0031)) (q (w 0x16fc138410b84d2 0x4562f780188227 0x144a08bc26b0031 0x211c00c411f8b7e) (w 0x4d627080188253 0x6209dc5bf1769 0x16fc556413f9352 0x5262df8c568283))) (q (q (w 0x620a5cb9d0031 0x347400c414d9a9e 0x5464ed8018829f 0x57a0aac5bf06f9) (w 0x2f5400c41578b7e 0x56e2df861e82b3 0x340a0afcc1d0031 0x16fc14e41618b7e)) (q (w 0x5961c9801882c7 0x2d4a0b3c4f30031 0x1d0400c41698b7e 0x5be1ee801882d7) (w 0x6206ac5bf01a9 0x16c00c417183ba 0x16e5fb86e68033 0x61650982450809)))) (q (q (q (w 0x158a0c3c5070ac5 0x49c3c441899a3e 0x63656787a2824f 0x64e1498d790521) (w 0x121428086cf16f9 0x1df43c285030902 0xfd4068803f095a 0x70c03141998aba)) (q (w 0x2db43c8406397b2 0x254c21b84d506be 0x35ac28183bf07da 0x1dfc3be87851a02) (w 0x2bec068803f095a 0x18c3c788ab0142 0x3443bf80a10032 0x35ac1f789528033))) (q (q (w 0x1e143c788ab10ea 0x34401f84ad0efa 0x454282895480c7 0x40c03184a502d6) (w 0x40e0688d27086e 0xfb420180bf07d1 0x141429285390b6a 0x2a6208acafb0b26)) (q (w 0x22ac0318d010876 0x18e068803f0f1e 0xb430c866d0ef5 0x18c2a9877f172e) (w 0x1e44081811506be 0x643c38d270efe 0x1de406881990f16 0x4045ab8894805b))))))) (q (q (q (q (q (q (w 0xb4031859102a2 0x6643c580190f0e 0x71c09440198efe 0xd841b387870106) (w 0x66068803f0032 0x32a016c247016d 0x7244fa8b9f03d2 0x231c1fc882280c7)) (q (w 0x9f2041c3ed034a 0x32a00dc01b0196 0x237c0098c1903d6 0x30e40398724816f) (w 0x4442648c2909a2 0xc605c803080e7 0x88c0f480cb1b25 0x27c66b40b9843e))) (q (q (w 0x40e6a188288203 0x159a088c1331271 0x2ae421141159242 0x27f42348439016a) (w 0x5cc026808906ce 0xa3419a40b582ee 0x3440518c948253 0x176c2e041518aba)) (q (w 0x5ae0a883410686 0x13dc63289370b81 0x5ac3ef80a3063a 0x15740a883410686) (w 0x1f6c5098c9482a3 0x159a0a8c55d02a2 0xd0c19f806f03be 0x2bf4110416b8f2a)))) (q (q (q (w 0xcfc19e856703ae 0x5ac12281998686 0x29c43ed415182a2 0x5ae1f6857b1236) (w 0xcfc19e83e5042e 0x89c0a887ab0aba 0x81c0b541998332 0x159c1f583e5042e)) (q (w 0x15741a1833f067a 0x5440cc806f0f56 0x2e7c6628b9282a3 0x1ba4123816b8a96) (w 0x6660a887cf1bd2 0x132427384b70f89 0xd0419f85910c76 0x1f1427b87c0833b))) (q (q (w 0x1ba20cfc85f1322 0x1c2c0cf807f02f6 0x133c3e241998332 0x91c0a186e9182a) (w 0x6643ca810116be 0x5443e7819d0fbe 0x210c08887948203 0x1f3c25684f901a2)) (q (w 0x40608082fb02a2 0x1f04001c0ed0005 0x4043e284f70223 0x134409184b88203) (w 0xc3e084f70f8a 0xe1a081010e56 0xcf40018d370ec5 0xd0c4974003867e))))) (q (q (q (q (w 0x34408841018682 0x44427b851082a3 0x54408f81010f2a 0x243c3b141018006) (w 0xd0c19e81010223 0x34b2080c0030f96 0x14941468539111a 0xacc3ed870b0a56)) (q (w 0x1f2c1a1833d056a 0xfaa0a8c2ab0006 0xcfc19e852b1952 0x54419a41998686) (w 0x149429c85b7044e 0xd0c2b0857b067a 0xc3e581010f9e 0x9143d54151867e))) (q (q (w 0x14e42bd85b702a2 0xcfc19e85250ac2 0x1f2c08087cf0686 0xc3e581110006) (w 0x20ba001c343067a 0x1d8a080c33f067a 0xcf406741118166 0x4043e940cf8682)) (q (w 0x962001c0030203 0xc3be833b0482 0x4342870a82a3 0x1f0408081510ec6) (w 0x33c3e0410181a2 0x4043ed40cf81a2 0xd0c2e340cf819e 0x1ba2067c0cf0682)))) (q (q (q (w 0x5dc0cc807f048e 0x20bc3e941018f96 0x40619f833d0202 0x40406b896f019d) (w 0xc3be8343067a 0x5da067c1110f96 0x1ba2080c335061a 0xfdc03c87d31c22)) (q (w 0xcf41f283eb105e 0xc3be81b9067e 0xe06780b30ec6 0x27c6c481450025) (w 0x5d2059c1b71ac2 0x336a067c0850262 0x2c8a088c00301b2 0x4440b98177025a))) (q (q (w 0x1ecc3848119019e 0x1220a8c0030e8e 0x10f42dc4199847e 0x67e06884f8833b) (w 0x9da0d4c0fb0f45 0x264414b8d39009a 0x57a0d6c00313d6 0x28dc111415f8a9e)) (q (w 0x35c1538d26836b 0x6cc1f18534836f 0x18620ddc54f0596 0x31140f488b51492) (w 0x4a43c28020837b 0x2fa404682130316 0x177c57241bf8006 0x28ec3a841c58bba)))))) (q (q (q (q (q (w 0x1120e4c18b0322 0x1862022c99100f2 0x285416a878b0cfe 0xfc02287890f22) (w 0x5be0b780d10002 0x1e1c0de80190169 0xc068803f0e86 0x344022803e837b)) (q (w 0x40cf816f037a 0x21d402b416f88fe 0x1b9a02bc4f7004a 0x27ac37182c3147a) (w 0x328c1fb86e50242 0x15e27b802500ae 0x6f655184dd1bc1 0x27ac06b88af017d))) (q (q (w 0x4844e080a504a2 0xfdc0d286e5152e 0x31c28141cb9946 0x1c9c3908175025e) (w 0x355426e84d90e66 0x940e58501037a 0x31e001805709ee 0x26c320864f0079)) (q (w 0xf1c056812f01d6 0x1ab403f89bf13c2 0x1ccc39387210dba 0x31c30e8105095a) (w 0x140c24084850a02 0xf600184f7004a 0x21436f86f105f9 0x2944df80eb01ce)))) (q (q (q (w 0x26e00181211382 0x1d14040807f093d 0xc04d879d0dca 0x140c280803d09b6) (w 0x28aa01ec4f7004a 0x1bac2538b971152 0xfb434183f7142a 0xf602b80c7007a)) (q (w 0x9344d740578306 0xc0409088588137 0x75c02480a4815b 0x48419982e7044e) (w 0x244c04540a58602 0x13fc1f980c7819e 0x4ea090c0030a06 0x30ba09dcc411222))) (q (q (w 0xc27d808b06f6 0xfcc21c88b28307 0x244c0c185011512 0x2034090846f019e) (w 0x43fa811f0276 0xac01f84f701a2 0xc40087510f0e 0x2b140e3805881a3)) (q (w 0xc55441bd8596 0x264403c82628397 0x74612187b8839f 0x2a1a0e9c18100ad) (w 0xb0c3dc82a50556 0x5143d180c3017a 0x1faa05ec13d0e72 0x1e2c08d89eb09ee))))) (q (q (q (q (w 0x3ec47a40bd817a 0x15bc2b388168187 0x132409ec4c70736 0x208c0eb85050c52) (w 0xbec0648091019a 0x23c2ec80bd0296 0x44004800d0176 0x25ec09e41458212)) (q (w 0x23c28281d7028a 0x2ec06480910296 0x2f400680110012 0x13dc6c740918212) (w 0x6043dc40bb8992 0x18a437b8cdd0606 0x4f627b8c1509fe 0x32641ba8d5900dd))) (q (q (w 0xe6c1d9856706b2 0x208c09e84c9098e 0x2f40068009019a 0x141404887a309ee) (w 0x1a2440b808f0bb2 0x17e209ec1090192 0xd741db81e10c3a 0xecc2b3856106d2)) (q (w 0xc054800d0736 0x51405d84c6828b 0x2f440b813d00da 0x2443d184f70fd6) (w 0x424064808f0a0a 0xaac150878a8177 0x100430489e501ae 0x4f63f5882100da)))) (q (q (q (w 0x1afc3488d57163d 0xfbc1f9868b0d7a 0x17ec066882300a2 0xb14295819b027a) (w 0x2ec2ae80a1101e 0x32404785050bb2 0x12b440287550152 0xc27b87eb0212)) (q (w 0x306405a880e80a3 0x3b43aa82970336 0x12b407980030fd6 0x1e2c004825109ee) (w 0x203a047c051022e 0x11fc05dc9fd0a9e 0xa4c15586170c2a 0x1e2c0768251011e))) (q (q (w 0x13dc3f58051022e 0x27040be8738811f 0x38c1498719066e 0x13dc3f5878b01da) (w 0x94408b808f1042 0x14604887a300a2 0x13dc0be80a317e9 0xcdc15b87190226)) (q (w 0x1b4410828700a2 0x3b4128829309ee 0x1faa047c4f70fd6 0x2ea048c4f71486) (w 0x23c27b87eb01da 0xaac30b861508fe 0x246128808f0122 0x140a05dc2cd1961)))))))) (q (q (q (q (q (q (q (w 0x3374066c46707c2 0x1fac38c80e102ee 0x2b46be887481c7 0x1e8c07180bb1042) (w 0x1e2c1618d350f72 0x2ebc27b87eb0122 0x246004800d0022 0x99c3c586ab00dd)) (q (w 0x185419b40bb8fd6 0x3b4198807d0556 0x38c00080fb0f16 0x13dc3f588b70f72) (w 0x1b2084c2f505f6 0x38a089c47f12ea 0x140c1c3868302f6 0x42408984f709fe))) (q (q (w 0x38e04880bd09ee 0x30e00682670185 0x23c6368be1101d 0x2ec5af88170196) (w 0x94404885d909ee 0x346c2878b00a2 0xbd400480bd0022 0x438c408f817a)) (q (w 0x80c27b87eb0d0a 0x12041db86948123 0x3345dd83b319b2 0x27ac1b184c70112) (w 0x1fac0a0899101da 0xf0c3c584f701c6 0x34048806f01f6 0x12b440287550152)))) (q (q (q (w 0x2f404782d900a2 0x215427440518006 0x3041e1806f0002 0x2502048c0bd00a2) (w 0x1bc03c86f7035e 0x3b4355817713c2 0x1e2c0768469058a 0x1fac20780910186)) (q (w 0x14605e80510856 0x5dc03f81990ded 0x1fac07686ab00de 0x34d417584f70f16) (w 0x44004808f00a2 0x1b3c2804009801a 0x2040d383ef06ce 0x334324864b0cd2))) (q (q (w 0x5cc0bb812f0112 0x26f2006c00317d2 0x31a028c3a115fe 0xc325408f8006) (w 0x2a60018aa48123 0xd4205dc0030d59 0xc45940bd8006 0x30e00186948183)) (q (w 0x1902063c0030c79 0xc4c740e38006 0x42600189dc81f7 0x355a089c00315e1) (w 0xc6b341178006 0x5060018912827b 0x820a2c003093d 0xc00b40218006))))) (q (q (q (q (w 0x52e001822a802f 0x2020ccc0030631 0xc08c40818006 0x1600180048233) (w 0x9a021c0030085 0xc49840278006 0x22e001808a834f 0x2d200ec0030039)) (q (w 0xb6401240038006 0x1e445db86e2816b 0x7563c5877b0ef2 0xb0c3df80a50e7d) (w 0xfbc4828a9883b3 0x54c27f887507e6 0x202c2568d4303b2 0x54e16c84f7004a))) (q (q (w 0x1b3c24284810175 0x27f205dc5010a06 0x1c7c52081d981c2 0x29439f80bb1b2e) (w 0xb0c3df880b095a 0x2ee16c84f7004a 0x1ae1f6806b1051 0x1ac4fe808317f9)) (q (w 0xb0c3df83f51046 0x9438f80e11482 0x76e16c8a410a06 0x2ea0eec4f70375) (w 0x12a205dc815195a 0x219c47580130532 0x1fc20efc001059a 0x1ea40ee84f70176)))) (q (q (q (w 0x88a05dc7e103be 0x1efc0a58227035e 0x1ea43ad880b0302 0x1e44076817700f2) (w 0x290406641dd8fe2 0x3b40bb8aa303ba 0x33627b87f10f22 0x96c095800d052d)) (q (w 0x205400181dd82e6 0x1d6c40584ad019a 0x13dc3f8879101da 0x1e440768bfd0f52) (w 0x256a066c4f70fe2 0x77e3f8806f0002 0x2b3c28f80831541 0x78e4fe881483c3))) (q (q (w 0x3b438f8a4103c2 0x285447441e18fe2 0x66c1cf811483db 0x1e404280890826) (w 0x5dc234850718e2 0x5bc08f81ed103a 0x20546568a0708fe 0x3b41b1875b1016)) (q (w 0x25440f041158f22 0x140a0f6c79103be 0x7b423f8acf0106 0x77c0f081150a3e) (w 0x1fc42568791019a 0xaac080408389ee 0xb0c3df81b900b2 0x19543f880e103c6)))))) (q (q (q (q (q (w 0x1c7c52081db0f52 0x13dc3f880830176 0xfd403581a88107 0x1fc438f81db1542) (w 0x2b3a035c2c30f7e 0x2ee27b80830206 0x20c0ef8d0f00d5 0x238c00940cd89ee)) (q (w 0x33443387a901e2 0x14e430582ab02a6 0xfb40d282470b76 0x1ac41487e10a06) (w 0x208c041810303be 0x33627b88150176 0x227437e82471901 0x35c07880f513c2))) (q (q (w 0xa140fd8448822b 0x182c198833507e6 0xaac0a9c8750c12 0x147c0dc81151772) (w 0x1ac05d8823019a 0x1d6c16187bf03be 0x20c08188290fe2 0x1d6c0a9406b89ee)) (q (w 0x20a43c882b50fe2 0x13dc03580830206 0x69205dc5a10a3e 0x572066c5030302) (w 0x914066871f056e 0x40c41480bb0f7e 0x1ac3c884f70106 0x1bc0008e1e8177)))) (q (q (q (w 0x2ec5678822819b 0x13dc0418103019a 0x205205dc06b0f22 0x1e4407680bb0802) (w 0x1fc4041882900d6 0x31c060406b89ee 0x22c04280c68107 0x33612381d08177)) (q (w 0x4c359834513a5 0x46409881108207 0x13dc44d8be9138e 0x44bb8b8f112e) (w 0x23403786c50d6a 0x12044cf411580de 0x105c02e87cd090a 0x3ba02ec3671702))) (q (q (w 0x244329805d0232 0x804174825f01c6 0x7a44508133107e 0x1ad40eb8d9f0fa2) (w 0x1b3408a80130d8a 0x2140cf889b0206 0x10c199405d8112 0x15ec0c34043862a)) (q (w 0xbbc17883cd0192 0xd1c1a481d7098e 0x1f54087856481df 0x299c50b83ed07be) (w 0x10c3f080ef0992 0x1b1435a86d903ae 0x1bac04f87490d66 0x1b3402e811500fe))))) (q (q (q (q (w 0x20a021c0130206 0x39c240848507de 0x132444b84ff0a02 0x10c44c84c709ee) (w 0xd2436286b502e6 0x227c16c84ad068e 0x4c02e8089010a 0xc1ef89428087)) (q (w 0x13dc26488970a02 0x10c08d816d098e 0x12b41a383490d6a 0x17404f874903ae) (w 0x4c08186cd022a 0x13dc4d583d48087 0x1b640c08b731412 0x31840bf889d0b3a))) (q (q (w 0x90c11181c70386 0x1e41aa809f0086 0x45402e807f0dd6 0x5b417440438026) (w 0x20e064800304a2 0x4c4f586870efd 0x2cfc04040c9822a 0x5b426389fd0992)) (q (w 0x2e4404880c90236 0x1acc36286b50106 0x12b403c83470692 0x1fc37580850112) (w 0x22840eb801300ba 0x40c36683670086 0x10c27b88968087 0x22440f9404380ba)))) (q (q (q (w 0x225c57583f50faa 0x1b341a386b309ee 0x17600980430206 0x20e055817f0f59) (w 0x2ae264845b098d 0x2ac5c380830db1 0x1bac12385b90af6 0xfb41fa83f70faa)) (q (w 0xd2427b889715d6 0x1b3402e889d068e 0x40c08a88a10086 0x91c375405d8026) (w 0x2bac1f683f70b72 0xfd43ea84f7112e 0x167427b889715d6 0x20e04f86cd06aa))) (q (q (w 0x11f444b81450101 0x13fc06b83ef08fe 0x139c36c81770a02 0x1ad404180ef0992) (w 0xd141a486b30d8a 0x17404f87490086 0x40c3668013022a 0x159c283819e80bb)) (q (w 0x40c36683a103ae 0x454009809f0e92 0x217a041c05d1136 0x226c04188a10086) (w 0x7ac272404380ba 0x2ae338878a8107 0xa440c985230b85 0x1442064c255055a))))))) (q (q (q (q (q (q (w 0x47a077c16b023e 0x40e0f4891f105a 0x43e15e809913ed 0x1e1408ac0910231) (w 0x2fac06e80d90e86 0x24206cc0cf17d2 0x5dc0b98089025a 0x1d0c3c281190222)) (q (w 0x1b7c08a4131819e 0x4b40bf81458de2 0xacc0b9808902a2 0x4c406f8de9110a) (w 0x1da0aec105019e 0x160c3c189e10ee2 0x88a0aec10502ba 0x1ff41218c610292))) (q (q (w 0x1dc03780790dde 0x5dc4f0820d056e 0x4142c1878317d2 0x4b408a40778556) (w 0x5cc04487330e42 0x4c406f88851be6 0x1de0ae8077019e 0x4040a2824302a1)) (q (w 0x2240cd825d0446 0x221414a829300f2 0x4c403780df1bd2 0x36608280cf01b2) (w 0x88c08082430f61 0x1bc03c86ef0336 0x2fa40bb89e1052a 0x1dc06c85830f06)))) (q (q (q (w 0x1a1c3774077820a 0x1bc0bb807913c2 0x13dc0cf807717d2 0x37e02c8d6e81b3) (w 0xfbc1f383bb0a01 0xbec0d88d84822b 0x12c09783310f36 0x41449a801d020e)) (q (w 0x1ec43a687f30f8e 0x7608d80dd0586 0x26e412682db0ff9 0x7f43fc83ed0dde) (w 0x45400e8acf0a06 0x1dc16187b102da 0x7606c84f7033e 0x1ba025c1890fed))) (q (q (w 0x5d44e380790d92 0x1dc06c80d7003a 0x31a00ec4f7033e 0x5dc0b98089025a) (w 0x170a06cc0cf0222 0x63c0c88759169e 0x11bc08c80c101b2 0x1254248849708fe)) (q (w 0x20fc04480048223 0x8ea08dc0cf02ee 0x19cc09981a1137e 0x41c0638005066a) (w 0x170420e811b01ba 0x65c3a789d10b86 0x146428b851b032a 0x33c14381110a3a))))) (q (q (q (q (w 0x5d41f08524800b 0x202404d84b11002 0x1d7c40286f10b82 0xfb428e85190a2e) (w 0x1d6c14087548137 0x46406080d901fe 0x132c1f683f30136 0x13fc567850303fa)) (q (w 0x11bc0a8800513ce 0x67c03b82c3003a 0x252002c10509ee 0x105200ec0870596) (w 0x48c57080778112 0x1de03b8174810f 0x37a04ac2470df5 0xb3427b819f0372))) (q (q (w 0x151c0b0409b8002 0x1c6206cc4f7033e 0x187426780d9142e 0x1404d84f70e22) (w 0x36400e871e81b3 0x7616580050136 0xfb423f80fd0e31 0x133c4fd89e7142e)) (q (w 0x2241b583ea8137 0x14405886c3018e 0x49438b83a10a0e 0x1c4406787010e32) (w 0x6f449d40518e3e 0x144567847f0163 0x1c54237809b0e3e 0x58a04dc11f0e22)))) (q (q (q (w 0x128c1c6847d146a 0x3e41668867111a 0x67c00e809b0002 0x14200ec00509ee) (w 0x47c3888acf13ce 0x15ec594409b8e2a 0x14426780c513f6 0x1c4438e846f0e32)) (q (w 0x3352062c715023e 0x1cc42c385df0576 0x123c06180c507ea 0x1c0438987150136) (w 0x1c743888d6b08de 0x3dc2578028818b 0x404130836d01ae 0x22c19682270d1a))) (q (q (w 0x285c56784410e62 0x6e428f8d6b07ea 0xb8403181788053 0xa438c89fb0e3e) (w 0x1c4c386871d018a 0x7438882c30e12 0x1422c84f7033e 0x91c29f40639c2a)) (q (w 0xfb41fb86db01b3 0x314014871900c6 0x13dc388819f08b2 0x1c3438982c30e12) (w 0x1400e8e150e3a 0xa65c58500803b 0xa41f680650b75 0x89c11880d70e32)))))) (q (q (q (q (q (w 0x2340108be9138e 0x1c4c380801d00de 0xb0c70a87110e12 0x9a00ec00509ee) (w 0x246c11385bb0a72 0x2e82010c3ed056a 0x15ec028819909f6 0x16e408f87150136)) (q (w 0x1c442378713135e 0xfd438c83f307da 0x6fc03740298e3a 0x840148227048e) (w 0x48c37f817f0e12 0x1c1423787010e26 0x1b6c1fa87190e22 0x23c03b402987ee))) (q (q (w 0x1c4c1f9802902e6 0xa638887050e02 0x1c7411f84510369 0x1e436d80c11ad6) (w 0x5d44df814100de 0x1c043898173138e 0x11fc21f80cf08de 0xdec063808a80a3)) (q (w 0x12cc1f283e7003e 0x140c028801f825a 0x1c0406780290a02 0xa638287110e26) (w 0x2d7200fc0cf003d 0x14621f80c109b6 0x144063811d16b9 0x1fc04280890dde)))) (q (q (q (w 0x67c002801d0052 0x242028c4f708b2 0x3a407280c300aa 0x1440bb811507ce) (w 0x1404281801f087e 0x96c582814a80a3 0x196228888c80c7 0x1ff41f4807905aa)) (q (w 0x7c0288d6b06f6 0x1400e80290002 0x140422c84f7033e 0x19400040518a06) (w 0x61c1b6406585aa 0xeec1e281d70fee 0xad406184fd014e 0x403287fd1ad6))) (q (q (w 0x67c002801d0052 0x140c280843f08b2 0x19627b87c70d36 0x19403bc1810f61) (w 0x67c002801d0052 0x1ffa032c45909ee 0xbec31185d90c72 0x1e6c12d89390b8a)) (q (w 0x1164377841f00ca 0x10fc26484f7033e 0x3944df85030a02 0x1aa40ba807902e6) (w 0x1b9469286e680cb 0x1764100868f17de 0x4a42e281d7019a 0xa3c11182250b5e))))) (q (q (q (q (w 0x1424294819b0272 0xe0c1f284af04f6 0x22c0c18d6b06f6 0x1ae4369806513f6) (w 0x1e40428091018e 0x5d44df80e901ca 0xa4000805102e6 0x13dc0cf8005003a)) (q (w 0x140c280843f08b2 0x7a42bd812680a3 0x2a2c0ad863b03ae 0x38c49e40658992) (w 0xb9449285c480ff 0x1de403f80af083a 0x5cc0ba808900ca 0x27ec067801f0f22))) (q (q (w 0xa400080510f06 0x13dc0cf8005003a 0x1404264850308b2 0x17644568758803f) (w 0xa442e182ab0c02 0x63c0c581910e86 0x200a028c4f7033e 0x202c2b0879d0206)) (q (w 0x27ec257825b15ca 0x1fcc2e085c313a2 0x6540cb834d0f0a 0x146428b851b069e) (w 0x10fc028801f0a3a 0xa400085010a06 0x13dc0cf8005003a 0x24542dd401f88b2)))) (q (q (q (w 0x75c01a40518f16 0x34c3c880db024e 0x16ec3c180510f1e 0x412385b90af6) (w 0x13dc0cf80050052 0xfb41fb86e308b2 0x7400f83f50f16 0x19cc33280c880a3)) (q (w 0x11b411d8027038a 0xcdc1f8891b03f6 0x20143aa81810f72 0x410188210d06) (w 0x1ccc0108728804f 0x6040bd873d0e42 0x25c07786e480cb 0x75c570885f00ca))) (q (q (w 0x16ec2288b2f00f2 0xfdc1f783ed0482 0xfbc1f98001004e 0x9e1fa857b07ee) (w 0x21a032c48f09fd 0x1d54402873910de 0x48424780c080ff 0x9c01440878282)) (q (w 0x7c22c8005003a 0x9e27b819f00a2 0x30a043c0cf010d 0x4b404880bb00ca) (w 0x21c0bb81730112 0xfd441088050eaa 0x19606783ef07e6 0x89c12382450d8d))))))))) (q (q (q (q (q (q (q (w 0x401380650b72 0x1164002801d0052 0x14400f83f707da 0x2852013c4f7033e) (w 0x7401480270946 0x116427b819f000a 0x1a0c0bd807e804f 0x1400e8029004e)) (q (w 0x7c1f983f508b2 0x12a013c4f7033e 0x47c01a813b03ae 0x8403b40358af6) (w 0x26bc3fe874d0fe6 0xd41f686ef048e 0x91c2dc85bb07de 0x381c1f683f70dde))) (q (q (w 0x8040eb80488043 0x5ec68b403582ea 0x91c010879b006a 0x1440138e070dde) (w 0xa4000801f07ee 0x67c22c8005003a 0x73429a400589ee 0x224089401d8382)) (q (w 0x14c02a8566803f 0x9e12d82968043 0xa6073845f01f5 0x1e464681c31b61) (w 0x2fa40bb807d00de 0x31142ac4035800a 0x349c01a40498756 0x31d423f80b1006b)))) (q (q (q (w 0x13e2025c0051482 0x7c0544051800a 0xdc42c813d025e 0x1c4c16187090606) (w 0x7e002870f0e02 0x7c3828d2703b9 0x1438787010e26 0xb2c0a48058803f)) (q (w 0x12c00f8ce90c3a 0x11fc63a870f090a 0x7e0028035000a 0x72c01486a30435) (w 0x136409e84fb0182 0x2164097812b006e 0x11fc16187090606 0x121424087010e26))) (q (q (w 0x144256804b0e1e 0x1c1c0028c75003e 0x4f459f80c2803f 0x5cc0bb80890226) (w 0x1c4c383801f1a4e 0x1c3c24284810e02 0x6f200fc0050096 0x7c0028c7508fe)) (q (w 0xde1f681e4803f 0x7e002801f0069 0x122401f81bd0049 0x7c0028c7508fe) (w 0xaf404c87f0803f 0x1f8c3d789e709fe 0x13fa01ac0050fde 0x266c3f8804b8132))))) (q (q (q (q (w 0x143f787af057a 0x12c03540538586 0x7c03d805280cb 0x1de693806880a7) (w 0x1400f8053007e 0xb0c00f803480a7 0x1ec415e8016806b 0x1343a687f30ffa)) (q (w 0x3840bb817300ea 0x5e01a82c3003e 0x25201ac0031025 0x6e45508ca507ee) (w 0x7c07089fd1026 0x1cda026c0050fde 0x1d60dc80050142 0x1bc03a804d182d))) (q (q (w 0x7c4fe88130d0a 0x143f780e100a6 0x6e46d88cf4809b 0x204c32a810b0046) (w 0x1fbc070804d13fa 0x136029801f000a 0x1cbc0a188f30661 0x7c087806b1412)) (q (w 0x14c012810b002e 0x1416187af057a 0x188c1984053809a 0xaf4037c4ff0c12) (w 0x1fe0ec87b480eb 0x7c15e807500c9 0x194018807e80cb 0xb0c00f804d00a6)))) (q (q (q (w 0x7c0344017802e 0x14693803f009b 0x1343874017802e 0xa02026c017000a) (w 0x2b3c38c850307da 0x2b0a029c017003e 0xfcc30281a70a72 0x19627f850307da)) (q (w 0x7c2ed8acf0e32 0x1d638e87010e26 0x17fc0d98ca70e29 0x66c567871900ca) (w 0x1c4c00f82ab036e 0x1ac387871d0e02 0x1bc00b80051a4e 0x144026805300d6))) (q (q (w 0x5c384871d003e 0x1c3c00f8076809b 0x134161800500a7 0x934472404d802e) (w 0xfb41fb82a70db6 0x1c6406b8d270556 0x2b3c034804b0a06 0x14387871d003e)) (q (w 0x12e00b8709002e 0x1c2402580750e3d 0x840ba4065802e 0xd9c1f081cb0a16) (w 0x1a94034877501ce 0x135408b80bd0d6e 0x140c27f83ef07e6 0x1c04389801f13ce)))))) (q (q (q (q (q (w 0x19438b80050e1e 0x13400b804b0e3e 0x1400b80528043 0x1bb200bc0210586) (w 0x140c0fe83ed03ca 0x369c0028017003e 0x7c03d8005003e 0x4040cd82948043)) (q (w 0x1360d580588097 0xfcc3ba86a30181 0x13fc28186cf09aa 0x5d402a8c0080a7) (w 0xfcc54c8413010a 0x13fc28180eb0d9e 0x1b6a02ac36713fa 0xfb41fb871903ca))) (q (q (w 0x5c00f8503159e 0x23ac00940178042 0x40403c82ab11b6 0x34d200fc01702ee) (w 0xbec6b682a30cc6 0x89c19a83330556 0x1f0c3d781b90172 0x5c002803f004a)) (q (w 0x2ee407880b68043 0x1e415588d31ada 0x5c00281770202 0x35c34c40598372) (w 0x5c000803100b2 0x32c0d78c6e80b3 0x1ef40318d5d039e 0x3b424388090eb2)))) (q (q (q (w 0x164455899100f2 0x5c00080050042 0x3b400d8be680cb 0x16400b800100d2) (w 0x40108065000a 0x254400b401b802e 0x6c032c47f0043 0x164034803e80df)) (q (w 0x2b3203ac06f000a 0x2f9c28185470482 0x5c000807501da 0x1402c803f0036) (w 0xcb4020401b80de 0x5c1328d0e8083 0x5c1648d6e80b3 0x1402c803e80df))) (q (q (w 0x1be0d5806e80b3 0x343c033809310c1 0x5c03781e90166 0x2b2437240679ac2) (w 0xd5c0b440758ef2 0x7a462184c504c6 0x164033811f00ea 0x343a033c11f1ac2)) (q (w 0x1d600b801301e2 0x441a3805d0af1 0x5c06a80750023 0x1e1402a40759ac2) (w 0x264401580779156 0x1a203dc1c902ee 0x21e6b1807f890e 0x22e030807b02da))))) (q (q (q (q (w 0x16403382d900ea 0x47c00284f91ac2 0x19e00b80010036 0x1e643ce874500a9) (w 0x2363cf80758f4e 0x1427c8d6100b2 0x23e00b8001023e 0x4dc67f817b0cb9)) (q (w 0x91c00b81e9013e 0x4402f80168123 0x17e6b0801701aa 0x1e1a013c0ed004d) (w 0x7240cd802700ee 0x403d80791c22 0x1de00d8005002e 0x17c0478d6100b2))) (q (q (w 0x1427c80670122 0x5c000801b023e 0x1ee046802480bf 0x343c2628bc70219) (w 0x5c04f8c430166 0x5c000807b1ac2 0x1ee00284f9023e 0x5a42438acf0011)) (q (w 0x7a462184c5005e 0x47c00b8001011a 0x17c03d803f09f2 0x26002801b00ce) (w 0xfd41b386cf0211 0x1b4409802f942e 0x7245678067890e 0x203c402805480db)))) (q (q (q (w 0x2d40e4806d00ce 0x157400d805f0012 0x2600284f9095a 0x17e3c38ac90de5) (w 0x19e37180bf1a0d 0x9c4f086f10019 0x72402f806701da 0x2642006c0610256)) (q (w 0x20043c3802b00c6 0x5a013c1c90f6a 0x2c00840618cb6 0x2457d80608017) (w 0x5c0008d610016 0x6c08f800509f2 0x5c16681548023 0x1204242803880c3))) (q (q (w 0x29ac1b38a1707ea 0x1e8c3cf879d031a 0x290c020814a8073 0x1ee440280ab0f16) (w 0x80c01381c9005e 0x6c01280170002 0x12b42ae8039000a 0x240088061004a)) (q (w 0x400d800509f2 0x2bbc0244039802e 0x7a44748be3172e 0x2400580110072) (w 0x400284f91ac2 0x2600d811f002e 0x2aaa008c0750049 0x1cd40bd86f307ee))))))) (q (q (q (q (q (q (w 0x5c3da879f015a 0x201cc005004a 0x162020c01700de 0x12600b80010772) (w 0x1cb40f381470029 0x54166804c802b 0x3d403484f9090e 0x468780d701e2)) (q (w 0x12400ac005002e 0x1e7a024c01b0082 0x9e002803f004e 0xfc00880770019) (w 0x6c0248027000a 0x3600b847f142a 0x140c1f682410065 0x2400b8001001a))) (q (q (w 0x460318176801b 0x22c638819b1c21 0x204c011881b06ce 0x1401f80170002) (w 0x5c23f8487142a 0x152011c005007e 0x3b43c280ed0e86 0x8c03480d10067)) (q (w 0xfc004801b002e 0x36002800d0092 0x12a406b829f003d 0x5c02c8d0f000e) (w 0x1ebc00287c3004a 0x540204007800a 0x5c00084f9000e 0x1a2003c01b000a)))) (q (q (q (w 0x3b400840158066 0x1d5440287a30f16 0x46002803f0f72 0x149406385190181) (w 0xe9457585070112 0xfd401786cf1722 0x72450b836714d6 0x12042428011003f)) (q (w 0x9c02884ad002a 0x1c01f801b001a 0x1f45114011800a 0x5600b80d11026) (w 0x68c04280c70d75 0x141c63889910d16 0x2e4440b88050f16 0x121400a8367003e))) (q (q (w 0x4423f84870902 0x340e48051095a 0x14003803f0012 0xcc5f940098036) (w 0x34004801180d2 0x14003803f0036 0x260228016800f 0x1c92006c181002d)) (q (w 0x22ac5f3401582fa 0x7e0e980168037 0x5f400b4023800e 0x9c67d8022804f) (w 0x7a017c00700a2 0x140384033804e 0x5c000802f0196 0x5cc039809c805f))))) (q (q (q (q (w 0x1400382c3007e 0x5c003817d008e 0x1040be80228083 0x22a011c017000e) (w 0xb0c01f800d02ae 0x1060028007005e 0x22c5b980090029 0x4423f81810d06)) (q (w 0x28c028806b0082 0xfc00b80010046 0xbc00280070586 0x212c0788042800f) (w 0x5c68789df0772 0x904027827c8023 0x91c0ce4015800a 0x5c46524023826a))) (q (q (w 0x140d7823f09e2 0xbe00b8001000e 0xf60288017007a 0x2642020c8ab0cad) (w 0x9402080ed010e 0x20845db86fa8083 0x10e03588750f4e 0x166c02184e70c69)) (q (w 0x3cc00e8d0b06b2 0x10cc13081710d06 0xb244ef801119ee 0x9402880070062) (w 0x5c00081af000a 0xf40028041005e 0x27940ea401d805e 0x540a7836108fe)))) (q (q (q (w 0xb542a78d5912a2 0xbc00e815f0376 0x5c0008007035e 0x87a00ac005004a) (w 0x411f8d7300ba 0x1bea00ec051002e 0xbe5a4848713c2 0xebc00e805709ce)) (q (w 0x277c0d580d701e2 0x14400b80011a1e 0xba018c005004a 0xebc00e8083177e) (w 0x6ac06b80f10026 0x53468789df0022 0x5c00080070062 0x46002802500a2))) (q (q (w 0x8a009c0ed0031 0x5c00080070b22 0x1d6401a401980a2 0x12b4003801d80fe) (w 0x14400280250047 0x940038013005f 0x1440088015000a 0x1bcc36f80028023)) (q (w 0x144256800713c2 0xc600a8005004a 0x5c000823f04b1 0xd2c007800a806b) (w 0x5c68780008017 0x3c06b8030801f 0x1440058011006a 0x3e0b780688017)))))) (q (q (q (q (q (w 0x5400884ad002e 0x14012800b0026 0x343a005c00700a2 0x5401c401181ae) (w 0x54008802e8027 0x2412017c0170002 0xec0298d6b07de 0xd9c052850309fe)) (q (w 0x1e143bc88ab0f1e 0x74076802b0ef6 0x14401284ad000e 0x760178015000a) (w 0x72400980110005 0x1401284ad0002 0x540288007002e 0x27943c280528007))) (q (q (w 0x564035806908c2 0x5c0b7803b081e 0x1a2401284ad000e 0x14400580050006) (w 0x592001c01d002a 0x3c40b3400b800e 0x42c2548c0d0016 0x14400b8001000e)) (q (w 0x20841fa83108017 0x12c7088333055a 0x1d643de819b0272 0x22ac24386fb035a) (w 0xd8c4f080790112 0x4003817700d2 0x1401f82d9002e 0x16a008c0030016)))) (q (q (q (w 0x54c1f683f701b2 0x1e3c00d8503159e 0x3b43bd87431156 0x147c00b80010022) (w 0xc0058005007e 0x5c00480008023 0x4e002800b007e 0x2c01f806500d1)) (q (w 0x560088003000a 0x45428180290101 0x1e1437180bf07ee 0x2f9a00ec0ed0e86) (w 0x8423f8b97005a 0x54076877f003a 0x2c01f80170002 0x460088003000a))) (q (q (w 0x140058401007d 0x7400c806a802b 0x12b4003801b00a6 0x22ac3c2803f00a2) (w 0xd9c00a877f000a 0x1401f878f0f0e 0x238c09f40158016 0x54344823f09e2)) (q (w 0x4003878700ce 0x2c01f8051002e 0x5600880050006 0x3b4008802300a1) (w 0xc005803f002a 0xdc5f34015800a 0x1e1c0b780670a06 0x1442568007002e))))) (q (q (q (w 0x2c0028011007e 0x3a00cc0150006 0x1c00b801901da 0x4401f8051095a) (w 0x54001800b000a 0xc00f80508007 0x2e0068002800f 0x9c00380a30886)) (q (w 0xc1618005007e 0x11fc0098724800f 0x28c0358a9116e6 0x6040c280570d06) (w 0x4013800705a6 0xc1618051002e 0xcc028400d800a 0x19c02f400f8006))) (q (w 0x5f4548847f0012 0x3c051800b000e 0xfc00b8001001a 0x280030586) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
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
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h15 h31 h39 h48 h55 h59 h61 h64 h79 h80 h84 h95 h112 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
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
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2082629 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4141,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u18 Z1094 18),(R u48 Z2031 48),Z3087⟩,⟨(R u39 Z310 39),(R u18 Z1303 18),(R u48 Z2224 48),Z3582⟩,⟨(R Z560 u79 79),Z1503,(R (R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64) u176 176),Z3920⟩,⟨(R u80 Z820 80),(R u34 Z1811 34),Z2757,Z4039⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4163,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1179 u95 95) u119 119),Z2088,Z3195⟩,⟨(R u80 Z384 80),(R Z1388 u95 95),Z2258,Z3670⟩,⟨(R u15 Z621 15),Z1542,Z2597,Z3941⟩,⟨Z936,(R u39 Z1866 39),Z2859,Z4060⟩⟩,⟨⟨(R u84 Z175 84),(R u84 Z1215 84),(R u34 Z2131 34),Z3319⟩,⟨(R u65 Z447 65),(R Z1420 u20 20),(R u111 Z2306 111),Z3800⟩,⟨Z653,(R u34 (R u1 Z1668 1) 34),(R Z2670 u20 20),Z3981⟩,⟨(R u84 (R u82 Z997 82) 84),(R u34 Z1917 34),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4081⟩⟩,⟨⟨(R u65 Z231 65),Z1256,Z2185,Z3495⟩,⟨(R u15 Z519 15),Z1464,Z2361,Z3900⟩,⟨Z707,Z1746,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4019⟩,⟨Z1043,(R u39 Z1965 39),Z2971,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4149,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1135,(R (R Z2059 u103 103) u112 112),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨(R u39 (R u15 Z318 15) 39),Z1343,(R u48 Z2230 48),Z3613⟩,⟨(R (R Z588 u16 16) u140 140),Z1509,Z2511,Z3925⟩,⟨(R (R u80 (R Z828 u79 79) 80) u112 112),(R u98 Z1826 98),Z2768,Z4045⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4167,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1184,Z2102,(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z406,(R (R Z1393 u95 95) u123 123),(R Z2271 u112 112),Z3706⟩,⟨Z628,(R (R Z1552 u86 86) u90 90),(R (R (R Z2619 u55 55) u59 59) u179 179),Z3946⟩,⟨(R Z941 u20 20),Z1877,(R (R (R Z2880 u55 55) u64 64) u184 184),Z4064⟩⟩,⟨⟨(R u84 Z187 84),(R u84 Z1225 84),(R u98 Z2148 98),Z3325⟩,⟨Z455,(R u84 Z1428 84),Z2329,Z3816⟩,⟨(R Z665 u79 79),(R u98 (R u65 Z1694 65) 98),Z2679,Z3990⟩,⟨(R u84 (R u82 Z1007 82) 84),(R u98 Z1932 98),Z2946,Z4089⟩⟩,⟨⟨(R u65 Z238 65),Z1274,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3505⟩,⟨(R u15 Z529 15),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2374,Z3904⟩,⟨Z716,(R u39 Z1764 39),Z2732,Z4024⟩,⟨Z1064,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z2990,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4155,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),Z2065,Z3113⟩,⟨Z332,(R (R (R Z1363 u31 31) u59 59) u155 155),(R u48 Z2236 48),Z3637⟩,⟨(R u80 Z604 80),Z1514,(R (R Z2537 u81 81) u114 114),Z3930⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1836 98),Z2781,Z4049⟩⟩,⟨⟨(R u65 Z126 65),Z1191,Z2112,Z3222⟩,⟨(R u1 Z421 1),Z1398,Z2283,Z3756⟩,⟨(R u15 Z633 15),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),(R (R Z2642 u119 119) u123 123),Z3951⟩,⟨(R u84 Z951 84),(R Z1900 u103 103),Z2897,Z4069⟩⟩,⟨⟨(R u1 Z207 1),Z1235,(R u98 Z2157 98),Z3359⟩,⟨(R (R Z509 u66 66) u90 90),(R u84 Z1438 84),(R u48 Z2333 48),Z3848⟩,⟨(R Z670 u79 79),(R u34 (R Z1729 u2 2) 34),(R u84 Z2683 84),Z4005⟩,⟨(R u84 (R u82 Z1011 82) 84),(R u98 Z1942 98),(R (R Z2959 u123 123) u125 125),Z4094⟩⟩,⟨⟨Z288,(R (R Z1283 u81 81) u90 90),(R u111 Z2201 111),Z3525⟩,⟨Z541,Z1490,(R Z2378 u112 112),Z3910⟩,⟨(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143),Z1781,(R (R Z2747 u119 119) u125 125),Z4030⟩,⟨(R (R Z1072 u81 81) u86 86),(R u39 Z2014 39),Z2997,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4159,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1158,Z2077,(R (R Z3122 u123 123) u128 128)⟩,⟨Z353,Z1369,Z2247,Z3644⟩,⟨Z615,Z1526,(R u34 (R u18 Z2557 18) 34),Z3936⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z1850,(R (R Z2801 u86 86) u114 114),Z4054⟩⟩,⟨⟨(R u65 Z130 65),Z1202,(R u34 Z2119 34),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u65 Z437 65),Z1406,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3774⟩,⟨Z643,(R (R Z1654 u95 95) u128 128),Z2647,Z3957⟩,⟨Z961,(R u34 Z1906 34),(R (R Z2909 u119 119) u128 128),Z4075⟩⟩,⟨⟨(R u65 Z221 65),Z1247,Z2170,Z3488⟩,⟨(R u15 Z513 15),Z1447,(R u48 Z2343 48),Z3868⟩,⟨(R (R Z695 u16 16) u142 142),(R u98 Z1735 98),(R u84 Z2693 84),Z4013⟩,⟨Z1025,(R u98 Z1950 98),Z2965,Z4098⟩⟩,⟨⟨Z300,(R u18 Z1293 18),(R u111 Z2209 111),Z3553⟩,⟨Z548,(R (R Z1499 u95 95) u125 125),(R (R u111 (R (R Z2430 u79 79) u103 103) 111) u112 112),Z3915⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z1799,(R (R Z2752 u119 119) u125 125),Z4034⟩,⟨(R u18 Z1083 18),(R u39 Z2021 39),(R (R Z3017 u90 90) u114 114),Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4143,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1129,Z2053,Z3091⟩,⟨(R u15 Z314 15),(R u18 Z1305 18),Z2226,Z3585⟩,⟨(R Z564 u79 79),Z1504,(R (R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64) u176 176),Z3922⟩,⟨(R (R u80 (R Z825 u79 79) 80) u112 112),(R u34 Z1813 34),Z2761,Z4040⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4164,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1180 u95 95) u119 119),Z2089,Z3196⟩,⟨(R u80 Z388 80),(R (R Z1389 u95 95) u123 123),Z2259,Z3697⟩,⟨(R u15 Z622 15),(R (R Z1547 u86 86) u90 90),Z2598,Z3943⟩,⟨Z937,(R u39 Z1867 39),Z2872,Z4061⟩⟩,⟨⟨(R u84 Z177 84),Z1216,(R u34 Z2132 34),Z3321⟩,⟨(R u65 Z449 65),(R u84 Z1425 84),(R u111 Z2313 111),Z3810⟩,⟨Z654,(R u34 (R u1 Z1669 1) 34),(R Z2671 u20 20),Z3983⟩,⟨(R u84 (R u82 Z998 82) 84),(R u34 Z1918 34),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4082⟩⟩,⟨⟨(R u65 Z232 65),Z1259,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3496⟩,⟨Z522,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2362,Z3901⟩,⟨(R u80 Z708 80),(R u39 Z1751 39),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4020⟩,⟨Z1044,(R u39 Z1971 39),Z2972,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4151,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1141,(R (R Z2061 u103 103) u112 112),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨(R u39 Z319 39),Z1344,Z2231,Z3632⟩,⟨(R (R Z590 u16 16) u140 140),Z1510,Z2512,Z3926⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1827 98),Z2776,Z4046⟩⟩,⟨⟨(R u65 Z117 65),Z1185,Z2103,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨(R u1 Z411 1),Z1394,(R Z2275 u112 112),Z3726⟩,⟨(R u15 Z630 15),Z1606,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3947⟩,⟨(R u84 Z948 84),Z1886,(R (R (R Z2881 u55 55) u64 64) u184 184),Z4065⟩⟩,⟨⟨Z194,(R u84 Z1226 84),(R u98 Z2151 98),Z3327⟩,⟨Z486,(R u84 Z1429 84),(R u48 Z2330 48),Z3817⟩,⟨(R Z666 u79 79),(R u98 (R u65 Z1695 65) 98),(R u84 Z2680 84),Z3995⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u98 Z1936 98),Z2947,Z4091⟩⟩,⟨⟨(R u65 Z239 65),Z1277,(R u111 Z2197 111),Z3517⟩,⟨(R u15 Z530 15),Z1478,Z2375,Z3905⟩,⟨Z722,(R u39 Z1765 39),Z2733,Z4026⟩,⟨Z1065,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z2991,Z4120⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4156,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),Z2067,(R (R Z3118 u123 123) u128 128)⟩,⟨(R (R Z348 u79 79) u103 103),(R (R (R Z1364 u31 31) u59 59) u155 155),(R u48 Z2240 48),Z3639⟩,⟨Z607,Z1515,(R (R Z2538 u81 81) u114 114),Z3932⟩,⟨(R u18 Z894 18),(R u98 Z1837 98),Z2782,Z4050⟩⟩,⟨⟨(R u65 Z127 65),Z1192,Z2114,Z3223⟩,⟨(R u1 Z423 1),Z1400,Z2285,Z3765⟩,⟨(R u15 Z634 15),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),(R Z2643 u119 119),Z3953⟩,⟨(R u84 Z952 84),(R Z1901 u103 103),Z2898,Z4071⟩⟩,⟨⟨(R u1 Z211 1),Z1236,(R u98 Z2160 98),Z3424⟩,⟨(R (R Z510 u66 66) u90 90),Z1439,Z2339,Z3849⟩,⟨Z671,(R u98 Z1730 98),Z2690,Z4007⟩,⟨(R u84 (R u82 Z1012 82) 84),(R u98 Z1943 98),(R (R Z2960 u123 123) u125 125),Z4095⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),(R (R Z1285 u81 81) u90 90),(R u111 Z2203 111),Z3545⟩,⟨Z542,(R (R Z1495 u95 95) u125 125),(R Z2379 u112 112),Z3912⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),Z1792,(R (R Z2748 u119 119) u125 125),Z4031⟩,⟨(R (R Z1074 u81 81) u86 86),(R u48 (R u39 Z2016 39) 48),Z3003,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4160,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1167,Z2080,(R Z3123 u128 128)⟩,⟨(R (R Z375 u16 16) u136 136),Z1370,Z2252,Z3651⟩,⟨Z618,Z1529,(R u34 (R u18 Z2560 18) 34),Z3937⟩,⟨Z917,Z1852,(R (R Z2802 u86 86) u114 114),Z4055⟩⟩,⟨⟨Z139,(R Z1205 u20 20),(R u34 Z2122 34),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u65 Z440 65),Z1407,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3793⟩,⟨Z650,Z1659,Z2652,Z3958⟩,⟨Z962,(R u34 Z1910 34),(R (R Z2910 u119 119) u128 128),Z4076⟩⟩,⟨⟨(R u65 Z225 65),Z1248,Z2172,Z3489⟩,⟨Z515,Z1452,(R u48 Z2344 48),Z3895⟩,⟨(R u80 Z698 80),(R u98 Z1736 98),(R Z2694 u114 114),Z4015⟩,⟨Z1032,Z1955,Z2966,Z4099⟩⟩,⟨⟨(R u15 Z305 15),(R u18 Z1297 18),(R u111 Z2214 111),Z3559⟩,⟨Z554,Z1500,(R u48 Z2446 48),Z3916⟩,⟨(R u80 Z814 80),(R u34 Z1801 34),Z2753,Z4035⟩,⟨(R u18 Z1087 18),(R u48 Z2025 48),Z3071,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4145,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1130,Z2056,(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨(R u39 (R u15 Z315 15) 39),(R u18 Z1306 18),(R u48 Z2228 48),Z3587⟩,⟨Z565,Z1507,Z2488,Z3923⟩,⟨(R (R u80 (R Z826 u79 79) 80) u112 112),(R u34 Z1814 34),Z2762,Z4042⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4165,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1181 u95 95) u119 119),Z2093,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R u80 Z394 80),(R (R Z1390 u95 95) u123 123),Z2265,Z3703⟩,⟨Z624,(R (R Z1548 u86 86) u90 90),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3944⟩,⟨(R Z938 u20 20),(R u39 Z1868 39),Z2875,Z4062⟩⟩,⟨⟨(R u84 Z184 84),Z1217,(R u34 Z2134 34),Z3323⟩,⟨(R u65 Z450 65),Z1426,(R u111 Z2317 111),Z3811⟩,⟨Z663,(R u98 (R u65 Z1689 65) 98),(R Z2673 u20 20),Z3985⟩,⟨(R u84 (R u82 Z999 82) 84),(R u34 Z1922 34),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4083⟩⟩,⟨⟨(R u65 Z233 65),Z1260,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3498⟩,⟨(R u15 Z524 15),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2363,Z3902⟩,⟨(R u80 Z709 80),(R u39 Z1752 39),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4021⟩,⟨Z1046,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z2978,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4153,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1150 u31 31) u151 151),(R (R Z2062 u103 103) u112 112),Z3111⟩,⟨(R u39 (R u15 Z320 15) 39),Z1349,Z2233,Z3633⟩,⟨(R u80 Z598 80),Z1512,Z2513,Z3927⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1828 98),Z2778,Z4047⟩⟩,⟨⟨(R u65 Z118 65),Z1186,Z2106,Z3220⟩,⟨(R u1 Z417 1),Z1395,Z2276,Z3745⟩,⟨(R u15 Z631 15),Z1617,Z2623,Z3948⟩,⟨(R u84 Z949 84),Z1888,(R (R (R Z2883 u55 55) u64 64) u184 184),Z4066⟩⟩,⟨⟨(R u1 Z205 1),(R u84 Z1227 84),(R u98 Z2152 98),Z3328⟩,⟨Z492,Z1430,(R u48 Z2331 48),Z3823⟩,⟨(R Z667 u79 79),(R u34 Z1721 34),Z2681,Z3997⟩,⟨(R u84 (R u82 Z1009 82) 84),(R u98 Z1937 98),Z2948,Z4092⟩⟩,⟨⟨Z244,Z1280,Z2198,Z3521⟩,⟨(R u15 Z531 15),Z1479,(R Z2376 u112 112),Z3907⟩,⟨(R u15 Z735 15),Z1770,Z2736,Z4028⟩,⟨Z1069,Z2011,Z2992,Z4121⟩⟩⟩,⟨⟨⟨⟨Z88,Z4157,Z88,Z88⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),Z2070,(R (R Z3119 u123 123) u128 128)⟩,⟨(R (R Z350 u79 79) u103 103),(R (R (R Z1366 u31 31) u59 59) u155 155),(R u48 Z2241 48),Z3641⟩,⟨(R u80 Z609 80),Z1516,(R (R Z2539 u81 81) u114 114),Z3934⟩,⟨(R u18 Z896 18),(R u98 Z1839 98),Z2787,Z4051⟩⟩,⟨⟨(R u65 Z128 65),Z1196,Z2115,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u1 Z424 1),Z1401,Z2294,Z3771⟩,⟨Z637,(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),(R (R Z2645 u119 119) u123 123),Z3955⟩,⟨(R u84 Z953 84),(R Z1904 u103 103),(R (R Z2906 u119 119) u128 128),Z4073⟩⟩,⟨⟨(R u1 Z212 1),Z1239,(R u98 Z2163 98),Z3445⟩,⟨(R (R Z511 u66 66) u90 90),(R u84 Z1440 84),(R u48 Z2341 48),Z3854⟩,⟨Z681,(R u98 Z1731 98),(R u84 Z2691 84),Z4009⟩,⟨(R u84 Z1021 84),(R u98 Z1944 98),(R (R Z2961 u123 123) u125 125),Z4096⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R (R Z1286 u81 81) u90 90),Z2205,Z3546⟩,⟨Z546,(R (R Z1496 u95 95) u125 125),(R Z2381 u112 112),Z3913⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R Z1794 u103 103),(R (R Z2750 u119 119) u125 125),Z4032⟩,⟨(R u18 Z1077 18),(R u48 (R u39 Z2019 39) 48),(R (R Z3015 u90 90) u114 114),Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4161,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1176 u95 95),Z2083,Z3177⟩,⟨(R (R Z377 u16 16) u136 136),Z1375,Z2253,Z3661⟩,⟨(R u15 Z619 15),Z1530,(R u34 (R u18 Z2561 18) 34),Z3938⟩,⟨Z934,(R u39 Z1854 39),(R (R Z2804 u86 86) u114 114),Z4057⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),(R u84 Z1213 84),(R u34 Z2125 34),Z3317⟩,⟨(R u65 Z443 65),Z1413,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3794⟩,⟨Z651,(R u34 (R u1 Z1663 1) 34),Z2653,Z3959⟩,⟨Z963,(R u34 Z1911 34),(R Z2911 u128 128),Z4077⟩⟩,⟨⟨(R u65 Z226 65),Z1251,Z2174,Z3491⟩,⟨(R u15 Z517 15),Z1453,(R u48 Z2345 48),Z3896⟩,⟨(R u80 Z700 80),(R u98 Z1739 98),Z2700,Z4017⟩,⟨Z1037,(R u39 Z1959 39),Z2968,Z4100⟩⟩,⟨⟨(R u15 Z308 15),(R u18 Z1299 18),(R Z2220 u123 123),Z3560⟩,⟨Z558,Z1501,(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),Z3917⟩,⟨(R u80 Z815 80),(R u34 Z1802 34),Z2755,Z4036⟩,⟨(R u18 Z1088 18),(R u48 Z2028 48),Z3085,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4147,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1132,(R (R Z2058 u103 103) u112 112),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨(R u15 Z317 15),Z1341,(R u48 Z2229 48),Z3602⟩,⟨Z575,Z1508,Z2499,Z3924⟩,⟨(R (R u80 (R Z827 u79 79) 80) u112 112),(R Z1824 u164 164),Z2767,Z4044⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4166,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1182,Z2096,(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨Z402,(R (R Z1392 u95 95) u123 123),Z2269,Z3704⟩,⟨Z626,(R (R Z1551 u86 86) u90 90),(R (R (R Z2616 u55 55) u59 59) u179 179),Z3945⟩,⟨(R Z940 u20 20),Z1872,Z2878,Z4063⟩⟩,⟨⟨(R u84 Z186 84),Z1218,(R u98 Z2145 98),Z3324⟩,⟨(R u65 Z452 65),Z1427,(R Z2327 u125 125),Z3813⟩,⟨Z664,(R u98 (R u65 Z1692 65) 98),Z2678,Z3987⟩,⟨(R u84 (R u82 Z1000 82) 84),(R u34 Z1923 34),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4084⟩⟩,⟨⟨(R u65 Z237 65),Z1273,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3503⟩,⟨(R u15 Z525 15),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2365,Z3903⟩,⟨(R u80 Z713 80),(R u39 Z1763 39),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4023⟩,⟨Z1063,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z2989,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4154,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),Z2064,Z3112⟩,⟨Z329,Z1355,(R u48 Z2235 48),Z3635⟩,⟨(R u80 Z603 80),Z1513,Z2525,Z3929⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1829 98),Z2779,Z4048⟩⟩,⟨⟨(R u65 Z125 65),Z1190,Z2109,Z3221⟩,⟨(R u1 Z420 1),Z1397,Z2281,Z3747⟩,⟨(R u15 Z632 15),(R (R (R Z1628 u31 31) u64 64) u160 160),(R (R Z2641 u119 119) u123 123),Z3950⟩,⟨(R u84 Z950 84),Z1898,(R (R (R Z2884 u55 55) u64 64) u184 184),Z4068⟩⟩,⟨⟨(R u1 Z206 1),Z1228,(R u98 Z2154 98),Z3352⟩,⟨Z498,(R u84 Z1437 84),(R u48 Z2332 48),Z3847⟩,⟨(R Z668 u79 79),(R u34 Z1724 34),(R u84 Z2682 84),Z4001⟩,⟨(R u84 (R u82 Z1010 82) 84),(R u98 Z1938 98),Z2958,Z4093⟩⟩,⟨⟨Z275,(R (R Z1282 u81 81) u90 90),Z2200,Z3524⟩,⟨Z536,Z1481,(R Z2377 u112 112),Z3908⟩,⟨(R (R (R (R u15 Z745 15) u16 16) u31 31) u143 143),Z1780,Z2745,Z4029⟩,⟨(R (R Z1070 u81 81) u86 86),(R u48 (R u39 Z2013 39) 48),Z2994,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4158,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1156,Z2076,(R (R Z3120 u123 123) u128 128)⟩,⟨(R (R Z351 u79 79) u103 103),(R (R (R Z1367 u31 31) u59 59) u155 155),(R u48 Z2242 48),Z3642⟩,⟨(R u80 Z610 80),Z1525,(R u34 (R u18 Z2551 18) 34),Z3935⟩,⟨(R u18 Z898 18),(R u98 Z1840 98),Z2793,Z4052⟩⟩,⟨⟨(R u65 Z129 65),Z1197,Z2117,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u1 Z426 1),Z1404,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3773⟩,⟨Z638,(R u80 Z1649 80),(R (R Z2646 u119 119) u123 123),Z3956⟩,⟨Z960,Z1905,(R (R Z2907 u119 119) u128 128),Z4074⟩⟩,⟨⟨(R u1 Z213 1),Z1242,Z2166,Z3449⟩,⟨Z512,(R Z1443 u90 90),(R u48 Z2342 48),Z3866⟩,⟨(R (R Z694 u16 16) u142 142),(R u98 Z1732 98),(R u84 Z2692 84),Z4011⟩,⟨Z1023,(R u98 Z1948 98),(R (R Z2964 u123 123) u125 125),Z4097⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u18 Z1290 18),(R u111 Z2207 111),Z3547⟩,⟨Z547,(R (R Z1497 u95 95) u125 125),(R u127 (R u111 Z2420 111) 127),Z3914⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R Z1795 u103 103),(R Z2751 u125 125),Z4033⟩,⟨(R u18 Z1081 18),(R u48 (R u39 Z2020 39) 48),(R (R Z3016 u90 90) u114 114),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4162,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1177 u95 95) u119 119),Z2086,Z3194⟩,⟨(R (R Z378 u16 16) u136 136),Z1381,Z2257,Z3665⟩,⟨(R u15 Z620 15),Z1536,Z2594,Z3939⟩,⟨Z935,(R u39 Z1855 39),(R (R Z2805 u86 86) u114 114),Z4059⟩⟩,⟨⟨Z172,(R u84 Z1214 84),(R u34 Z2128 34),Z3318⟩,⟨(R u65 Z446 65),(R Z1418 u20 20),(R u111 Z2303 111),Z3799⟩,⟨Z652,(R u34 (R u1 Z1666 1) 34),Z2655,Z3960⟩,⟨(R Z969 u81 81),(R u34 Z1916 34),Z2912,Z4078⟩⟩,⟨⟨(R u65 Z227 65),Z1254,Z2179,Z3493⟩,⟨(R u15 Z518 15),Z1455,Z2354,Z3898⟩,⟨(R u80 Z701 80),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2707,Z4018⟩,⟨Z1038,(R u39 Z1962 39),Z2969,Z4101⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u18 Z1302 18),Z2223,Z3561⟩,⟨(R Z559 u79 79),Z1502,(R (R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64) u176 176),Z3918⟩,⟨(R u80 Z817 80),(R u34 Z1810 34),Z2756,Z4037⟩,⟨(R u18 Z1089 18),(R u48 Z2029 48),Z3086,Z4132⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
