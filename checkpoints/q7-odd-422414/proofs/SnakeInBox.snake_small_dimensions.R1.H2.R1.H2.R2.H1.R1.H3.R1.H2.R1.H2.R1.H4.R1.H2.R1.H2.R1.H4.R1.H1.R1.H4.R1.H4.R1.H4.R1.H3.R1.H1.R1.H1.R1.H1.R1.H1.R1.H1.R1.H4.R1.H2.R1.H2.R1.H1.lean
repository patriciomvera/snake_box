import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2576393 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 139100905971869) (lf 136905641320629) (lf 141841429446674)) (node (lf 12953297041) (lf 14832738507) (lf 3318163) (lf 12953297041)) (node (lf 15906218155) (lf 8120901657) (lf 14362722390) (lf 15906218155)) (node (lf 100617260679318) (lf 66527500754985) (lf 16644964472) (lf 100617260679318))) (node (node (lf 11476770955) (lf 11953940565911115726914) (lf 136905574121656) (lf 11476770955)) (node (lf 1482925) (lf 63228026216531) (lf 14630912090) (lf 1482925)) (node (lf 132504104607919) (lf 1810525) (lf 15369420854) (lf 132504104607919)) (node (lf 106115288719529) (lf 15906726091) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 14161207443) (lf 1035945575462789314) (lf 139104060407996) (lf 14161207443)) (node (lf 3825606697) (lf 1744981) (lf 136349643374616) (lf 3825606697)) (node (lf 133603213615283) (lf 121510733389981) (lf 119859653066816) (lf 133603213615283)) (node (lf 1531963) (lf 132507057627309) (lf 1531963) (lf 1531963))) (node (node (lf 48382269923348) (lf 1663051) (lf 3178801) (lf 48382269923348)) (node (lf 96218878664843) (lf 5839142982) (lf 12885426211) (lf 96218878664843)) (node (lf 12685090997) (lf 860261) (lf 16107880534) (lf 12685090997)) (node (lf 68723570860077) (lf 134706483716307) (lf 68723570860077) (lf 68723570860077)))) (node (node (node (lf 1597575) (lf 4362567728) (lf 9150688575524852891828) (lf 1597575)) (node (lf 352291) (lf 5436432455) (lf 3309933) (lf 352291)) (node (lf 97318524510375) (lf 119311441666201) (lf 15436464230) (lf 97318524510375)) (node (lf 35737953558569) (lf 136904835915977) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 86321394720907) (lf 1679561) (lf 2072701) (lf 86321394720907)) (node (lf 56628540153895) (lf 102157552558725185994768402) (lf 16912613500) (lf 56628540153895)) (node (lf 132504104607889) (lf 6241869853) (lf 136351656640566) (lf 132504104607889)) (node (lf 136901614297257) (lf 129207851638955) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 954862087250813074) (lf 5973286983) (lf 3285391) (lf 954862087250813074)) (node (lf 11879653543) (lf 7852466261) (lf 105563585773596) (lf 11879653543)) (node (lf 133603213598867) (lf 1135028616763703500) (lf 128655746220096) (lf 133603213598867)) (node (lf 32989308665898) (lf 1974447) (lf 32989308665898) (lf 32989308665898))) (node (node (lf 14564139161) (lf 12175328519691929477186) (lf 3178821) (lf 14564139161)) (node (lf 129205167055019) (lf 118761685827734) (lf 14631067738) (lf 129205167055019)) (node (lf 31339772796967) (lf 1908965) (lf 16107913306) (lf 31339772796967)) (node (lf 68723839311917) (lf 134156727763122) (lf 68723839311917) (lf 68723839311917)))) (node (node (node (lf 1335443) (lf 106115490054320) (lf 66528306077785) (lf 1335443)) (node (lf 1400995) (lf 1712209) (lf 3309941) (lf 1400995)) (node (lf 96768768688294) (lf 1794139) (lf 16644423800) (lf 96768768688294)) (node (lf 66524279136281) (lf 136904835670185) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 936845489248239752) (lf 1026937276964864194) (lf 68727262117948) (lf 936845489248239752)) (node (lf 100617059360903) (lf 133605092925651) (lf 100065759117336) (lf 100617059360903)) (node (lf 63225878454323) (lf 6241820701) (lf 12483076154) (lf 63225878454323)) (node (lf 136901614280857) (lf 68726792478765) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 118209782161559) (lf 14564270279) (lf 3244315) (lf 118209782161559)) (node (lf 15637815465) (lf 16443416787) (lf 133051376877596) (lf 15637815465)) (node (lf 1482805) (lf 6174736464) (lf 138551351017536) (lf 1482805)) (node (lf 12617998514) (lf 131957100691630) (lf 12617998514) (lf 12617998514))) (node (node (lf 483347) (lf 1679437) (lf 3293509) (lf 483347)) (node (lf 1417261) (lf 5973401673) (lf 16643981347) (lf 1417261)) (node (lf 3691397158) (lf 57181517660198) (lf 1966309) (lf 3691397158)) (node (lf 106115557187741) (lf 66528306159669) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 13355901063) (lf 1630403) (lf 66528238829624) (lf 13355901063)) (node (lf 1384611) (lf 1728595) (lf 3219847) (lf 1384611)) (node (lf 97318524526737) (lf 120960977617098) (lf 13087719478) (lf 97318524526737)) (node (lf 66524816023577) (lf 59380809351242) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 679955) (lf 6912925767) (lf 139104127525053) (lf 679955)) (node (lf 8486322021408760414342) (lf 133605092909203) (lf 117657945423896) (lf 8486322021408760414342)) (node (lf 92487031319405306755432466) (lf 105181121517887267174711324) (lf 16107651130) (lf 92487031319405306755432466)) (node (lf 136901614182553) (lf 139104396091627) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 963853893275631750) (lf 15638077641) (lf 3309861) (lf 963853893275631750)) (node (lf 1400875) (lf 1761367) (lf 1425571) (lf 1400875)) (node (lf 7852236853) (lf 63229100089443) (lf 1966147) (lf 7852236853)) (node (lf 35738222026805) (lf 63779392733266) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 1286173) (lf 6241787981) (lf 3162451) (lf 1286173)) (node (lf 7315267629) (lf 8120901717) (lf 12483674170) (lf 7315267629)) (node (lf 828762948696850582) (lf 15504007367) (lf 136354877866086) (lf 828762948696850582)) (node (lf 139100906021021) (lf 112434676543674628493180980) (lf 139100906021021) (lf 139100906021021))))) (node (node (node (node (lf 1138823) (lf 139100905906333) (lf 139104664576213) (lf 1138823)) (node (lf 12953264273) (lf 15906480331) (lf 3211625) (lf 12953264273)) (node (lf 12685025453) (lf 136903762043093) (lf 14631157850) (lf 12685025453)) (node (lf 1515577) (lf 13282128667113555558440) (lf 16913399932) (lf 1515577))) (node (node (lf 13624254603) (lf 1646787) (lf 136905573990584) (lf 13624254603)) (node (lf 1876149) (lf 50033618214931) (lf 1966224) (lf 1876149)) (node (lf 132503030833297) (lf 6241869909) (lf 126456051843126) (lf 132503030833297)) (node (lf 106115288719513) (lf 15906726059) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 14161436819) (lf 1035937878814244998) (lf 3162371) (lf 14161436819)) (node (lf 3288670217) (lf 5973385299) (lf 10940022812) (lf 3288670217)) (node (lf 102816619585683) (lf 139103053766813) (lf 12885729344) (lf 102816619585683)) (node (lf 33539064487979) (lf 8855504637150434525356) (lf 33539064487979) (lf 33539064487979))) (node (node (lf 48382269923336) (lf 6107537483) (lf 3211569) (lf 48382269923336)) (node (lf 102815948431499) (lf 119311441748119) (lf 1597603) (lf 102815948431499)) (node (lf 16443187381) (lf 893029) (lf 136353804124246) (lf 16443187381)) (node (lf 35738221977629) (lf 134706483585203) (lf 35738221977629) (lf 35738221977629)))) (node (node (node (lf 1204363) (lf 4362534960) (lf 9298262528114529304756) (lf 1204363)) (node (lf 417827) (lf 663627) (lf 3342701) (lf 417827)) (node (lf 11879702699) (lf 136903762043033) (lf 15704899690) (lf 11879702699)) (node (lf 35737953558553) (lf 136904835915945) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 95117487743115) (lf 1745097) (lf 68727329366109) (lf 95117487743115)) (node (lf 1324114368224616482) (lf 102158438002440724053245970) (lf 85772107743256) (lf 1324114368224616482)) (node (lf 1466419) (lf 68725718605909) (lf 105565599039546) (lf 1466419)) (node (lf 136901614297241) (lf 1062978719843958954) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 100615582834835) (lf 7047028807) (lf 3293443) (lf 100615582834835)) (node (lf 12416524455) (lf 7852499029) (lf 13087506460) (lf 12416524455)) (node (lf 6863008549520194945170) (lf 995415378645057692) (lf 16107700288) (lf 6863008549520194945170)) (node (lf 103916399648939) (lf 1925351) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 237587) (lf 129207314784459) (lf 3195205) (lf 237587)) (node (lf 129205167022219) (lf 118211594469526) (lf 15435874339) (lf 129205167022219)) (node (lf 30790016974886) (lf 1941733) (lf 136354072559706) (lf 30790016974886)) (node (lf 68723839311901) (lf 133605831098546) (lf 68723839311901) (lf 68723839311901)))) (node (node (node (lf 1597587) (lf 581699) (lf 66528305946681) (lf 1597587)) (node (lf 1466531) (lf 663629) (lf 3342709) (lf 1466531)) (node (lf 1450033) (lf 6241869907) (lf 16912859260) (lf 1450033)) (node (lf 35737953542169) (lf 8855486620552901755048) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 1204243) (lf 1630279) (lf 68726725247036) (lf 1204243)) (node (lf 127005875364007) (lf 133605361361107) (lf 102264782405656) (lf 127005875364007)) (node (lf 32439284424723) (lf 8389369933) (lf 15369453626) (lf 32439284424723)) (node (lf 106115288604825) (lf 59930564993069) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 118209782145171) (lf 15638012103) (lf 3178789) (lf 118209782145171)) (node (lf 12416524425) (lf 14832836821) (lf 136349911810076) (lf 12416524425)) (node (lf 4094074931) (lf 753752) (lf 14362894422) (lf 4094074931)) (node (lf 12617998506) (lf 16175145137) (lf 12617998506) (lf 12617998506))) (node (node (lf 745491) (lf 5436448843) (lf 3342661) (lf 745491)) (node (lf 3288703019) (lf 8120901719) (lf 16644333688) (lf 3288703019)) (node (lf 101717107957911) (lf 57181517430822) (lf 16644874360) (lf 101717107957911)) (node (lf 139101174472891) (lf 68727329415253) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 13356032135) (lf 1663171) (lf 66527433523256) (lf 13356032135)) (node (lf 1482915) (lf 50033618231379) (lf 10201727000) (lf 1482915)) (node (lf 106114751783081) (lf 14765744338) (lf 117659958689846) (lf 106114751783081)) (node (lf 106115288719541) (lf 59380809351210) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 5570453523) (lf 12027736550504451858498) (lf 139104597410012) (lf 5570453523)) (node (lf 3288670247) (lf 133605361344659) (lf 128653061865496) (lf 3288670247)) (node (lf 102816619602099) (lf 139103053766869) (lf 133053390143546) (lf 102816619602099)) (node (lf 7084382990303170461848) (lf 139104127639757) (lf 7084382990303170461848) (lf 7084382990303170461848))) (node (node (lf 963870386017198226) (lf 15638143177) (lf 3326245) (lf 963870386017198226)) (node (lf 58827831877675) (lf 48384350765126) (lf 12214255651) (lf 58827831877675)) (node (lf 12416622771) (lf 8634112179769926238370) (lf 1966275) (lf 12416622771)) (node (lf 35738222026797) (lf 63779392733234) (lf 35738222026797) (lf 35738222026797))) (node (node (lf 990895282651824268) (lf 7315529805) (lf 3342675) (lf 990895282651824268)) (node (lf 7315365933) (lf 5973385241) (lf 12886327360) (lf 7315365933)) (node (lf 101167352135846) (lf 15504007335) (lf 138553901154406) (lf 101167352135846)) (node (lf 139101174472885) (lf 112434676557187076642734132) (lf 139101174472885) (lf 139101174472885))))) (node (node (node (node (lf 1204359) (lf 9298010295745849426076) (lf 139104664576181) (lf 1204359)) (node (lf 12886179992) (lf 15906611405) (lf 3309929) (lf 12886179992)) (node (lf 15906250925) (lf 119311441764505) (lf 1425509) (lf 15906250925)) (node (lf 35737953558581) (lf 13282196222757233557544) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 13624500363) (lf 1679555) (lf 1121530463204868280) (lf 13624500363)) (node (lf 1026919682631073954) (lf 63227757748243) (lf 16241524850) (lf 1026919682631073954)) (node (lf 132504104607913) (lf 6241869901) (lf 128655075131446) (lf 132504104607913)) (node (lf 136902151184567) (lf 130307900334251) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 945853788350218387) (lf 1646665) (lf 3187075) (lf 945853788350218387)) (node (lf 7046832169) (lf 6241820755) (lf 11678220316) (lf 7046832169)) (node (lf 133603213631667) (lf 139103053717661) (lf 15369502784) (lf 133603213631667)) (node (lf 4094124083) (lf 1974507) (lf 4094124083) (lf 4094124083))) (node (node (lf 12416393367) (lf 7181279307) (lf 3277107) (lf 12416393367)) (node (lf 129205167038635) (lf 118761685926086) (lf 14362632278) (lf 129205167038635)) (node (lf 16443220149) (lf 958565) (lf 14630559834) (lf 16443220149)) (node (lf 68723839311925) (lf 134156727894226) (lf 68723839311925) (lf 68723839311925)))) (node (node (node (lf 1335435) (lf 12953559217) (lf 9298276040562678857908) (lf 1335435)) (node (lf 811043) (lf 663623) (lf 3285391) (lf 811043)) (node (lf 11879702695) (lf 977398781112287384) (lf 1966254) (lf 11879702695)) (node (lf 66524816023607) (lf 136905372803273) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 112711552966797) (lf 1745101) (lf 68727262249052) (lf 112711552966797)) (node (lf 100617059377319) (lf 102158438020455122562727954) (lf 10939990040) (lf 100617059377319)) (node (lf 32439284441139) (lf 68725718605901) (lf 13087752250) (lf 32439284441139)) (node (lf 106115288703129) (lf 1941613) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 118207768879251) (lf 5973352521) (lf 3326211) (lf 118207768879251)) (node (lf 15637749927) (lf 14564368595) (lf 119857237147676) (lf 15637749927)) (node (lf 8929043885775664726162) (lf 1135028616360984732) (lf 133053792796736) (lf 8929043885775664726162)) (node (lf 103366643826858) (lf 1925295) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 483357) (lf 129207314768011) (lf 3227973) (lf 483357)) (node (lf 8633859947400709554314) (lf 1777753) (lf 1966115) (lf 8633859947400709554314)) (node (lf 3758546994) (lf 2007269) (lf 138553095848026) (lf 3758546994)) (node (lf 106115557187765) (lf 2007157) (lf 106115557187765) (lf 106115557187765)))) (node (node (node (lf 873787397950750854) (lf 614467) (lf 66528238960728) (lf 873787397950750854)) (node (lf 1859747) (lf 663625) (lf 3252619) (lf 1859747)) (node (lf 167129056116776) (lf 50583642456138) (lf 102266795671606) (lf 167129056116776)) (node (lf 66524816023605) (lf 1925227) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 172051) (lf 5839069255) (lf 139104664527069) (lf 172051)) (node (lf 127005875298439) (lf 133605361377491) (lf 105563317338136) (lf 127005875298439)) (node (lf 63225878470707) (lf 6241755165) (lf 126456320278586) (lf 63225878470707)) (node (lf 136902151184553) (lf 13429720636300764741676) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 118209782145159) (lf 13490512009) (lf 3195173) (lf 118209782145159)) (node (lf 15637881001) (lf 16443449557) (lf 138548935098396) (lf 15637881001)) (node (lf 7852204085) (lf 753744) (lf 14631329882) (lf 7852204085)) (node (lf 12550815914) (lf 1085497268139327664) (lf 12550815914) (lf 12550815914))) (node (node (lf 745531) (lf 6241755211) (lf 3211591) (lf 745531)) (node (lf 7315234859) (lf 5973401625) (lf 16912769148) (lf 7315234859)) (node (lf 101717107859607) (lf 56631426072614) (lf 16913309820) (lf 101717107859607)) (node (lf 139100906021045) (lf 68727597867061) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 891803995751907463) (lf 1728707) (lf 136905641238713) (lf 891803995751907463)) (node (lf 1417385) (lf 63227757764691) (lf 1425552) (lf 1417385)) (node (lf 97318524493969) (lf 14765744330) (lf 119858981978166) (lf 97318524493969)) (node (lf 101717107974297) (lf 58830449360938) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 14161191059) (lf 127008023060679) (lf 139104597409980) (lf 14161191059)) (node (lf 3825541159) (lf 8043744303020015894674) (lf 16107372568) (lf 3825541159)) (node (lf 133602945179827) (lf 121510733455517) (lf 136351925076026) (lf 133602945179827)) (node (lf 9150418326558640242840) (lf 139104127639725) (lf 9150418326558640242840) (lf 9150418326558640242840))) (node (node (lf 963870386017198214) (lf 14564270217) (lf 3309863) (lf 963870386017198214)) (node (lf 1342104577746755618) (lf 5906292818) (lf 12215148598) (lf 1342104577746755618)) (node (lf 12685058227) (lf 8929278099347788546210) (lf 16241942642) (lf 12685058227)) (node (lf 68723839311931) (lf 63779392602162) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 10537345169) (lf 7315628109) (lf 3244381) (lf 10537345169)) (node (lf 11879686315) (lf 8120901705) (lf 1425475) (lf 11879686315)) (node (lf 101167352135830) (lf 1908841) (lf 16108044394) (lf 101167352135830)) (node (lf 139101174472877) (lf 139104933028083) (lf 139101174472877) (lf 139101174472877))))) (node (node (node (node (lf 1335431) (lf 4362567736) (lf 139104933028021) (lf 1335431)) (node (lf 319523) (lf 8707854109071898132620) (lf 3342697) (lf 319523)) (node (lf 15906349229) (lf 136903762043081) (lf 1876142) (lf 15906349229)) (node (lf 66524279136309) (lf 136905372803303) (lf 66524279136309) (lf 66524279136309))) (node (node (lf 111062084059275) (lf 1745091) (lf 136904768684216) (lf 111062084059275)) (node (lf 1368103) (lf 63228026183699) (lf 16644178040) (lf 1368103)) (node (lf 132503030800529) (lf 8389369947) (lf 16107618358) (lf 132503030800529)) (node (lf 101717107875993) (lf 15772442795) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 86321931657363) (lf 5436416071) (lf 3227907) (lf 86321931657363)) (node (lf 7046897705) (lf 7852433491) (lf 102265050841116) (lf 7046897705)) (node (lf 133602945163411) (lf 139103053652125) (lf 126456722931776) (lf 133602945163411)) (node (lf 3959840811) (lf 1974503) (lf 3959840811) (lf 3959840811))) (node (node (lf 14563877015) (lf 7181393995) (lf 3350935) (lf 14563877015)) (node (lf 102816082649227) (lf 118761685926038) (lf 14630469667) (lf 102816082649227)) (node (lf 1499191) (lf 1876195) (lf 126458467762266) (lf 1499191)) (node (lf 35738221912093) (lf 134156727894194) (lf 35738221912093) (lf 35738221912093)))) (node (node (node (lf 1597579) (lf 12953526449) (lf 2039929) (lf 1597579)) (node (lf 1368227) (lf 5369315398) (lf 3277173) (lf 1368227)) (node (lf 11745452199) (lf 1117012018828214424) (lf 16241770610) (lf 11745452199)) (node (lf 66524279136297) (lf 136905372803241) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 918828892453707914) (lf 1876173) (lf 68727262249020) (lf 918828892453707914)) (node (lf 127005875314855) (lf 120410953392339) (lf 11678187544) (lf 127005875314855)) (node (lf 63225610018867) (lf 8389369941) (lf 119859250413626) (lf 63225610018867)) (node (lf 136902151184565) (lf 68726792478797) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 118207768879239) (lf 14027399367) (lf 3350935) (lf 118207768879239)) (node (lf 12416589993) (lf 14832804051) (lf 16107405340) (lf 12416589993)) (node (lf 8929061900174174208146) (lf 6241853521) (lf 136352327729216) (lf 8929061900174174208146)) (node (lf 103366643826858) (lf 1892527) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 745501) (lf 1053954476615417994) (lf 3260741) (lf 745501)) (node (lf 8633913990596238000266) (lf 5973401685) (lf 1966243) (lf 8633913990596238000266)) (node (lf 3758546982) (lf 57181517660230) (lf 1966181) (lf 3758546982)) (node (lf 106115557187757) (lf 68727597867123) (lf 106115557187757) (lf 106115557187757)))) (node (node (node (lf 11208417415) (lf 680003) (lf 66528238960696) (lf 11208417415)) (node (lf 10773348927599370633250) (lf 132505178579089) (lf 3187075) (lf 10773348927599370633250)) (node (lf 106114751783085) (lf 121510733439179) (lf 105565330604086) (lf 106114751783085)) (node (lf 66524816023593) (lf 59930565173323) (lf 66524816023593) (lf 66524816023593))) (node (node (lf 417811) (lf 6912811079) (lf 139104664395965) (lf 417811)) (node (lf 8486285992611741450374) (lf 120410953375891) (lf 13087473688) (lf 8486285992611741450374)) (node (lf 63225610002451) (lf 8389369885) (lf 128655343566906) (lf 63225610002451)) (node (lf 136902151184537) (lf 13429788191944442740780) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 819738705199775878) (lf 14564335817) (lf 3260709) (lf 819738705199775878)) (node (lf 15637749897) (lf 16443482325) (lf 1425443) (lf 15637749897)) (node (lf 4094074901) (lf 720976) (lf 1876163) (lf 4094074901)) (node (lf 1548349) (lf 1990771) (lf 1548349) (lf 1548349))) (node (node (lf 1270064576834273298) (lf 7315497035) (lf 3244363) (lf 1270064576834273298)) (node (lf 4094042157) (lf 66526426882073) (lf 12215238710) (lf 4094042157)) (node (lf 100617327796375) (lf 128108608643271) (lf 16108011622) (lf 100617327796375)) (node (lf 139100906021037) (lf 112434528969722038816768052) (lf 139100906021037) (lf 139100906021037)))) (node (node (node (lf 900812294652502150) (lf 1859779) (lf 136905574121688) (lf 900812294652502150)) (node (lf 1482921) (lf 63228026200147) (lf 12214992950) (lf 1482921)) (node (lf 106114751783057) (lf 14698561738) (lf 12214640694) (lf 106114751783057)) (node (lf 136901614297269) (lf 15906726115) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 12013723795) (lf 118210990497927) (lf 139104597278908) (lf 12013723795)) (node (lf 7046766631) (lf 8929188018558074372242) (lf 133051108442136) (lf 7046766631)) (node (lf 102816485367955) (lf 139103053766861) (lf 13087801408) (lf 102816485367955)) (node (lf 9150449853405299277976) (lf 139104396091597) (lf 9150449853405299277976) (lf 9150449853405299277976))) (node (node (lf 1253401) (lf 15638012041) (lf 3309867) (lf 1253401)) (node (lf 102816082665643) (lf 5906292806) (lf 12482723875) (lf 102816082665643)) (node (lf 16443154611) (lf 827491) (lf 16644595832) (lf 16443154611)) (node (lf 68723570860085) (lf 63228495937586) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 12953297049) (lf 14027432139) (lf 3293533) (lf 12953297049)) (node (lf 12684992683) (lf 5973286937) (lf 1597614) (lf 12684992683)) (node (lf 101167352037526) (lf 66527500755017) (lf 16242311282) (lf 101167352037526)) (node (lf 139101174472861) (lf 136905641320661) (lf 139101174472861) (lf 139101174472861))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8c22c2c2b505c9 0xc0425e458784ae 0x8c22c5c5810b13 0x120422c458d8612) (w 0x163e110809708e2 0x161a2c8c0cb02f9 0x5140e7427f84fe 0x15a419484ce8b0f)) (q (w 0x165602782e88b27 0x165e04981490029 0x10ba2ccc1630819 0x7420efc3f503be) (w 0x56c0a543f583ae 0x3fc080843c8b37 0x167e0ee82068b3b 0xfa22d0c30b084d))) (q (q (w 0x6b405245a387fa 0x154c27280148b4b 0x1554274801489cb 0x154e0d985a489d3) (w 0x52182c3050b19 0x60226ec51909ba 0xcfc11845558166 0x146c17985288b1b)) (q (w 0x16960d5817c8a37 0x7cc2ba84f50aa5 0x112423245a783de 0x88209cc4570272) (w 0x24c0e7444988d2 0xdb421e44658122 0x11942a985a986d6 0x15d427a80a488cb)))) (q (q (q (w 0x6b60d681b308ca 0x6ce04b844f08b5 0x742227c3fd0845 0x24c0c0445b83e6) (w 0x8741754465811e 0xff41f344f58432 0x15d61fe841e8aa7 0x16ae26281eb0a25)) (q (w 0x136626c84ff0029 0x119627a84650029 0x16b61b3836d07c9 0x73a05bc08f016d) (w 0x10822d7c1ed0276 0x5f22d8c36906da 0x14422d9c04b0286 0x6f22dac50105e6))) (q (q (w 0x3b20dec09d0142 0x16de0e881d501fe 0x114c2dcc4970885 0x22ddc0970002) (w 0x81a221c4450886 0x634260444583ae 0xfbc21845bd8316 0x170619b842c8b7f)) (q (w 0x10ea2e1c18d0415 0x75c21f45c587da 0x6342af45c787da 0xcec2c6453f8a7e) (w 0x163615b831e8677 0x17122e4c15f087d 0x10222e2c3d9075a 0x172e220843b02ca))))) (q (q (q (q (w 0xc7a2e6c3590739 0x11e22e7c21b043a 0x125e2348479892e 0x16da2e8c37d06dd) (w 0x174e0ea85b78122 0xc7a2eac1910a9d 0x164405b45d7856a 0x176616982308b23)) (q (w 0xc6a2edc01b05d1 0x4ac0c045dd8502 0x109c0b1840a8bbf 0xd642a445e1883e) (w 0x17141cc45e38a8e 0x17960ad81ba8b8b 0x107c21180d50725 0x2de06580b68bcf))) (q (q (w 0x522f4c5910301 0x11a2256c4b7095a 0x11a611080010b72 0x12de1e783cd06b5) (w 0x4b609681330b75 0x4ce21b81650819 0x60204cc0990029 0x5140ea45b9828a)) (q (w 0x17b608983d48bd7 0x107a2f7c2d50875 0xd9c1ad45f18722 0x17ce15a82e686b7) (w 0xf922cac3050b29 0xacc18d85f585ae 0xe44183841e8bef 0x107c06a84228723)))) (q (q (q (w 0x4e609c809681ab 0xfaa2eec5dd063d 0xfbc20c45f9828a 0x17f619383148bf7) (w 0xf7a2ffc1eb040d 0x752300c39d038e 0xa6c23443a98752 0x99c1ce46038546)) (q (w 0x57c0b281ce8c0b 0x18260a283e68c0f 0xfa4305c12b02d9 0x183e0ea84f88c1b) (w 0xd5a308c0eb0bd5 0xc041a94613852a 0x185e19083528c2b 0xd4a30cc23905bd))) (q (q (w 0x7e4262461b866e 0x187619383290a26 0x88230fc32706a5 0xc9c1aa447388e6) (w 0xb9400c82e68c43 0x188c12182e48c47 0x189e17683528c4b 0x14322e8c5d1084d)) (q (w 0x6840bd4629878a 0x18b6020817c8c57 0x742236c46d0441 0xe1c20f462f82ca) (w 0x18ce0d2817e8c63 0x189a31ac3fd0875 0x3341c946378642 0xc3a31cc427019b)))))) (q (q (q (q (q (w 0x18ee17282eb00a2 0x1032238c4710441 0x18f61f283eb02be 0xdbc1ba80bf0709) (w 0x125e24b8220817f 0xc84193843b0a25 0x19060f881d08c7f 0x722321c239051d)) (q (w 0x2541ad41c983ba 0x53e049814e86b7 0x102215ec21d0579 0xdb4205440986da) (w 0xd7604a835c8817 0x532120c2190481 0x244077414d8126 0x3b604880ec81df))) (q (q (w 0x2e215fc21d057d 0x86412140b9811e 0x52e049814a8487 0x10322ccc36d0b31) (w 0xdac1e1440d86da 0x9be10d826e8787 0xe4a13fc21b04fd 0x24c2cd439386d2)) (q (w 0x12de04a84b68b37 0xe0a099c2d70265 0xd941fc438386c2 0x8ee109823a87f3) (w 0xe1210ac21504d1 0xd941fd426986c2 0xfde1b283f6870b 0xed21dbc363076d)))) (q (q (q (w 0x85c15643b586c6 0xaa610b82a8855b 0x372155c2170555 0x21c05540dd8112) (w 0x6b62d381ac8157 0x21fdc2170c05 0x1134000444b8896 0x62238000889b)) (q (w 0x25a223c453012d 0x115c04b445388aa 0x25e22c809688ab 0x88222bc46b0441) (w 0x1264229422188de 0x115e24c845688a7 0x11b2000c4950001 0x123422a4459892a))) (q (q (w 0x886246822088ab 0x112a235c48108fd 0x1204238444b8902 0x1136233844c88db) (w 0x52047c08f0029 0x25400a409b8136 0x2460488014812b 0x52049c0930029)) (q (w 0x130c00a446789de 0x56279801488df 0x292003c0070149 0x44052400d801a) (w 0x29627180a48023 0xd72238c21f06b5 0xd9c25b435d86ce 0x4ce1b6813288ff))))) (q (q (q (q (w 0x29204ac21f0129 0x156c23340a58aae 0x11be265846e88cf 0x190a00ac55f0029) (w 0x5cc2cd448184ce 0x340038092891b 0x12661338314892b 0x12de15e804307cd)) (q (w 0x130e1bf83810b1d 0x132e00280410bd1 0x17d2271c23905b5 0xb441f544ef859e) (w 0x10415e44f387ce 0x11ee226847a8aaf 0x34008800709b1 0x169e14c831a8abf))) (q (q (w 0x16dc2f545f585ba 0xae417545b7828a 0xed423684888c07 0xabc18d464381f6) (w 0x191e0ee82088c8b 0x1022265c0430995 0x192621d844102ca 0xaaa2afc5070abd)) (q (w 0x187422042ab892e 0x31c1c1461d8642 0xe621c1c419082a 0xee4285826706b2) (w 0x81c27d464b875a 0xd141a382308c9b 0x19460d9848a8c9f 0x157a2f7c2d30bdd)))) (q (q (q (w 0x11d411d46538246 0xbf41a78457051e 0x11d614c82e48477 0x10b421880fb0769) (w 0x1f403784c481f7 0x144418084af093a 0x142232ac353076b 0x144c3258657878e)) (q (w 0x17bc16886248c97 0xf1c2e5843b0456 0xf5c28384ff0c96 0x8e432b45cb8a26) (w 0x172c28082a105b6 0x143432a83270642 0x82c27d45cb876a 0xf922f7c1130252))) (q (q (w 0xf1c286464b8562 0x100e201864a8cb3 0x10fc0ac81ff0c99 0x144c20c83ed07f2) (w 0x66403e84ae87f3 0x12741fc808109f6 0x8c41228221091e 0xee41df835b0806)) (q (w 0x13f4282850709fe 0xc8c19283210a1e 0xc9c2898329098a 0x82414885ec8443) (w 0x13ec20a837d06ae 0x18fc0eb81ff07da 0x143432c82210882 0xca426283210a22))))))) (q (q (q (q (q (q (w 0x172c32a83270a26 0x195c28641ff876a 0x8e418982da8443 0x19540ff85010442) (w 0x14417441ff876a 0xed620283e68627 0xfe613c8275051d 0x100e2da86190a01)) (q (w 0x5440f38197012d 0x13ec2af82090416 0x14140898129024e 0xb44324412989ae) (w 0xe0a0a8c31b0876 0x195a0cbc4570906 0x48c09443838806 0x20427d4129893a))) (q (q (w 0x116423e83388807 0x11f614c83e488af 0xaa21c1c3830a19 0xaa61ed83d90076) (w 0x10bc241c0f90411 0x100c0ca809703d2 0x131426b8505093a 0x8541474403866e)) (q (w 0xdfc2368402842b 0x17ec1f784150702 0xcbc19984fd0a0a 0x172e15a831a8807) (w 0x100c0cb45ed8642 0xccc27e8505052a 0x143c1ab83ef065e 0x7fc28185110bda)))) (q (q (q (w 0x98418e41978706 0xd64325c3990807 0xee428583c70a12 0x144c1908151075a) (w 0xf5c0ff8503032e 0xc8418d41518a1a 0x140c2f6850e832f 0x5460ff838302a2)) (q (w 0x13f428284030475 0x8ee19082f905b2 0xc6c2ca82b709b1 0x9b4135850709fe) (w 0x142c10a8233063a 0x11dc1a7823b06b2 0xbe427e850508b2 0xc8418084af05fa))) (q (q (w 0x11e415483330a06 0x141419983ef0892 0xbe417e82d909fa 0x19241d6864a842b) (w 0x142c1ac83d70c8a 0x9f413a83988477 0x18a411d850284d7 0xc8410a85130442)) (q (w 0x14440a881ff0706 0xc841c185cb0a1e 0xd4c0a8c1ff0a06 0x88611e82e4842b) (w 0x110c19e806b0989 0x13fc18d85dd0462 0x8ee26b84fd0a0e 0x3ee236848901f5))))) (q (q (q (q (w 0x3ec13ac29306a9 0xbf427e8505072a 0xaa207dc3ef05f2 0x142c1ac83af092e) (w 0xf1c284842d01f6 0x13f4282850f07de 0x3ee17c82f305fa 0x10b41d7823b0891)) (q (w 0xbe417e84fd0a0a 0x8ee17682e5047a 0x9f61f684130c19 0x8ec1ad84ef0c79) (w 0x13dc314850b04fa 0xad42e582e700a2 0x141c27f842901f6 0x140c2da82ed02a2))) (q (q (w 0x85418084af03fe 0xec23d40fb8a22 0x10441ec83db0552 0x13f4172823306de) (w 0xbe417982ed09ae 0x9941d983988077 0x11342218473088e 0x14427b81370152)) (q (w 0xdbc1b8823305d2 0xf641ef841107e2 0x13f4282803b0532 0xbe417e82ed09ae) (w 0x14241ac8301095e 0x143c1e2850b078e 0x7fc28882150b6a 0xf5422581288077)))) (q (q (q (w 0xd6c1f2843500d6 0x94c11e84c5078a 0xb9419d8343049e 0x144c01d82b50b96) (w 0x13f428384ff01f6 0x140c2da82ed09ae 0x1434288821503fe 0x1ae0f981d28077)) (q (w 0x53207dc3e303a1 0x4a60ea81d302ba 0x546202814107cd 0xf720ffc29905b5) (w 0xc7210ac12b0532 0x5140bd423b84de 0x10642e3820684fb 0xece19b83548707))) (q (q (w 0x8c21dcc183040d 0xba21a0c341067a 0x69410843dd847e 0x10ae215839887c7) (w 0x171222cc2f5095d 0xc6c18e829904c2 0x5fc0ad814e88ef 0x17bc1ea44978302)) (q (w 0x107c21384350306 0xbb4286849d071a 0xc841aa83530522 0xb8221ac33b0076) (w 0xa4c23444d9854a 0xa3c14e8511852a 0x16d611c84d905b6 0x171618383030461)))))) (q (q (q (q (q (w 0x13642da82ef08d1 0x16d614982950472 0x17822e3c33306a9 0x157a2f7c22b071a) (w 0xb4418d460d82c2 0xb4628385e1083e 0x192e22480370885 0xf641ef827107e6)) (q (w 0xb9432282990462 0x8cc11c82370a02 0x17bc168837d06de 0x13f4282850709fe) (w 0xd64289803b09ae 0x142c28786590a12 0xa2421582a885a3 0x121423c80bf0472))) (q (q (w 0xa4c197846d0892 0xd641ab8353052a 0x142428682d105da 0x13f428285130cb2) (w 0x140c287803b081e 0xa3a144c6290a16 0x11da154c2390b6a 0x14341e3850906b2)) (q (w 0x140c314850b0512 0x67c21042898a1e 0x121405f42d1880e 0x99417882ef08da) (w 0x141411c82a90c32 0x2fe1ac84d709fa 0xfcc13882950c95 0xf641ef823106aa)))) (q (q (q (w 0x17bc3128299059e 0xd6428680bf0a02 0x141c27f86590a12 0x103c26b84fd0a0a) (w 0xc84285850f0076 0x10d419086270a26 0x141c27f86290512 0xd641ec40bf8a06)) (q (w 0xa260a1818084cb 0x11a2154c1d70c99 0xdbc1cc8237075e 0x14341c3850906b2) (w 0x141424c829f054e 0x143c01d84d709fa 0x2fc193850b04ce 0xf1c312429f86fa))) (q (q (w 0x14042f0822b0a1a 0x13fc24c82990542 0x142c287803b0a0e 0x144c14f80bf064e) (w 0x80c2af429f8c52 0xe1c28643f38402 0x113221ac03b0857 0x11cc27c8601054e)) (q (w 0x141419283230c3a 0xe641d684d709fa 0x117c03a80dc88ef 0x11dc24c82a70896) (w 0xe741cc823701ea 0x10d4284835906de 0x99c28784d709fa 0xa7c05f86290a16))))) (q (q (q (q (w 0x71c307429f86fa 0x107c1f683db0256 0x14241ac839d01b2 0x143c01d829f0cb2) (w 0x2fc314850b04ce 0xa7e176861e838f 0x71a153c0bf038e 0x8dc23b41c78c4e)) (q (w 0x11da11bc35904ce 0x71c11b828f052a 0x99c1ac82a70a26 0x196428486290a16) (w 0x73a05fc50f017e 0x1312072c14501ca 0xc84194843f07e6 0xa141418318838f))) (q (q (w 0xa0e19f8634846f 0x8de15a82370b89 0x13fc129842b0c49 0xbd41ab42a785ca) (w 0x74218cc1ab095e 0x17b41a943f3828a 0x2fc14f850305da 0x8e40ff83e4853f)) (q (w 0x195a0ffc50906b6 0x1404286842b8c32 0xa7e1768513053e 0x71c21f81b50551) (w 0x10840c186270642 0xa7c01d83fd086a 0xefc1e841c7817e 0xf9414c84990c7e)))) (q (q (q (w 0x13fc2e281c706b6 0xa7c01d83fd0a0e 0xaa6314850b017e 0xaa428081c703fd) (w 0xec1fe82ed09fe 0x71e31480bf053e 0x8de2e282370505 0x8dc280865903fd)) (q (w 0xff431481c70a06 0x141c27f82ed053e 0xa3a0e3c03b017e 0xe415582950492) (w 0x11f424c41ff8586 0xa7e285835b0507 0xaa60b9816d09ed 0x13fc28683c5053d))) (q (q (w 0x144c32c8327017e 0x99c0ff8498886b 0x8c413883c50a16 0x10d41ff850d071a) (w 0x13f4282850709fe 0xc9c01d80bf07ae 0xaaa0ffc5130c3e 0xd4414782c30492)) (q (w 0x12740678652886b 0x10d4148c29107aa 0x99c24c83af0072 0xeb428683c50a16) (w 0x109c1f68401085a 0x13f428281ff083e 0x71c01d80bf07ae 0x14420ffc513064e)))))))) (q (q (q (q (q (q (q (w 0x1264240829b0546 0x14341e38509064e 0x13f428286290a16 0x7fe28981ff09ae) (w 0xaa214dc2b5054d 0xf1c1ad83eb0256 0x109c0c186290a1a 0x13fc15a82e70536)) (q (w 0x7fc28181c70076 0x794103429b817e 0x13ec27b80a90366 0x11cc25781b70356) (w 0xbbc17a827101e2 0xb6c118855f05e2 0x60c14c82b302b6 0x13fc21183e507ce))) (q (q (w 0x135c27e85050a0e 0x140c28981c70076 0x9c611c80bf03fe 0x16ac1a9807d08b1) (w 0x12741e9821109f6 0xfb420e843103ae 0xd6c11c837304e2 0xe1c1c7838d0a12)) (q (w 0x13fc1be86290a1a 0xa6c28085130076 0xeb414883548537 0x109c1f68401085a) (w 0x2fc14d850d083e 0xa4628981c70076 0x98414382970939 0xcdc262802d051e)))) (q (q (q (w 0x10042af83c10a26 0xdcc13883ff0462 0xf141ad837d0472 0x14041c783870a12) (w 0x140c14883210b96 0x14341c680bf03fe 0xb627f85070076 0x8e4016834f05bd)) (q (w 0x140428683870a12 0xec14883210b96 0xb605f81ff0a06 0x7940d980bb02dd) (w 0x13ec078820b040e 0x12bc0dc81b70abe 0xd5c17882f508e6 0x13f4282831909ee))) (q (q (w 0x60c20f840109ae 0x172c280802d084e 0x144c19783330642 0xec0e385030522) (w 0x10aa016c0bf03fe 0x1404286802d069e 0x140c14883210b96 0xd2a016c0bf03fe)) (q (w 0xff431a843d03f2 0xe1c27f829e8373 0x71c1fe841f0a1a 0x7fe01d802d017e) (w 0xcec11883bf0c69 0x7fc28142718566 0xf141ad83e504e2 0x13fc2868387071a))))) (q (q (q (q (w 0xb41fe841f0a0e 0x7fe01d80bf038e 0x18d421f81070c19 0x35421181ff0642) (w 0x2fc0e3802d07fa 0x12dc1f2402d8076 0x2fe0f782108077 0x118a0e3c0d10725)) (q (w 0xd2a0ffc11508a6 0x2a41b842718456 0x7cc0e742878702 0x11b424883f68523) (w 0xa6e14085d8852f 0x5660ac82c9052d 0xa7e15c805305cd 0x56621981590859))) (q (q (w 0xf0a151c14903a9 0xa8416e42a7845a 0xace2cb81d08553 0x23a164c4070845) (w 0x74a00bc0170082 0x664294404181ce 0xc6607481d485b7 0x11321adc199040d)) (q (w 0x554218438180e2 0xeda0aac1e5040e 0x64c10341e584f6 0x5740ea419383b2) (w 0xb341f2438783a6 0xb3415e438d85aa 0xb361668556871f 0x7421dfc141039d)))) (q (q (q (w 0x10041f343c18292 0x57c0a641418282 0xf560bb81d487a7 0x52a1fbc03f0125) (w 0x10761f583e502be 0x90a215c3b1085d 0x10d617582e704a2 0xad41f54453856e)) (q (w 0xf940af83ea88b3 0x52c1f54463856a 0x4a223bc2b508c6 0x8f4118447981ce) (w 0x10f4142834a88fb 0x16c42b94481887e 0x5ae09a816a890b 0x124612d825305d1))) (q (q (w 0xc7224ec3fd07c9 0x12be18f82bf059e 0xf6a25bc0a70bbd 0xff430444c586b2) (w 0xeac0e5814a89af 0x10ec21e828102ba 0x72c1d542818776 0xc5e21d843d062e)) (q (w 0xe8c18e843903a5 0x10842cd83170742 0x8c42e2825b0076 0xf940218281043a) (w 0xee1c683fd07ce 0xdac0a583170371 0xa041c6803b0146 0xff41f383e50086)))))) (q (q (q (q (q (w 0xef40fb843c8077 0x166c0ad8369092a 0xec21180d5083e 0xf9c1f2821d0086) (w 0xc2c042403b87fa 0x160c30f85688503 0x160c30d84ce862f 0x14e403684ce86d7)) (q (w 0xe8e1e6802c8743 0x37606e844b08bd 0x10e608d8117000d 0x10ee08d81170929) (w 0x2e2077c0ff01dd 0x102205cc111079e 0x1106220843d05ae 0x117e1f384f30b31))) (q (q (w 0x74a27bc161039d 0xb3c15e44f983ee 0xa141e483c2857b 0x167421f843d01da) (w 0x56e0ad84f689f7 0x13de06780cb0221 0xca6193832909a9 0x12aa26ac47f07cd)) (q (w 0x2e2255c4d30602 0x177413740b989ee 0x2c40c0426f863e 0x133419b856c89ef) (w 0xf1c23843298652 0xa141e144cd878a 0x10fc21e80e90787 0x10f41e1843e89ff)))) (q (q (q (w 0x108c12d80cc8787 0x8ac31c45038842 0x102e281840b05aa 0x842282c1f903a5) (w 0x7d421e450783e6 0x6d42834509880e 0x204010802e8a17 0x8611482550062)) (q (w 0x109a017c35906e9 0xbd4260450d834a 0xc0425c44c185e6 0x9641e483928973) (w 0x130425c856284b3 0x13060af817a8973 0x842232c46509c9 0x94c312410d821a))) (q (q (w 0x7f4108451185ca 0xfc0a74513822e 0x109a2abc17f02f6 0xd722afc2e504a6) (w 0x87c23f435d843e 0x5e10e801688ff 0x332166c2e30599 0x86c14d40cd86d2)) (q (w 0xa6e00884948437 0x157a171c05509ed 0x242ca4307860e 0x13de2d6863c892b) (w 0xa5a155c2170555 0x22406e429786ca 0x140e2d8850281bb 0x1721b0c3610985))))) (q (q (q (q (w 0xa6a02dc05b000a 0x2c23c405d814a 0x13cc20683e68537 0x11e60588496881b) (w 0xdc2077c0ef0221 0x7ec10844c386b2 0x66c10844f38336 0xdee1bd83e68abf)) (q (w 0x5f212fc25f003d 0x51422f456d80a2 0x34008809488bf 0x1721b3c367000e) (w 0x4404745738276 0x166608b80be8b2b 0x16762c183ef0afd 0x7b42d781090421))) (q (q (w 0x6d408d82108b57 0x16d615a83e48b5f 0xc7a2e5c2b50c45 0x9442ec45df84da) (w 0x13d617382eb09ea 0xf0c22082a70811 0x11020b1c163054f 0xc7a082c2a7020a)) (q (w 0x14c0be440984c2 0x65e14c81968bb3 0x5b22f0c2f306a5 0x6a41b345ed826a) (w 0x7d40e845ef833e 0x183e31786088c1b 0x74a30ec0250bad 0x1c048462381be)))) (q (q (q (w 0xf2401646298022 0x18e61fe84208c5f 0x12ca21ec1f30879 0x13d418d46158c2a) (w 0x161227ac2b50bba 0x161231ec25304b6 0x144212bc24f04ae 0x86c277858506ee)) (q (w 0x173c2eb863d0462 0x86e15a831b0bba 0x107a288c1a502f5 0x13da1b6c36d06d2) (w 0x18f610f821d044e 0x11b231fc14507d1 0xcbc2394645865e 0xbf4309464b8666))) (q (q (w 0x191619986448c27 0x61e0c781870365 0x18b60a3862d07d5 0x442326c3c90ac1) (w 0x6bc2114653814e 0x7140b646558802 0xb1e16383848caf 0x10fa1c2c15d0b91)) (q (w 0x7741dc443f87fa 0xdd412582688773 0x1c4221424b86e2 0xd4617e835084d3) (w 0xf7a2e4c3270861 0xeda163c3db058e 0xf6e1ce839b04ee 0x14020a5c0430295))))))) (q (q (q (q (q (q (w 0x57c20545018c9a 0x12c272464d8a06 0x18e412d81c68cb3 0x96c32741c7889e) (w 0x196e2278639087e 0x101c1c9825b0845 0x5741e142d185a2 0xeda32ec0a1080e)) (q (w 0x5840bd46518ca2 0x2b42ab415d82ba 0x19860c682068cbf 0x6000845100ed) (w 0x160203bc185088d 0x198e1a9845185e6 0xb6e2de82db0961 0x12c62de85d50969))) (q (q (w 0x16f6052800d0c51 0x48e091812700b9 0x1282047c08f02f5 0x160a093c4a9064e) (w 0x15a20f5c4cf03d6 0x11ca250c4cf00de 0x81a198c3350662 0x2bc2ab43358cae)) (q (w 0x175603984688953 0x10b4218827b0c85 0x342b9860c8c53 0x23e049808e8c87) (w 0x24e0ce813d0ad9 0xdd21a8c29506a1 0x4423346578472 0x163a008c00d000e)))) (q (q (q (w 0x163e276856f0ab2 0x1082332c1f700b9 0xa7423444018802 0x199e07e85bc853b) (w 0x16a4153812500b9 0x7ec1e1412583e6 0x11442b041fb8142 0x462b8801088a3)) (q (w 0x14f2334c2390aed 0xc0424d466b8602 0xa4224dc353094e 0x16a42b982918b7a) (w 0x19b6040849a894f 0x133a259c66b0965 0x17219bc583066e 0x1742a9466b890a))) (q (q (w 0x17e41d385b68cdf 0x16400584cb0546 0x204093849a80b3 0x12cc03684aa824f) (w 0x14c02a8094874f 0x160c2fd857e8937 0x12a604f84a88957 0x1652255c4ab0b01)) (q (w 0x29600680a5000e 0xff422782cd07c9 0xbac128830e8997 0x1bc297425185ce) (w 0x102c2ab42eb898e 0x167426244c78b62 0x15822cac57f0afa 0x15821b5c36b05e6))))) (q (q (q (q (w 0x97a17ac4bd05ea 0xda410d40d781ae 0x97e09d860e8437 0x1942010c24f0041) (w 0x22c096424f86c6 0x4b62d8840a8117 0x16aa1b4c5b10c99 0x16542bb440b8336)) (q (w 0x8b411d45958b02 0x8b613782bf059e 0xa4211dc1010b79 0xe7c238405d80ba) (w 0x3b607e80ec8523 0x40409281a10a0d 0x16a403581d10476 0xf9207ec1f30882))) (q (q (w 0xf3c0164125843a 0xdac3318562857f 0x12e418b43298652 0x1582194c32900fe) (w 0x12e41a983210bea 0xe7c03f836a873f 0xca631785810652 0xdae206840b04f9)) (q (w 0xe7e10c82270c75 0x732205c11b0021 0x4ec0bd810903da 0x442084c5990816) (w 0x420e6c17b0396 0x7b40e6840b815a 0xb42cc81090422 0x60c2c484aa8213)))) (q (q (q (w 0xdaa084c5810212 0x11c4084845f028a 0x102a084c02d079a 0x5fc09d802d0b32) (w 0x4240d1856d00a2 0x47c25141098652 0x7362c584aa8347 0x128a194c0750ad1)) (q (w 0x102e1d0836b8102 0xdac26741098212 0x110604f865e86d7 0x422254c1a10951) (w 0x8841184109857e 0x42631781088443 0x41225cc1a10881 0x46c08b85730c1a))) (q (q (w 0x4240f985a9005a 0x4142af80fc820b 0xb41e6810903e6 0x37c31584a681fb) (w 0x161c23883b5021e 0xf2407e83cd028a 0x102c08481f3005a 0x440d184f281fb)) (q (w 0xf7c25b8374820b 0xb9c17482990466 0x3f631780fc8213 0x50c2ec41a3857e) (w 0xed606f85bc86eb 0xe7e111821d073d 0x14c1f482d504a1 0x94615c829f028e)))))) (q (q (q (q (q (w 0x152c0e681990979 0x43c30341cd8346 0x135422f840d04fa 0xa7e31e814508fe) (w 0x1844238825f0819 0x16442dc425f828a 0xa7c02c82d5828a 0x9b41e84059839a)) (q (w 0x12f40ee835a87a3 0x10362a585830a72 0x119a02cc1a300b2 0x1640e6825104be) (w 0x1640d1840c80b3 0x16cc05b828880b3 0xf4418e40b78096 0x187c1a985690642))) (q (q (w 0x16405b84670b06 0x15a42d383d8839b 0xd4c30f83590642 0x15fc1e685770afa) (w 0x7360e685830b3a 0x14417382150bd1 0xa260288464842b 0x16742bf821508a1)) (q (w 0x8560e682ed00b2 0xb9c2be829904c9 0x15fc22883cd00a2 0xbb410a85770b3a) (w 0x23a0e6c059039a 0x97c31e809508be 0x1640e6829f016e 0x14416f8500816f)))) (q (q (q (w 0x10bc2418360839b 0x654199832f082a 0x156427684ab0b7e 0x7742bf859d0aee) (w 0x14e40d1854b0b06 0x10c24b4195816e 0xf342be42158302 0x15dc2bf802f04bf)) (q (w 0xba41198215014e 0xbcc280805105ce 0x164016819505da 0x1f4251402f816e) (w 0x160c30d84cf014f 0xe5c1b7419580b2 0x17f42e484110866 0xc9c01683cd0afa))) (q (q (w 0x15dc29c856903ba 0xad4119854b0b06 0x14417382e90532 0x65417682f30a02) (w 0x68c02c80b7005e 0x74c0fb8642805f 0x164071864280b3 0x514154855c80b3)) (q (w 0x7e40e981d10122 0x75205bc06f08de 0x13a42e7809107ee 0x14402584e5016e) (w 0x7440a18090816f 0x14432c40e383a6 0xbcc1738500832b 0x1441d3421585da))))) (q (q (q (q (w 0x12fc1ac860084cb 0x9b414c82b50976 0xd0c18e831b04c2 0x99602882650966) (w 0x1062144c2890959 0x17c0df429f8332 0xa2404780990136 0xc6a02fc2d9073e)) (q (w 0x11441a9408f8686 0x26e08981108133 0x1640eb80ad0412 0x12f202cc0e703a6) (w 0x115c0e682cb053e 0xd4c1ab8279051a 0x184c2b785590a96 0xc041328450837f))) (q (q (w 0x1b403a8569037e 0x6fe29c84290346 0x64c20d81db06c1 0x12f20c9c19906b6) (w 0x64e1918193014e 0x1640e6c3290a71 0x9960d1854b0ae2 0x10640cc807d0979)) (q (w 0xe8403c84570596 0xd5c13c84a30c26 0xc442b7855906a6 0x4241ac825e80fb) (w 0xbb422884f50afe 0x1640df826500fa 0x15c40d1854b0852 0x114405b40598aee)))) (q (q (q (w 0x2b41ba84bd02f2 0x81c00881830332 0x50c0eb81f503ee 0x152c016802f01c6) (w 0x1f623380130346 0x13b42b481930b25 0xd4c1ab82790ab2 0xadc2718560816f)) (q (w 0xc8405b831b0532 0xadc19440b786a6 0x162c2288195042a 0x68c2a580b705e6) (w 0x16403e853908ce 0xbe2bb802d005e 0x160202cc59306a5 0x1f6317802f805e))) (q (q (w 0x38a05bc0e70059 0x17c27240e38082 0x4261ac860480bf 0x13d20bcc2a50539) (w 0xae41f5419380a6 0x8641724195828e 0x14c2294199843a 0x25424d8602837f)) (q (w 0x66423e409586ba 0x17941f342158b0a 0x107210cc42301aa 0x97e10f821d0026) (w 0x145a01ec03d0091 0x8ac1a440498962 0x16b411042658452 0x2a6054816e8443))))))))) (q (q (q (q (q (q (q (q (w 0xfc246416f831e 0x6ae0d5856c831f 0xf9213cc36d0bcd 0xa26172841f06ee) (w 0x125214ec07f061d 0x8a4138429f847e 0x9c602a83dc8453 0xca2152c07f00ad)) (q (w 0x89c1a442a98c5e 0x176c16a42cb844a 0x10415942e58b72 0xaae17c82aa8567) (w 0x2d605a80550b71 0x5142f780af02f5 0xca60738090815f 0x189414c84990af9))) (q (q (w 0x18bc15f82650c4e 0x18bc2b442658642 0x1892132c3cd04ca 0x14e2169c2cf05a6) (w 0xd6e1548349878a 0xb21aec18d0b01 0xb5c31f426584ca 0xa4c1554375859e)) (q (w 0xaae01c835506a6 0xb6429e849906a2 0xd4629b85310642 0xa0e29b84710505) (w 0xff431b86310a71 0xc841a883fd0506 0xaa4297826507ae 0xbae15482ea8507)))) (q (q (q (w 0xfaa141c35b0505 0xc8424c82990c16 0xd6e31784a086a3 0x11d21cbc3c50a95) (w 0x15a42be84990c4e 0x193c11e8321078e 0x9941ad81f90b52 0xd442be439f8506)) (q (w 0x1604238818d0ad2 0x12621cfc39f0c5e 0x14a428f85250556 0xc8416c839f0a3a) (w 0x16a4327824507ae 0x9941ad828303f2 0xbb411042ab8746 0x152424c829906a6))) (q (q (w 0xb2110c5410796 0xd44258829f0566 0xe5c2a284710a92 0xd141a383210442) (w 0x145c2a0828303f2 0xd6c15585450c9e 0x7cc07d422184ca 0x10ec034850681f7)) (q (w 0x18941f5830f0292 0xb4c0a8848101f6 0x7cc2d483cf08fe 0xb413282830442) (w 0x88433680698452 0x884034807f0642 0x3ee06781c680d3 0xb4c2a986650901))))) (q (q (q (q (w 0x1a41fe828308e2 0x19ba0e3c22904ca 0x12040fb822186ce 0x6c40e38289059e) (w 0xc2c1b6844f01aa 0x1a41fe8283010a 0xa0406a41b184ca 0x12040fa81f706ce)) (q (w 0xff4141822905a6 0x1a40d8803b0796 0x8ec03541b184ca 0x113c06a81c7835e) (w 0x10f42d482850b8a 0xff414181b103e6 0x12420d8c26500d2 0x196c238821900ca))) (q (q (w 0x16a42e2841f0712 0xd9a032c3fd03f2 0xec1de83a5077e 0xff41a3839100ca) (w 0x71c0fc85a90c9e 0x16a4327865b0722 0xd1c1a281f90372 0xa0c03483fd0362)) (q (w 0xf1c03e403b84ca 0xc2430a406584e2 0x193c29c853d00ca 0xaa4190853305d6) (w 0xfca032c03b04ca 0x212034c6090266 0xdec006827d034e 0xfcc21b81f503ee)))) (q (q (q (w 0x99416c80b500be 0xdd41a5822f028a 0x1a202fc03b00ca 0xec032805f08e2) (w 0x2541bc843480bf 0x94415c804b032a 0xec02f80050016 0x1a60fc83f280bf)) (q (w 0xec132806500be 0x196154834900bf 0xc3c1728055005d 0x2d60fb80e4812b) (w 0x15b40d3800705a9 0xf3404a80510126 0x8a41e5834b045e 0xf1405a8375028a))) (q (q (w 0xec032805f04ca 0x99401d806500d2 0xd9a003c03b0346 0xfcc0fa81f7015e) (w 0xb340be405189ae 0x11c405a85ef089e 0x135c0a2863f00a2 0xf34238405187fa)) (q (w 0x1c028828280bf 0x5b2003c2650076 0x4c2fc84dd0a7e 0xfac0958009001e) (w 0xd2a01dc21f043a 0x89c1118199053a 0xf941fe803b044a 0x87c10e852d0596)))))) (q (q (q (q (q (w 0x242003c2a9000e 0xee0c082e300a6 0xb82028c21f0249 0x16a41da40658472) (w 0x7cc285806b035e 0x130421140698a0e 0xc941aa4091833e 0xf5408840938526)) (q (w 0xe4234409581ce 0xd403040af858a 0x7e12e801e806b 0x2d62658237089d) (w 0xb82024c2db0091 0xcac2ea40e58542 0xb8424c8235065a 0xd941af83d8824b))) (q (q (w 0x224046839c832b 0x65410981248113 0x99c04482a105c2 0x4960d784008113) (w 0x4e20cac0430299 0x5a4125413982a6 0xbbc178847282d3 0x3dc0ab85ba8363)) (q (w 0x82c01a80610186 0x774219403580c6 0x18e1f7842c80c3 0x30e058855b01c5) (w 0x30c0fa81f70021 0x5840be40e3815a 0x2b42b885730022 0x4ac1b4859481ef)))) (q (q (q (w 0x75c103818302fa 0x3fc2a585eb079a 0x38c05980f703de 0x38e0bf80c38186) (w 0x68a07bc2070a95 0x75c0c180f7034a 0x30c31981a281ef 0x4ec22282a681ff)) (q (w 0x165407181830a96 0x16e41e683cf01fe 0x13e20abc12b0186 0x16540ab817d81be) (w 0x30c2dc83cf079a 0x26c10541578256 0x37c0c180ff0a96 0x38c0ab81a90022))) (q (q (w 0x4204dc0c30276 0x602071c19d034e 0x81a04dc0c30136 0x15bc2768559006a) (w 0x39c01d40358a96 0xd417b85610222 0x5cc0ba81830ab6 0x16040d080cf0136)) (q (w 0x30e0718011097a 0xd2067c0e702b5 0x56c01d856105ee 0x1604061819b019e) (w 0x5cc0ba81830ab6 0xd607184bd0136 0xd40cf81a90021 0x37c07b81ce806b))))) (q (q (q (q (w 0xd604d8173006a 0x82413781130129 0x165414c81f90942 0xd640eb809b07be) (w 0x15fc1e6857d0aee 0x4ac1e780fd0a96 0xee0e981d5028a 0x2cc00b84710bf1)) (q (w 0x25607380e904fa 0x160c2b080890ad1 0x72c1538055045a 0x5ec0a1813b07ee) (w 0x15f404a857f021e 0xec07480df01ce 0xee01a809b0ab6 0xd6430c82ed0ba1))) (q (q (w 0x5c1f540898472 0x2242bf814504fa 0x26c1e7847f0aee 0x5e2be803b006a) (w 0x14e029805508cd 0x26c02980170ac1 0x13142be4017879a 0x4ac2bf8577079a)) (q (w 0xd413e83ed02f6 0x1084068811080a7 0x5c07383cf00a6 0x44201dc0350076) (w 0x15c401d85730206 0xd40bd801701ce 0x75201ac0170082 0x26c0bb801701ce)))) (q (q (q (w 0x6342954017806a 0x96c1c940358a7a 0x5b413480768077 0x82c0ed81890116) (w 0x96401840538412 0x75c2e4407781ae 0xd4c0cb82dc8113 0xb41e480168117)) (q (w 0x26e11c80e4812b 0x2ce2a581eb0411 0x30e06480fb0aad 0x332064c40703f5) (w 0x1954092851104b6 0x642dc40cd827a 0x13142a640198036 0x74200dc5490a8e))) (q (q (w 0x140df40cf83f2 0x38e0cc862481af 0x2ba072c22b05a5 0x85c0bc40af842e) (w 0x1f6207807c81ef 0xb42072c22701c9 0x78421540fb833e 0x7cc2d4805c81fb)) (q (w 0x68c0d280c280bb 0x18e425440c3813e 0x3fe0d181a50716 0x121433580a502f5) (w 0x2960d181a5081e 0xc32061c0ff0185 0x5fc033825b016a 0x11c42278639071a))))))) (q (q (q (q (q (q (w 0x29407f84b9015a 0x103c2428513079a 0x142033c1a3034a 0xb4220806707fa) (w 0x13cc28381fd014a 0x1460d181a507c6 0x68c0d285130209 0x25401680510186)) (q (w 0x24401d842080a3 0x69426384b902be 0x144401683cf00a2 0xf8a01dc1a3012a) (w 0x12141d1843901de 0x33404a81a5081e 0x68c01683cf0076 0x14440bf803f08ce))) (q (q (w 0x18b201dc1a3034a 0x2c423381a3034a 0xb41e784710076 0x140c0b2810c80cf) (w 0xb41e78067025a 0x68c0d280510076 0x9a01dc02d079a 0x143400f803104fe)) (q (w 0xffc087802b00ee 0x2b40b284c7014a 0x14420784850a06 0xf8c01d80950006) (w 0x68c0d2811f0106 0x384102401f8946 0x20400f815d0222 0x1440d1811f07c6)))) (q (q (q (w 0xb404a84a30076 0xfa200fc62f057e 0x7e41594027831e 0xd601a85148057) (w 0xee293835d0a95 0x1462c0858b0831 0x19e21f81070c69 0x11203bc18d0b3d)) (q (w 0x9b42eb4045809a 0xd5c14a864a8107 0x3e4223409186a6 0x81c060843302aa) (w 0xff406a40958412 0x81a058c221014b 0xbc419840b58076 0xe62061c35506ae))) (q (q (w 0xdc2066c27304f6 0x882063c0c7017a 0x113c052836d02c2 0x1b426840e1887e) (w 0x13e429d84a50102 0x10c0e9859a8103 0x6f4040849d0aa6 0x27405082910376)) (q (w 0x382040c1070202 0x7b41df406780ce 0x2860028478813b 0x10742da813303a5) (w 0x38a070c2b50636 0x38e11583030562 0xb7a013c0270849 0xe0a077c357051a))))) (q (q (q (q (w 0xf2428740ff8642 0x16d400341018afe 0xc94224410388fe 0x116408041058646) (w 0x4360b183c2820f 0x8400f816d093d 0x4ac2cb801d0482 0x7c0c1805b08b6)) (q (w 0x34c0658429035a 0x7cc108815100ba 0x174065811101ce 0x11fc0a881f30422) (w 0x760f98623079e 0x7600e83c90ab5 0x17404e840509fd 0x74090811b022e))) (q (q (w 0xf341e1401d83e6 0x742010c12103e6 0x17401081f302be 0xf2408640218236) (w 0x84403481d301d2 0x5f400e81f30042 0xfac080401d805a 0x16e2d181008043)) (q (w 0x402034c5c50591 0xa8c080409d87ce 0x741dd80688197 0x6bc05180c90a12) (w 0x1a615a8100803b 0x402051c3d7029d 0x165c08040c987d2 0x39e1f0810081a7)))) (q (q (q (w 0x402074c3d70299 0xaec080410f87fa 0x46e15c8100822f 0x40208fc3ff0201) (w 0x51c08041218292 0x4b62eb8100824b 0x40209dc5f70201 0xf5c324413d89ee)) (q (w 0x51627781008287 0x4020a3c5850201 0x118c080414988ee 0x5060a08100829b) (w 0x4020a7c3d70535 0x154c08041518782 0x56e2e5810082af 0x16720aec5b50201))) (q (q (w 0xf5c153415f87ae 0x58e30e810082c3 0x4020b2c21b0201 0x13d4080417384ae) (w 0x5de21f810082eb 0x12aa0bcc44f0201 0xf5c2ca417b87ae 0x5fe0c9810082fb)) (q (w 0x402003c0070201 0x97c0804181842a 0x64e2f58100831b 0x4020cbc49d0201) (w 0x195408041998aea 0x6761eb83d28337 0x4a200dc3d70035 0x64080412987ae)))))) (q (q (q (q (q (w 0x67e1eb84ae8033 0x402015c02b0201 0x29408040b18162 0x20e0418100814b) (w 0x402050c3d70141 0x19c0804027804e 0x6862f9810080cf 0x4020cac3d70329)) (q (w 0x38408040e381c6 0x406081810081c3 0x1502081c3d70219 0x74a084c5470212) (w 0x10c2086c1510652 0x1a4137415187da 0x47408c800c8347 0x4761ac839a8233))) (q (q (w 0x6a04fc09f01f5 0x17b207dc517026a 0x152c25e85270316 0x121c0b482c6834b) (w 0x62422a81b3091e 0xfc0ba4169830a 0x3b20a4c149020e 0x141c0e9843b02c6)) (q (w 0x4f420c81830092 0xc142e285290266 0xfb40a6851905da 0x524083812102ba) (w 0x1774238813b0a42 0xc2076c0690636 0x1484293849f0246 0x51c26e82550046)))) (q (q (q (w 0x8c40b980ed02b6 0x146409d812d0bba 0x41c090814d00d2 0x177c29084710292) (w 0x17140ad818109ba 0x48403485190bba 0x8e2908149020e 0x382018c63702b5)) (q (w 0x8c01884dd02c6 0x14840a481070242 0x8e034831b028a 0xd541a982fb0c51) (w 0x8c26685268063 0x28602a80a08047 0x9e2070c62f0ae1 0x20421e40ed821e))) (q (q (w 0x2940a080b10376 0x206070810f02f2 0xe00f80030549 0xcea058c0e10461) (w 0x384006410f81c2 0x48e07085c4801b 0x10ea09dc0e10681 0x3840ba414581c2)) (q (w 0x57607085bc829b 0x6020b9c0e102fd 0x384333417581c2 0x466070811882f3) (w 0xab2070c0e10291 0xb84161803908f6 0x13f201cc2390c32 0xe720a4c5590792))))) (q (q (q (q (w 0x10520bfc3950bc6 0x6061bf836f0492 0x69e18a834f051d 0x21c046865709d5) (w 0x16040c880508353 0xc42c14051897a 0x9bc1ca805100b6 0xfb416b80b1048a)) (q (w 0x13401f84bd0192 0x15bc0058013029a 0x45c18d83210bba 0xbd404540318292) (w 0xc629380310ac2 0xc601880a70741 0x152c06481dd02a1 0x160c08b801f024a))) (q (q (w 0x16c04c403f8a72 0x5cc18d8321007e 0xc608b8031024a 0x1406983a90041) (w 0x45c18f80310026 0xf3c2e9403f8016 0x34c01f802108e2 0x45c0188013000a)) (q (w 0xbd407740218016 0xec0bd40318ac2 0x2c1d1826e807f 0xc6413740438086) (w 0x19a2028c00b005a 0x158414c82e1057e 0x1460218051056e 0xd5202dc3590af9)))) (q (q (q (w 0x2ac149823907f2 0x112c226845d0362 0x2f404cc14901de 0x13b4019816d02e2) (w 0x14429c81350ade 0xba019c5610042 0x12c01685550b4a 0x1401880330a4e)) (q (w 0xee42c140318086 0x152c1d0808f0bb2 0xc415b8043003e 0x692019c0510a72) (w 0xe82025c06d06d6 0xcc0258045008e 0x10c01080510a72 0x1132010c031056e))) (q (q (w 0x52422b40318292 0x10e0a4846c8067 0x110a022c14908e5 0x5240ac40478292) (w 0x29e0a482968097 0x372055c1490701 0x5241b040b18292 0x3760a486448193)) (q (w 0x9a208bc1490c95 0x52419841258292 0x60a4800082a3 0x6c2029c14900a5) (w 0x52404841598292 0x30e0a480c28123 0xe2082c1490209 0x7e402c40398292)))))))) (q (q (q (q (q (q (q (w 0x16430b817680b3 0x16630f83110b06 0xfb42c180890421 0x22606a80a5036a) (w 0x5b2052c0a90b1d 0x10b41d780a502a6 0xbec00f85270b92 0x272052c32705fe)) (q (w 0x160c05283ed0c16 0xe8c2be84710102 0x3c400f85270aee 0x6dc02c84bd0306) (w 0x42040c2bf017e 0x460cd80810112 0x44040c2ed00b1 0x3440bc81d28023))) (q (q (w 0x66c107820d084e 0x46008805905da 0x34c01086410941 0x752044c55b08ce) (w 0x2c00184a102c6 0xc250409d8112 0xd32005c0890016 0xc6c2ee806b01ca)) (q (w 0x484001806902c6 0xafc04e80890016 0x2e03f84a08007 0x133c0f8810d0059) (w 0x5342b4855b00de 0x182c32040038006 0x442c081910942 0x7c29384bd0ad2)))) (q (q (q (w 0x18dc18d400b8016 0x2c008c06902b6 0x168409940038006 0xe1c08c80b90202) (w 0x15c251802d021a 0xc6c0b281630326 0x156c008814d08ce 0x322005c02100d2)) (q (w 0xac016401183d2 0x12642fe85930b06 0x90c1e5857d04ce 0xa6400585690ab6) (w 0x10200fc2e705d2 0x149c330802d03ae 0xae2a58581005e 0xeb41d580e7083d))) (q (q (w 0x98c2be804b01d6 0x15bc2fe849904c2 0x160c193840f0532 0x94c015805900ce) (w 0x119c00f8245047a 0x46c00380030ad2 0x7e00582e905ce 0x69c2c1828b0c41)) (q (w 0x2c2b4805901da 0x69c1c183168057 0xec1d1857d04ce 0x6411f802b0b02) (w 0xa64003801f057e 0x152c17482e70466 0x66001800b0ad2 0xa540828073008d))))) (q (q (q (q (w 0x13b42b7835706a6 0x2c2b4801905da 0x4ac1fa82068033 0x152c01d801f82da) (w 0x152a015c5270006 0x25200fc003003e 0x434023832703ae 0x156c276856f00e6)) (q (w 0x160c2b480030a96 0x13c005800700ce 0x62c25e40078032 0xc2a5801f000e) (w 0xac040802b0a4e 0xe016800b0ad2 0xc003c0170059 0xbc417780328007))) (q (q (w 0x2e1aa835707f2 0x2c200bc0690635 0x99c302839901ea 0x8e426c80008033) (w 0x76c0b4401f8136 0x191c104820b06b2 0x13b42b7857d0b86 0xbe02384468057)) (q (w 0xce2a080750a55 0x32020c4710279 0x12f2006c2030402 0xd5a023c1830b42) (w 0x45c0ac82df048e 0xf242be404b8666 0x4d40b84057805a 0x1ae06f802c80b3)))) (q (q (q (w 0x19c0cc8389021d 0x139c01c856680df 0x22607f83528103 0x3ba04ac0390af1) (w 0x84233409b85e6 0x114430c85768043 0x2562788094813b 0xa4c2e340a58136)) (q (w 0x3bc05581590153 0x11417c80908163 0x29a022c0a90c26 0xd54030843104f6) (w 0x3f40d9406183ba 0x184199804b014e 0x61404582f105de 0x22a025c3350312))) (q (q (w 0x28403e406185e6 0x9d2053c02d0123 0x25c0d9804302a2 0x194c01640b983c6) (w 0x3463178538817f 0xcd204ec09d0a01 0x27405385270076 0x3443178581057e)) (q (w 0x36c1d8839a813b 0xb1c0e183da814f 0x76c0d9848b0926 0x3e41cd40d383b2) (w 0x2ec26140d581b6 0x81c10580d3018a 0x100c01940bb86b2 0x24407d40c582fe)))))) (q (q (q (q (q (w 0xd4c2f084130a02 0xc7401940d38a56 0x98406980db8642 0x15242f18399005a) (w 0x34e069802c81bf 0x6a062c0f50189 0x31412783f10262 0x37c069832104d6)) (q (w 0xf142f18549018e 0x151c2a7852b09c2 0x1222063c2bf013a 0x9340f282f90086) (w 0x10e1aa8353019a 0x140404885ed0a2d 0x36c295802d0bc2 0x15242f1839904c2))) (q (q (w 0x1b41a184c88123 0xce29580c50066 0x1b419c82c10285 0xc842a8852b00ea) (w 0x9ac1db848908d6 0x2441d680330086 0x178c063854f0a86 0x15441e28549057e)) (q (w 0xce04e854b013a 0x145c1b982330625 0x12d404b8187017a 0xc0428080dd022e) (w 0x105417682f305fa 0xcbc0f080c9082e 0x18c21781df0666 0xfbc295854309c2)))) (q (q (q (w 0xf1404e854a8087 0x71405785be80c7 0x150c2708043075e 0x6042a4852b0a8e) (w 0x6c2f183d90a8e 0x153c01983ef00c6 0x73200dc2bf013a 0x18bc2c040338c5e)) (q (w 0x1a404784ce8087 0x18c030850080c7 0xcc068804300da 0x18bc2c1862f0036) (w 0x53402a807c80c3 0x14f403a856a80c7 0x246018804480fb 0x14c426f852f00e6))) (q (q (w 0x139c2b28090812f 0x1f404b807500e2 0x18c29e407580c2 0x1404188803880fb) (w 0x137c00d807500fa 0x10203ec2bf0a6a 0x134c00a833d04da 0x4b400b805500c6)) (q (w 0x1060348173029a 0x10428083110149 0x10ba020c42900da 0x10202ac36506c6) (w 0x1f403a801b057e 0x5bc09c404180c2 0x81c0b681e9006e 0x137c298801b00c2))))) (q (q (q (q (w 0x145415f85350a7a 0x5201ac041006a 0x20c0a6804f009a 0x8c070807708e2) (w 0x14041888094802b 0x7741038049002a 0xafc0308041006a 0x22a01bc01b00ea)) (q (w 0x140401b80770a36 0x7741038049002a 0x18403a8041006a 0x11200ac2bf0036) (w 0x138a01ac5510156 0x5c14c850105e6 0x132401a8343011e 0x14ac2a184e100da))) (q (q (w 0x6c03a854f0a8e 0xb7a00ac2bf002a 0x160a00bc23902b2 0x6e276856f0162) (w 0x9400680ad0221 0x214014831d00f6 0x212006c2af007a 0x3418d40258686)) (q (w 0x9425180210232 0x35c04f80a30356 0x28401982bf0c5e 0x494230400d802a) (w 0x167c05380c1022a 0x15f42c183590c8e 0x15dc00683cd09da 0xb415f862f0a72)))) (q (q (q (w 0x1e4149800a801b 0x8e42b783a1002e 0x2a402a80168017 0x1364018800b03ba) (w 0x6a42bb800b8472 0x18bc29c800d0a02 0x3615f80330622 0xc1a00bc05f032d)) (q (w 0xf342388107031e 0x5342ee834d0276 0x1a400b80e30636 0x54019800d057e) (w 0x6a401c8576802f 0xafc18880170a02 0x156c019800d0792 0x5a2006c02d0792))) (q (q (w 0x5e1ac80bb01aa 0xc407b82930185 0xbc426c82e1003e 0x137c29a80ef0472) (w 0xd7c163401f8a62 0x2f40c284930132 0x1640b680ab00e2 0x1540584021826a)) (q (w 0x14a010c02103ba 0x21c01040258ade 0xdf4023402180b2 0x13ac0b583710316) (w 0xaa014c087011a 0x15dc2b7857d002e 0x10a4207802d079a 0x149c0688029002a))))))) (q (q (q (q (q (q (w 0x5415f800d0c5e 0x148c26d800a802f 0x5c280801f0042 0xc4400a840f057e) (w 0x2e317800d0066 0x5e006862f0a4d 0x6140798071005d 0x942cf81c90312)) (q (w 0x4d4276856f0b06 0x18bc005801701a2 0x47c2ee81748017 0x6840a38377004e) (w 0x48a00bc0e100d2 0x1a40c680170bba 0x54005800d0066 0x1bc00d8538802f))) (q (q (w 0x14041e3808b05da 0x34019818d002e 0x140200bc0150016 0x148c26d80230072) (w 0x9842e6401b8622 0x86317840a803f 0x8e0ab814b032d 0xe72012c0e10a01)) (q (w 0x9e1ef82990812 0xb2014c10b0059 0x53c016402b88fe 0xc60a2802c805f) (w 0xb201ac5af0059 0x8400a402d8652 0xde010854a802b 0x15ea005c0210016)))) (q (q (q (w 0x15da01cc1a90072 0x1974011403d80b6 0x2c1d1816702ae 0x5a011c0150056) (w 0xe4280402b8042 0x59c019831101c2 0xe8c23880230016 0x73402580248047)) (q (w 0x77402a84ed0afa 0x14e400581670046 0x11c401b8015081e 0x18bc01b802b0746) (w 0xe3c15e8066802b 0x961d8858e8047 0x145c01980170035 0xda00ac0150042))) (q (q (w 0x840058015001a 0x360e0800b8c5e 0x1ac08180290a0d 0x7cc0e9800b03e6) (w 0xe140b040158016 0x2c0fc80cf0686 0x9dc0f1824e802f 0x47433081e7073a)) (q (w 0x133c2be803d050e 0x149c27685770b02 0x36400b854b0037 0x1ac1d180150852) (w 0xbe405c40178016 0xa1c309808903ce 0x133c01d803d0cc2 0x13b42b785770b02))))) (q (q (q (q (w 0x2c282854b0a4e 0x5e1d18015002e 0x861d9828b0739 0xf62014c583007a) (w 0x9bc14c803d02be 0xae00580b70b02 0x4bc2e082f90049 0x2a4309861b050e)) (q (w 0x160c01e817d02be 0x4a2012c5270aee 0xe8c00b802b00a2 0xd6401340178016) (w 0x2c320812b0aee 0x7cc01a805c8057 0x15a00ec00b003a 0x133a015c0d90056))) (q (q (w 0xac2c1803d0042 0x15c06c806b003a 0x7600580170746 0x754017819504dd) (w 0x74010c00b070e 0x7c0cf401d8746 0x7e00580510aee 0x2a015c13f0015)) (q (w 0x744005403383a6 0xde0fc800a806b 0x2a01cc1d50015 0x2dc005404180d6) (w 0x11e090800a808b 0x2a024c0cb0015 0xbc005404b8282 0x136284800a805f)))) (q (q (q (w 0x2a000c00d0001 0xb40054007800e 0xe001800a805b 0x15f2005c00d0031) (w 0x48c2f8400d8746 0xd419f810f086e 0x1342c680e9063a 0x984026815d003e)) (q (w 0xf408e839d075a 0x5c1d180d90aee 0x200bc00d0082 0xc4403c8027026e) (w 0x5540c481fe8003 0x133c19b80b30bfe 0xf408e83b10002 0x15bc2a585770b06))) (q (q (w 0x3400b852709da 0x8406c801d0746 0x19a417040018746 0x68c280826f0532) (w 0x3600083a3008a 0x10a00bc0010005 0x5c200cc5010136 0xc400ec527017e)) (q (w 0x8242a5401f8256 0x7c00e81d70226 0xcc01c80490256 0x3400b80190096) (w 0x1c00083a308e2 0x1942bc40018c5e 0x3628082dd05e6 0x104016802b02c1)))))) (q (q (q (q (w 0x42401b801a802f 0xd200cc4290afa 0x5406c8019002e 0x13ea00bc0010746) (w 0xd400b8005033a 0xe8c00a80d90032 0x152a002c001005e 0x5e01981d7016a)) (q (w 0x161d18015000a 0x4200ac6610a4d 0x4bc20b82f9019a 0xfc01e85830c42) (w 0x149c0af803b02fa 0x5427685770ad2 0x1fc09340118afa 0xe8c0148015899e))) (q (q (w 0x152a00cc3a300ae 0x36400c85810022 0x4600080050746 0x10c1d180250029) (w 0x4400b83a300ae 0x32002c001000a 0x24c309850107f6 0x13b42b785690006)) (q (w 0x162c080050002 0x1cc01e800b0af9 0x8a005c3a30ad2 0x55c0cb80470006) (w 0x141d184710016 0xfec24c40058002 0x160c2be8093064e 0xbc404084ed0ade)))) (w 0xe8c001850101de 0x18bc00080050016 0x431780068003 0xe0048001857e))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,194),(1,135),(563,131951194357894),(791,241)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2576393,get4 s2576393 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2576393 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (w 0x2002c00f0001 0xc00284670026 0xc5e 0x0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h11 h15 h31 h39 h48 h55 h56 h59 h61 h64 h79 h80 h95 h112 h119 h123 h125 h128
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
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
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have u13 := (R (R (R (R (R u15 (R Z747 u11 11) 15) u16 16) u31 31) u47 47) u143 143)
  have u7 := (R (R (R (R (R u15 (R Z749 u11 11) 15) u16 16) u31 31) u47 47) u143 143)
  have u5 := (R u13 (R u7 (R u1 Z205 1) 7) 13)
  have u71 := (R u7 Z300 7)
  have u8 := (R u39 (R u15 (R u7 Z309 7) 15) 39)
  have u3 := (R u39 (R u15 (R u7 Z318 7) 15) 39)
  have u23 := (R u39 (R u15 (R u7 Z320 7) 15) 39)
  have u77 := (R u13 Z618 13)
  have good : Claims4 f s2576393 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1545,Z2995,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u80 Z817 80),(R u98 Z1936 98),Z3756,(R u80 Z817 80)⟩,⟨(R u82 Z1109 82),(R u48 Z2242 48),(R Z4023 u23 23),(R u82 Z1109 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2656,(R Z4163 u56 56),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z226 65),(R u34 (R Z1729 u2 2) 34),(R (R Z3119 u123 123) u128 128),(R u65 Z226 65)⟩,⟨(R u82 Z910 82),Z2076,(R Z3908 u8 8),(R u82 Z910 82)⟩,⟨Z1217,Z2329,Z4043,Z1217⟩,⟨Z1425,(R u119 Z2729 119),Z1425,Z1425⟩⟩,⟨⟨(R u65 Z447 65),(R Z1793 u103 103),(R (R Z3227 u125 125) u128 128),(R u65 Z447 65)⟩,⟨(R u18 Z981 18),Z2117,Z3938,(R u18 Z981 18)⟩,⟨Z1268,Z2364,Z4069,Z1268⟩,⟨Z1447,Z2795,Z1447,Z1447⟩⟩,⟨⟨(R (R (R Z588 u11 11) u16 16) u140 140),Z1852,Z3545,(R (R (R Z588 u11 11) u16 16) u140 140)⟩,⟨Z1052,(R (R (R (R Z2196 u11 11) u47 47) u59 59) u171 171),Z3987,Z1052⟩,⟨(R u82 Z1325 82),(R u34 (R u18 Z2557 18) 34),(R Z4120 u56 56),(R u82 Z1325 82)⟩,⟨Z1509,Z2946,Z1509,Z1509⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),Z3015,(R u65 Z27 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z1959 39),Z3816,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1156,Z2258,(R Z4028 u23 23),Z1156⟩,⟨Z1399,Z2681,Z1399,Z1399⟩⟩,⟨⟨Z275,(R u98 Z1735 98),Z3177,Z275⟩,⟨Z926,Z2086,(R Z3917 u8 8),Z926⟩,⟨Z1228,(R u48 Z2333 48),Z4048,Z1228⟩,⟨Z1429,Z2745,Z1429,Z1429⟩⟩,⟨⟨(R Z509 u66 66),(R u34 Z1801 34),Z3324,(R Z509 u66 66)⟩,⟨(R u82 Z997 82),(R u34 Z2131 34),Z3946,(R u82 Z997 82)⟩,⟨Z1280,(R Z2376 u112 112),Z4074,Z1280⟩,⟨(R (R (R Z1469 u31 31) u61 61) u157 157),(R u127 (R u119 Z2841 119) 127),(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R Z1469 u31 31) u61 61) u157 157)⟩⟩,⟨⟨(R u80 Z610 80),(R Z1877 u5 5),Z3632,(R u80 Z610 80)⟩,⟨Z1064,(R (R Z2221 u111 111) u123 123),Z3998,Z1064⟩,⟨Z1343,(R u98 (R u82 Z2583 82) 98),(R Z4129 u56 56),Z1343⟩,⟨Z1515,(R (R Z2961 u123 123) u125 125),Z1515,Z1515⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1654 u95 95) u128 128),Z3085,(R u65 Z31 65)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2011,Z3848,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1176 u71 71) u95 95),Z2276,(R Z4032 u23 23),(R (R Z1176 u71 71) u95 95)⟩,⟨Z1404,Z2693,Z1404,Z1404⟩⟩,⟨⟨(R Z402 u71 71),(R u98 (R Z1745 u66 66) 98),(R (R (R Z3200 u61 61) u64 64) u190 190),(R Z402 u71 71)⟩,⟨Z960,Z2093,Z3923,Z960⟩,⟨Z1242,(R u48 Z2342 48),Z4057,Z1242⟩,⟨Z1436,Z2762,Z1436,Z1436⟩⟩,⟨⟨Z548,(R u98 Z1827 98),Z3445,Z548⟩,⟨(R u82 Z1009 82),(R u98 Z2151 98),Z3958,(R u82 Z1009 82)⟩,⟨Z1288,(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),Z4078,Z1288⟩,⟨(R (R (R Z1496 u77 77) u95 95) u125 125),(R u119 (R Z2855 u103 103) 119),(R (R (R Z1496 u77 77) u95 95) u125 125),(R (R (R Z1496 u77 77) u95 95) u125 125)⟩⟩,⟨⟨(R u15 (R u13 Z630 13) 15),Z1905,Z3639,(R u15 (R u13 Z630 13) 15)⟩,⟨Z1076,(R u48 Z2228 48),Z4013,Z1076⟩,⟨(R (R (R (R Z1367 u11 11) u31 31) u59 59) u155 155),(R (R (R Z2616 u55 55) u59 59) u179 179),(R Z4146 u56 56),(R (R (R (R Z1367 u11 11) u31 31) u59 59) u155 155)⟩,⟨Z1529,Z2969,Z1529,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 (R u65 Z1689 65) 98),(R (R (R Z3094 u59 59) u64 64) u188 188),(R u65 Z129 65)⟩,⟨(R u82 Z901 82),Z2064,Z3868,(R u82 Z901 82)⟩,⟨Z1211,(R (R Z2323 u111 111) u125 125),Z4037,Z1211⟩,⟨Z1413,(R (R (R Z2721 u55 55) u61 61) u181 181),Z1413,Z1413⟩⟩,⟨⟨(R u13 (R u1 Z424 1) 13),(R u39 Z1763 39),Z3223,(R u13 (R u1 Z424 1) 13)⟩,⟨Z967,Z2106,Z3929,Z967⟩,⟨Z1260,Z2354,(R Z4061 u56 56),Z1260⟩,⟨Z1440,Z2781,Z1440,Z1440⟩⟩,⟨⟨(R Z560 u79 79),(R u98 Z1837 98),Z3495,(R Z560 u79 79)⟩,⟨Z1023,Z2170,(R Z3982 u23 23),Z1023⟩,⟨(R u18 Z1306 18),Z2499,(R Z4095 u56 56),(R u18 Z1306 18)⟩,⟨Z1501,(R (R (R Z2933 u59 59) u61 61) u185 185),Z1501,Z1501⟩⟩,⟨⟨Z671,(R u34 Z1916 34),Z3697,Z671⟩,⟨(R u18 Z1089 18),(R u48 Z2235 48),(R Z4018 u23 23),(R u18 Z1089 18)⟩,⟨(R Z1388 u95 95),(R u119 Z2632 119),Z4156,(R Z1388 u95 95)⟩,⟨Z1536,Z2990,Z1536,Z1536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1546,Z2997,(R u65 Z24 65)⟩,⟨(R u80 Z820 80),(R u98 Z1937 98),Z3794,(R u80 Z820 80)⟩,⟨(R u82 Z1113 82),Z2252,(R Z4024 u23 23),(R u82 Z1113 82)⟩,⟨Z1394,(R Z2670 u56 56),(R Z4164 u56 56),Z1394⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1730 98),(R (R Z3120 u123 123) u128 128),(R u65 Z227 65)⟩,⟨(R u82 Z914 82),Z2077,(R (R Z3914 u8 8) u56 56),(R u82 Z914 82)⟩,⟨Z1224,(R u48 Z2330 48),Z4044,Z1224⟩,⟨Z1426,(R u119 Z2730 119),Z1426,Z1426⟩⟩,⟨⟨(R u65 Z452 65),(R Z1795 u103 103),Z3317,(R u65 Z452 65)⟩,⟨(R u18 Z982 18),(R u34 Z2119 34),Z3942,(R u18 Z982 18)⟩,⟨Z1273,Z2365,Z4071,Z1273⟩,⟨Z1452,Z2802,Z1452,Z1452⟩⟩,⟨⟨(R (R (R Z590 u11 11) u16 16) u140 140),(R u39 Z1854 39),Z3546,(R (R (R Z590 u11 11) u16 16) u140 140)⟩,⟨Z1057,Z2200,Z3992,Z1057⟩,⟨(R u82 Z1329 82),(R u34 (R u18 Z2560 18) 34),Z4122,(R u82 Z1329 82)⟩,⟨Z1512,Z2948,Z1512,Z1512⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),Z3016,(R u65 Z28 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 (R u7 Z1962 7) 39),Z3817,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u119 Z1159 119),Z2259,(R Z4029 u23 23),(R u119 Z1159 119)⟩,⟨Z1400,Z2682,Z1400,Z1400⟩⟩,⟨⟨Z276,(R u98 Z1736 98),Z3194,Z276⟩,⟨(R (R Z940 u3 3) u23 23),Z2088,Z3918,(R (R Z940 u3 3) u23 23)⟩,⟨Z1235,Z2335,Z4050,Z1235⟩,⟨Z1430,(R Z2751 u125 125),Z1430,Z1430⟩⟩,⟨⟨Z541,(R u34 Z1802 34),Z3325,Z541⟩,⟨(R u82 Z998 82),(R u34 Z2134 34),Z3948,(R u82 Z998 82)⟩,⟨Z1282,(R Z2377 u112 112),(R Z4075 u56 56),Z1282⟩,⟨Z1478,(R u127 (R u119 Z2843 119) 127),Z1478,Z1478⟩⟩,⟨⟨(R u15 (R u13 Z619 13) 15),Z1886,Z3633,(R u15 (R u13 Z619 13) 15)⟩,⟨Z1069,(R (R Z2222 u111 111) u123 123),Z4005,Z1069⟩,⟨(R (R (R Z1363 u31 31) u59 59) u155 155),(R u98 (R u82 Z2586 82) 98),Z4131,(R (R (R Z1363 u31 31) u59 59) u155 155)⟩,⟨Z1516,(R (R Z2964 u123 123) u125 125),Z1516,Z1516⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u34 (R u1 Z1663 1) 34),Z3087,(R u65 Z32 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u48 (R u39 Z2013 39) 48),Z3849,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1182,(R u13 Z2283 13),(R Z4033 u23 23),Z1182⟩,⟨Z1406,Z2696,Z1406,Z1406⟩⟩,⟨⟨Z406,Z1746,(R (R (R Z3201 u61 61) u64 64) u190 190),Z406⟩,⟨Z961,Z2096,Z3924,Z961⟩,⟨Z1247,(R u48 Z2343 48),Z4058,Z1247⟩,⟨Z1437,Z2763,Z1437,Z1437⟩⟩,⟨⟨Z554,(R u98 Z1828 98),Z3488,Z554⟩,⟨(R u82 Z1010 82),(R u98 Z2154 98),Z3959,(R u82 Z1010 82)⟩,⟨(R u18 Z1293 18),(R (R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64) u176 176),Z4082,(R u18 Z1293 18)⟩,⟨(R (R (R Z1497 u77 77) u95 95) u125 125),(R u119 Z2892 119),(R (R (R Z1497 u77 77) u95 95) u125 125),(R (R (R Z1497 u77 77) u95 95) u125 125)⟩⟩,⟨⟨(R u15 (R u13 Z631 13) 15),(R u34 Z1906 34),Z3641,(R u15 (R u13 Z631 13) 15)⟩,⟨(R u18 Z1077 18),(R u48 Z2229 48),Z4014,(R u18 Z1077 18)⟩,⟨Z1370,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4150,Z1370⟩,⟨Z1530,Z2971,Z1530,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 (R u65 Z1692 65) 98),(R (R (R Z3096 u59 59) u64 64) u188 188),(R u65 Z130 65)⟩,⟨(R u82 Z903 82),Z2065,(R Z3895 u8 8),(R u82 Z903 82)⟩,⟨Z1213,(R (R (R Z2325 u77 77) u111 111) u125 125),Z4039,Z1213⟩,⟨Z1421,(R (R (R Z2722 u55 55) u61 61) u181 181),Z1421,Z1421⟩⟩,⟨⟨(R u1 Z426 1),(R Z1770 u3 3),(R (R Z3224 u125 125) u128 128),(R u1 Z426 1)⟩,⟨(R u18 Z971 18),Z2109,Z3935,(R u18 Z971 18)⟩,⟨Z1262,Z2361,Z4062,Z1262⟩,⟨Z1441,Z2787,Z1441,Z1441⟩⟩,⟨⟨(R Z561 u79 79),(R u98 Z1839 98),Z3496,(R Z561 u79 79)⟩,⟨Z1032,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3983,Z1032⟩,⟨(R u82 Z1316 82),Z2537,(R Z4096 u56 56),(R u82 Z1316 82)⟩,⟨Z1502,(R (R (R Z2934 u59 59) u61 61) u185 185),Z1502,Z1502⟩⟩,⟨⟨(R Z722 u77 77),(R u34 Z1917 34),Z3706,(R Z722 u77 77)⟩,⟨(R u18 Z1094 18),(R u48 Z2236 48),(R Z4019 u23 23),(R u18 Z1094 18)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u119 Z2633 119),Z4157,(R (R Z1389 u95 95) u123 123)⟩,⟨Z1539,Z2991,Z1539,Z1539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1551,Z2998,(R u65 Z25 65)⟩,⟨(R (R u80 (R Z826 u79 79) 80) u112 112),(R u98 Z1948 98),Z3799,(R (R u80 (R Z826 u79 79) 80) u112 112)⟩,⟨(R u82 Z1115 82),Z2253,(R Z4026 u23 23),(R u82 Z1115 82)⟩,⟨Z1395,(R Z2673 u56 56),Z1395,Z1395⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1731 98),(R Z3121 u123 123),(R u65 Z239 65)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2080,(R Z3915 u8 8),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1226,(R u48 Z2331 48),Z4045,Z1226⟩,⟨Z1427,Z2733,Z1427,Z1427⟩⟩,⟨⟨(R Z455 u77 77),Z1799,Z3318,(R Z455 u77 77)⟩,⟨(R u18 Z983 18),(R u34 Z2122 34),(R Z3943 u23 23),(R u18 Z983 18)⟩,⟨Z1274,Z2374,Z4072,Z1274⟩,⟨(R u13 Z1453 13),(R u127 (R u119 Z2834 119) 127),(R u13 Z1453 13),(R u13 Z1453 13)⟩⟩,⟨⟨(R u80 Z597 80),(R u39 Z1855 39),Z3559,(R u80 Z597 80)⟩,⟨Z1058,(R (R Z2217 u111 111) u123 123),Z3996,Z1058⟩,⟨(R u82 Z1332 82),(R u34 (R u18 Z2561 18) 34),Z4125,(R u82 Z1332 82)⟩,⟨Z1513,(R (R Z2959 u123 123) u125 125),Z1513,Z1513⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u80 Z1646 80),Z3017,(R u65 Z29 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 (R u7 Z1965 7) 39),Z3823,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u119 Z1162 119),(R Z2271 u112 112),(R (R Z4030 u23 23) u56 56),(R u119 Z1162 119)⟩,⟨Z1401,Z2690,Z1401,Z1401⟩⟩,⟨⟨Z293,(R u98 Z1739 98),(R (R (R Z3198 u61 61) u64 64) u190 190),Z293⟩,⟨Z948,Z2089,Z3921,Z948⟩,⟨Z1236,Z2337,Z4052,Z1236⟩,⟨Z1432,Z2753,Z1432,Z1432⟩⟩,⟨⟨Z542,(R u34 Z1810 34),Z3327,Z542⟩,⟨(R u82 Z1000 82),(R u98 Z2145 98),Z3951,(R u82 Z1000 82)⟩,⟨Z1285,(R Z2381 u112 112),Z4076,Z1285⟩,⟨(R (R Z1494 u77 77) u95 95),(R u127 (R u119 Z2847 119) 127),(R (R Z1494 u77 77) u95 95),(R (R Z1494 u77 77) u95 95)⟩⟩,⟨⟨(R u15 (R u13 Z621 13) 15),Z1898,Z3635,(R u15 (R u13 Z621 13) 15)⟩,⟨Z1072,Z2223,(R Z4009 u56 56),Z1072⟩,⟨(R (R (R (R Z1364 u11 11) u31 31) u59 59) u155 155),(R u98 (R u82 Z2587 82) 98),Z4132,(R (R (R (R Z1364 u11 11) u31 31) u59 59) u155 155)⟩,⟨Z1527,Z2965,Z1527,Z1527⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u34 (R u1 Z1666 1) 34),(R (R (R Z3092 u59 59) u64 64) u188 188),(R (R u65 Z34 65) u66 66)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u48 (R u39 Z2016 39) 48),Z3854,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R (R Z1205 u8 8) u23 23) u56 56),(R (R (R Z2297 u47 47) u61 61) u173 173),Z4034,(R (R (R Z1205 u8 8) u23 23) u56 56)⟩,⟨Z1407,Z2700,Z1407,Z1407⟩⟩,⟨⟨(R u13 (R u1 Z411 1) 13),(R u39 Z1751 39),Z3220,(R u13 (R u1 Z411 1) 13)⟩,⟨Z963,Z2102,Z3925,Z963⟩,⟨Z1248,(R u48 Z2344 48),Z4059,Z1248⟩,⟨Z1438,(R Z2776 u56 56),Z1438,Z1438⟩⟩,⟨⟨Z558,(R u98 Z1829 98),Z3489,Z558⟩,⟨(R u82 Z1011 82),(R u98 Z2157 98),Z3960,(R u82 Z1011 82)⟩,⟨(R u18 Z1303 18),(R (R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64) u176 176),Z4084,(R u18 Z1303 18)⟩,⟨(R (R (R Z1499 u77 77) u95 95) u125 125),(R Z2911 u128 128),(R (R (R Z1499 u77 77) u95 95) u125 125),(R (R (R Z1499 u77 77) u95 95) u125 125)⟩⟩,⟨⟨(R u15 (R u13 Z634 13) 15),(R u34 Z1910 34),Z3644,(R u15 (R u13 Z634 13) 15)⟩,⟨(R u18 Z1083 18),(R u48 Z2230 48),Z4016,(R u18 Z1083 18)⟩,⟨Z1375,(R (R (R Z2620 u55 55) u59 59) u179 179),Z4152,Z1375⟩,⟨Z1533,Z2978,Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),(R u98 (R u65 Z1694 65) 98),Z3112,(R Z139 u71 71)⟩,⟨(R u82 Z906 82),Z2067,(R (R Z3900 u8 8) u23 23),(R u82 Z906 82)⟩,⟨Z1214,(R (R (R Z2326 u77 77) u111 111) u125 125),Z4040,Z1214⟩,⟨Z1423,(R (R (R Z2726 u55 55) u61 61) u181 181),Z1423,Z1423⟩⟩,⟨⟨(R u65 Z441 65),Z1780,(R (R Z3225 u125 125) u128 128),(R u65 Z441 65)⟩,⟨(R u18 Z972 18),Z2112,(R Z3936 u56 56),(R u18 Z972 18)⟩,⟨Z1265,Z2362,Z4063,Z1265⟩,⟨Z1444,Z2788,Z1444,Z1444⟩⟩,⟨⟨(R Z563 u79 79),(R u98 Z1840 98),Z3505,(R Z563 u79 79)⟩,⟨(R (R Z1044 u5 5) u23 23),(R (R (R (R Z2193 u11 11) u47 47) u59 59) u171 171),Z3984,(R (R Z1044 u5 5) u23 23)⟩,⟨(R u82 Z1319 82),Z2539,Z4098,(R u82 Z1319 82)⟩,⟨Z1504,(R (R (R Z2935 u59 59) u61 61) u185 185),Z1504,Z1504⟩⟩,⟨⟨(R u80 Z814 80),(R u34 Z1922 34),Z3745,(R u80 Z814 80)⟩,⟨(R u82 Z1103 82),(R u48 Z2240 48),(R Z4020 u23 23),(R u82 Z1103 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2647,(R Z4158 u56 56),(R (R Z1390 u95 95) u123 123)⟩,⟨Z1541,Z2992,Z1541,Z1541⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),Z3004,(R u65 Z26 65)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1955,Z3800,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1120 82),Z2257,(R Z4027 u23 23),(R u82 Z1120 82)⟩,⟨Z1398,Z2678,Z1398,Z1398⟩⟩,⟨⟨(R (R Z244 u71 71) u77 77),(R u98 Z1732 98),(R (R Z3122 u123 123) u128 128),(R (R Z244 u71 71) u77 77)⟩,⟨Z917,Z2083,(R Z3916 u8 8),Z917⟩,⟨Z1227,(R u48 Z2332 48),(R Z4046 u56 56),Z1227⟩,⟨Z1428,(R u119 Z2739 119),Z1428,Z1428⟩⟩,⟨⟨Z486,(R u34 Z1800 34),Z3321,Z486⟩,⟨(R u18 Z985 18),(R u34 Z2125 34),Z3945,(R u18 Z985 18)⟩,⟨Z1277,Z2375,Z4073,Z1277⟩,⟨(R u13 Z1464 13),(R u127 (R u119 Z2837 119) 127),(R u13 Z1464 13),(R u13 Z1464 13)⟩⟩,⟨⟨(R u80 Z598 80),(R u39 Z1866 39),Z3613,(R u80 Z598 80)⟩,⟨Z1063,(R (R Z2219 u111 111) u123 123),Z3997,Z1063⟩,⟨Z1341,(R u98 (R u82 Z2577 82) 98),Z4127,Z1341⟩,⟨Z1514,(R (R Z2960 u123 123) u125 125),Z1514,Z1514⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u80 Z1649 80),Z3071,(R u65 Z30 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3847,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u119 Z1168 119),(R Z2275 u112 112),(R Z4031 u23 23),(R u119 Z1168 119)⟩,⟨Z1403,Z2691,Z1403,Z1403⟩⟩,⟨⟨(R Z298 u66 66),(R u98 Z1740 98),(R (R (R Z3199 u61 61) u64 64) u190 190),(R Z298 u66 66)⟩,⟨Z952,Z2091,(R Z3922 u23 23),Z952⟩,⟨Z1239,(R u48 Z2341 48),Z4055,Z1239⟩,⟨Z1433,Z2761,Z1433,Z1433⟩⟩,⟨⟨Z547,(R u98 Z1826 98),Z3328,Z547⟩,⟨(R u82 Z1007 82),(R u98 Z2148 98),(R Z3957 u56 56),(R u82 Z1007 82)⟩,⟨Z1286,(R u48 Z2446 48),Z4077,Z1286⟩,⟨(R (R Z1495 u95 95) u125 125),(R u127 (R u119 Z2850 119) 127),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u15 (R u13 Z622 13) 15),(R Z1901 u103 103),Z3637,(R u15 (R u13 Z622 13) 15)⟩,⟨Z1074,(R u48 Z2224 48),(R Z4010 u56 56),Z1074⟩,⟨(R (R (R (R Z1366 u11 11) u31 31) u59 59) u155 155),(R (R (R Z2615 u55 55) u59 59) u179 179),(R Z4145 u56 56),(R (R (R (R Z1366 u11 11) u31 31) u59 59) u155 155)⟩,⟨Z1528,Z2966,Z1528,Z1528⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u34 (R u1 Z1668 1) 34),(R (R (R Z3093 u59 59) u64 64) u188 188),(R u65 Z128 65)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2053,Z3866,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1210,Z2307,Z4035,Z1210⟩,⟨Z1412,Z2706,Z1412,Z1412⟩⟩,⟨⟨(R u13 (R u1 Z423 1) 13),(R u39 Z1752 39),Z3222,(R u13 (R u1 Z423 1) 13)⟩,⟨Z966,Z2103,Z3927,Z966⟩,⟨Z1251,(R u48 Z2345 48),Z4060,Z1251⟩,⟨Z1439,(R Z2779 u56 56),Z1439,Z1439⟩⟩,⟨⟨(R Z559 u79 79),(R u98 Z1836 98),Z3493,(R Z559 u79 79)⟩,⟨(R u82 Z1012 82),(R u98 Z2160 98),(R Z3981 u23 23),(R u82 Z1012 82)⟩,⟨(R u18 Z1305 18),(R (R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64) u176 176),Z4090,(R u18 Z1305 18)⟩,⟨Z1500,Z2912,Z1500,Z1500⟩⟩,⟨⟨(R u13 (R Z643 u5 5) 13),(R u34 Z1911 34),Z3665,(R u13 (R Z643 u5 5) 13)⟩,⟨(R u18 Z1087 18),Z2233,(R Z4017 u23 23),(R u18 Z1087 18)⟩,⟨Z1381,Z2623,(R Z4154 u56 56),Z1381⟩,⟨Z1535,Z2989,Z1535,Z1535⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),(R u98 (R u65 Z1695 65) 98),(R (R Z3118 u123 123) u128 128),(R Z191 u66 66)⟩,⟨(R u82 Z907 82),Z2070,(R Z3901 u8 8),(R u82 Z907 82)⟩,⟨Z1216,(R (R (R Z2328 u77 77) u111 111) u125 125),Z4042,Z1216⟩,⟨Z1424,(R u119 Z2727 119),Z1424,Z1424⟩⟩,⟨⟨(R u65 Z446 65),Z1781,(R (R Z3226 u125 125) u128 128),(R u65 Z446 65)⟩,⟨(R u18 Z974 18),Z2114,Z3937,(R u18 Z974 18)⟩,⟨Z1267,Z2363,Z4066,Z1267⟩,⟨Z1446,Z2793,Z1446,Z1446⟩⟩,⟨⟨Z565,(R u98 Z1841 98),Z3524,Z565⟩,⟨Z1051,(R (R (R (R Z2195 u11 11) u47 47) u59 59) u171 171),Z3985,Z1051⟩,⟨(R u82 Z1323 82),(R u34 (R u18 Z2551 18) 34),Z4100,(R u82 Z1323 82)⟩,⟨Z1507,(R (R (R Z2938 u59 59) u61 61) u185 185),Z1507,Z1507⟩⟩,⟨⟨(R u80 Z815 80),(R u98 Z1932 98),Z3747,(R u80 Z815 80)⟩,⟨(R u82 Z1107 82),(R u48 Z2241 48),(R Z4021 u23 23),(R u82 Z1107 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2655,(R Z4162 u56 56),(R (R Z1392 u95 95) u123 123)⟩,⟨Z1542,Z2994,Z1542,Z1542⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
