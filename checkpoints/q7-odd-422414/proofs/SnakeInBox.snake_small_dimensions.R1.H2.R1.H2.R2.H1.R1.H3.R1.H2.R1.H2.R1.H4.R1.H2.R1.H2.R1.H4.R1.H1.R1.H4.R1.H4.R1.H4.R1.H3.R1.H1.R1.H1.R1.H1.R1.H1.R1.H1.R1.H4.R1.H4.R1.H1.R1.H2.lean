import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s2575820 : Store4 := (node (node (node (node (node (lf 155655) (lf 1089973376418857106) (lf 62129454243913) (lf 3375473)) (node (lf 5570207763) (lf 139100906021037) (lf 70926084153425) (lf 1335324)) (node (lf 19193348110) (lf 7315628109) (lf 70926889492573) (lf 138550948364346)) (node (lf 102816082649227) (lf 16711885001) (lf 3440943) (lf 102816082649227))) (node (node (lf 4765048839) (lf 101717107957911) (lf 1080992019110232232) (lf 3187075)) (node (lf 46731190542357) (lf 1646787) (lf 1666395641519816786) (lf 12482723875)) (node (lf 1368103) (lf 5436448785) (lf 3129472) (lf 126458467762266)) (node (lf 15906250925) (lf 51133398294557) (lf 3522875) (lf 15906250925))) (node (node (lf 80396297311661228071944203) (lf 11511308765289616048152) (lf 1062978719843958954) (lf 3309953)) (node (lf 10330573011789929414664) (lf 5973286983) (lf 68727329415253) (lf 100067235512366)) (node (lf 6715398561535624495238) (lf 133605361361107) (lf 3547567) (lf 138553901154406)) (node (lf 26941189365777) (lf 14765719760) (lf 3490127) (lf 26941189365777))) (node (node (lf 3154255887) (lf 846779546229620890) (lf 139104127393965) (lf 229400)) (node (lf 120409073868939) (lf 58829040082955) (lf 70926621024313) (lf 12214640694)) (node (lf 15637749897) (lf 16443449557) (lf 3490079) (lf 15637749897)) (node (lf 32439150206995) (lf 57731273252903) (lf 3342691) (lf 32439150206995)))) (node (node (node (lf 1335431) (lf 4094107701) (lf 66528037642313) (lf 3482023)) (node (lf 3422773267) (lf 1548465) (lf 13577312604388730732592) (lf 1597468)) (node (lf 352291) (lf 14832771277) (lf 14020102025498824900668) (lf 15436636262)) (node (lf 8633913991695816810658) (lf 1558296054712647754) (lf 3244337) (lf 8633913991695816810658))) (node (node (lf 11208417415) (lf 101167352135830) (lf 59930564976683) (lf 3416479)) (node (lf 3691192343) (lf 1745097) (lf 134706483716307) (lf 14631067738)) (node (lf 30239724199943) (lf 62127843418129) (lf 1729453183732744304) (lf 136354072559706)) (node (lf 1433647) (lf 68725718491165) (lf 3178821) (lf 1433647))) (node (node (lf 13624500363) (lf 16711622825) (lf 68726792478797) (lf 1335312)) (node (lf 1269787) (lf 7047159881) (lf 112434676557187076642734132) (lf 119858445107246)) (node (lf 3825541159) (lf 133605361344659) (lf 3457297) (lf 138554169589866)) (node (lf 62125695688721) (lf 106994141352965631956762658) (lf 3539285) (lf 62125695688721))) (node (node (lf 95667109314694) (lf 102816283967642) (lf 1135039063399170220) (lf 12214255640)) (node (lf 119859250946186) (lf 58829979607051) (lf 13872496542763149099064) (lf 133053121708086)) (node (lf 58827026571307) (lf 14497235142) (lf 3227941) (lf 58827026571307)) (node (lf 63225878470707) (lf 1612345848116068390) (lf 3178857) (lf 63225878470707)))) (node (node (node (lf 1597579) (lf 31339772796967) (lf 136905372803303) (lf 3473779)) (node (lf 10403111059) (lf 614467) (lf 16175177937) (lf 16107044892)) (node (lf 1400995) (lf 5436432455) (lf 139104664527069) (lf 16107724912)) (node (lf 3288703019) (lf 121510733439131) (lf 3522869) (lf 3288703019))) (node (node (lf 13745036271623) (lf 31339772813337) (lf 1630362445917274154) (lf 3359103)) (node (lf 12282159239) (lf 6912811079) (lf 134156727894194) (lf 16107044899)) (node (lf 88858040197222780681601030) (lf 131955422757064) (lf 3227907) (lf 16107044965)) (node (lf 1360113478899384334) (lf 139103053766869) (lf 3293509) (lf 1360113478899384334))) (node (node (lf 24740957921293) (lf 1414163272303001642) (lf 110016824868412175078228012) (lf 1597456)) (node (lf 6107144219) (lf 14564335817) (lf 139104933028053) (lf 131953073193006)) (node (lf 7046897705) (lf 6241820755) (lf 3375385) (lf 136355683172466)) (node (lf 11879702697) (lf 1089999767919411362) (lf 3440987) (lf 11879702697))) (node (node (lf 44533509398543) (lf 33539064438813) (lf 1925351) (lf 14630469656)) (node (lf 10478020865789331144716) (lf 129207314768011) (lf 136905641107641) (lf 13087752250)) (node (lf 58827026554891) (lf 14094483606) (lf 3162407) (lf 58827026554891)) (node (lf 92487031301390908245950482) (lf 15638257831) (lf 3391851) (lf 92487031301390908245950482)))) (node (node (node (lf 1105927) (lf 1396146674501828630) (lf 136905372803241) (lf 3252619)) (node (lf 14161240211) (lf 1663171) (lf 132507057856721) (lf 11677319203)) (node (lf 1384611) (lf 183623811153934) (lf 139104597410012) (lf 16644595832)) (node (lf 11879686315) (lf 120960977617050) (lf 3211577) (lf 11879686315))) (node (node (lf 1138699) (lf 66524279136281) (lf 15906726059) (lf 3473791)) (node (lf 31337759301641) (lf 13490512007) (lf 2007157) (lf 16643981347)) (node (lf 127005875314855) (lf 12470404363979179180050) (lf 3350935) (lf 128658296356966)) (node (lf 11879702695) (lf 1135028616763703500) (lf 3293515) (lf 11879702695))) (node (node (lf 1171471) (lf 103916399648939) (lf 139104127639725) (lf 16107044880)) (node (lf 3959644171) (lf 1663051) (lf 138555110105300) (lf 102266795671606)) (node (lf 12416589993) (lf 14564368595) (lf 3359007) (lf 12416589993)) (node (lf 1080961229026328744) (lf 958565) (lf 3318163) (lf 1080961229026328744))) (node (node (lf 10035389090457605750796) (lf 68723570745373) (lf 1974385) (lf 16107044888)) (node (lf 1812127759) (lf 5436448843) (lf 136904768684216) (lf 128655343566906)) (node (lf 102816082665643) (lf 1549304248486494280) (lf 3244331) (lf 102816082665643)) (node (lf 133603213598867) (lf 15503777959) (lf 3244397) (lf 133603213598867))))) (node (node (node (node (lf 9518817198302440800262) (lf 3825639475) (lf 62129454243881) (lf 3408241)) (node (lf 1812127763) (lf 16980091053) (lf 70926083956785) (lf 11677319196)) (node (lf 19193315342) (lf 14027432139) (lf 70926889492541) (lf 14630469699)) (node (lf 129205167055019) (lf 16711885013) (lf 3457327) (lf 129205167055019))) (node (node (lf 79187223900077411688054791) (lf 101717107859607) (lf 1117020816129196200) (lf 3219847)) (node (lf 1237015) (lf 1679555) (lf 1666395641519816754) (lf 12483584058)) (node (lf 30239724216359) (lf 7583965257) (lf 8658067577) (lf 128657491050586)) (node (lf 15906349229) (lf 51133398229021) (lf 3277117) (lf 15906349229))) (node (node (lf 10403045515) (lf 12416639145) (lf 1941613) (lf 3342721)) (node (lf 10330573028832560988180) (lf 7047028807) (lf 68727329415221) (lf 102266258800686)) (node (lf 8486285992611741450374) (lf 16309248211) (lf 3383707) (lf 131957099724906)) (node (lf 62125695688749) (lf 1859683) (lf 3539279) (lf 62125695688749))) (node (node (lf 122891) (lf 103366643826858) (lf 1135039063399416012) (lf 286744)) (node (lf 102264984453258) (lf 7181393995) (lf 13872528070710125199448) (lf 126456051843126)) (node (lf 8560118009301034123400) (lf 16443482325) (lf 3522847) (lf 8560118009301034123400)) (node (lf 63225878454323) (lf 56631493189671) (lf 3408231) (lf 63225878454323)))) (node (node (node (lf 1597575) (lf 7852204085) (lf 66528037642281) (lf 3539313)) (node (lf 5570256915) (lf 1515697) (lf 13577380161132188794928) (lf 14630469660)) (node (lf 417827) (lf 15906513101) (lf 14020102025498824769596) (lf 15704342595)) (node (lf 8633859947400709554314) (lf 1558296054712647706) (lf 3162419) (lf 8633859947400709554314))) (node (node (lf 13355901063) (lf 101167352037526) (lf 58830516477995) (lf 3441021)) (node (lf 3691175955) (lf 1745101) (lf 134706483716275) (lf 15435874339)) (node (lf 56628540203047) (lf 62127843385361) (lf 3162371) (lf 138553095848026)) (node (lf 25841409253391) (lf 14832853205) (lf 3195205) (lf 25841409253391))) (node (node (lf 7453250302387237781643) (lf 136351858475176) (lf 68726792478765) (lf 11677319184)) (node (lf 1946378259) (lf 14027399367) (lf 139104933028083) (lf 11677769774)) (node (lf 7046766631) (lf 8929206032956583854226) (lf 3522833) (lf 133057014022256)) (node (lf 62125695639569) (lf 106994141370980030466244642) (lf 3277145) (lf 62125695639569))) (node (node (lf 9597698182) (lf 1548349) (lf 1974507) (lf 12482723864)) (node (lf 33537051025421) (lf 99740291233316286277107722) (lf 13872528070709319761976) (lf 136351656640566)) (node (lf 58827831877675) (lf 14497235094) (lf 3260709) (lf 58827831877675)) (node (lf 63225610002451) (lf 1612345298024710182) (lf 3228009) (lf 63225610002451)))) (node (node (node (lf 1335443) (lf 31339772698647) (lf 136904835915977) (lf 3506547)) (node (lf 12013723795) (lf 680003) (lf 16175177905) (lf 16241279004)) (node (lf 1466531) (lf 5436399631) (lf 139104664527037) (lf 16241279043)) (node (lf 7315234859) (lf 121510733373595) (lf 3424567) (lf 7315234859))) (node (node (lf 22541666230281) (lf 66524279136309) (lf 1630361895557480490) (lf 3383707)) (node (lf 100065692762246) (lf 6912794631) (lf 134156727763122) (lf 16107462768)) (node (lf 88859811120682653817520134) (lf 1728595) (lf 3260675) (lf 16241279077)) (node (lf 1360112928808026126) (lf 139103053766861) (lf 3342661) (lf 1360112928808026126))) (node (node (lf 42333143965709) (lf 1414163272303001626) (lf 110016824881924623227781164) (lf 14630469648)) (node (lf 50031738724379) (lf 15638077641) (lf 138555110105330) (lf 133052584837166)) (node (lf 11879653543) (lf 7852433491) (lf 3424537) (lf 138554706460786)) (node (lf 16174686383) (lf 827491) (lf 3473755) (lf 16174686383))) (node (node (lf 44531361882121) (lf 68723570860077) (lf 1925295) (lf 827416)) (node (lf 10478164980977407000588) (lf 1053962173263995074) (lf 136905574121688) (lf 119859250413626)) (node (lf 58827831861259) (lf 1777753) (lf 3211559) (lf 58827831861259)) (node (lf 102816619585683) (lf 128108608413863) (lf 3457387) (lf 102816619585683)))) (node (node (node (lf 4764803079) (lf 1396146674501730326) (lf 132506789159081) (lf 3375481)) (node (lf 14161436819) (lf 1728707) (lf 1085497268139327664) (lf 11678277678)) (node (lf 1417379) (lf 183623811121166) (lf 139104597409980) (lf 16912449603)) (node (lf 12684992683) (lf 120960977551514) (lf 3391803) (lf 12684992683))) (node (node (lf 2885902347) (lf 66524279119897) (lf 130307900137643) (lf 3506559)) (node (lf 48929945346057) (lf 15503777927) (lf 68727597867123) (lf 16644333688)) (node (lf 100617059360903) (lf 12470512450370236071954) (lf 3449251) (lf 131956831289446)) (node (lf 11745452199) (lf 1810649) (lf 3359055) (lf 11745452199))) (node (node (lf 1140973575) (lf 103916399648923) (lf 139104396091597) (lf 16241278992)) (node (lf 6107127819) (lf 6107537483) (lf 2039929) (lf 12214362166)) (node (lf 15637815465) (lf 14832804051) (lf 3408159) (lf 15637815465)) (node (lf 1466419) (lf 1892455) (lf 3514795) (lf 1466419))) (node (node (lf 10035389090457605750792) (lf 11658900734477227950124) (lf 70926084186217) (lf 16241279000)) (node (lf 157231907782670) (lf 6241755211) (lf 2072701) (lf 131953878499386)) (node (lf 129204361732267) (lf 1777877) (lf 3309867) (lf 129204361732267)) (node (lf 837769598262853778) (lf 1044962122311188646) (lf 3309933) (lf 837769598262853778))))) (node (node (node (node (lf 1138823) (lf 4094074931) (lf 66527500755017) (lf 3441009)) (node (lf 3422740499) (lf 138551150198956) (lf 13577380161132188991568) (lf 12214255644)) (node (lf 157231907782670) (lf 14832738507) (lf 68727329235005) (lf 14631329882)) (node (lf 129205167022219) (lf 16711885001) (lf 3506479) (lf 129205167022219))) (node (node (lf 10134610055) (lf 100617327796375) (lf 1925227) (lf 3375485)) (node (lf 1677910035) (lf 1745091) (lf 1666395641519685682) (lf 1597603)) (node (lf 56628003282983) (lf 5436416017) (lf 8658067569) (lf 131956025983066)) (node (lf 15906218125) (lf 68725718605853) (lf 3350935) (lf 15906218125))) (node (node (lf 11476885643) (lf 16711622839) (lf 68727060930667) (lf 196624)) (node (lf 10330573028832560988168) (lf 5973352521) (lf 68727597867093) (lf 11677491246)) (node (lf 1384489) (lf 14698569875) (lf 3424519) (lf 133056611369066)) (node (lf 26941189333009) (lf 63229100089443) (lf 3162451) (lf 26941189333009))) (node (node (lf 122887) (lf 103366643826842) (lf 1080994218401956012) (lf 1335320)) (node (lf 119857170497674) (lf 6107521035) (lf 13872528070710125199416) (lf 128655075131446)) (node (lf 1400875) (lf 14564352151) (lf 3178789) (lf 1400875)) (node (lf 63225475784723) (lf 1612345848116297798) (lf 3424615) (lf 63225475784723)))) (node (node (node (lf 1204363) (lf 93091568025198314593337364) (lf 108807456308923179341512744) (lf 3391859)) (node (lf 5570453523) (lf 12617973936) (lf 13577380161131920359472) (lf 15435874332)) (node (lf 811043) (lf 15906611405) (lf 14020102025498287898684) (lf 15705071722)) (node (lf 8633913991695749628042) (lf 1558296054712582170) (lf 3277107) (lf 8633913991695749628042))) (node (node (lf 13356032135) (lf 100617260679318) (lf 1630362445917470794) (lf 3473789)) (node (lf 3691175943) (lf 116561924391106) (lf 134706483585203) (lf 15436374118)) (node (lf 56628003266567) (lf 16174948557) (lf 3187075) (lf 15435874405)) (node (lf 1360113478899417126) (lf 14832853197) (lf 3227973) (lf 1360113478899417126))) (node (node (lf 1155085) (lf 1531963) (lf 68727060930637) (lf 12214255632)) (node (lf 1946378251) (lf 14564270279) (lf 136905641320661) (lf 126455514972206)) (node (lf 3825606697) (lf 1744981) (lf 3391763) (lf 136355548954736)) (node (lf 11215841098488869093392) (lf 1053968771877191842) (lf 3359067) (lf 11215841098488869093392))) (node (node (lf 11678113930) (lf 33539064504349) (lf 1974503) (lf 548888)) (node (lf 51131384569883) (lf 129207314784459) (lf 136905641238745) (lf 138550679928886)) (node (lf 32438747488267) (lf 118761350283414) (lf 3309861) (lf 32438747488267)) (node (lf 63225878437907) (lf 128108608643271) (lf 3309929) (lf 63225878437907)))) (node (node (node (lf 1597587) (lf 30239992635415) (lf 136904835915945) (lf 3539315)) (node (lf 14161207443) (lf 811075) (lf 16175145169) (lf 16643981340)) (node (lf 1859747) (lf 5033746447) (lf 139104664395965) (lf 16241942642)) (node (lf 4094042157) (lf 120410684874907) (lf 3506487) (lf 4094042157))) (node (node (lf 40133852274697) (lf 31339772715033) (lf 15906726115) (lf 3408255)) (node (lf 31337759301653) (lf 12027736542807803314182) (lf 1099011914909499570) (lf 16241279011)) (node (lf 100617059377319) (lf 63228026200147) (lf 3293443) (lf 16643981413)) (node (lf 97318524510375) (lf 16980353237) (lf 3211591) (lf 97318524510375))) (node (node (lf 13691363466) (lf 1414163272302936090) (lf 139104396091627) (lf 15435874320)) (node (lf 3959644179) (lf 15638143177) (lf 136355885498580) (lf 136351119769646)) (node (lf 12416524455) (lf 7852499029) (lf 3391773) (lf 138555109113976)) (node (lf 16174686381) (lf 860261) (lf 3490139) (lf 16174686381))) (node (node (lf 44533509398537) (lf 68723570860061) (lf 1892527) (lf 15435874328)) (node (lf 10478164998020038606868) (lf 1053954476615417994) (lf 136905574121656) (lf 12483076154)) (node (lf 90067113590792198824411146) (lf 66526426865689) (lf 3326247) (lf 90067113590792198824411146)) (node (lf 133603213631667) (lf 15504007367) (lf 3539307) (lf 133603213631667)))) (node (node (node (lf 2617368583) (lf 1396146124410372118) (lf 136904835670185) (lf 3424633)) (node (lf 15944596496403) (lf 1859779) (lf 1990771) (lf 12214255651)) (node (lf 1417385) (lf 183623408467982) (lf 139104597278908) (lf 16913031292)) (node (lf 15906218155) (lf 120410617757850) (lf 3473723) (lf 15906218155))) (node (node (lf 5033385995) (lf 66524279021593) (lf 15772442827) (lf 3539327)) (node (lf 48932092846089) (lf 1035937878814244998) (lf 66528306159701) (lf 16912449571)) (node (lf 127005875364007) (lf 14698586323) (lf 3482023) (lf 133056342933606)) (node (lf 792729753094504590) (lf 1810641) (lf 3408207) (lf 792729753094504590))) (node (node (lf 3154255887) (lf 103916399583387) (lf 139104396091565) (lf 16643981328)) (node (lf 6107389979) (lf 7181279307) (lf 66528306077785) (lf 13087719478)) (node (lf 12416524425) (lf 16443416787) (lf 3440927) (lf 12416524425)) (node (lf 32439284441139) (lf 57731273482311) (lf 3162467) (lf 32439284441139))) (node (node (lf 1204243) (lf 12685107373) (lf 62129722695761) (lf 16643981336)) (node (lf 157231907782670) (lf 6241787981) (lf 70926889558125) (lf 133053390143546)) (node (lf 102815948431499) (lf 1777865) (lf 3359023) (lf 102815948431499)) (node (lf 1089973376620322978) (lf 1908841) (lf 3342701) (lf 1089973376620322978))))) (node (node (node (node (lf 1204359) (lf 7852171315) (lf 66527500754985) (lf 3457393)) (node (lf 5570224147) (lf 1548473) (lf 13577380161132188991536) (lf 12482723868)) (node (lf 319523) (lf 15906480331) (lf 14020102025498824900700) (lf 15435874371)) (node (lf 6862972516324592599178) (lf 1794139) (lf 3522863) (lf 6862972516324592599178))) (node (node (lf 13355835527) (lf 101167352135846) (lf 59930565173291) (lf 3391869)) (node (lf 1677910023) (lf 1679561) (lf 1666395090623021106) (lf 14630469667)) (node (lf 56628540153895) (lf 7583965201) (lf 8658034801) (lf 133055537627226)) (node (lf 8707709976289488486540) (lf 68725718556701) (lf 3547567) (lf 8707709976289488486540))) (node (node (lf 13624369291) (lf 136901614297257) (lf 62129722712109) (lf 229392)) (node (lf 10330573028832560971784) (lf 7047094345) (lf 68727597867061) (lf 13087653934)) (node (lf 3288670247) (lf 16309182611) (lf 3391755) (lf 136355146301546)) (node (lf 62125695688745) (lf 106993846205060452603936802) (lf 3277139) (lf 62125695688745))) (node (node (lf 385039) (lf 103366643761306) (lf 1135037413930401964) (lf 11677319192)) (node (lf 119859250946194) (lf 7181262859) (lf 13872528070710125068344) (lf 131953610063926)) (node (lf 32438747504683) (lf 14161600663) (lf 3195173) (lf 32438747504683)) (node (lf 32439284424723) (lf 1612345848116297766) (lf 3457383) (lf 32439284424723)))) (node (node (node (lf 1335435) (lf 1499191) (lf 108807751488355205353373736) (lf 3424627)) (node (lf 82814444134824463330082835) (lf 581699) (lf 16175177961) (lf 15704342556)) (node (lf 1368227) (lf 8707854109071898132620) (lf 14020088509751603462204) (lf 16107044931)) (node (lf 1417261) (lf 1558295504352788506) (lf 3309875) (lf 1417261))) (node (node (lf 1122313) (lf 1515577) (lf 1630362445917470762) (lf 3539325)) (node (lf 12282159251) (lf 1630279) (lf 134156727894226) (lf 15704809578)) (node (lf 56628540137479) (lf 16174948553) (lf 3195139) (lf 15704342629)) (node (lf 1360113478899417102) (lf 16980353243) (lf 3260741) (lf 1360113478899417102))) (node (node (lf 15944059559947) (lf 33539064422427) (lf 68727060930605) (lf 12482723856)) (node (lf 3959660571) (lf 15638012103) (lf 139104664576213) (lf 128654538260526)) (node (lf 7046832169) (lf 5973385299) (lf 3424531) (lf 138554572243056)) (node (lf 11879702701) (lf 1089997568896155810) (lf 3391835) (lf 11879702701))) (node (node (lf 11678113926) (lf 68723570860085) (lf 1974447) (lf 1597464)) (node (lf 51129237020685) (lf 120410282221707) (lf 136905641238713) (lf 12482797626)) (node (lf 58827831894059) (lf 14497136790) (lf 3326245) (lf 58827831894059)) (node (lf 92484965266054652776169490) (lf 15638257863) (lf 3342697) (lf 92484965266054652776169490)))) (node (node (node (lf 873787397950750854) (lf 1396146674501828646) (lf 136905372803273) (lf 3342709)) (node (lf 12013756563) (lf 1630403) (lf 16175145137) (lf 16912449564)) (node (lf 10773348927599370633250) (lf 183623811153990) (lf 139104127525053) (lf 16643981379)) (node (lf 7315365933) (lf 120960977617098) (lf 3522871) (lf 7315365933))) (node (node (lf 11275411590) (lf 66524279136297) (lf 15906726091) (lf 3441023)) (node (lf 48929945346069) (lf 15503794375) (lf 133605831098546) (lf 16241680498)) (node (lf 100616656707719) (lf 63228026183699) (lf 3326211) (lf 16912449637)) (node (lf 11879702699) (lf 16980353229) (lf 3244363) (lf 11879702699))) (node (node (lf 13691617421) (lf 1414162721943142426) (lf 139104127639757) (lf 15704342544)) (node (lf 6107127827) (lf 8560262142083443769480) (lf 138554908754132) (lf 138550143057966)) (node (lf 15637749927) (lf 102762974726248130400632852) (lf 3522845) (lf 15637749927)) (node (lf 16174686377) (lf 893029) (lf 3539291) (lf 16174686377))) (node (node (lf 10035244958226898321416) (lf 68723570810909) (lf 131957100691630) (lf 15704342552)) (node (lf 10478164998020038606860) (lf 1679437) (lf 136905573990584) (lf 126456320278586)) (node (lf 90068884532266470469812234) (lf 66526426767385) (lf 3195179) (lf 90068884532266470469812234)) (node (lf 133602945163411) (lf 15504007335) (lf 3178861) (lf 133602945163411)))) (node (node (node (lf 4764917767) (lf 101717107957927) (lf 1117024664621465768) (lf 3449251)) (node (lf 29139004497941) (lf 11953940565911115726914) (lf 64329148555347) (lf 12215148598)) (node (lf 11544101026) (lf 1712209) (lf 139104060407996) (lf 14630559834)) (node (lf 12685025453) (lf 1810525) (lf 3506491) (lf 12685025453))) (node (node (lf 5033517067) (lf 11511025036863824265240) (lf 15772442795) (lf 3277185)) (node (lf 10330428896601853558792) (lf 1646665) (lf 66528306159669) (lf 16912769148)) (node (lf 127005875298439) (lf 16309199059) (lf 3514795) (lf 136354877866086)) (node (lf 1450033) (lf 1777873) (lf 3457359) (lf 1450033))) (node (node (lf 139279) (lf 102816351084699) (lf 132507057627309) (lf 16912449552)) (node (lf 120409073868947) (lf 58829979623499) (lf 70926621024345) (lf 119858981978166)) (node (lf 15637881001) (lf 14832836821) (lf 3473695) (lf 15637881001)) (node (lf 63225610018867) (lf 57731273482279) (lf 3309923) (lf 63225610018867))) (node (node (lf 3422724115) (lf 16980091067) (lf 70926084186161) (lf 16912449560)) (node (lf 19193348118) (lf 7315529805) (lf 70926889558077) (lf 136351925076026)) (node (lf 129205167038635) (lf 2040025) (lf 3408175) (lf 129205167038635)) (node (lf 1089971177395601554) (lf 66528037642343) (lf 3285391) (lf 1089971177395601554))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11423abc34306d1 0xa541f2445187ae 0x4341f34759851e 0x1740d7475b820e) (w 0x156631985588ebb 0x3fa3afc61f0b01 0x244132476181ba 0x1d9630f861c8ec7)) (q (w 0x187630e861f0c09 0x138a2bec6330af9 0x18ec290476787fe 0x15843b5c53f0ed3) (w 0x14823b7c1030edb 0x186c3b8c5430c62 0x16c42ec856c8ee7 0x139a3bac29f022e))) (q (q (w 0x14f42f344e78ee6 0x8a23bbc3eb0bcf 0x1dcc3b3477982aa 0x1df61a183968ef7) (w 0x158a3bfc6330c01 0x1e0e08087818a82 0x18023c2c16504cd 0x7d413147878afa)) (q (w 0x160c304855e8f13 0x1e3605182288f17 0x138a3c7c1210459 0x37408047918ee6) (w 0x1e560b781ae8f27 0x1e5e08981f9002d 0x7c42b286210b15 0x9bc284458b822e)))) (q (q (q (w 0x121a3ccc523098e 0xdba0e3c1c70816 0x121a3cdc2cb05a2 0x11141ff84eb0c3a) (w 0xfe41b7461d8a46 0x1e7e3c581008f3b 0x1e860cd819d0a35 0x157c29e85830361)) (q (w 0x18923d2c1030f47 0x18242df45438a86 0x17062ed85c08f4f 0x14ec2c947a98b0a) (w 0x17323d5c21b0a77 0x14fc2cf45cd8c66 0x1ebe314859a8f5b 0x1eb42ea47b18ab6))) (q (q (w 0x1c1435480168f5b 0x1ece2e686248d53 0x1ed635f871d002d 0x1a8e37886a3002d) (w 0x14823dbc5390b65 0xed415647b98c6e 0x14f42c147bb876e 0x3a400680e68f7b)) (q (w 0x4400a80e281cf 0xa6414d839681d3 0x1f060ed82528f7f 0x158410d853f0b29) (w 0x1f0e29d855c8b2b 0x1f1624685410c15 0x5a3e3c76d01f5 0x18e234fc6dd0d3e))))) (q (q (q (q (w 0x1f2629085830c12 0x15042c347cb8362 0x1f3e1d982ac8f9b 0x15823e8c6290c4d) (w 0x55c08f453f8a7e 0x166431185668fa7 0x73c08f47d5822e 0x1b5a3ebc6bf0dae)) (q (w 0xa7a3ebc7d703a2 0x1afc08f47d98b52 0x45c29c856e8d7f 0x15be04a83988a73) (w 0x99a3edc4cb09ed 0x98a3eec17d01c2 0x1f7e13e828d0332 0x1f4e08787d309f1))) (q (q (w 0x8b23f0c27f04c9 0xdc23f1c10f0226 0x12c23f2c2970536 0x150c2dd47e78996) (w 0x1fa60ed82648a87 0x173a3f5c6330b75 0x1f0c07d47ed8c52 0x1fc626584f28fdf)) (q (w 0xc6c3f9c7a70abd 0x3ee3d180fa8feb 0x19e22c9c75f0b25 0x13e23afc67f0a4a) (w 0x1fd408147a386fe 0x14f42af81028fef 0xffc1f445838b06 0x1a6c36380168ff3)))) (q (q (q (w 0x1f943f180168d37 0x50e08781428fc7 0x1fee37b80cf0d19 0x15862b085db0c75) (w 0x95229ec53d0c0d 0x92a3fec27502de 0x187c30747ff823a 0x5940ed82628c1f)) (q (w 0x164e2c981b29003 0x994134819b0315 0x2016310852a9007 0x201e08b80030aca) (w 0x1832404c16902e2 0x14ac001460d8c52 0x1f44301452b8a5a 0x180e11c87aa8a5b))) (q (q (w 0x166c3d5c6290afd 0x2036142828c9017 0x1b52407c11d03ae 0x1682408c6ff02de) (w 0x12ec28545418a82 0xf3e08a83ce8b43 0x6c2409c4430a11 0x1dfc2dd47878f0e)) (q (w 0x1dfe25c85188b77 0xe5c1d8c3b10f9d 0x20561b084d48f9f 0x8e405487ef0431) (w 0x1284221877e8fdf 0x205e06f83988eff 0x94a40cc6090be5 0x5bc218481b83d2)))))) (q (q (q (q (q (w 0x207e31485f0903b 0x942410c2430519 0x1eac2f848238a82 0x1eae1b1851e8be3) (w 0x209614c829b0739 0x16a42e2c6210b89 0x9a40888802904f 0x20a613f851c9007)) (q (w 0xe72415c4450a19 0x1114245482d8686 0x20c61dd836a905f 0x50a419c61f0bc9) (w 0xeb41cd47798ef2 0x20de1d682ac906b 0xab241cc3ad072d 0x2441b5483b86be))) (q (q (w 0x20c64188398907b 0xab241fc3050731 0xab2420c37b06fa 0xf041b783030596) (w 0x21161c282ac9087 0xab2423c1db0459 0x135c279484986b6 0x21361d588369097)) (q (w 0x10823bfc77f0859 0x213e27984f702be 0x161a428c8190861 0x1de411645878f8a) (w 0x19bc33280168ef3 0xc40285a88ccb 0xd401885a9853e 0x30c06280a1013a)))) (q (q (q (w 0x11d423983cc8f8b 0x7740f38806900b 0x215628a84d890a7 0xab208cc119002d) (w 0x7d41164857865e 0x216e0fa826890b3 0x146242ec27d04cd 0x1504129485f86c2)) (q (w 0x218e20e84f290c3 0xe6a432c34306d5 0x12ba433c3b305da 0xebc28e486986c6) (w 0x10741c084f290d7 0x13cc0af84f690db 0x1b0402e864c90df 0x20fe41f839c90e3))) (q (q (w 0x25c439c25b01c5 0x21de0fa84b690eb 0x40243cc6290ab5 0x139a43dc2530f62) (w 0x1fb431a487d8976 0x31243fc5210712 0x16a2440c033047a 0x952441c2db05ca)) (q (w 0xdfc1b548858f62 0xe5c02382f4910f 0x1f0c08148898732 0x12b426a488b8432) (w 0x119e1868466911b 0x173a447c4450859 0xe343b085cf90f2 0x18e4290487981ba))))) (q (q (q (q (w 0x2112449c6091123 0xcb442b48458706 0xb8c068838c90af 0x17cc30485d2912b) (w 0xb8c21983890be7 0x226606780fe912f 0x158629085610201 0x176c309489b80ce)) (q (w 0x12c244ec5d50942 0x1db407f489f83ea 0x228e02f876e9143 0x1b5a3e1c7c30431) (w 0x149c29186d108aa 0x229e0c2885a914b 0x1482454c1530285 0x22b631488ab8c6a))) (q (q (w 0x22c628488af8c4e 0x1dba459c3a50d05 0x18a431a48b580b2 0x22bc28346278c4e) (w 0x16ce2d9829e8c6b 0xf023b5c76b0ba9 0x126427948b7863e 0x22ee21a84ae9173)) (q (w 0x189e29086270a19 0x11ac45ec3310781 0x22ec1b183610556 0x230618f8316917f) (w 0x148412b85410c79 0x165e2d385969187 0x231629082190c7a 0xdaa313c2750c4d)))) (q (q (q (w 0x1472015c3690056 0x98c36148c78f76 0xda2464c26b04ea 0x181a465c02b057a) (w 0x224e24286079126 0xf02466c37f109d 0x22ec26c88cf86fe 0xab422b830d0616)) (q (w 0x50a45dc8bf0d8e 0x22fe11382290052 0x2346186830b0781 0xcfc1bf88d3855a) (w 0x18ec292852091ab 0x1b1c46a88ba8c77 0x1dce3b984ea9177 0x121446ac3270c95))) (q (q (w 0x148431886330c02 0x229422186d507fe 0x1b3445d86d10daa 0xffc1f248a588d6) (w 0x235e12182269177 0x8a246cc33f0559 0x11c445248db812a 0x16b62d6829e914b)) (q (w 0x9542cdc8ad0b35 0x237620884f2915b 0x199a46fc35d09e5 0x8aa470c6c10472) (w 0x132c28c48e3848a 0x239e1bf88ca91cb 0x37412b48e98d8e 0x1b5c3dd88e491d7))))))) (q (q (q (q (q (q (w 0x20e2472c6c70a4a 0x55c210483985da 0x192a477c4f911db 0x3741c648f180be) (w 0x16c62d8829e91e7 0x12ba47ac2390ee5 0x1d9c1f284b90786 0x18cc30f861b0bca)) (q (w 0xffc29386310c6e 0x23e626c84ae91ef 0x1b5429388f70a41 0x15d247bc6cd0da2) (w 0x8f4098829f0f6e 0x1d9c27583e7098a 0x18cc30f861b0bca 0x23d429086310c6e))) (q (q (w 0x149c36586990d8a 0x23e41e186d507fe 0x23dc15882b309f6 0xdcc33386cd0da2) (w 0x1b1c15682f71196 0xdcc3c8413191d2 0x1eec28c84b91196 0xffc29386c7114a)) (q (w 0x1b3436888e90daa 0x103a098c1310dae 0x52e1f283eb0296 0x4c22bac0d10d05) (w 0x157c080413188d6 0xc6c2f2c5bf0c12 0x209c14f463180be 0x17562ed85d48c67)))) (q (q (q (w 0x1b422edc0e10739 0x232a31bc6cd0ef6 0xaac19847678d8e 0x4c23dbc3c10f23) (w 0x94a098c76706f6 0xed428c459b8b36 0x209e135828c8ecf 0x4c247ac7bb0a31)) (q (w 0x4841f3413188e2 0x23ee478810091ef 0x34447ec05f0201 0x18f42d385630d06) (w 0x158e36485210c96 0xdbc2df82af0635 0x1dbc31c80a30c12 0x158a2dfc05f0a42))) (q (q (w 0x1b5231cc1310686 0x18e4472c8e50a4e 0x18e6452846b0da2 0xf3a452c24509ed) (w 0x4541e643cf853a 0x8060898200879b 0xf420a0c10f0281 0x44c0ff43d1822a)) (q (w 0xd2e14d834a83ff 0x6220c3c111030d 0x4440c541898222 0xaf614b82bc8317) (w 0x7ea0fec11303f9 0x4440c641fb8226 0xbd614c82f4831b 0x2012179c29905e5))))) (q (q (q (q (w 0xd8c42a4805822a 0x10361ea840c90ab 0xbaa15ac28f0569 0x4240bb42eb8522) (w 0x103e1ea840e82ef 0x7c2264c3d90991 0x42c0f741f18216 0x114e1eb845283df)) (q (w 0xcea19cc2930671 0x4240ba433b8526 0x4ce083813282eb 0xf1a1e4c10d0791) (w 0x4341e543c7821a 0x71e29381c68797 0x20222c5c10b0b15 0xa4444148098212))) (q (q (w 0x14d629a80029107 0xa29bc5370005 0x14c4001452f8a5e 0xe29980028a63) (w 0x102011c5450045 0x153404740418a8e 0x23e2a7808e8a67 0x45a2a2c565022d)) (q (w 0x15a408b45478ace 0x153e2b581168a9b 0x83208bc56d022d 0x16ac14f420d8b22) (w 0xa7e2d7829e8acb 0x14821abc5c906ad 0x18fc29445218c7a 0x15a632085288acf)))) (q (q (q (w 0x1552294c6430a51 0x18a402045558c52 0x14ce31485328083 0x8a2a9c61f0aa5) (w 0x187c04740238c3e 0x15263048548811f 0x155a2a5c5a70a95 0x169c10645578b4e)) (q (w 0x15ae31085dc841b 0x15da2b6c6210ae1 0x188c29745718c46 0x151e31185468a5f) (w 0x17aa2b2c6230ac9 0x186429845778c32 0x153630c854c8a63 0xa2c8c6190b59))) (q (q (w 0x17fc2a740038bfe 0xa7e2ff829e8a9f 0x14d22d3c5d90b71 0x17642d845358bb2) (w 0x14de2d285368b57 0x5a087c10f002d 0x44400b4115822a 0x44e08980168223)) (q (w 0x5a08dc11b002d 0x1adc00b45a58d5a 0x16be35980168b5b 0x5a2d8c681002d) (w 0x1abc00b45b98d76 0x5e32480168b93 0x47a004c009023d 0x4c08f400f801e)))))) (q (q (q (q (q (w 0x47e352811e8027 0xf1a1e4c2950791 0xa541e543c7852a 0xf261e983c88797) (w 0xf2a1e3c3d3078d 0xa741e643cb87a6 0x17761ae888c8bb3 0x169208ac29d0229)) (q (w 0x1c542d645a58e12 0x16be38885ae8b5b 0x16e22d8c6890b61 0x1c342e445b98e32) (w 0x5e32880168b93 0xf3425783611195 0x23622f5c6390d8e 0x125427945ff8d8e))) (q (q (w 0xab42ff85ea8c13 0x1fb42de45eb8d8e 0x17fe11081fa8b7b 0x18e436383cd095d) (w 0x3c00481128c33 0x238405488c48c3f 0xb8c1c746218d82 0x7d4361862381ba)) (q (w 0x76c3b485d50c42 0x1b1c1e684b10cce 0xccc36486390d9e 0x21fa310c6d50c32) (w 0xf041cf862985c6 0x17ac4278333065a 0x18641bf86390d9e 0x23d230cc6c90c42)))) (q (q (q (w 0x149c36b86d108b6 0x222a310c6c70a46 0x199c36080a900be 0x8bc0ed82450c96) (w 0x12c431086d509ee 0x186431c86c7079a 0x188436a837f0bd6 0x1dd230cc5eb0c32)) (q (w 0x62a310c405080e 0x2543bc463d808a 0x114072463f800e 0x66c0c5464184ca) (w 0x3404c88028c87 0x1946303848a8c93 0x1b0c06e805f10f5 0x192c0ed826b04fe))) (q (q (w 0xedc22d84b70a3e 0x148c29386d70da2 0x17ac36383cd0daa 0x402340c8e90c72) (w 0x17c1c786898b9e 0x9fc36180dd05c6 0xedc22d851f0c96 0x148c29386d70da2)) (q (w 0x17c34446a58daa 0xe24341864b01a2 0x1b2446782e3073e 0x1b4419683330d9e) (w 0x1a9426586d70a4a 0x18642b186810666 0x1b242f586390d9e 0x23e4439851e8c33))))) (q (q (q (q (w 0xc0c46784b7012e 0x20fc1cb82ef060e 0xeb415586c7079a 0x1a9606782528d03) (w 0x186431c83430d01 0x239436845eb8bd6 0x40a30cc30b065a 0x1ab6325868180be)) (q (w 0x9a413282ef0c85 0xd6c43446438736 0x12c41ae84b68d5f 0x1b5c29186d48d67) (w 0xc7235bc4cf099a 0x11b436846bb8bca 0x2064401c88f0e13 0xf0c36b82e31122))) (q (q (w 0xed435786cf0d92 0x200c36b48698756 0x206421684430ece 0x200e17183c31122) (w 0xd842f5846d0f6d 0x222436488030f6f 0x1b1c15688690d9e 0x2242401c6390bd6)) (q (w 0x1b3c368888f1032 0x12bc43487b690e7 0x1b1c15685eb1006 0x173c1c747b78c72) (w 0x14740d184649007 0x1eda3b3c76710d3 0x1ede36382ad067e 0xc62266c4cd11b9)))) (q (q (q (w 0x225243dc31f11e2 0x14dc2f0487f874a 0x2434d488d8792 0x12ca46cc00f0026) (w 0x179418c48e98666 0x15d4478c05f0bcb 0x8e427345758c96 0x15d6171857491ff)) (q (w 0x240602f83270bc9 0x1a0c06889038e12 0x18e436782e30c96 0xa1c27b49058bd6) (w 0x242613f851e920f 0x1942413c22f104d 0xb644814651888a 0xd0c41f83970192))) (q (q (w 0x1b241d685eb0c96 0x89a3dbc7b7120a 0x133436a490382a6 0x1b5c29285230da2) (w 0x1332482c35f076a 0x148c36886d50706 0x11b43b3490b8a4a 0x1adc482890b0dae)) (q (w 0x17ac31c86c7055a 0x239438446398f6e 0x1edc31c85eb061a 0x1c2629387088d6f) (w 0x1c243b3c37f0da9 0x186435b83c10bd6 0xc6a2f5c7b70c72 0x220a02dc05b0566)))))))) (q (q (q (q (q (q (q (w 0xe2c1c68619866e 0x1ade15783168c73 0x1c261ad835f1195 0x142a3dbc6c7055a) (w 0x1ecc1c548e5915e 0x141c2a183168f67 0x1b3a2a1c44505c6 0xda4157854308e2)) (q (w 0xe7c36b84bb11aa 0x1b442f586d30daa 0xeac364835b06be 0x1edc36382ad076a) (w 0x213a2a1c7b708da 0x1b1c156836306be 0xfbc1b447b78a86 0xd6c1af87b709e6))) (q (q (w 0x150c36382ad06c6 0x23741ad88e68f6f 0xab41b1835f0f6e 0x23622a1c5430d8e) (w 0x1ecc28547b78492 0x24163d3831c8f67 0x2282485c5431179 0x28c1b7490d8146)) (q (w 0x1e360ed878c921f 0x1b1c156837b1215 0x244630684a09217 0x128430887a710f5) (w 0xd7428c86d70976 0x232c17183c50666 0x11b424886cf0d9a 0x17ac36986c708d6)))) (q (q (q (w 0x3442b046118782 0x1a0c48ac05f1227 0x246602f8560922f 0x150c36386110559) (w 0x1b1c156890b06f6 0x24434d46118daa 0xe64023836b0056 0x242e19e869b872e)) (q (w 0x21ea48dc0c91231 0xe6c16c87690b82 0x150c1e0864b1236 0x18da308c6110d92) (w 0x184231bc4bb08e2 0x184636382ad06f6 0x1a0c43dc0cf11f9 0x11343ba491b8c96))) (q (q (w 0xd74473444d889e 0xcc4236849509e6 0x1b1c15683830782 0x247624a88de889f) (w 0x21bc28c845911b1 0x150c227491f89a2 0x21a428c444f8c22 0x3241cd454389a2)) (q (w 0x134428c461185b2 0x2486199836a90d3 0x248e06883a50715 0xe2231fc09b0c7d) (w 0xabc1b8489d913a 0x249e26a8518924b 0xcea494c0590639 0x14e42fe46338c66))))) (q (q (q (q (w 0x217e1af885e8bfb 0x249a494c2af1251 0x534272485f90be 0x141a495c40b091a) (w 0x2541a5492d888a 0x12ba497c36f06d2 0xbd2498c4cf067e 0xccc2574933860e)) (q (w 0x24de157836e926b 0xbee18082fb0859 0x17e234dc3430d35 0xadc1b445778aee) (w 0x24e625d892c8bf3 0x24ee07082f10735 0x99249ec27f04cd 0x9a249fc51d095a))) (q (q (w 0x25c114494183fe 0x3243e049438122 0x19223e0c3990966 0x66431e46498136) (w 0x5fc133494584ca 0xcb4227494784fa 0x24ba4a4c3c1065e 0x24ba4a5c2a90596)) (q (w 0x24824a6c2a9056e 0xeb44a449218146 0x12924a7c44f0ac6 0x76c1cc89518666) (w 0x238447e82290192 0x183c29f80a3045e 0x1ee43b4876f10fa 0x1b5436b86d30976)))) (q (q (q (w 0x245c36448e180be 0xdcc32588e1122f 0x23864a783bb129e 0xdac4a7c1db12a1) (w 0x1b0c064895384ca 0x142c48d88fd04d6 0x183c3e8853f0146 0x1ee445587690ede)) (q (w 0x25241cf864b00be 0x1b4c25d88e106fa 0xe6a470c6d50dae 0x184418c491b85b2) (w 0x170429f805f11fa 0x238436883270ed2 0x158a308c64b122e 0x245e2278611075a))) (q (q (w 0xdd4193892b0899 0x9dc333864b0c6e 0x1a6436286cb0d06 0x224429e87b90eca) (w 0x1b3c2838917057e 0x18441cf850b1272 0x238436888ab0fa2 0x1b5c36986d50976)) (q (w 0x156c3f68922889b 0xda447e83330c23 0xf0436482cb01a2 0x18de2f5837d0d36) (w 0xdac470c0a30edd 0x17c31b83b90686 0xaa41be86830c96 0x1b5c22685eb054e)))))) (q (q (q (q (q (w 0x32429f88fa889b 0x249c183839b0ed2 0x249a31bc2ab089a 0x18dc2b148fb88b6) (w 0xc7c2df4637889e 0xdf448bc3c10c96 0x158a31bc6371257 0x113431b8563875e)) (q (w 0x25260fa82268c6f 0xc624aac5bf0c95 0x24ac2f549578fe6 0x113622685630c6e) (w 0xa322b1c2b906dd 0xb643bf4637848a 0x1dfe1cc839b0666 0x61a495c2010459))) (q (q (w 0xd8c4254187808a 0xaa420b884a92b3 0x257626b84f692b7 0x257e03d80bb0205) (w 0xa40aa82230281 0x147a0a0c36f07f6 0x1102111c4590502 0x219c22b851f04ba)) (q (w 0x25c0ff486785da 0x144c4b0c26304ce 0x28c35649638872 0xf3a356c2cf06de) (w 0xb4c425496588e2 0x1ab442549678552 0xeb422787690a7e 0x113436489170756)))) (q (q (q (w 0x1ab41d789168d5b 0x183c25046ad8d92 0xdfc35649178f72 0x91c27c46ad889a) (w 0x113a4b4c415048f 0x233a227c2a90556 0x16fa4b5c303060a 0x11ac368864b064e)) (q (w 0x1ade18f86b692db 0x22cc314849f0a0d 0x1b4c3b888730c4a 0x1b4422286ad05c6) (w 0x212c208896d0d9e 0x127e36b844f089a 0x212a439c2af125d 0x20cc43983e507fa))) (q (q (w 0x127c36683c50f72 0x25b436786d3070e 0x127e227844d0d5a 0x170446786b7125d) (w 0xb8c1c3844d0ed2 0x113c356896d0d9e 0x104c363849f0f76 0x230446746b7889a)) (q (w 0x25340a087bb055e 0xf441c387690b82 0x25b436782e30d8e 0x1adc27c849f0d5a) (w 0x15dc22946b7889a 0xbfc23e81930296 0xf942168433058e 0x1704419881f062e))))) (q (q (q (q (w 0x21cc3b487b91156 0x13ec35b86cd078a 0x1b3c171844f093e 0x113426d86cb12da) (w 0x52e36986ad070e 0x1132163c3350c31 0xda20a5c14b06fe 0x98a098c131059e)) (q (w 0x12da24fc1f502fe 0x68c28e43498692 0x186605480fe8aef 0x1ab61868307072d) (w 0x18a235bc1f504c9 0xf3636783cd126a 0xa32460c45d0a35 0x7d445f493584fa))) (q (q (w 0x17ac1c28954929b 0x235646a844d0296 0x141c221828b0935 0x13e425c87710c4a) (w 0x1b4442b841709e6 0xe1422786c711aa 0x1b5c226814b0bd6 0x1b5c45986c8889f)) (q (w 0x113c1cf869b089e 0x11340a585eb070a 0x113c26588a4889f 0x11340a585eb070a) (w 0x1b0c21f82688d37 0xe2c25880c901a6 0x1da446285d503b6 0xccc051869b0d82)))) (q (q (q (w 0x8bc167813106de 0xebc364868309ee 0x132c27982d30782 0x11340a585eb070a) (w 0x15ac2a2469b889e 0x1a6c1e646c38796 0x1b1c1e083af0d92 0x132c279841305a6)) (q (w 0x52c2f58385089e 0xb4c1e0839f089a 0xe1422784cb09e6 0x52e226814b0bd6) (w 0xf921e6c15b0841 0x1344427444d878a 0x116428d444f8552 0x150e2a182ac8d37))) (q (q (w 0xab2459c2d309e5 0x249a434c3b110d2 0x236246ac2ad08ae 0x49c1f349558506) (w 0x9fc1314407880e 0x25be182883a92db 0x25c61a380af06d5 0x236225ac2210969)) (q (w 0x7e4134497383ae 0xe342e7810492eb 0xc14424497781ba 0x25e6344838a9093) (w 0x23ea2c6c58d03dd 0xf2421948fb8556 0x25f6155846492f7 0x23523d6c7ad04a9))))))) (q (q (q (q (q (q (w 0x76c11348d58f76 0x26063dd88fa92ff 0x18e24b9c1d512e5 0x156c15982b10fda) (w 0xe9406888fd0c62 0x18e634c86cb0d06 0x192c4c1c0d11201 0xe143dd49858d06)) (q (w 0xeec22b8518930f 0x21ca276c84509da 0xed41c583330262 0x1b2427683c1073e) (w 0x2a444541318d8e 0xed424c851889db 0x13cc363885709a2 0x1266363885709a2))) (q (q (w 0x3444c4c68910fd 0x1a0c4c6c05f1317 0x1b4423586cf0c96 0x23ea4c7c14b0a4a) (w 0x1b1c1be88410bd6 0x52c36a85270da2 0x14444b9849a9323 0x264e1be87ba92e7)) (q (w 0x1b5c363837f1322 0x13ca4c8c6c9131e 0x21cc3f684cb0262 0x34408086310ab6) (w 0x1b3c325832700be 0x1a0c1da898505c6 0x263c36b89910782 0x25cc27941318d92)))) (q (q (q (w 0x1eec09886d1082e 0x1b5c4c883c10d8e 0x2252098c6c9131e 0x17c344c0d10d12) (w 0x11ac32586cf12e7 0x4c436a85270da2 0x26441e0839f0d06 0x1b4a098c14b0d92)) (q (w 0xd3432585eb0c72 0x11b442b832f0d9a 0x52c36385250da2 0x132c4594639863e) (w 0x247c43948b38bd6 0x192c06886310d9e 0xc7c4c2868305c6 0xefc45984990da2))) (q (q (w 0x4c436486390dae 0x1b3a24cc131077a 0x149c368846b0aea 0x4c418f84990daa) (w 0x2222098c6c90296 0x116c22a82ad06b2 0x15d60f488608933 0x217a31cc5230ecd)) (q (w 0xebc36385eb0932 0x1b5429386d106fa 0x52c31c86d706fe 0x1f4428744998262) (w 0x40c0ed88c90ab6 0x2a44458443033a 0x1edc14586c10936 0x13e425c822f048a))))) (q (q (q (q (w 0x192c333805f09e6 0x148c36886d5082e 0x1b5c15686830a4a 0xe7c1d783ab075a) (w 0x4c40a586c70782 0xeac48546398932 0x1b5c29286d110ae 0x1264098814b0d8e)) (q (w 0x92427c46cf8c72 0x11dc02284408ecf 0xd1420a80e3079e 0xe6c1cb895504fe) (w 0xcc446883030a3e 0x218645983af05a6 0xf4423b82af0281 0x147c05484590fee))) (q (q (w 0x9143db82870d82 0x1b1c459886109f2 0x17c3338639063e 0x4c436783af0c96) (w 0x22e443446c18932 0x215c196832f09a2 0x4c436386cf0d82 0x215a360c6390932)) (q (w 0x1b5c36883af1216 0x1b0436a85230a4e 0x4c40a586c70c72 0x68428d41318932) (w 0x12661b084d68297 0x34c1c5463989ea 0x1b1e25584408d83 0x9a2367c18104cd)))) (q (q (q (w 0x11408847b78306 0x218613a850c8fef 0x14d2434c2e30dbd 0x1a7a439c0d701b6) (w 0x22ce0048013001e 0x22e61b08359095d 0xe5a1afc35f106d 0x99241bc39b0132)) (q (w 0x1e5c1a448c983f2 0xdba485c6dd0d3e 0x25c131491f804e 0x344080495584ce) (w 0x263e1d88398930b 0x1dfa4c8c1210361 0x13ca3bfc81f0c1a 0x135c427495992b2))) (q (q (w 0x26463e68990932b 0x9a22c3c5870361 0x24c0894997844a 0x266e0fd84b69333) (w 0xaf24cec44b0a11 0xdc41b5899f859a 0x12da4d1c3451343 0xd0c4cd49a58686)) (q (w 0x26a60c08940934f 0x10c2405c80b04a1 0xadc15645f18be2 0x55410082289357) (w 0x201a0aac92b0286 0x12824d6c12d024a 0x72432749af878a 0xa541e988069363)))))) (q (q (q (q (q (w 0x26d60ea89349367 0x26de16a82cf06dd 0x135a4dcc0610361 0x69402549bb8a2a) (w 0x9c4cf41a5833a 0x6ca4cfc37106d6 0x177428d480b9016 0x26f613382650872)) (q (w 0x11924dfc4cb095d 0x2706146851b0342 0x6b4128812112fd 0x31a4bfc7cd0a82) (w 0x9bc12849c3813e 0x118428f426f83ba 0x211e0908846938b 0x4ca4e3c4450a11))) (q (q (w 0x201a297c52f0ae6 0x128a403c04f00a2 0x9640fd49c9878a 0x146428d83050882) (w 0xa6c42249cb88ae 0x12c4257809b1396 0x9fc28d49cb8996 0x1164140851a939b)) (q (w 0x272c43781fb0c3e 0x12c4257829b0136 0xc9c31849cb8996 0x160e2c181b2939f) (w 0x12324e8c0a90edd 0x1f240d949d3864e 0x2756033876e8f93 0x4ac3e549d78152)))) (q (q (q (w 0x20d6176883493b3 0x1a424edc2490011 0x14824eec6fb019e 0x14d42bd48239046) (w 0x242d649df82ea 0x73c00449e1801e 0x73c30f49e383a2 0x2435149e583a2)) (q (w 0x16f418c49e7801e 0x279e00989e68b7b 0x27a61c8835b0695 0x13522ddc5bb0631) (w 0x147c4f5c51b06c6 0x12c435984d893db 0x11644f582228d67 0xa044b042238502))) (q (q (w 0x1eae3d584d493d7 0x11924f7c7a1033a 0x146c0c5830d08de 0x14624f8c7a10a3a) (w 0x17741c885198aee 0x134e3d584d28aef 0xee23d5c8050961 0x108a4f9c8cf0fe2)) (q (w 0x11d44d049f5936e 0x14e42f083c893ef 0x27ee171831693f3 0xbd24fec3471341) (w 0x174a4ffc39d107e 0x24161c482af120a 0x992500c3071081 0x12ec3a24a0383fe))))) (q (q (q (q (w 0x197c25d865a940b 0x11ac23685d8940f 0x282e265851a9413 0x1192506c3c50dc5) (w 0x12e44744a0f861a 0xa9c15483b891d3 0x146c507851c9423 0xdac01580b2941f)) (q (w 0x13dc16a88ec9427 0xaa44774a1589ea 0x23be50a84d706c2 0xa3250bc3ff090d) (w 0x1eec28f4a1984fe 0x287602380e29437 0x287e24d846d0845 0xf02510c2491431))) (q (q (w 0xb8c1c64a2390ae 0x24bc00382bc944b 0x11144494a278696 0x5bc21748938a4a) (w 0xd401987749453 0x28b612289349457 0x1dde1e287771121 0x802517c24509f1)) (q (w 0x28ce2568a318136 0x1d223c8c2a90f21 0x28cc1144a3585c6 0x28de12288a506d6) (w 0x232a3bfc3af0efd 0xf9a51cc369059e 0xa0c1464a3b8bc6 0x24c1004a3d839e)))) (q (q (q (w 0x13e251fc22b044e 0x6c2520c369059e 0x33c3424a4387c2 0xd7e1be835e948b) (w 0x20121e8c29d07a1 0xd8c4dd4805853a 0x27a604c89e89377 0x212214cc29912dd)) (q (w 0x149441748498536 0x187e009861e905f 0x20aa2d0c5230b41 0xb444a5482b8a4a) (w 0x43608689b29297 0x22221c0c3811481 0xa4c319496f8f7e 0x26ce08489de8c67))) (q (q (w 0x1dea444c4731111 0x148c43e477b8a4e 0x26b608389ac90fb 0x210a310c3d50c41) (w 0x1403748438fca 0x47c30f406d80da 0x187e293893880df 0x26a2433c3b310cd)) (q (w 0xdfc4f94939801a 0x277e0ce84649353 0x38a4f9c7ff1269 0xf9a520c005000e) (w 0x1ffc1464a47878a 0x80400381429493 0x293615e836e9497 0x2856115813d1429))))))))) (q (q (q (q (q (q (q (q (w 0x8fe2a38599047d 0x16663a083ff0ea9 0xaa4155835b1179 0x1cf41ff8750917b) (w 0x3c00985a4949f 0x29460e881cf13c6 0x2400780130b71 0x5640e7824514a7)) (q (w 0x295e171843294ab 0x89a52cc35d06d5 0xb8c4ab4a5b826a 0x10c133495781fa) (w 0x297e10f826294bb 0x992530c1d51459 0xebc484463d8c7a 0x20860eb882094c7))) (q (q (w 0x10ca532c1f50d65 0xefc24d45f38be6 0x1acc09c85d894cf 0x8ec04f820c94d3) (w 0x117426988c0841b 0x20d4234844094d7 0x9e408b446985e2 0x25340a9894894db)) (q (w 0x1ed425d89e0929b 0x2400780130b72 0x29c602a81a694df 0x452539ca5f0379) (w 0x29d6004800f0026 0x3c53bc013021d 0x73c49a4a79823e 0x29f61ae84d694f7)))) (q (q (q (w 0x1d2a53fc3270cb5 0x1ca2540c74f0976 0x432541c695074a 0x12ec3754a8583d6) (w 0x2a260e8828c950f 0x11c0724a8b8492 0x2652546c95504ce 0xffc2724a8f86c6)) (q (w 0x111423986e49523 0x2a5604c84b69527 0x3d404e809f100d 0xd0c2574a9781ee) (w 0x2a6e1a1802a9533 0x2a7606680cb0a6d 0x2a7e01e804f01ed 0x176a550c4b91531))) (q (q (w 0x14b441745db85e2 0x2594220452d9056 0x2a8e048826892cb 0x7d44a480290451) (w 0x4dc0378228954b 0x27a428e4aa78052 0xb3441d4aa98bba 0x20ee1b583710fca)) (q (w 0x9f40bf87890445 0x27b44be84d48447 0xe4c546497d941e 0xb4c16884f88727) (w 0x2aae0fa84d6951b 0x2ab64be81a113d9 0x1ba557c0af0451 0x2ac6114822b0272))))) (q (q (q (q (w 0x168629188af0b41 0x22be1c588e90a15 0x1da43b885d50c4a 0x2ace31c8a2e91d3) (w 0x2c41154ab58832 0x126427c4137826e 0x92420a8ab789ea 0x2aee0f482189573)) (q (w 0x2400780130cc9 0x129430688aa8ccb 0x3c00485c8957b 0x5e44aa4abf8026) (w 0x4c00481109583 0x90c53a86b29587 0x33c3454ac5848a 0x2b260808793158f))) (q (q (w 0x17c60b785f10f29 0x124c28f83bb09f1 0x10ca24bc28d092e 0x20640d983eb062a) (w 0x9442ce87bd0bce 0x2afc1e2812b02de 0x11b423588d90b4a 0x279c13581e908de)) (q (w 0x1bc3f389e104fe 0x4c007800914ea 0x22ca18ac4970506 0x240878315044e) (w 0x47c007806f0026 0x157218ac4970506 0x33c34748d98c1e 0x1ebc128825302de)))) (q (q (q (w 0x13d2565cac90ab6 0x3745634acd8996 0x13e42898a66958f 0xc540eb841909ea) (w 0x125e1438315892e 0x126a533c4ef0a35 0x299c28f828b077a 0x288a24bc315092e)) (q (w 0x211427984d10a22 0x125c22e811f08b6 0x231a533c3150492 0x299c2778417050e) (w 0x92424b845d023e 0xb8c43c4315862a 0x21e62378130892f 0x1b920c6c18d14e1))) (q (q (w 0x1a1a463c6d902de 0x2a433a4a6781a2 0x1e4a567c12b14e3 0x5a568c1af0f16) (w 0x242d24ad3801e 0x27822d2c00f0026 0x4ac3d249e18026 0x1bdc054805d15ab)) (q (w 0xc6256bc66b0c9e 0x195a3d4c1af0f52 0x1745684ad980ba 0x1bac095873e95a3) (w 0x2b7602e879295b7 0x20c256fc16f15a1 0xb543ab4ae18686 0xb443ab4ae3859e)))))) (q (q (q (q (q (w 0xfb451c4ae58596 0xab414c86af0eae 0x20fc412882d15c6 0x224214cc3430732) (w 0x19c18e4ae78a4a 0x2bae067861895d3 0x1d9a576c245044d 0x19c3d24aef882a)) (q (w 0x40a579c1bf15e3 0x11145144af580ce 0xa6c15288f895ef 0x5f43c44af9853a) (w 0x11cc0c34afb84fa 0xdaa0c3c44110ce 0xc9c32848678126 0x1eb41c64afd8a4a))) (q (q (w 0x2bfe2ac85508f5b 0x1292580c05d0201 0xccc25047e98fd2 0x2c1605180be9607) (w 0x14aa583c819085d 0x104427a40d981b2 0x11145838ae69613 0x2c2e31083e6960f)) (q (w 0x872586c31107c9 0x10a41c64b0f8242 0x12e43d944298a1a 0x1fb445747b38666) (w 0x1ec408248af8fa2 0x2b9a589c2551623 0x2b42954b158a7a 0x2c662e78894962f)))) (q (q (q (w 0x14721a9c3530991 0xb6448044c98996 0x2c7606789189637 0x2baa58fc78111f9) (w 0x2b40814b218a7e 0xfac161840e9647 0x35406c4b2587ce 0x3660558b1681ab)) (q (w 0x5b4094812310a5 0x5bc4114b1782ce 0x26e609589b89047 0xd4e2518353094d) (w 0x14e42b58617078e 0xec428e4b278a8a 0x2cae04d81fa9653 0x2cb623883d107f5))) (q (q (w 0x23ca3c5c78b035d 0xf145834b2f85c6 0x1e363c68252960f 0xf32598c4b90ef5) (w 0xf363ed8acd05aa 0x10ca2fec5fd08a5 0x2c92599c8ab103e 0x19c3c94b358bde)) (q (w 0x2ce601a807a966f 0x20721a4c1f70691 0x4d451f481d85c6 0x6c40908a3e9677) (w 0x2cfe3c08b36967b 0x2d0634984bb0d2d 0x1e925a1c8af0ab5 0x27540984b4580ba))))) (q (q (q (q (w 0x2d2620e84f8968f 0x66442e4b4b855a 0x19c0984b4d926a 0x2d461b18aaa969f) (w 0x2b0a5a9c9bb09ed 0x2552561c11f001e 0x2d560ff800d0316 0x24ca31ec63d04c5)) (q (w 0x89a21dc0490876 0x28c4ea4933821e 0x2d66033831a96af 0x1c925adc04301c9) (w 0x6ba5aec69101a2 0x2644115479f8f3e 0x2d7e3c089849323 0x1dbc29080a31321))) (q (q (w 0x2d863c688989323 0x26425b1c1db0b35 0x1744c84b6580ce 0x2da609c8a3e96cf) (w 0xc625b5c16f1159 0x104427c4b6d863e 0x2dbe03788be8823 0x2dc6002800701c9)) (q (w 0x58c20a84190e75 0x2b4a0b1c1210256 0x13da569c0090026 0x44c4994b7389a2) (w 0x204640887469267 0x2dd614782910d75 0x13da2c9c5930439 0xb1c1c54b779556)))) (q (q (q (w 0x4c2d84b79871a 0x16ba2d8c00f0012 0x2dee00780090026 0x1c7c35387030ee9) (w 0x1cc438787748d4f 0x2cac25847038d62 0x2d2a5bec4af1657 0x2641324b4b889e)) (q (w 0x9063ea824096ff 0x23ca3eac16f11d5 0x2b0a2f9c16f0be6 0x4ac52348eb8332) (w 0x25f40eb806e9703 0xa0c5354b8384fe 0x2e1e0678100970b 0x26125afcb5f0bad))) (q (q (w 0xc543a34b8980ce 0x260a5c5c7490e86 0x2b7432b498385c6 0x19c5644add8df2) (w 0x1d0c5488746971b 0xa0c53a4b8f8e72 0x2e4e1418a529723 0x1ff21b6c4a906d9)) (q (w 0x5bc3a14b95819e 0x1e4c3804b978df6 0x202e0b7880a9733 0x191a4d8c9b10df5) (w 0x7245cdc64f019e 0x2b743914b9d93ba 0x2e7e0ed896c95bb 0x2262486c0c91219))))))) (q (q (q (q (q (q (w 0x7541464ba18146 0x3c00486a89747 0x41c2974ba58026 0x72424681b10816) (w 0x2d960df8b648a5f 0x152c4af4ba7851a 0x28c5a3495f8f02 0x1bc561896c968f)) (q (w 0x175c3c080fe9753 0x2de05b80f49757 0x194a5c4cb890d2d 0x7240d84bad80c2) (w 0x2eb63928653175a 0x2ebe08085cf1449 0x127a5d8c06f0fcd 0xb44d0449f84fa))) (q (q (w 0xdc25d9c22b06e2 0x23e21fcc22b07f2 0x10f41cb4bb59172 0x13641b08756976f) (w 0xd0c35984b307ea 0xaac1b1896e9773 0x2e64395436389b2 0x2eee0378ac49733)) (q (w 0x235a5dec0dd0e55 0xfdc2ec4a6994d2 0x21641228a65177f 0x4525e0c1f50452) (w 0x2aca5e1c0af0162 0x19c3e54ab3848a 0x1d3c43e874a8f97 0x1c040b78748978b)))) (q (q (q (w 0x24ac0168154978f 0x5561b5836f0c7e 0x24ae1228a6116dd 0x2ad2530cbc50e99) (w 0xa0c5d14ab58486 0x126c3cd8a1a96df 0x1de25d1c45d03aa 0x2e8a3bcc06f0012)) (q (w 0x27d43f287790506 0x2dc25d1c46d062a 0x2453b4bc58722 0x283a53bc00f023e) (w 0xd94257414b8296 0x147a5e4c4cb0fb6 0x1a6a5e5cb91086a 0xffc3b9469b8506))) (q (q (w 0x22fc0a9828c979b 0xd744b74bcf844e 0x147428f84d508c2 0x1164269869a97a3) (w 0x296426a44d38506 0x2a940884a59902a 0x2b0c14d863f0486 0x11dc24f843f10ee)) (q (w 0x1e240fa8265008a 0x2f140884bd384fe 0x20ec28e4bc59212 0x54c037483b94b2) (w 0x2f5650c82290456 0x28625ebc2430ef1 0x3741294bd9845e 0x67404c8bc497b7))))) (q (q (q (q (w 0x2bec3c4887704ca 0x76204cc27f03ea 0x3443794bc58342 0x1742b04bdd8d0e) (w 0x2f7e22189648ac3 0x181e0e4860713a5 0x2e1a016c02d0285 0x1804246414380ba)) (q (w 0x22fc5258a3e97c3 0x19642228a169497 0x27225f1c65f0cae 0x27263a587431502) (w 0x271a502c4451409 0x1d0439e87390976 0x2343194be58e76 0x22643b0868a97cf))) (q (q (w 0x2fae222863497d3 0x1aca5f6c46d0cf1 0xfde0fa894907ee 0x1c925f7c1c90f3d) (w 0x12ec3bd4bf19056 0x1a2c40e868e97e7 0x2be408d8bba97eb 0x196a5ddc243048a)) (q (w 0xc545c24bf780c2 0x1d8e0498762970b 0x2ad250bc527142d 0xd6445e4ab5862a) (w 0x2c5e0858b16917b 0x214a2fec3d70bf9 0xe4c13348538216 0x259e16889668727)))) (q (q (q (w 0x61a328c5250ca1 0x272439d418788ae 0x67456149c98e9a 0x2fee5eb8bd497f3) (w 0x11b45fd811d1745 0x8a45188bb297f7 0x2e145ebcbd71463 0x90c50c4bfb97f6)) (q (w 0x187c076850897fb 0xa1c11440ed888a 0x2ffe0fa861f84ca 0x2fe40ce8b8317f9) (w 0x9fc4f6893d04ca 0x2ff63c883c09707 0xebc435881509aa 0x2645df822c9803))) (q (q (w 0xebc07280150122 0x1140c5819d1212 0x9fc0fa878904ca 0xe5c0fb8a1c977f) (w 0x1b02601c4b70732 0xe7c45b4c058b9e 0x301e14d84ae916f 0x2e5c604c1c90cad)) (q (w 0x1ef43ca4c0b82de 0x1d4c3a5874515ce 0xe943434c0d8dfa 0x21f42cc4c0f8de6) (w 0x1744c24c118ee6 0x197c39586971827 0x1c9c6098692982b 0x9f45294c178cb6)))))) (q (q (q (q (q (w 0x306e13e89e09833 0x3c009810f15d9 0x307608f806f0012 0x2b2260fc15b1565) (w 0x285a610c7690a7e 0xf4c4fc4c23888a 0x111457b81c70f32 0x30961fb894c93f3)) (q (w 0x1e6404483d30b15 0x208c0b7825515ee 0x7440984089888a 0xe001858c8f33) (w 0x16363b98c11149d 0x208e3a0827517c9 0x2bde3fd89190ca9 0x1982608c4730261))) (q (q (w 0x1982613c645163a 0x16345304c2984ea 0x224c45b882a8b1b 0x298619585aa916f) (w 0x11ac615c5d914c9 0x111456c8990985b 0x30be3b88601090e 0x1952618cb670cb9)) (q (w 0x2d9c5f14c3396ce 0x1dc43008c311866 0x23de47b822697c7 0x6fc1458be30261) (w 0x281c4e386569863 0x8a2619c1c90cbe 0x19640ed805d11c2 0x18945f18c331392)))) (q (q (q (w 0x30ce455860d0ee2 0x30cc3a681c90cb9 0x2f8e5f1828d04d6 0x1a3402e80ed0201) (w 0xffc26e87390caa 0x281427244dd949e 0x186c30084dd090e 0x1da429f87710c4a)) (q (w 0x16644e9865e89bb 0x13763b8860109ba 0x17448b89210edd 0x1d0c39d8659078a) (w 0x2a42490c74b1502 0x13740e48655140e 0x163430d83731242 0x2bf226ec22f0ee2))) (q (q (w 0x1d1c32e89218392 0x13743aa874d140b 0x13760988c3117c6 0x40c03d80b909d5) (w 0x1e042a5895f0eca 0xc9c4e9860b0c0a 0x19ec32d8a4f12bf 0x11a45538932949f)) (q (w 0x9640f988bd0696 0x8a43f28bb30192 0x14fc05181010456 0x19c1e787690ede) (w 0x13745b28935051a 0x28c4a3877888d3 0x14fc08081030192 0x11a412180670ed2))))) (q (q (q (q (w 0x2f4271446989ba 0x152c3b2807b09ca 0xc9c4e9860b0c0a 0x11a62348130817b) (w 0x28ea26ec0670f8d 0x1b341d283ff115e 0x1b2436886d50dae 0x32407084dd0d06)) (q (w 0x1acc453826b0786 0x43c090828d0146 0x25246128aaf0452 0x30ac24f8ac5154a) (w 0x43e23481f515f2 0x201a234c3ff0179 0x3f403c805b0196 0x12fc3c0854b0fd6))) (q (q (w 0x123405e860b0c02 0x255a05ec05f064e 0x308c5bd448d81a2 0x7440df8a51157e) (w 0x29ec3b88601093f 0x1b5e45a81bc8d93 0x89c11582590146 0x2dec53789c68ef3)) (q (w 0x9ac3bc8135157e 0x1dc431286c9051a 0x60436b46c994f6 0x279405180b10226) (w 0x484113822b03e6 0x1d042cc83c507ce 0x1d4c38e874f0e92 0x98236bc7b91066)))) (q (q (q (w 0x1bc60c8229121a 0x96c1cd426183a2 0x4d41cf8a83044e 0xa341358c191056) (w 0x10bc16c816504c2 0x1d1c1e28445111e 0x1b243a8874d0e7e 0x18940878a7b0dae)) (q (w 0x986455881f0ee2 0x169224fc1cf093d 0x2dec53784e507fe 0x88448f806a8b4b) (w 0x9f442e82630086 0x180424f8a7302f2 0x5e413e858d06e6 0x98411782430b4a))) (q (q (w 0x1b2608787710c36 0xf9408182af121d 0x1d042cc8059078a 0x29cc3a9874f0e92) (w 0x9f40bc86c9039e 0x43c2c683730b4a 0x1dc430d85210f02 0x90c11787b91066)) (q (w 0x29c29846c984c2 0x15e408081030106 0x29cc01f817500b2 0x63c0bc888f085e) (w 0x294c60c83c5088a 0x1cfc33e874714aa 0x1ae438b87550e9a 0x98412186c90ea2)))))))) (q (q (q (q (q (q (q (w 0x14844558781103e 0x299408781a9049a 0x43e08784730bb2 0x5d66188be30261) (w 0x1f5c5bd8b15093d 0x9860e781d10352 0x127e37b88230d19 0x1b2637c88990d1d)) (q (w 0x19720bac26102e9 0x1d543a6874715fa 0xfa20bac1bf02ea 0x484112809b124a) (w 0x224a36bca3f0402 0xfa43b786c90626 0x8a411380a30242 0x14843c083ff0dae))) (q (q (w 0x2c2a189c7b91066 0x245c11383510242 0x112c1e281db03c6 0x1bec2d085090892) (w 0x1c3c54087431392 0x2f94189874b0d62 0x1ee4312860d1066 0xc4e13587711156)) (q (w 0x1ee441986d711ed 0x1d243a08599078a 0x1dd22ccc7530e9e 0x4841f384030802) (w 0x130417d816b147e 0x1424286842f0986 0xf1431285e71032 0x1d1c3b88ae7088a)))) (q (q (q (w 0x1cd43a6873f0dfe 0xc4c3a886b90e2e 0x43c146826b0b32 0x9d45a0417582ea) (w 0x12ec3a286fd116e 0x13942c683730c4a 0xdba189c7710c36 0x22ec1578b411742)) (q (w 0x1d4c3a48701078a 0x1e041ff84e50626 0x20cc3b8861b0a42 0x43c2c683730f72) (w 0x127a189c175045e 0x18d224fc7710c4a 0x188434884490752 0x1bec272837503c6))) (q (q (w 0x2a043a186791392 0x1d2c358870f0e9e 0x16940c7849f0626 0x22ac2c6861b0c1a) (w 0x90c117810f0ee2 0x130c3ba431382ea 0x218428482fb06aa 0x100c200869504ea)) (q (w 0x111439a87170d72 0x1dc4312818f078a 0x224a17dcae71032 0x206421682fb161a) (w 0x2b9c22283c50bce 0x1cfc37f874714a6 0xc4c3a887550e9a 0x5d608781750486))))) (q (q (q (q (w 0x143425c8a99181d 0x9ac04482fb8a12 0x71c0df81c3051a 0x22624e8445142e) (w 0x8ac05188990d2d 0x1e043e681ad0242 0x6b40e4865e835b 0x30ba0d6c701178e)) (q (w 0x83c0d680891812 0x14842a083ff0bb2 0x207c3b886250c02 0xcac0e640899156) (w 0x153408b85890b56 0x22dc1b98bcd029a 0x224c17e8285031e 0xf64415835507fe))) (q (q (w 0x11141358509098e 0x111450b81bf051a 0x2264067878c835b 0x70e29085410f02) (w 0x984146826b0d2e 0x70c34741cd8e02 0x1be4130828d04d6 0x22409881cd035a)) (q (w 0x189441987590eb6 0xffc3b887b90c02 0x25fa044c175021e 0x6b60b789f904e6) (w 0x6fc0d68a510261 0x1a320d6c6ab093a 0x12e454c8721074a 0xa34135882b0a12)))) (q (q (q (w 0x14f440c8625035a 0x2b9c22285210ee2 0x2243a086f70e72 0x2260ba810f0bb2) (w 0xe942848aa10e41 0x25fa0d6c27510c2 0x9d434841c382de 0x6fc13081310386)) (q (w 0x1bec29087430e9e 0x1a444ee8b60839b 0x1bec29085410f02 0x2240e6828d04d6) (w 0x76c4d24089821e 0xccc25a836a839b 0x12e454c86f31246 0x18142e6876509ca))) (q (q (w 0x187450b83730c02 0x98622283ff045e 0xbf626283a70a0d 0xe32189c32914c1) (w 0x16cc37980d105be 0x12e428283771532 0x17343b284e509d6 0xc4c24286010c0a)) (q (w 0x111413b81170a72 0x72c35086ef0dea 0x1a1c17e82fb04c2 0x11141ff822f0c9e) (w 0x90c4f3818f0cd6 0x43c04481750bb2 0x72c189811684c3 0x139426284c70c9e)))))) (q (q (q (q (q (w 0x14f43b28487090a 0x63c130862d0c56 0x1bd437786a113ce 0x224121822f021e) (w 0x1e4a0e5c44507fe 0x9d4345864700e2 0x2a641b98893116e 0x189424384e50972)) (q (w 0x2f3429e87810c36 0x72c57385210ee2 0x8bc0ba85d9088a 0x2da038c3ff0112) (w 0x3745f48275074a 0x12e454c87230d1e 0x1e042ab861b09ca 0x19dc2908771179a))) (q (q (w 0x43c2ec80710df2 0xffc044822f02ea 0x2de02f865e80e3 0x139425c8a991732) (w 0x14843b887810c36 0x43c2ec83ff00e2 0x1c6044822f02ea 0x1dc431281ad0d19)) (q (w 0x1d0437b8739088a 0x5d408785d900e2 0x2a641a1836280e3 0x34c21488ac8113) (w 0x9d40448725074a 0x1dc431287430e9e 0x1bec34888ab0fda 0x5d408785d900e2)))) (q (q (q (w 0x14245508a8280e3 0x189434a827510c2 0x1d1c22286ff0ee2 0x5d403887550e9a) (w 0x2d9a038c10f0bb2 0x22632781311362 0x5d64ee88fd0cb1 0x4020d6c5210f02)) (q (w 0x1e040338991173a 0x11cc0e5c1310a42 0x293a130c071021e 0x12ec50381c900ba) (w 0x1fec580865485bf 0x1e0416f84e507fe 0x30443b8861b0a42 0x984087822f00e2))) (q (q (w 0x197a130c10f035a 0x1a5c290878110f6 0x43c13082df8e02 0xffc303864e84c3) (w 0x32441842fb8dee 0x2b2408080a30686 0x14843c080670ede 0x210446542fb85f6)) (q (w 0x4c217ec3431072 0x1c4130847305f6 0x1c608781ad021e 0x1a543b6887b0cb9) (w 0x1c408782618dfe 0x3845a68ab080e3 0x1e741fc837b0696 0x7cc115813f0fc6))))) (q (q (q (q (w 0x1c44ea80a30452 0x3b4323410f8262 0x3b632d8657140e 0x3b40e48785035d) (w 0x1e0431281010192 0x19c29087710f9a 0x33429742fb850e 0x1f3430080a5014e)) (q (w 0x1dc43b78919064e 0x19fc033865f0a42 0x4c417d871b0d2e 0x11c41ed820f021e) (w 0x76c30f410f80e2 0x2d744188333094a 0x183405188fd0192 0x148445589d50f02))) (q (q (w 0x1d2c54086d10cb2 0x43e0388475021e 0x2ec33b42fb8396 0xc9c57e887d00f6) (w 0x4045ce80ed181a 0x1dc43c0854b0c4a 0xb7c4ea80670a42 0x4c417d822f08e2)) (q (w 0x2da205dc10f00e2 0x11d405d40ed8486 0x158432c40bb80e2 0x2ec23a813113ba) (w 0x2eea05dc071021e 0x2bc3598a7515f6 0x2f0453483f70162 0x22ba087c47103ea)))) (q (q (q (w 0x1ff40ed8723074a 0x1ebc13a80cf1596 0x2fd216fcac90ab6 0x207c16f868f088a) (w 0x1a9216fcac90ab6 0x43c0e542fb84ea 0x2c020e5c0710176 0x1ff42cf86590a7e)) (q (w 0x1bec348874313ba 0xcae02e879e8653 0x2f1c067865f0392 0xd563a787010d2e) (w 0x26c42388afd0df1 0xdc21bbc1310c9e 0xd8c11084af07ea 0x19c16f83431772))) (q (q (w 0x4c40e5837708e2 0xca403880bb021e 0x2ec087813108e2 0x11c4098835500e2) (w 0x11d403880bb021e 0x17e415640bb80e2 0x1d342388a04821f 0x2ec03887550daa)) (q (w 0x2eca038c07108ea 0x1dbc0518229129e 0x12ec455860d00ce 0x72e263820c8177) (w 0x29c0e581c51011 0x19ec34987450cb6 0x6cc05d87130e66 0x8ac13581db0242))))))) (q (q (q (q (q (q (w 0x28c041828d0452 0x26443b78101037e 0x1f343b4853f00ce 0x1c423581310a42) (w 0x21f41b989528177 0x215c24d41cb8976 0x20c442e833d17f2 0x27d40e58c1713c2)) (q (w 0x40405180c90fca 0xa2c14380670ede 0x14fc05d822f0486 0x4c4455860d0ed2) (w 0x12fc0f740bb80e2 0x163c19984a7122e 0x32406685351062 0x4040518083014e))) (q (q (w 0x30541e2805d0ede 0x1a5c3a9867f0cbe 0x1af438d87490e82 0x22ac29f860d0176) (w 0x93410781310ed2 0x292a041c07108d6 0x28c0aa40bb901e 0x14fc43e837315ea)) (q (w 0x1d120aac1310ed2 0x72e34986fd172a 0x150405d822f02aa 0x197a05dc1310a42) (w 0x2ec38086970286 0x11ac09887690a7e 0x7ba041c08300e2 0xf1425389170986)))) (q (q (q (w 0x163c41887470666 0x334394853508d6 0x29405380c9019e 0x1dbc08089850146) (w 0x22ac02e853f0c1a 0x1a5433e865d0ed2 0x1c5c35c8071041e 0x1cfc36a87510eaa)) (q (w 0x2e1c34b40838106 0x11b404140bb8e02 0x90c407408380e2 0x1a1c609864e8287) (w 0x14fc5c681558de6 0x1abc47c41ef8ed2 0x7bc1a18c03041b 0x30b4098846b0bb2))) (q (q (w 0x4ca041c08300e2 0x151c2c585730002 0xf5c51442df8216 0x8140a382df07a6) (w 0x1f5412a81b3032a 0x207c3de816f0f2a 0x3742ad855f0f5e 0x1c4236808285bf)) (q (w 0x2cea038c07108de 0x2aa441d40838486 0x11845fc896d0442 0x27b4556811d126a) (w 0xca613f8b8312fa 0x1a0c32583ff0179 0x1b1436686d30cce 0x1b4436a86cb0d32))))) (q (q (q (q (w 0x28c0ec814513aa 0x134c0df828b17aa 0x2ea205ec0710652 0x134c05e8a190486) (w 0x26205ec0710652 0x2f4c05e40998536 0x29ac5d440bd80e2 0x62a1aac27f1042)) (q (w 0x99425b80450132 0x11ac0fa87890bb2 0x1c413f80bd06aa 0x1c413f8aac8133) (w 0xd561d78bd0817b 0x2b04539804301ca 0x27b45d48b8317f2 0x9fc05e8a190486))) (q (q (w 0x264239809900e2 0x5e446b8ba8817b 0x2f40fa87890376 0x1c413f809908de) (w 0x5bc5ce88ac8133 0x2d5c5eb40bd8386 0x264098847709a6 0xebc60141c380e2)) (q (w 0xdde48188be86c7 0xd8a1ebc1db0fa9 0x11a437d43638686 0x2e9c09843f78dfe) (w 0x29d403784b087f3 0xfdc32744018d36 0xd8a1fbc66b1362 0xfda201c3af1796)))) (q (q (q (w 0x100c0338af71842 0xfe412184010972 0x70c04c813108ee 0x2f456e43f780e2) (w 0x2243b485210a7e 0x2262ec83630262 0x26c432783ff12bd 0x1bfc37d86f70cd6)) (q (w 0x2edc1b140bd80ce 0x30821fcc343075e 0x2f41fc840380ce 0xfdc13582870112) (w 0x1c40e180990262 0x129c42383ea8113 0xdac1b78333055e 0x70e02f865c817b))) (q (q (w 0x2afc4f08121148d 0x20cc1178a3d147e 0x20c1ff87b9179a 0x22457b807108e6) (w 0x98604c82610132 0x1a1c32789830de5 0x2b1c2cd43f78df2 0x12c450781db04d6)) (q (w 0x1dec11784b9147a 0x1c821fcc3f7179a 0x1ce434686551306 0x19744c187288853) (w 0xfe4224c7470d2a 0x26413083630852 0x1c404484730bb2 0x1bcc064877e84c3)))))) (q (q (q (q (q (w 0xf144c189191156 0x1bf437c86870c9e 0x264038808908e6 0x1fe404d878e87f3) (w 0xdbc45e82af0696 0x11a65f480a306d6 0x1e442428443124d 0x11a41d783c1063e)) (q (w 0x224429f88330a7a 0xffc1fc87690f72 0xfe6038826106e6 0x183441980a30179) (w 0x33c45587b91142 0x1d1c37f8695078a 0x26457b83f90ea2 0x9841b9808908e6))) (q (q (w 0x6f43d08a0e817b 0x8b414582870bba 0xabc3fc81210456 0x28c02c836b06de) (w 0x14fc4198be91592 0xdcc1fb87690f72 0x10a4224807108e6 0x26413080bd06c6)) (q (w 0x1c404484730bb2 0x2fea044c099035a 0xd8c0f740bd968e 0x1c423585d9017a) (w 0x11bc04c81310112 0xb7c59b40898112 0x2efc194409980ce 0x2f6038808908e2)))) (q (q (q (w 0x260c14183550de5 0x1be4343864f13ce 0x2e740d741ad8df6 0x148429f87cd0202) (w 0x4c4033816f0ed2 0x1a3c58e865683df 0x11c407681ad03de 0x6b605e80710112)) (q (w 0xe641cb80c91635 0x260c3798343075e 0x1bec37c86870c9e 0x9861d7839683df) (w 0xb7e5638bef0ca5 0xfd40238bc306e1 0xebc1b18399072e 0xb7c39243298686))) (q (q (w 0x19c24e816f0132 0x4cc2b685f68133 0x6c401084510816 0x59c16d89d30916) (w 0x240429e87bd0c62 0x157c0e4832715a2 0x1d0c3a3865701ba 0xca404c872315ba)) (q (w 0x4c40d6806703de 0xf6c27d820f017a 0x11d4038808908e2 0x266044846d0112) (w 0x98a05ec0a71539 0x2b0a099c227036a 0x1bc09941ad82f2 0x1d0a0dac1d10267))))) (q (q (q (q (w 0x7cc08841ef88e6 0x293216fc26704ca 0x26841a582a906b2 0xd5631f89a08653) (w 0x236a16fc6cf05bd 0x25c54a43598136 0xd8e1e28a56812f 0xb5a1fbc2f70f89)) (q (w 0x115c47a43f98776 0x2844476440b854e 0x12da214ca2f15da 0xb5a0fbc1f7068e) (w 0xe5a01bc41f006e 0xccc4d7441f85de 0xa6c14b83688893 0x11464b38330852f))) (q (q (w 0xe6a234c0af1345 0x205a177c2ef01c2 0x107c4b74485868a 0x121e183885e883f) (w 0xa5a24fc37d11a9 0x2a3c42744b586fe 0x21041a18838897f 0x1f12275c37b11aa)) (q (w 0xa5c4d545058aa6 0x27c51545078eae 0x239a286c0c3018a 0x13361bf84cd067e) (w 0x14be26589070991 0x266a2a3c2cb06d1 0x155e14e829b002a 0x158629385230e9d)))) (q (q (q (w 0x15b63a48a250e55 0x1c8a182c30505e5 0x941b7457397e2 0x260c32f4027804e) (w 0x16361998a128b13 0x2c42e484970d51 0x14943a644978146 0x3741c545998a46)) (q (w 0x1d842d2c5cf0b37 0xc9c2dd882e8b9b 0x17de05488a28b9f 0xb8c06982750f59) (w 0x1a2c22286268bf3 0x20aa302c5990e4a 0x18942188a25049e 0x1da43b888190baa))) (q (q (w 0x93e222852515ce 0x23a2303cb2f0e49 0x2d0a069c0d316c6 0x19c5658b3703b6) (w 0x1ff43d88ac88c3b 0x175a30fcac700ce 0x232c199838b167e 0xe7c50880dd08da)) (q (w 0x1a2a313c46f0262 0x4c431387230c3e 0x3054098462788de 0x28942eb878108de) (w 0x189c3a4872b177a 0x18a2313c46b073e 0x1dac2cd462b8666 0x1f2231fc3330c5b)))))))))) (q (q (q (w 0x169459b46838256 0x93a34cc3330b4b 0x93e348868f05c6 0xe7c127827501a5) (w 0x2072069c6270b32 0xe7c302424f9032 0x34e31380d30e46 0x2844238863f1195)) (q (w 0x34c3138599073e 0x18161a381fa81a7 0x1a2c31fcaeb0ce1 0x14843c080990dbe) (w 0x34e06986270b32 0x1d0c3488b970bf1 0x24c2ff45f9849a 0x239c3d9884e8bff))) (w 0x1a961cf8a1101ba 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1338782651207984607975840436797446),(4,11544100999),(7,11544101003),(9,11544101011),(11,80273610948624),(17,127242025229758921382625287),(19,14496686215),(21,14497235079),(22,1035937327380496551),(27,5030631862445675805811126671048838),(32,126033247002113479417102347),(45,1504258905759424519),(54,1425551),(55,12013895848),(56,138555109597312),(65,1089973376687399081),(68,136354878382208),(71,127242468005662085500534803),(75,133605830647955),(76,16644497536),(91,16912449551),(93,1288168044376326158),(94,123615100178951894835863575),(105,5111781311830104479823838317617211),(106,14351864159359312551942),(108,14351864157160289263626),(115,14631256219),(116,13087752347),(118,1089998115900416169),(125,1771099121151069306894),(134,29922832695026112912244742),(135,8523368656135651950786),(136,873792345753075846),(137,873796743799586950),(138,124804368777350),(139,14905419600110310195234),(140,873791246241448070),(141,873793445264703622),(143,13087637672),(152,1425454),(153,465521978842596042451436535976),(155,101167352062087),(160,70126220951342822276407470),(161,1135039609732260009),(165,9335151511563211866289),(170,1288149352678113327),(177,5050775606442694630595751628365863),(186,157246270423152),(187,10994736881380184383498),(195,626468692609219500911581560987),(196,1053944579064430763),(197,1053937981860438154),(198,4787228084062333391904306187575434),(210,8744666513181148037259),(214,102816082649256),(218,56826413432934087213310124),(225,16643981327),(227,13577348635934796931113),(229,94909606117824641413038127),(230,133605831172147),(247,131953140301930),(248,11289920813158069854226),(251,133605830877331),(253,102266796662930),(254,133053390700723),(255,133053122240658),(256,133053390676114),(262,9298276039463033086162),(273,9335169523209788121261),(287,247605237042488134778759692312),(288,297135834677144667480610062360),(291,1121523865061089449),(295,15680218910242854363183),(304,139102919475402),(311,11585118260682304167978),(331,1769667),(332,133606300934298),(335,14794739153262386675778),(346,1468229558448218118),(350,126457260597382),(355,284756435538809090376894529542),(367,58639839069354977142194310),(373,12175328519691929477130),(375,990912328303599755),(377,128657491853515),(378,128656552321162),(381,1414199006430904349),(382,8966176092193809825986),(386,128657693294795),(393,122407908650548009959440401),(394,16980582641),(404,8929260079446553149574),(405,216198623455821841),(412,1522266157712302098),(413,1522279351851835410),(420,1094498968963309715),(421,1089990970819895442),(425,921139219441970303187357696050),(426,8486326528305781694598),(427,130568268577384601418874900),(428,116010826260627),(431,121510733488322),(433,13355960682153648021546),(438,9039999095636198211734),(443,8486331036855090684078),(448,136903292166328),(457,995407130697097386),(472,1139532216458084546),(483,194620672491619),(484,194621209362531),(485,194621209395299),(486,76473745663680668939780273),(487,16242229475),(488,16242262243),(491,11585361481452877209647),(507,3122383375952297372136621685297776514333548554),(508,8560284660081580621960),(512,1139544862452703400),(513,119855357845551),(515,13208413748962376736809),(517,1139544861915586754),(518,13282160193960348811304),(519,13282196226605859799080),(520,1121528813870317752),(527,1053963273782313099),(532,5111783786803820740778642877374642),(541,15906463915),(548,13651540937845836177511),(550,13208386729564038815814),(551,9335174029561080512725),(552,9298280542513844068556),(553,13429788193594314162220),(563,1135037413930541228),(564,1035948323100582022),(578,120960977428627),(579,76473708765677925904785611),(582,3948013103322346209294),(587,579421831594915420737851064379),(588,138554908754137),(591,76473708765686172242051266),(602,2040003),(607,623997044361407791259945992392),(612,1139547611231649980),(614,9187573055922254708930),(617,1139547061408850093),(622,70371898507286),(627,576527280542253112),(629,76473708734152178757337282),(630,252231819058159630),(642,4694442991860514126867617576783566700420407306),(643,8966158071747785162956),(646,25577393810344079191474197003519500690074068238353),(652,139104597278893),(656,3539072),(660,1837539574789636208),(661,14351864145614343323654),(662,37783101309053563100954672),(663,1139547611231650008),(664,14647012050793696149510),(665,126033542186047456325828627),(666,14942159955973048975366),(667,15089733908562725388294),(668,15089887040847405711394),(669,3449143),(670,3481969),(671,3514655),(672,3547451),(673,626472924366164548418442690754),(674,14315123789751604543522),(675,118761350373577),(676,3481873),(677,3547409),(678,14647165183078376472610),(679,14794739135668052885538),(681,3449113),(682,3416349),(683,133603750527158),(684,3383583),(688,138554572284025),(689,118760745910407),(690,14499591248083033849922),(691,1801510777770672240),(692,1819525176280154224),(693,3187043),(694,104581381609640741120475162),(695,990912324880752787),(696,3219755),(697,940906974040123966614305194044),(698,15975398314778928013338),(699,76473708662090184122540187),(702,3383599),(705,211692274780913678),(707,316946806048744545341571121166),(708,9297717521632996319261),(709,282280554095039643588122443794),(710,118759470809171),(712,14647165200672710262850),(713,16624574905800796888285198),(714,1292563883072208918),(715,3547447),(716,136355549028477),(717,1558296054712647739),(720,563016481593065532),(722,414381199000559663),(723,3318091),(724,2028448957264014187361744988487686),(725,14942313105852063088706),(726,1089951383434608754),(727,1080944184179867760),(728,11544100892),(729,15052993570294320398402),(732,1116972981198831736),(733,202865264640014),(734,190770636734478),(735,118755846389777),(736,3514703),(738,3187027),(740,1053922586415644778),(742,414381199000559638),(743,37783101309043665348468750),(746,3514715),(748,15705358563),(749,1058466323049701515),(750,136355885244595),(754,43985431379982),(755,3481959),(757,133604085973038),(760,32644945066125572801159182),(761,32342381650910975959195695),(763,70372435370001),(764,594281945629620459927595606063),(766,307042983687456028022492430370),(767,102266997989527),(769,15532703475857474396182),(770,1094490720411500723),(771,104580938815667102796185659),(772,1121530463808848081),(774,3416435),(775,3449203),(776,1292601818639646749),(780,157233853972505),(782,330793344987911139304130238278346524188698),(783,8043343424918617710621),(784,2454431560583041301546289728946210),(785,1558304301049856059),(787,76171218961780544923779131),(788,576519582350270546),(789,950329897300754523),(790,576511335945879611),(792,43985162944529),(793,34458075586179676921987090),(794,576529479565672540),(795,136901815623856),(796,9298280542513307263160),(797,28723617905),(798,8633923006042299809964),(799,10552519444362613415965),(800,8043627195683594133650),(801,579422437386234018282077536410),(804,1053958323832209555),(808,563012083009585200),(818,11544100888),(832,19193315345),(833,4722830383870988599310),(836,481935743770664974),(844,950310105017442351),(845,139104597401773),(847,819735405792378934),(849,837749804301860922),(850,23021427557448230056221228121691771780320155107387),(851,539769061058762446553242501160),(854,130306826453197),(855,133605831188693),(857,1135043461848514738),(859,1094478076094898330),(861,40686628061198),(863,138550009200764),(864,12765561280206010277917),(865,282282369181081190045405478946),(867,74055672631994578025996458),(897,594245071879327059109264850984),(900,1035949424625909954),(939,133605361385670),(942,1360113478899417105),(943,138554572283928),(944,157236270161942),(945,103366643605651),(946,3449209),(947,136904768684201),(948,3506304),(950,2351232),(951,8590114830),(952,3383424),(953,576527279736946744),(955,4722884455657577693222),(957,544999334170386520),(958,133605428519114),(960,3547423),(961,29058351118),(963,1661854653933207566),(964,1094478076094898346),(965,1292559484488859662),(968,16107872465),(969,157236270161934),(970,11142315338119512449038),(971,8965991420966902775942),(972,11879653422),(973,14027399318),(975,216198623455821838),(976,139104596893867),(977,16712007864),(978,216198623187353614),(979,3481935),(980,2951812344557387202574),(981,1099011912761753775),(983,3416379),(984,2580767),(986,1134987379708313724),(987,1058448728716075162),(988,3440768),(989,139103053611202),(990,3481903),(991,14765744323),(992,777500098112323837167787278395),(993,1292563883072307222),(994,3122240455364105195389349438561857214248787978),(995,70370489188366),(997,70371965788198),(998,3547439),(999,9335038905077705801922),(1000,3416445),(1001,1121515066820493479),(1004,14315123807345938333762),(1005,1139547611231617208),(1006,986391685037924491),(1007,102816686686381),(1008,139100771729562),(1010,1597590),(1011,1139547611231699122),(1012,111832575132382713950920786),(1014,3416411),(1015,4464359791306752598030),(1016,1139547611231748312),(1017,2744607),(1018,157785287868430),(1019,873792346357121158),(1021,126456320278555),(1023,136351858475181),(1024,103366642786347),(1025,1292583126337929242),(1026,1859759),(1027,16616688715103144019930474951534026758),(1028,2170465435547780508135207559380998),(1029,32340979549720044529565710),(1030,1135009373028221100),(1032,9150639005139001606187),(1033,14020592919508079771708),(1034,136355885498585),(1036,3481963),(1037,11585073225236054728730),(1039,3416427),(1040,132503769112745),(1042,14698438810),(1043,11811659833),(1044,139104597278907),(1046,133605361270938),(1049,3449191),(1050,129207314784410),(1051,120960977551507),(1054,118761349931155),(1055,120410617782426),(1056,14564294850),(1057,990910679506051222),(1058,136903761952962),(1060,121510196502728),(1061,9298280542513307254996),(1062,121510733349058),(1063,9187577558973267247304),(1064,1914089222441615402),(1065,2028404386284037923462673126735878),(1066,136355885326525),(1067,132505379938498),(1068,1094477526070509718),(1069,1094477526070542490),(1070,102815948423322),(1071,9335169527061367455961),(1073,1121530462131003561),(1074,133605361385622),(1075,118761350127763),(1076,981884781506158646),(1077,139104597270716),(1078,136905573867689),(1079,136905573990569),(1080,100067235512335),(1081,14942272563556993163270),(1082,103915862581386),(1083,1094498968359362743),(1084,1974318),(1085,157234122432529),(1086,563016481593032760),(1087,1558314197728321565),(1088,84629271881429188815798289),(1089,247615514018863101733507317766),(1090,1292566082363932698),(1091,16711827606),(1092,8117553796213009563823),(1093,252231819058135054),(1094,282281160218219458583758716934),(1095,13356005721448725102666),(1096,3473536),(1097,563012083009781840),(1098,1558304301117038621),(1099,3948044635120968810538),(1100,157234122432534),(1101,8590319642),(1102,35063091961364546388115530),(1103,1099011914909311159),(1104,8590147606),(1105,8590114833),(1106,136905573990583),(1108,1035925232752582790),(1109,3408000),(1112,576529479565672508),(1113,100067102228534),(1116,133605831155925),(1117,13208413754460270772294),(1118,16107872467),(1119,8486331036855090659496),(1120,1139544862318100653),(1121,576493191252230170),(1122,576491542320398358),(1123,8633913996085943459883),(1124,1094478076094660755),(1125,1035946675645513922),(1126,1121530463741853896),(1127,16711909584),(1128,15906570445),(1129,1067471873171325122),(1130,76473708765686171906408642),(1131,100617260703910),(1132,3039519),(1134,1121530463808970968),(1135,1121523865061335251),(1136,10134487054),(1137,136901479940246),(1138,576529479565541436),(1139,1121522765146947778),(1141,11879669928),(1142,1080992019110232231),(1143,76171514204273412018733223),(1144,43985431379985),(1145,1558296054712582203),(1148,9298276039463033012434),(1149,9335169527061703000269),(1150,19193348113),(1151,4722911482202137485337),(1152,62127373238289),(1154,7342218522535402225678),(1155,136905573990589),(1156,139104060407995),(1157,601707171482019217629267410998),(1159,14497136663),(1160,1878064824006230098),(1161,70374851321870),(1162,70374851321873),(1165,120960977158219),(1166,9187564034979104710865),(1168,563012083009314833),(1169,1558314196654506013),(1171,9335169527061367455956),(1172,183631797674058),(1173,75264524637584925044097192),(1174,114852675792886373922201692),(1175,1089990971088339142),(1176,139104530219221),(1177,7158165463545855164550),(1178,102816686669997),(1179,14496743495),(1180,8929066404873044705419),(1181,1058466873409495179),(1182,139100771664026),(1183,76473524199153047258488986),(1184,8929066404872709161106),(1185,101167351947411),(1186,70729097265498520244568235),(1188,1094477526137757862),(1189,133055538405577),(1190,73450729886136926427553966),(1192,1666447868389384242),(1194,103366643761299),(1196,9298280542513307295960),(1197,9298280542513911234761),(1198,9298280542512233480376),(1200,1089974476467519658),(1201,76473598085222830704124086),(1202,1090000867967975594),(1204,1121523315305275561),(1205,16711786699),(1206,139100771729578),(1207,1053963273782313164),(1208,133605159788691),(1209,481935743770664977),(1210,1094477525197996179),(1211,3394610777814538043406),(1212,414381199000289294),(1213,109420847483397314911485994),(1214,76473708765688922161774764),(1216,76473708765689469971529922),(1217,508965587872096273),(1218,157236269916174),(1219,1139547609755230402),(1220,4612167953617241980942),(1221,563008783400542222),(1222,563008783400542225),(1223,9335038905077571535002),(1225,139103053750466),(1226,623997044361407791259610415304),(1227,6899906535768877908119),(1228,873796744135131270),(1229,8966135548799832473746),(1230,114852675792886373519163437),(1231,126457931284623),(1232,126457931284614),(1234,133605831172274),(1235,8966135553747634798738),(1236,75264598433585463513710796),(1238,2089335797133173826439968242941962),(1240,1080966169043017775),(1241,163425616307353245215308726278),(1242,132503702012077),(1243,15638012054),(1244,11142297321521979711505),(1245,134706416558269),(1246,76473708734147778764562586),(1247,1139547611231699154),(1248,76473561182725832682471608),(1249,84628054252211733247762440),(1250,1139531665762648237),(1253,9335174031210683580598),(1254,139104597409979),(1255,62127104802833),(1256,70372435369998),(1257,13577380161131920097297),(1258,8590319638),(1259,70372435550233),(1260,4722830383871055749134),(1261,136901614207111),(1262,131953878499355),(1263,1080994218401956011),(1264,133052451061874),(1265,11879702663),(1266,873796745880264850),(1267,102266125484090),(1268,133055739748507),(1269,9335142475223409205418),(1270,1139547061408858300),(1271,9335169527058145845419),(1272,9335151508261589835914),(1273,1116995524140335277),(1275,115460466196614),(1277,1504261105521393734),(1278,1094501163355758726),(1279,1053962723422060682),(1280,130306692178114),(1281,8929070911221920907410),(1284,1974499),(1285,1139547611231781052),(1286,8486321992267675230262),(1287,9335151511563211866284),(1288,138553297944777),(1289,118761350152338),(1290,75264635363083714307678358),(1291,13577348635934797389872),(1292,139100771778736),(1293,1139540461520175292),(1294,111612913737874),(1295,74962293209714411527602344),(1296,1139547607473193129),(1297,1085488470972596418),(1298,1558304301117038618),(1299,73148498570862451714842824),(1300,13355929156955920621615),(1302,1121499123834814637),(1303,136904768684215),(1304,8929260061856649109654),(1305,134704335896755),(1306,1135035757280059467),(1307,1121515066954801302),(1308,1049465171511754946),(1310,139100570378413),(1311,1089973376754573478),(1312,12483518599),(1313,91277773661069779199713294),(1314,100059517992987),(1315,13208386729564038815782),(1316,1116996073896149165),(1317,73148498426729669506482344),(1321,136350985945208),(1323,1630361895557619754),(1324,136355885498518),(1325,828762948696924329),(1326,846779545692528779),(1327,6936818046562217574567),(1329,139104060399803),(1331,102260688764955),(1333,9335169527061702738093),(1334,1000293334364073782189368819741),(1336,126450682748951),(1338,15235121320),(1339,11544101031),(1340,94569275646086),(1341,102816686661805),(1342,138554908754131),(1343,133048558297169),(1345,1117012562744901725),(1346,2332722233172369314840953806209030),(1347,9150404784419448447030),(1348,103366442475689),(1349,136901815558313),(1350,136903225057464),(1353,6715403041492127555638),(1355,3166841946425577600608726120151796729356886022),(1356,134156727894235),(1357,133605361385607),(1358,15089733908563463725062),(1359,85837127731351193309552651),(1361,842270998262898835),(1362,1094477526137757831),(1364,76473708765672976156090523),(1365,9298262511619103187123),(1369,1135044011537268919),(1370,1121529364296949929),(1371,1135044011537268920),(1372,1135044011537260713),(1373,11437499272096421175318),(1374,576524531696025650),(1375,128654404550762),(1377,11544125608),(1379,14630215707),(1380,157244792987662),(1381,70730203498120360675893262),(1382,1139547611231748280),(1383,1035858154019414039),(1385,11544100880),(1386,3800277003555106373646),(1387,8486339975326613241903),(1388,128649974374415),(1389,9150620988537844391975),(1390,10552591572333918765103),(1391,3948013091778749390865),(1392,133605360877718),(1393,133606300934345),(1394,133605361328329),(1396,183623408468015),(1397,1288061932712206361),(1398,136901480038566),(1399,136904701575337),(1400,26391433494550),(1401,97309933486102),(1402,19193520150),(1405,1094477526070567051),(1407,2351385),(1408,157233317101585),(1409,1666447868389384290),(1410,10330856755609085313032),(1411,4612203994514123972650),(1412,1121530463808970936),(1415,1396207697397170198),(1416,173174826385422),(1417,2213875024314650247182),(1419,247607957310063223079140941863),(1420,1292591923102179357),(1423,29058351121),(1424,1932076679426187289),(1425,157233853874183),(1426,891425031574052344718489354278),(1427,4125806661722910743014263376384913609589063714),(1428,9335151500016058122428),(1429,9003105606938687652022),(1430,1089998668676251814),(1432,1103448436743397464),(1433,576519582752784426),(1434,1010267275345448851108805279782),(1436,82209907541635740163252238),(1438,747788930603473929464065679374),(1442,216198623187353617),(1444,1121515067961442473),(1445,5132066196407472388676893934026921),(1446,102816686645402),(1447,1425423),(1448,9298262516566905512115),(1449,9187568541327712297144),(1450,599233708111389553770578165932),(1452,183623811121199),(1453,119857170497679),(1454,131956025983003),(1455,190771374563342),(1457,806214706070511642),(1461,4722848401019082498074),(1462,183632468197390),(1463,139104395657389),(1464,14631002247),(1465,1139547609419653304),(1466,4496506894),(1467,623997043402050974995499638963),(1468,7017998479299053705291418459914246),(1469,131952939434096),(1470,1099011914909302966),(1471,950362888019001491),(1472,108203104088588605979025455),(1474,139104463233197),(1475,157234122432526),(1476,1288168040215306287),(1477,1053910490579599466),(1479,7626800101776696917023053826572344),(1480,139103456174248),(1481,1139547057851531384),(1483,8855491099955487432747),(1485,12482469904),(1486,1080966168439021595),(1487,139100771663923),(1489,9335137969424221667478),(1490,119858311528538),(1492,139100771680424),(1493,23286988822),(1494,11142914404283945705510),(1495,481935743770640398),(1496,9335174031210079158440),(1498,9298276039463033053394),(1502,1135026961186775067),(1505,124806851911818),(1506,1080994214576505000),(1507,9298212957725321977899),(1508,9335174031210079256727),(1511,8486349051803691532462),(1513,76473524289235485099221166),(1516,139100771713081),(1517,1414180314800414770),(1518,119859250151451),(1519,1090000315997306989),(1520,15200693639618360901680),(1523,34458075586179676921987123),(1524,157244792987670),(1525,4722929496602325114972),(1526,15503065112),(1527,4169175852932334231566),(1529,4612231017211802476632),(1531,133048557756431),(1532,15906201768),(1534,131956161052885),(1535,1094477526070411414),(1536,9335169527061635883196),(1538,10588845479508283187229),(1539,134156727894211),(1541,72544183090806216125177899),(1544,1925166),(1546,1288168046523809839),(1547,1288162548965589039),(1548,1116996623987441784),(1549,1089975026223218802),(1550,136901479989416),(1551,9298280542510018601129),(1555,8590417944),(1556,68723570860056)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575820,get4 s2575820 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575820 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe7c23a861d0261 0x93c2e9461d81ba 0x17e43478a25088a 0x11c406e861d04ea) (w 0x11d40988627073e 0x15041eb84b0849f 0x28942f985d70786 0x2df21ebc0dd05c6)) (q (w 0x284446645f3914a 0x1aa605486848c3b 0x28cc2e686610852 0x1a9446582750666) (w 0x1874126839f1422 0x93e31380d3049e 0x11d409884710bf1 0x189c1278525073e))) (q (q (w 0x5d41998c048b9b 0xe7c508869111ce 0x14942e68627049a 0x1c8a127c0d3049e) (w 0x1a2c23881310c3e 0x2c7a2e6c24f08ea 0x142c329862f158e 0x12e41cf868b04ea)) (q (w 0x1c9429285cd0c3a 0x34e0698627049e 0x15b42eb87811829 0x4c41cf8471177a) (w 0x197a127c0d308ea 0x1b042eb878111fa 0x1a5c5de88cb0666 0x15b6395839f1422)))) (q (q (q (w 0x15b22b0c5610ea9 0x34e1dd824f01a6 0x223a127c6070e85 0x18ac47c456d85c6) (w 0x12da2e6c7490bb2 0x17e61b5899b0126 0x158a303c59501fd 0xf5c3a145638162)) (q (w 0x5bc12b461d8e4a 0x175c3c0854115ba 0x187e12680dd0716 0x2b24313c7b104ad) (w 0x187c391816f158e 0x12bc0ed833300ce 0x4c423685d90962 0x34a30fc39f08de))) (q (q (w 0x5bc44b462b8f76 0x1d1c29387428c5f 0x1ca429387248d4b 0x1eac30284ae8d83) (w 0x2ca364c4750bb2 0xdac01584b30126 0x137656384dc8967 0x149c35283d70e51)) (q (w 0xadc1b780a309ba 0xd1c0fd84b10bb2 0x1b24098861d0966 0x43c2ec43d7849a) (w 0xaa415384af0967 0xef4494803689bb 0x146c5078243034a 0x1e9c129826b1382))))) (q (q (q (q (w 0xb8c2eb85d30a82 0xa9c1cf80dd0b36 0xf0c3178130806f 0xda0d2c4b10f56) (w 0x95c0b7813108ea 0x15040d281db0226 0x1b0406e859b0bae 0x158c35284dd0666)) (q (w 0x39c1eb809912e2 0x34c1cf861f0c56 0x286a01bc24d060a 0x34c01b88550a22) (w 0xc1606e8978834b 0x4ac1ebc0a90b05 0x1c8436f867102de 0x17e419985a50e46))) (q (q (w 0xe7c23685d900ce 0x1376126846f0262 0x274353805301e5 0x95c274858b06ea) (w 0x1ebc3b2814704da 0x160c3cf8b130aaa 0x5bc563855b0aba 0x1a2c329867115ea)) (q (w 0x169438f87290e46 0x8bc1fe8a390666 0x63c0ea8b6f0936 0x215c24b8067001e) (w 0x2e8c05181a5057e 0x83c4b8846d1042 0xe7c237813109ba 0x144426784b9093a)))) (q (q (q (w 0x51e069803710aa 0x18fa24bc4b30bf1 0x1a2c36f87690a7e 0x149c32e44b38c5a) (w 0x1e0412688fd02ea 0x166c06e84dd8bae 0x125c19984b30d82 0x23ca259c2a7049a)) (q (w 0x1b0417180dd09ba 0x69425980990d4a 0xdc267839f028e 0x75424d403781a6) (w 0x1cfc293873a828f 0x4ac24086e6834b 0x1e9c18d83eb07ca 0x4142ae855f1066))) (q (q (w 0x17e405182af0786 0x1206126836b06d2 0x69424083330609 0x19c20186c101ba) (w 0x11cc098839f08e2 0x1f12182c03708d6 0x14e2201c4e109be 0x2a5c2f0827104da)) (q (w 0xf9409681250796 0x19e432c840307d2 0x1d3439886b10d22 0x149c193865c8903) (w 0x1e9c18d84810967 0xb942aa85531066 0x156c2ae855f05b6 0x19c082897716ea)))))) (q (q (q (q (q (w 0xda405182af01ba 0x69434c849d06d6 0x264238846b0d82 0x10942398131060a) (w 0xda201bc39f006e 0x104c1f682ad06b6 0x1a6c50585d9061a 0x21bc2f98a751722)) (q (w 0x93401b84cb09e6 0xde069899301a6 0x9142ec8bc91429 0x132c18a86c908ea) (w 0x4161dd829681a7 0x1aa43304037806e 0x1d2458c8b88860b 0x18a434743ed8d2e))) (q (q (w 0x120645587ed1246 0x148c34a8b5f1245 0xccc1f680670902 0x28242f5870911f2) (w 0x28441cf846f08da 0xda41fa820c899f 0x8341998480841b 0xe7c1dd83ed0b32)) (q (w 0x137650884750bd6 0x8361ad837b0419 0x1732270c5990ac1 0x1c2447c83330902) (w 0x133c27084dd0bb2 0x224a267ca11073e 0x9e435384090646 0x131c26281c70ae6)))) (q (q (q (w 0x2fac17b86010c4a 0x17ac1dc84450ee2 0x11b423a820d0e4a 0x1c8c3458a11073e) (w 0x71e39587290a46 0x17ac03389d10ce1 0x148c03886df08de 0x2844267872b0e52)) (q (w 0x224c1938652841b 0x1c84106872507fe 0x1cac3948723038e 0x261418241c7899e) (w 0x14843c080670ede 0x34430c420d89c2 0x284410685ea8647 0x11ac270807108e6))) (q (q (w 0x7245f0420d838e 0x2eb4329857d064e 0xffc2f5812b0e4a 0x1c8439286df08e6) (w 0x1384038820d0e52 0x28440e3847108d6 0x71e5d5838a80e3 0x1c04343861102a9)) (q (w 0x1064495420d8de6 0x248c34744c5945e 0x40a263c38905c6 0x1e044c284cf860a) (w 0x13761f684c70bae 0x86c5d2822f1369 0x157424d853b0832 0x2a43d28103037e))))) (q (q (q (q (w 0x1c8436f86710256 0x19c10684c509ba 0x239c199846f0bd6 0x215c1dc846d061a) (w 0x284401b839f099a 0x173a262c07106fe 0x1a3c348864705c6 0x1bec4c1864e89bb)) (q (w 0x262228dc6f90d0e 0x1a222b0c74316ba 0xccc263457380ce 0x156c15787ed06d2) (w 0xc9c06881010c62 0x19c2b085730cae 0x191c0e484dc898f 0xfb403384c70d22))) (q (q (w 0x404075807887db 0x14b430587810a96 0x149419381c90916 0x1c8c3928653088a) (w 0x19c1f6872b0d16 0x3ae1bf84750bd6 0x19641f6c05f0ac1 0x120624085250d22)) (q (w 0x1a5c3a485890e9d 0x149431a44818902 0x1cac3918725088a 0x239c25c83330902) (w 0xe7c26280eb109e 0x3ae038837f1422 0x4ac326448188d6 0x58c1eb44c58caa)))) (q (q (q (w 0x23920b1c6790dce 0x3445f744c78a4a 0x131c39586970cbe 0xa2427c816102c6) (w 0x2b0c13289db04d6 0x6140bf80e50222 0x17ac2148067041a 0x12a4220847302ca)) (q (w 0x120442784b9095a 0xd1c42483b9061a 0x11c447387090666 0x2844038837f01d6) (w 0x284a038c037073e 0xccc48240e590ce 0x2bd2075c36b06de 0x1b9c33c81618152))) (q (q (w 0x5fe0c0811082c7 0x1b9a106cacf042d 0x19c21dcc73b0256 0x8bc276442989da) (w 0x1bec29386288903 0x55409844c788de 0x34c26386fe82ab 0xe242eb878102aa)) (q (w 0x125c37c833305c6 0xed41db86f3073e 0x1e1c4e940d39326 0x1bec4d8852707fe) (w 0x193c03086ff08d6 0x5562398131006e 0x272c436869b14e9 0x1bdc09581550996))))))) (q (q (q (q (q (q (w 0x34c239813108e2 0xdc36c80710f76 0x5562ca8af481a7 0x196224bc0e5096d) (w 0x16d2263c73b1372 0xb9415a81770ae2 0xc6c0d781930252 0x18424581b10632)) (q (w 0x161a26ec655064e 0x552296c32700c2 0x1ce433b812b0152 0x6045b881108a97) (w 0xd1c256896d04ca 0x52c4f9457184fe 0x1c22c3c27f141e 0x2dc413245898f76))) (q (q (w 0x9fc2c380b3095a 0x11b4087836f068e 0xa9c42082a9056e 0xd9c17180ea821f) (w 0x57411782d70a96 0x123c249806f1432 0x9fc4e688c10962 0x19044b640eb8bb2)) (q (w 0x1a24372415d84fe 0x176424b80eb0d0a 0x8bc21486de81d7 0x27342498a1901d6) (w 0xd1c0ae81db095a 0x215c0988067092e 0xa9c42082a908de 0x125a075c10f0bb2)))) (q (q (q (w 0x3ac23b85870ae2 0xa9c420810f0bb2 0x1c4069839f0b12 0x25b425589cc81d7) (w 0x222a087c43f086a 0x4ac26e420d841a 0x28640df81b1098e 0x1ef43d3820d045e)) (q (w 0x15742af853b0a7a 0x273c326420d8202 0x1fbc33842d78dce 0x1b02106c20d0e52) (w 0xabc16b820d12f2 0x2dc40ed80b306de 0xd1c4de815d0192 0x109413f84970666))) (q (q (w 0x4c4033810f08d6 0x1eec4c982bf08e6 0x3ac2388037073e 0xf32075c07101a6) (w 0x29d45d8410f82b2 0x2dc405989b682b3 0x2fe449e89550f76 0xc3442284f310de)) (q (w 0x132c069827f139a 0x1fda069c07101d6 0x264c35b87890ac6 0x7dc44f88550f76) (w 0x1adc022878881d7 0x1a1c2b9813083ef 0x26429386fb08de 0x1bea106c6ff073e))))) (q (q (q (q (w 0x1bfc23580990a4e 0xdc379820d0df2 0x2f0c1b6403781a6 0x3ac4c985d907ea) (w 0x7dc0fa896d13e2 0x34c01b807104fe 0x11ac2388bd281d7 0x7de0fa896d0306)) (q (w 0x34c038803701d6 0x132c4c988a4806f 0x41403880d3006e 0x232c3848a26806f) (w 0x34e4268071806e 0x23f2075c4190ecd 0x72c067859f0a7e 0x552082c6930dfa))) (q (q (w 0x4ac054828d045e 0x1cf449586e91836 0x18e407541558da6 0x3ae18a84190492) (w 0x1cf40958af302a9 0x24ac37480a90da6 0x11bc236867b01d6 0x554082865a82ab)) (q (w 0x1d4c23786d308d6 0xa746034105862a 0x8360ea806e82ab 0x1b6214ec7810205) (w 0x117c0a342d795ae 0xdfc14b8a22828f 0xaa415284cc861b 0x125a186c105061a)))) (q (q (q (w 0xa9c4d483431412 0x105c517832f0552 0xa5c4264367820a 0x1be4344868686db) (w 0xdb401b44178de6 0xeec082830d06ce 0x256c1b64105861a 0x41424e83150776)) (q (w 0x125446f896e861b 0x11ac51183c10556 0xc36186837f0f7e 0xf02074c0e91049) (w 0x1d84533436796a6 0x1c4511436d81fe 0x12544674419852e 0x2374279841906b6))) (q (q (w 0xdfc1b5895b14fa 0x41424e830d062a 0xd7430488ce8833 0xd9404a834b06b6) (w 0x1064082849d061a 0x256c23682bc86b7 0x127418a802b06d2 0xd6e1ad837f020a)) (q (w 0x1c4467891d1445 0x1c6186846d11ce 0xc365bd85250d7d 0x9fc4b044198492) (w 0x13f4581839c8853 0x1834219842f05b2 0x6b42144435903e 0xfb439241ad9442)))))) (q (q (q (q (q (w 0xfb629286910cb2 0x1d22214c9110ab5 0x1e04340443f9306 0x123e1d7894a88bf) (w 0x1256171816f0f51 0x1a02255c4750261 0x265c0de44c78146 0x40a266c18101c2)) (q (w 0x13f602e84dd8f16 0x22e1a8808b0b51 0x8aa1aac00706a9 0xdbc27c82cf11da) (w 0x15c658b821a8a97 0x121a2b9cb170361 0x121e38a884106fe 0xdec38a837f093d))) (q (q (w 0x16260e4875c893f 0x2a8a1c9c39312c9 0x16f41c7458b83e6 0x16961e287468b2b) (w 0x1a022d4c05f0cb1 0x18522dec05f0fea 0x23ea2e6c4a10f06 0x96c28f45cf876e)) (q (w 0x28c22f85c28baf 0x17c16c88430632 0x17e611783808be7 0x263c16c80c90bc9) (w 0x200c3c94609872e 0x2db41e0460b81ba 0x2ebc2af839f0f4e 0x1bca30ec2e30202)))) (q (q (q (w 0x271230fcbe906da 0x90c54446298502 0x18ac099828c8c57 0x2144448413394f6) (w 0x111429288b08c57 0x18b604d81fe888b 0x1042317c9ef12c1 0x18aa208cb090932)) (q (w 0x92c146449985c6 0x18d603089d88c57 0x187231cc0cf0f3d 0x21ec342463f81a2) (w 0x264c42f46418c9a 0x3fc57f80c28d13 0xcee19d80870102 0xfe61de83f90f75))) (q (q (w 0x138234cc32f1099 0x1c441d7884d070a 0x1c945ae838c8d4f 0x1c92354c39f075e) (w 0x220c39246c98c3a 0xb141ba83c1075e 0xc7c39886b106e6 0xdd633c874d09c2)) (q (w 0xf04275c37d09d5 0xb9c39286a5075e 0x138418f871105ca 0x1d45ec80c48d97) (w 0x102366c4dd037e 0x13c080855b0d96 0x16a432c8691019a 0x45c11789c28d97))))) (q (q (q (q (w 0x1d40e281c11432 0xebc1cd46cf837e 0x1e7a36ac0c916ba 0x12e422446cf8d9e) (w 0x1df443583970e96 0x1d0c1718725075e 0x1b4423a84730e76 0x1ac42a9860f0d9e)) (q (w 0x112613f82d90e62 0x21ac3a183bb0d91 0x2dec52c84d30a3a 0x45c0f88145093a) (w 0x95c138826b04da 0x2a422486fb04aa 0x1a4439886b10146 0x156c3d786590cf2))) (q (q (w 0xb6436a81010aba 0x9c458941f18b1e 0x6d60da86d08893 0x1bec13f86cd1432) (w 0x1b9c08b818f0892 0x220411782390476 0x1c3c29a81f10f8a 0x1d3434887310d62)) (q (w 0x154417c86590cf2 0xb6436a81010ab2 0xa340e88b7a83e3 0x1b441358a3d0b1f) (w 0x1cc117879f01e2 0x29406080c300ea 0x15442ad8555013a 0x1c0a061c1010ab2)))) (q (q (q (w 0x152403b8051064a 0x2c4a364c1010abe 0x286414686fb04d6 0x28436481bf0d9b) (w 0x2204060822f0476 0x7c405380310f8a 0x1cc4358870f0186 0x196433c874d0d22)) (q (w 0x4042ac855105f2 0xfa20f8c2d90daa 0x1cec36882c7025a 0xdc23884730e96) (w 0xe2c17183110d4a 0xf041cf83af0e4a 0x7c41b982c509be 0x156c2af87ed0bce))) (q (q (w 0x1ac416c86d50202 0x1d34270831f0e62 0x1b220f8c6cb0b52 0x1b340df807700a6) (w 0x304117823b0142 0x29c0188881018a 0x157c2a4855d0aa6 0x6d437d40c58202)) (q (w 0xa240c784490f3e 0x1b343738117037e 0x1ac411782390476 0x1c3c44087c50e62) (w 0x15742a987310d62 0x65403b41b58202 0x2e408b880701e2 0x2d611e823b016a)))))))) (q (q (q (q (q (q (q (w 0x31c05083250fb1 0x1d6398870f00ea 0x28405cc05101e1 0x10c43ec8453032e) (w 0x1c3c2398743064a 0x1d43cf41978e62 0x6d405a81970da2 0x14d429585fb0642)) (q (w 0xf041b980c3018a 0x207c2a985490d52 0x15742af85550fda 0x1ac438781010ab6) (w 0x1384348831f0e62 0x196433c874d0b32 0x177413240758b52 0xebc13f88290732))) (q (q (w 0x3245ae89dd016b 0x1b2c0f880748187 0x1b9a03ac4e10186 0x76c40a87ef0f12) (w 0xe62062c74d12da 0x21020cbc397143a 0x163a0dac71108ae 0x21042748461045e)) (q (w 0x11d439d86bb07ba 0x1d0c5cb842d0da2 0x12e422180c5036a 0x1d34388851d0a3e) (w 0x15743b2855b103e 0x3161b981650202 0xacc4298a5b0dcd 0x1cec3a186bb02d6)))) (q (q (q (w 0x1cc4387847508e6 0x2f9a0f8c1db028a 0x1c9454b860b0742 0x1aec24e84eb0566) (w 0x1cec42f83250642 0x1b445cb8471036a 0x2dec129814503e2 0xa1c13f82830df6)) (q (w 0x1aa41e080c504d6 0x1c4439886b10e1e 0x1ebc2aa8691063e 0x30c080855b0fda) (w 0xfa20dac6590cf2 0x89c05181210806 0x4ac30341f18452 0x7c437382390152))) (q (q (w 0x2e5c238873b0622 0xbe439886b10e1e 0x1b9c0548402847b 0xc4421581f107ca) (w 0x11d4239873b0e86 0x94c0ed823d0da2 0x9ac143827f0df6 0xbe439886b10e1e)) (q (w 0x127413686c283e3 0x1bec100825302ce 0x8060ed87310d62 0x2de41cf88410781) (w 0x25343a58c010e4a 0x115c092812d0402 0x24c23984410da2 0xf0c215822b0d4a))))) (q (q (q (q (w 0x1ac41f483e50242 0x138434887110e62 0x80639d82d902ca 0x4840dc81b10da1) (w 0xc44100423d837e 0x8ac0518403064a 0x1cc4358870f044e 0x19e43488659063e)) (q (w 0xbe427080c30e9a 0x79c37d4201851a 0x76c097837512da 0x2a43f786070f8a) (w 0x1cc4358870f0472 0x4042ae85530d22 0x6d417c81650186 0x196433c874d00ea))) (q (q (w 0x134a162c5a909c2 0xe7c1d7824f006e 0x1f145bd83730782 0x1c3c100822f0486) (w 0x1fb418f87310d62 0x20cc0da81f105f2 0x156c3d7855d0aa6 0x1d342d480c30202)) (q (w 0x1b9c32c86910cf2 0x25b437d873b058a 0x93e270807502ca 0x93c090831107d1) (w 0x1cc4358870f0806 0x157441985530d22 0x6d417c80c30202 0x196433c874d00ea)))) (q (q (q (w 0x93e39d85a909c2 0xb428f83bb06dd 0xfaa016c47308b2 0xb43a1842b0622) (w 0x8b4121812116f6 0x7c412780a30452 0x154c4198075036a 0x4042ad87af0aba)) (q (w 0x1d3427085a90186 0x1b9c32c86910cf2 0xa32016c73b058a 0x1c9210fc21f047a) (w 0x267c17185dd10d6 0x5943a18477037a 0x1164363869a847b 0x88411e424f89a6))) (q (q (w 0xa2c1218b7b049e 0x1b9c016821f0402 0x1ef43f6873b058a 0x7c416c81650abe) (w 0x154c4198075036a 0x4042ad87af0aba 0x1d3427085a90186 0xb632c86910cf2)) (q (w 0xebc1cb85dd10d5 0x2e5c171896d0e4a 0x11c423a87430da2 0x6d416c81f1005a) (w 0x154c2ad87af0d22 0x30c080855d1066 0x138432c86790e9a 0xb603a81650b52)))))) (q (q (q (q (q (w 0x5cc36884730d49 0x31413f86fb02da 0xb401f86a90782 0x4042ad87ed00ea) (w 0x16a418f84e10186 0x1aa4467402d8cf2 0x1fb4016831f00eb 0x1a4406681010ab6)) (q (w 0x53403b40c38b52 0x284381850d0066 0x3dc079827704f2 0x1de39886b10e1e) (w 0xaa062c31f119d 0x255413381130722 0x9ac13a86fb04c6 0xeec1c680f70e4a))) (q (q (w 0x30c3a780c5073e 0x155401c802d0e22 0x156c02081650fda 0x16a432c804f0202) (w 0x1d3a061c691019a 0x1fb4016831f00ea 0x1d62d481010ab6 0xd5c06383330bf1)) (q (w 0x3162ae85530f02 0xe041b5822f1609 0xe443f4874a818f 0xd3c063814d8686) (w 0x233c1dd884d018a 0x9ac13a84ff0df6 0x3cc07a872500e6 0x1c441d380a1071a)))) (q (q (q (w 0x19e43488659063e 0x156c30687ed0aaa 0x16a4080855d0aa6 0x14dc159873a818b) (w 0x30427c809d0826 0x1c94039822f109a 0x28c1c680770f8a 0x233c1bf836f073e)) (q (w 0xc7c38886b106f2 0x136c33c86910cb2 0x156c3f685550186 0x157c2a4855d0aa6) (w 0xa7c2e585b30202 0x1d406286bb055e 0x16a4398870f005a 0x21341c6872480eb))) (q (q (w 0x1c4415f88cf073e 0x4042ad87ed063e 0x30c19080748187 0x1d601686590b52) (w 0x21741438b4916f5 0xc8432c40c384ce 0x26dc570884a818b 0x160c23986d082db)) (q (w 0x12841e283e30e86 0xacc54e85b30982 0x1d2c42584130e76 0xabc1b487570666) (w 0x1cc4358870f063a 0x157c3d382bf0e9e 0x3240b680a30206 0x28c081855b0c1a))))) (q (q (q (q (w 0xeac061816502da 0x233c1bf83af109a 0x3245ae89dd018a 0x16a418f871100ea) (w 0x14c203ac02d0d22 0x11cc2db86d1025a 0xfa41e2874305d6 0x316358870f07ca)) (q (w 0x2fc117882d12b9 0xc4081855d0aa6 0x164429880a1014e 0x19e439886b10e1e) (w 0xe6c42682bf0756 0x10d42f140bf8e22 0x104c39d80c5078a 0x1d3c3a5884b07fa))) (q (q (w 0x2fc2db82eb0686 0xeac06181650622 0xe6c1ce83bb109a 0x32c06689dd0daa) (w 0x1c4406480d116ba 0xb434886590b52 0x2fe03a82f905b2 0x2b8c2ec8a2f092d)) (q (w 0x109441683910a0e 0xbe416c838705d6 0x1762061c2a9054e 0x12bc43184130802) (w 0xe2c26587f10666 0xe141cf87251422 0x4042ad87ed0186 0xe1418f83c10b52)))) (q (q (q (w 0x104c226873a8187 0xbac425831107fa 0xaa417c8387075e 0x159a062c74b070a) (w 0xe2c27d8335053e 0x1d2c06287251422 0x136c398870f0186 0x156c3f6807505f2)) (q (w 0x2fc080855d1066 0xf041cf82bf0b52 0x30e0168385063e 0x316467837f01a5) (w 0x1440a4809f0e05 0xde403b87c50182 0xc4011829f0b96 0x1d2c5bc8335014e))) (q (q (w 0x1c9401b874f0716 0x233c1cf884d0f76 0x1c3c06183250622 0xc7c38887310d62) (w 0x136c33c86910cb2 0x155403a82f9005a 0x15742a9855b0fda 0x2fc080855f0a92)) (q (w 0x141c42540238b52 0xfb442683ad0826 0xd34467837f08e2 0x1cc438783250b22) (w 0xbe432c831f0e22 0x15a427d85b700ea 0xc601684db0b4e 0x284406383330299))))))) (q (q (q (q (q (q (w 0x1bec467837f018a 0x1cc135827509fe 0x2841d380f301ea 0x1cc438783250b22) (w 0x1554348831f0e22 0x15742a9855b0c1a 0xc427d85a90202 0x19642db85a70ad2)) (q (w 0xbe401684db0cf2 0x1c0a018c0bf00ea 0x28413c879f038a 0x3cc3a786d1013e) (w 0xe7c1d78473153e 0xb9c3928743119e 0x19e418f832505ca 0x156c2aa82f9005a))) (q (q (w 0xfc2d480bf0202 0xc4011804f00ea 0x2dea011c6590d22 0x13e13e8031826a) (w 0x297a03ac24509c1 0x2dec027813302f2 0x1de115804f826a 0x1d204fc2450131)) (q (w 0x1dc03ac09f04fe 0xb7c070832880ef 0x1442c871108ea 0x1de03b804f001a) (w 0xbd45b88aa904c1 0x2dec230819d10ba 0x9fc12189ed08e6 0x216404c84e11432)))) (q (q (q (w 0x7cc4f280770b5e 0x13c4718711009e 0x2dea027c04f045a 0x1d413140778486) (w 0x13c110807702f2 0x22413f84e080eb 0x27940de407788ea 0x99c13187110086)) (q (w 0x944f181bc8113 0x98c11280891332 0x13c388858b00ee 0x89c058899880ef) (w 0x1c4403b81810376 0x89a03bc075009e 0x13c38889990062 0x6f2018c07514f6))) (q (q (w 0x1bc4f28a8b04b2 0x1c0148025044e 0x13c3888a7b0062 0x1c92018c07700ea) (w 0x29f4348841f10fe 0x184c2ea893d0e9e 0x11cc3a183c50946 0x1d2c01881810e76)) (q (w 0x12e4113825b03b6 0x13e03a89491376 0x13dc27a82d51199 0x1d403b8475009e) (w 0x6040068088809f 0x2dea018c031009e 0x1d4018813514f6 0x68c28b84668063))))) (q (q (q (q (w 0x1d60f488c2809f 0x1de32282390cb9 0xbea044c6110645 0x2c44129409f8f62) (w 0x9fc3278647019e 0x10b438540a184d6 0x1d42053c291052a 0x148c3a580bf820a)) (q (w 0x16ec24540c38a4a 0x72450b8750818b 0xb4c369873d145e 0xf0423984710166) (w 0x1d2c45e82ad06fa 0x110c22a84570a7a 0x11444c89650abe 0xe6c1cb86fd0d26))) (q (q (w 0x1c542d682f11276 0x31e05183af0cb6 0xebc06380910add 0xebc1a28398818f) (w 0x4ce235874a81e7 0xb6407980c91202 0x24da0a6c3af106e 0x29fc156831b06fa)) (q (w 0x157c3a588bd0f4e 0x259447e845508ae 0xe6c1cb80c9008a 0x31c0a685ad05e2) (w 0x196c02f83af0e2a 0x7fc21c8262818f 0x242413f879b0162 0xab41e080c71482)))) (q (q (q (w 0xebc38a833d1082 0x1e6c05889ea829b 0x2904484846513be 0x6d6059836e82db) (w 0x1da42938751145e 0x23f429f814d02da 0x196c1e082d30596 0x2104511874b055a)) (q (w 0x3241d78715067a 0x5342f9839a829b 0x21041e0831f0cb6 0x53619e83af0e2a) (w 0x2bbc23b81570379 0x10c02280c709f2 0xa24141828713c2 0xe6c41b80e31482))) (q (q (w 0xc0c484851f124e 0x1c5451183c111a2 0x1412021c3af0556 0x8e4480855d05ce) (w 0x26437480a90c32 0x1d2c06485270d26 0x173c33d87450736 0xdfc24f84870ea2)) (q (w 0xbdc32d804306e6 0xebc39987130d6a 0xe5c41b814c8087 0x31a022c043075e) (w 0x11c1ca82f50056 0x11438a80431082 0xe64079814c808b 0x10e1d78043008a)))))) (q (q (q (q (q (w 0x3406f864913fd 0x31e1218ba4808b 0x2652079cb630451 0x107450c84bf17fa) (w 0x7d455a896902b6 0x1a20a6ca2f0442 0x29ec13e819914ba 0x940a6806f126a)) (q (w 0x2dda012c37f0442 0x2adc21082a905aa 0x12d4089406983ea 0x2ad4495414d83e6) (w 0x6ee2b0872482db 0x197a0a6c0b10299 0x18a20f8c74f1202 0x10440b64201876e))) (q (q (w 0x8840fa831508de 0x21144dd82ee82db 0x1bc0ad84f909ea 0xb7c01284cd033e) (w 0x4400281f501c2 0xd2a012c221029a 0x11d451c419f86ba 0xdfc27b84f9033e)) (q (w 0x4411081f5004a 0x9609881f3029a 0x233a10fc1850725 0xaac5a8816d08a2) (w 0x7d41bf84f71556 0xc2c46742258442 0x147c0b6818513be 0x234a0c2c14d044a)))) (q (q (q (w 0x3840cf837f0702 0x147c268818504ce 0x440f981f50a3a 0x6161128221029a) (w 0x1444209821f08ed 0x1eec1c284f709f2 0x440fa8225030a 0x6a4110816d029a)) (q (w 0xdfc27b4011804a 0x5361c18b72804b 0x46008827f0449 0x5b657a87f315d1) (w 0x28fa0c2c2e30bc9 0x3ca087c153021e 0x19c0dd40f38146 0x1ba0cfc74f0d22))) (q (q (w 0x8ac1148a7b026a 0x52e265814a8377 0x28da04fc09f1131 0x294a0f9c09906fe) (w 0x20320facb7b0a4e 0x87e121811d02a6 0x1ebc1a9826d17b5 0x28c04f42258c1a)) (q (w 0x914576822b03b6 0x294c29186be813f 0x30e0618752845b 0x228211ec0cf0655) (w 0x307c03440f381e6 0x91431b8bcf129a 0x4d409d8a7880d3 0x29ec0dd8011044e))))) (q (q (q (q (w 0xfcc476413b848a 0x2bb4008822a8377 0x2aca130c24504b7 0x9de12288ef07e2) (w 0x147c35b8391006d 0x9e643b828108ba 0x288a15fc3b311f5 0x1192162c3af1082)) (q (w 0x6b2169c9df13d6 0x134459441b7836e 0x1c23442d58552 0xbae1268c0a85bf) (w 0x28e2178c2971195 0xbb40c3430b852e 0xbb60678448830f 0x22a169c2d308c5))) (q (q (w 0xa5c069408b8526 0xa06140862e81a7 0x1822149c3d50805 0x106427043218762) (w 0xa9615282d48653 0x2e3a151c2a30815 0x2bc1aa42d58d4a 0xcd620a85d88657)) (q (w 0xf9a1a5c3af16e1 0x1ffc3ef434d87aa 0x9ce139899c86a7 0xebc3448a010735) (w 0xd5e19e82c486ab 0x176413c437592de 0x9e613f8a6b0446 0xde65c380cf1109)))) (q (q (q (w 0x4c4135838380ce 0x2a640f680c2871b 0x1d4a1c8c039135a 0x110c51483c50962) (w 0x4c41d68391031a 0x1c0439b871b0e92 0x8b426c81db075e 0x207c3de82570366)) (q (w 0x156c2af81bf0f5e 0x9b45c3823d019e 0xe0c033865f04e2 0x50c3808bc7071a) (w 0x17643a086970262 0x138429183ab08da 0x1520c6c099075e 0x15613381a701c2))) (q (q (w 0xeec2b187dd0235 0xab42708821045a 0x148c38e83ad0756 0x126a08dc3af0132) (w 0x1afc0d3c1d70836 0x11408d804f04fa 0x1c741568699031a 0x13841d683ab0a46)) (q (w 0x69a08dc099075e 0x442027cc19009e 0xab402a817d0ac6 0xeec38c83ad0756) (w 0xebc04c84e103aa 0x27a4110836a80ab 0x1540ce826704c6 0x208411683bb136a))))))))) (q (q (q (q (q (q (q (q (w 0x11426c889f009e 0xab423685d90d32 0x46c38c83ad0756 0x13e04c83af09c2) (w 0x1bfc40882750705 0x46c3aa8695009e 0x138423783af0262 0x13842358099075e)) (q (w 0x24ca027c099075e 0x90c0a182ef026e 0x108c0a38a5280ab 0xf04420837d00aa) (w 0x11b402782df0e32 0xbc2088c09909c2 0xcbc1df811b867a 0x1384236811110ae))) (q (q (w 0x1382088c0990e32 0x46a09bc09908da 0x148c38e8a230552 0x108c0a3822c8237) (w 0xb7c420837d00aa 0x1c7409b811b077e 0x26427081110a46 0x20845d44055809e)) (q (w 0x15413f846d04f2 0x25b42ee896e8223 0x7d45fc82230402 0x13c48488290132) (w 0x300208dc11100aa 0x46c1218119154a 0x2d407080df0222 0x13c02a87bf04fe)))) (q (q (q (w 0x4341a681168223 0x78c0f682b30a6a 0x20cc3d382530636 0x157c08481670f5e) (w 0x2dd42c1855b0aba 0x19c57a89b1173a 0x4c418f803915e2 0x20c1e081190242)) (q (w 0xd94058826b147e 0x69428e80430146 0x26407684d51462 0x22f412181450f7e) (w 0x1540278111032e 0x44402781970686 0x10c12183588087 0x46e4a183988233))) (q (q (w 0x13c12180430232 0x466259802c8087 0x46e1ac804f0235 0x147c22c846105e9) (w 0x20dc08d82870026 0x10c02a804f001a 0x1a5406786fe8237 0x196209bc9dd0a4e)) (q (w 0x14620a1c65d0a4e 0x2641a181f509aa 0x22f40218055009e 0x46c088804f032e) (w 0x25bc1a488fa8087 0xafc1ab411b832e 0x11b42ec811b0f7e 0x154088804308d6))))) (q (q (q (q (w 0x176408d8343009e 0x444021846d08d6 0x1d1a021c04f00aa 0x19743948a8312e6) (w 0x1caa027c7550d2a 0x16aa02ac7290a46 0x1d02088c3a30742 0xe429582b308da)) (q (w 0xdc405880af0f6a 0xe3c3ec8333066e 0xe843f68325055e 0x156c47886bb0746) (w 0x3444c282e3175e 0x1cdc34b865f0e92 0x13c291871b0d7a 0x26402a84e108d6))) (q (q (w 0x9c438040af8086 0x45c2ec80f110ee 0x30411d83db00e6 0x20419d82b51102) (w 0x16d42e38001014a 0xa7c08883330c66 0x154c192838f0aca 0xe841b985550fda)) (q (w 0x157447886bb0746 0xb8c5d7861d0ab6 0x197c3a480d1130a 0x1af439b867f0d2e) (w 0x11ac02785230e36 0x15427080af0186 0x1972000c0430132 0x2027c65f0a46)))) (q (q (q (w 0x604c804f00be 0x235a02ac46b0231 0x2e9424d81db02ae 0x9ac14182891596) (w 0x116c484851f0de6 0x4c442b8a231082 0xdc504846f1262 0x1c14392872708d6)) (q (w 0x45a039c0010086 0x16ac11d80810172 0xe3c19287c50c66 0xe842aa87ed0aa6) (w 0x123406880390746 0x105c2ad855d05c6 0x1a8437a86ef0d46 0x40c33586f90d0e))) (q (q (w 0x28c05880a11596 0x55c46b822b03b6 0xa2450f849b028a 0xdcc1be826b050e) (w 0xdc1e089090a3e 0x149c03980010086 0x11b4237832b0262 0x1c54344863e8073)) (q (w 0x401c87450d26 0x187201cc52700e6 0x1c5406880819082 0x2082050c7450d26) (w 0x21040aa811f0a26 0x117405080370782 0x4021803908b6 0xbc201cc52700e6)))))) (q (q (q (q (q (w 0x288c050833f08da 0xefc1de832d052e 0x149c0398039065e 0xb40c287428073) (w 0x10c01c802d96ba 0xbb201cc52700e6 0x784092811702ce 0x2741e5853307ce)) (q (w 0xe8408888830bbe 0xda414983330716 0x1fb417282db121e 0xe8403f88828143) (w 0x9ac07b825301e2 0x115c187851f009a 0x20cc05083bf1082 0x1bec2aa87af0aa6))) (q (q (w 0xb6415782b10566 0x7dc01b855b0aba 0x1d2c47e85e50c62 0x1a4438787310d62) (w 0x50c5ae86790e22 0x11cc23581a50262 0xe4212805508e2 0x149c000804300e6)) (q (w 0x7b40ae86fa8073 0x29404e853303b6 0xb1c5bc83a11106 0x69402d832b0562) (w 0x11c43f687a708e6 0x1794318855b0abe 0x1a4439886b111fa 0x1b040a18b5d0cf2)))) (q (q (q (w 0xe429380010086 0x160a026c46b00aa 0x1a8c09085c902de 0xcac51f80a30162) (w 0x1b40c4804b1462 0x9fc07380830262 0xbcc23682431042 0x173c02b8043009a)) (q (w 0x401c849d170a 0x279c06e80808097 0x292c0638abf023e 0x11bc2e78b850086) (w 0x57202ac00108da 0x11bc195805500de 0x11b40008b850086 0x13401c849d0096))) (q (q (w 0xe401686c08073 0xb60218527009a 0x28c09881c90f49 0x8a409081350073) (w 0x1bfc5ed81db11ae 0x9ac13f82871726 0x156c3d7865d0002 0x10c3948695130a)) (q (w 0x1222025c02d0e9a 0x147c0d283e10886 0x4c41fc84710362 0x6fc15781d102b6) (w 0x93c2388376809b 0x11cc00081d911d6 0x6fc03d802f009a 0x152429e8719051a))))) (q (q (q (q (w 0x4644c2855f0f7a 0x34448082d9139e 0x1ca43a689830d4a 0xb434a865d0086) (w 0x147a017c04b0002 0x90c5298459006e 0x1d344c186a5005e 0x1a5432e80430e52)) (q (w 0xbe0258001005a 0x14ca026c24314a5 0x220c08b80a503ca 0x2de41d080ef0222) (w 0xd40198051058e 0x6fc03d80790036 0x1d44269804d051a 0x273c352804b005e))) (q (q (w 0x1d3408c89831202 0x1cd435c87170002 0x1fb4068865d0cfa 0x26142af85490ab6) (w 0x10c01687290d2a 0x23c419281108037 0xbe06882e3175e 0x15a4017846b0e8d)) (q (w 0x1974394801b08f2 0xb438b87350d2a 0x26400084fb0086 0x26423781428003) (w 0x4033805f0c96 0x6e02f8ad28003 0xb634a85270d21 0xbe37d85270dfd)))) (q (q (q (w 0xce0008245021d 0x28640a981b903b1 0xd6000824504b6 0x3b2021c1350261) (w 0x41228415159a 0x13660e80008097 0xdba019c04b0065 0x4841bf813b0072)) (q (w 0xe6000824504b6 0x13e401c82cf0375 0x4122825b06fe 0xfc4008854a8073) (w 0xdfc01a84f90fbe 0x4122825b0cbe 0x292a008c5250072 0x28fc0268a3d07e2))) (q (q (w 0xdfc27c87db02b6 0x2cf201ac001048a 0x28f40d081311416 0xe60df8001048a) (w 0x9201ac0110069 0x41228a3f0996 0x55c1bf8246804b 0x13402ac02500a3)) (q (w 0xd431b80578506 0x10fa036c0010022 0x1d5c254872b0882 0xa140cd81a309ae) (w 0x6c40dc813080e7 0x484039828d037e 0xda445e8a33044e 0x18c43de82d9055e))))))) (q (q (q (q (q (q (w 0xc9c2af88a503e2 0x1c0405d837f019e 0x914008806d0cbe 0x2d3a008c5250002) (w 0x1b60008245147a 0x6c01280670085 0x6e29280b700da 0x286403681531751)) (q (w 0x4400d825b016e 0x4600082450a4a 0x91414680390099 0xa0c026401b8002) (w 0x157c3de80550036 0x442d4800102ea 0x40c05e81008037 0x1c3c26d85290cf2))) (q (q (w 0x161429f84fb0d62 0x48401881310362 0x6fc00885a904b6 0x4122801b1432) (w 0x3245ff82768037 0x40c080825b0146 0x17c000824502ea 0x1a9c3e940398cb2)) (q (w 0x2d7412d839b169a 0x412280c913ba 0x157c3d3831905b2 0x8c32c805f0072) (w 0x2dea021c0110036 0x6c40df8a2d00a2 0x96c01881210262 0x2018c001048a)))) (q (q (q (w 0x10ac0f7405586fe 0xc6409e873b07ce 0x22fa036c1210046 0x13e41fe806d07e2) (w 0x95410f81db00aa 0x1bec13a809f05f6 0x1ef43d380430062 0x15742af87af1066)) (q (w 0x196402f80390ab6 0x4122801b0e9e 0x149434840118022 0x144026401b8d2e) (w 0xd414640318002 0x1a5c02f80310506 0x4400082450c8e 0xc600886910a4a))) (q (q (w 0x28fc1468bc51415 0x91408e8283147a 0x9201ac00104c2 0x6c000803104c2) (w 0x23840f940118022 0x3ca018c05f004b 0x191c32f80cf04ea 0x400882450062)) (q (w 0x17c00880248063 0x2ada012c0310c9e 0x5c1f8804d15f6 0x195c4c58653008a) (w 0x96c09e813f0272 0x11c432f8001048a 0x4f4323864b00ce 0x4122802504b6))))) (q (q (q (q (w 0x2aac3ef804c802f 0x4e427a8a2f06c2 0xc6000824504b6 0x14fc30089d30071) (w 0x440d885850afa 0xc41fe80170242 0x96c09e813100ce 0x5e0008245004a)) (q (w 0xc60008a2d0099 0x4e401881bf002d 0x4122802504b6 0x409d8068802f) (w 0xc200bc017004a 0x96c00b828900a2 0x5e0008245004a 0x91431b8a1900ad))) (q (q (w 0x292a012c001002e 0xf34019804d147a 0x147a018c001048a 0x68449e88a90696) (w 0x54c02688eb147a 0x94018825b04fe 0x960008017048a 0x147c1dd83f109f1)) (q (w 0x9fc0a9813d178a 0x5c000824504b6 0x443e54031804a 0x460908131037e) (w 0xcc008803503b1 0x132008c0170062 0xc40198011147a 0x4600b8001048a)))) (q (q (q (w 0x2864141804b0099 0x5c01280110c6e 0x3ea008c001048a 0x200bc067019e) (w 0x1b7a000c01106b6 0x5b2008c6710152 0x2214564402585c6 0x2f740804031958e)) (q (w 0x7e425b40339592 0x28d43954035868e 0x10e19989228073 0x13e2022c20914d9) (w 0x290c18d404b908a 0x260c372404d80ce 0x14637386850c9a 0x15606880dd0d0d))) (q (q (w 0x1eea02bcac717b9 0x132c43740698826 0x2aec413881a80db 0x157429d855b0f5e) (w 0x1b6036815880e7 0x6a03dc05f0919 0x20b401b407f86b6 0x20e00389fc8103)) (q (w 0x26617c82ff0859 0x27e0a8814907cd 0x28637c83c50ded 0x103a057ca0d0dc9) (w 0x15ec0bb40b18bde 0x2f63cb87b68173 0xaa060c0d915e9 0x2dfc0ae40c7976a)))))) (q (q (q (q (q (w 0x25ac4b740d984fe 0x24c0fd40e7872e 0x3be2a382f081db 0x3ce2658b2b137d) (w 0x4a4403854900f1 0x1e9411a82310abe 0x19ec05484ed15ea 0x1ccc38986b50d26)) (q (w 0x29fc02e80010dd2 0x1f40ed86d30392 0x8e405f40798cb6 0x4374867b09da) (w 0x1d2c32d805d03b6 0x13b203cc6d300f2 0x2fe00086e917ee 0x1e6000807903fd))) (q (q (w 0x87409584710e79 0x2a430c855d0a76 0x1f0a07bc0010dd2 0x3ee05486190472) (w 0x19ec00089d10dd1 0x4460e484fc821f 0x25b40b2865b0152 0x1ba408785250ea6)) (q (w 0x1d2c33d80790002 0x43e36980670da6 0x19ec00089d70dd1 0x11ac31e411b8da6) (w 0x46c061827f170a 0x10203cc079021e 0x11ac429874505d2 0x2c5c0d788070382)))) (q (q (q (w 0x181c3de81290246 0x156c2af81e703ba 0x1a4c05f805d0152 0x8e432d8c1701ba) (w 0x1ccc38986b50cf6 0x1c9c37e80010dd2 0x1e436981050ea2 0x3760548b44817f)) (q (w 0x196c0e480a9002d 0x1bf400bc0010dd2 0x1e4238873d0256 0x1a4c00086e90da6) (w 0x72456f410f8cf6 0x1d2c08787450cb6 0x1e437e86d3017e 0x3dc3a240bf8e4e))) (q (q (w 0x7242c48795162e 0x1ba43998713002e 0x1ef4067865b0002 0x2fdc3498b870abe) (w 0x1ef42b9823c802f 0xdd207bcb870abe 0x1d4c08283af057e 0x5c3a581330396)) (q (w 0x1a4c5c3855b0f5e 0x1b4c38a867b17ee 0x5e05f80790dfa 0x35c4508087071d) (w 0x24e203cc7690baa 0x1a0432d40bf8002 0x35e05187690a7e 0x2582087c3230cf5))))) (q (q (q (q (w 0x1d2c2938751036e 0x35c061827f08de 0x214a06bc0170002 0x5a08dc2e7024e) (w 0x73c4f0411f88de 0x1c9a092c01703a2 0x13541ae896f00f6 0x24240d6882911a2)) (q (w 0x1ee18f8745002e 0x20dc1cd8a410369 0x16f439382d9055e 0x1e9c02f848d0632) (w 0x1a4c37e88990abe 0x228c061807b0267 0x1a4c33d865b0152 0x1d1410783bd077e))) (q (q (w 0x43a03dc125063e 0x1d4c393863b0a7e 0xf043dd884d0d26 0x47c3a5807b0e2a) (w 0x149c1bf875080f7 0x19ec32d80a91146 0x1ee03d811f0e96 0x43e33d85f70cb5)) (q (w 0xf0208fcb190645 0x47c1cf812586fa 0x47e33d86930e8a 0x47c39383af0249) (w 0x35c09940c38186 0x83c1de80a90f36 0x196c168831f0e8a 0x43c03d80c30cf6)))) (q (q (q (w 0x1ba200bc01708e6 0x161a00bc0170002 0x724296407b8002 0x17ac322812b0187) (w 0xdf400084730cd2 0xdfc33e83ff0a4e 0x2fcc33f40d78cea 0x19f4337801711aa)) (q (w 0xdec1be837301ae 0x19e206bc37f0cea 0x35e23880d708d6 0x19c2087c9210c89) (w 0x1843e780c505c6 0x19142ee81c9064e 0x80422183070c7a 0x1eec2c3890904fe))) (q (q (w 0x19bc000810f0cfe 0x19e429386670cee 0x35c23a846d0cfa 0xdfc1be866f1082) (w 0x43e1a187c0818b 0x5a08fc44517d9 0x47c25c84bb021e 0x2134335837f0cfa)) (q (w 0x14842a0837d0cde 0x30a406b8677018a 0x263a087c0c50cd6 0xdf41bf83550686) (w 0x147c183877c823f 0x2dac03a826b002e 0x11d4334866702de 0x19fc08f80c90002)))))))) (q (q (q (q (q (w 0x19ac33b8841021e 0x19bc42680d7018a 0x149c5f6407586fa 0x1d61bf867d00ea) (w 0x19e419381c90929 0x11d4333806108da 0x31433580d70cee 0x1d632280750ce2)) (q (w 0x316322898d0cc1 0x1912087c4bb0889 0x35c33b8893064e 0x19d41bf867d07fe) (w 0x161c302411f80ea 0x2cc400084af0962 0x19d41bf867d06e6 0x19fc06b80750bb2))) (q (q (w 0x20a208fc679023e 0x12e425d867f0f76 0x19bc1be83730ef6 0x5c1bf867d0cf2) (w 0x49603a8675023e 0x14e4223816b085d 0x206445d82b10b66 0x20cc105809f097a)) (q (w 0x1ee43b9877b1122 0x5c1e281250cd6 0x19e429383ff023e 0xdcc339866d0cc6) (w 0x19dc337884105ee 0x19f403a867501ae 0x78c11f411f86fe 0x9cc04f84a303d2)))) (q (q (q (w 0x1ee431288330c1e 0x148c43e84bb0ee2 0x5c1e289810cfe 0x19d433786730cc6) (w 0xe9c330409f8cfa 0x148c614850a824b 0x8cc31041338cfa 0x40998669024a)) (q (w 0x198c27384e304e6 0x19bc42082f70cda 0x1dc4312861b06e6 0x35c33b866b0a46) (w 0xdfc33e80750cea 0x2a640628670824b 0x19fc09284b9018b 0x47c335809f0bb2))) (q (q (w 0x210406b867700ea 0xdcc1bf837d0cde 0xc40e6880a824b 0x433480670256) (w 0x147c333826b02de 0x4943dd845b08de 0xdf41b9866b013e 0x35c2ec86771082)) (q (w 0x47c1bf80750cea 0x116c48440318cde 0x47c420837d0f76 0x199a018c0310cde) (w 0x19a40df81d30c6a 0x9ac409409f8002 0x191404f828d0936 0x189411784e307fa))))) (w 0xdcc3b884e70c36 0x47c42b80750cea 0x19fc291866f06f6 0x27e1bf867d0062))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,183),(1,1338782651207984607975840436797446),(4,11544100999),(7,11544101003),(8,119858981978135),(9,11544101011),(11,1982578),(13,138554572283932),(17,131950053294161),(18,481935192605712406),(19,14496686215),(21,14497235079),(22,136355549028380),(23,1117024661466521658),(24,16980320280),(25,157244794028046),(26,133605830910099),(27,16309264602),(28,1135035763588563019),(32,126033247002113479417102347),(33,1558361477936275485),(34,1000293334364073784938147889181),(37,1121523864255873208),(38,100956448244176647748976687),(39,138555109154832),(40,1080992565643927606),(42,12482994203),(43,14631256091),(45,1504258905759424519),(52,9335174025712856965314),(54,1139547611231617196),(55,12013895848),(56,1121528812863553730),(57,86746921329209985479163926),(58,15503925272),(59,136343267500048),(60,70374851690515),(61,9335169528161147633851),(63,138555176263708),(64,133605495488666),(65,133606099042451),(68,4612095891077146583065),(69,2028471242300489109506482273075206),(71,127242468005662085500534803),(75,133605830647955),(76,1630361895557537869),(79,14563573784),(80,8634112156672665083962),(83,199027308986435),(87,8634112154473641828406),(88,15053083657681976754216),(90,1139547059864952986),(91,16912449551),(92,14905446625006609326090),(93,1288168044376326158),(94,601709890642776143012215996550),(95,1089973925906169995),(96,117578587792400664234311690),(97,4722875446805297152017),(98,9003105606932915642392),(99,9298276039463032995975),(105,126458670022856),(106,14351864159359312551942),(107,15772360728),(108,1139530566653665458),(110,2029358046731238055953),(114,118761350152371),(115,1121524964841447634),(116,14698438842),(117,136905439977641),(118,102266796662935),(119,126458334429393),(121,9335174031210079273142),(123,16616688732438838669024236502295650318),(125,544965794837250073),(130,16712081522),(134,29922832695026112912244742),(135,4612231017211802509372),(136,508932599234871313),(137,873796743799586950),(138,124804368777350),(139,14905419600110310195234),(140,136355549028433),(141,145657968881034064474700805100757015912454),(152,1425454),(155,1117024661466521627),(160,70126220951342822276407470),(161,136355549028368),(165,76473745663680669208248497),(166,139104932765880),(170,16376553667),(172,1139547611231256744),(174,1139530565042978962),(176,157233854144537),(177,1288161447038025775),(187,10994736881380184383498),(191,7158178969948368552070),(195,76473229078273864857125019),(196,1053944579064430763),(197,1053937981860438154),(207,9298240005717674033199),(210,1117024664419311718),(214,76473745659147929032982703),(225,16643981327),(227,414381199000289302),(248,1135039055814803482),(250,1117024660527317121),(253,102266796662930),(254,133053390700723),(255,133053122240658),(256,139101979762861),(262,132503165083816),(274,69293554643706700057063938193233428509),(278,1135043457083310209),(286,2176931999321182937105),(288,297135834677144667480610062360),(311,11585118260682304167978),(320,9335169527058078810285),(332,133606300934298),(334,29058318350),(337,139104597401805),(338,1139547609620979900),(350,126457260597382),(354,9335137989217981399234),(361,73148867591322213893497014),(362,931005871798913197877985361976),(363,8486340043496535490607),(373,8855491030132271210539),(375,990912328303599755),(376,126458334429384),(378,128656552321162),(382,8966176092193809825986),(386,12214042647),(389,128108541444306),(390,1135039059036799105),(393,122407908650548009959440401),(394,16980582641),(400,76472638710395466014130190),(401,1288079524898250777),(404,1135039059909247105),(410,1121524965713928361),(412,1522266157712302098),(425,1116995524140351661),(429,2040049),(431,121510733488322),(433,13355960682153648021546),(435,9187568538578396356792),(438,157242645766166),(444,270248416054059022),(448,136903292166328),(472,1139532216458084546),(476,8855473083357954695207),(483,194620672491619),(484,194621209362531),(485,194621209395299),(487,16242229475),(488,16242262243),(491,2029353540382831616014),(507,3122383375952297372136621685297776514333548554),(515,13208413748962376736809),(518,13282160193960348811304),(527,1053963273782313099),(532,1292596872448065618),(541,15906463915),(546,563013732679901244),(551,9335174029561080512725),(552,9298280542513844068556),(559,29058318353),(576,833196170988953614),(578,120960977428627),(582,3948013103322346209294),(583,1139543761464467657),(588,576520133112717354),(597,1892398),(610,1035927973007777808),(611,19194372113),(612,1139547611231649980),(615,157242376814606),(622,216198623455789070),(624,138555110064257),(627,576527280542253112),(630,252231819058159630),(638,216198623455789073),(643,8966158071747785162956),(653,1080992565912363066),(656,3539072),(663,1139547611231650008),(666,14942159955973048975366),(667,15089733908562725388294),(668,15089887040847405711394),(669,3449143),(670,3481969),(671,3514655),(673,626472924366164548418442690754),(674,14315123789751604543522),(676,3481873),(678,14647165183078376472610),(679,14794739135668052885538),(681,3449113),(682,3416349),(683,133603750527158),(684,3383583),(691,1801510777770672240),(693,3187043),(694,13356005721448725102683),(696,51509613241051774149857492653679403030),(698,15975398314778928013338),(699,76473708662090184122540187),(705,211692274780913678),(707,76473708774696121416507574),(708,1360149213027319825),(710,118759470809171),(713,16624574905800796888285198),(714,3357676760570014154766),(715,3547447),(717,1558296054712647739),(720,563016481593065532),(722,9150638968851158327395),(725,14942313105852063088706),(728,11544100892),(732,1116972981198831736),(735,118755846389777),(736,3514703),(738,3187027),(742,4280162592939336482830),(743,1139547061408899277),(746,3514715),(747,9335115471767922434203),(748,15705358563),(749,1058466323049701515),(755,3481959),(760,32644945066125572801159182),(766,307042983687456028022492430370),(767,102266997989527),(769,15532703475857474396182),(771,252231818252861462),(774,3416435),(775,3449203),(782,972836349491232782),(783,157244794028054),(784,2454431560583041301546289728946210),(785,1558304301049856059),(787,1292565532004139034),(789,1116996073896149160),(790,133055068422323),(792,43985162944529),(796,2176931999321182937102),(798,8633923006042299809964),(800,157242377068598),(801,579422437386234018282077536410),(808,563012083009585200),(818,11544100888),(832,19193315345),(833,4722830383870988599310),(845,139104597401773),(847,819735405792378934),(850,1117024664687747178),(854,130306826453197),(855,133605831188693),(857,1135043461848514738),(864,1117024663614005338),(939,133605361385670),(943,138554572283928),(945,103366643605651),(946,3449209),(948,3506304),(950,2351232),(951,8590114830),(952,3383424),(955,4722884455657577693222),(957,544999334170386520),(958,133605428519114),(960,3547423),(968,16107872465),(972,11879653422),(973,14027399318),(975,216198623455821838),(976,139104596893867),(977,16712007864),(978,216198623187353614),(979,3481935),(983,3416379),(984,2580767),(988,3440768),(989,139103053611202),(990,3481903),(991,14765744323),(994,3122240455364105195389349438561857214248787978),(995,70370489188366),(998,3547439),(1000,3416445),(1005,1139547611231617208),(1008,139100771729562),(1010,1597590),(1011,1139547611231699122),(1014,3416411),(1016,1139547611231748312),(1021,126456320278555),(1023,136351858475181),(1024,103366642786347),(1026,1859759),(1027,16616688715103144019930474951534026758),(1028,2170465435547780508135207559380998),(1029,32340979549720044529565710),(1032,9150639005139001606187),(1034,136355885498585),(1036,3481963),(1037,11585073225236054728730),(1039,3416427),(1044,139104597278907),(1049,3449191),(1050,129207314784410),(1054,118761349931155),(1055,120410617782426),(1056,14564294850),(1057,990910679506051222),(1058,136903761952962),(1062,121510733349058),(1065,2028404386284037923462673126735878),(1067,132505379938498),(1069,1094477526070542490),(1074,133605361385622),(1076,981884781506158646),(1077,139104597270716),(1079,136905573990569),(1080,100067235512335),(1081,14942272563556993163270),(1082,103915862581386),(1084,1974318),(1086,563016481593032760),(1087,1558314197728321565),(1091,16711827606),(1092,8117553796213009563823),(1093,252231819058135054),(1094,282281160218219458583758716934),(1096,3473536),(1097,563012083009781840),(1098,1558304301117038621),(1099,3948044635120968810538),(1100,157234122432534),(1101,8590319642),(1102,35063091961364546388115530),(1104,8590147606),(1113,100067102228534),(1116,133605831155925),(1122,576491542320398358),(1123,8633913996085943459883),(1124,1094478076094660755),(1127,16711909584),(1128,15906570445),(1130,76473708765686171906408642),(1132,3039519),(1139,1121522765146947778),(1141,11879669928),(1144,43985431379985),(1148,9298276039463033012434),(1150,19193348113),(1151,4722911482202137485337),(1152,62127373238289),(1155,136905573990589),(1156,139104060407995),(1157,601707171482019217629267410998),(1161,70374851321870),(1162,70374851321873),(1165,120960977158219),(1168,563012083009314833),(1171,9335169527061367455956),(1174,114852675792886373922201692),(1175,1089990971088339142),(1176,139104530219221),(1178,102816686669997),(1180,8929066404873044705419),(1182,139100771664026),(1183,76473524199153047258488986),(1184,8929066404872709161106),(1186,70729097265498520244568235),(1192,1666447868389384242),(1194,103366643761299),(1196,9298280542513307295960),(1197,9298280542513911234761),(1200,1089974476467519658),(1201,76473598085222830704124086),(1205,16711786699),(1206,139100771729578),(1207,1053963273782313164),(1210,1094477525197996179),(1213,109420847483397314911485994),(1214,76473708765688922161774764),(1217,508965587872096273),(1218,157236269916174),(1219,1139547609755230402),(1225,139103053750466),(1228,873796744135131270),(1232,126457931284614),(1234,133605831172274),(1235,8966135553747634798738),(1238,2089335797133173826439968242941962),(1240,1080966169043017775),(1241,163425616307353245215308726278),(1242,132503702012077),(1243,15638012054),(1247,1139547611231699154),(1255,62127104802833),(1258,8590319638),(1260,4722830383871055749134),(1261,136901614207111),(1266,873796745880264850),(1267,102266125484090),(1270,1139547061408858300),(1275,115460466196614),(1277,1504261105521393734),(1279,1053962723422060682),(1281,8929070911221920907410),(1284,1974499),(1285,1139547611231781052),(1287,9335151511563211866284),(1289,118761350152338),(1292,139100771778736),(1297,1085488470972596418),(1299,73148498570862451714842824),(1300,13355929156955920621615),(1310,139100570378413),(1312,12483518599),(1314,100059517992987),(1315,13208386729564038815782),(1316,1116996073896149165),(1323,1630361895557619754),(1329,139104060399803),(1336,126450682748951),(1339,11544101031),(1342,138554908754131),(1346,2332722233172369314840953806209030),(1347,9150404784419448447030),(1349,136901815558313),(1350,136903225057464),(1353,6715403041492127555638),(1355,3166841946425577600608726120151796729356886022),(1356,134156727894235),(1357,133605361385607),(1372,1135044011537260713),(1373,11437499272096421175318),(1374,576524531696025650),(1375,128654404550762),(1377,11544125608),(1379,14630215707),(1382,1139547611231748280),(1383,1035858154019414039),(1385,11544100880),(1386,3800277003555106373646),(1388,128649974374415),(1389,9150620988537844391975),(1392,133605360877718),(1393,133606300934345),(1394,133605361328329),(1396,183623408468015),(1397,1288061932712206361),(1399,136904701575337),(1402,19193520150),(1408,157233317101585),(1411,4612203994514123972650),(1415,1396207697397170198),(1417,2213875024314650247182),(1419,247607957310063223079140941863),(1424,1932076679426187289),(1425,157233853874183),(1426,891425031574052344718489354278),(1427,4125806661722910743014263376384913609589063714),(1430,1089998668676251814),(1433,576519582752784426),(1434,1010267275345448851108805279782),(1436,82209907541635740163252238),(1445,5132066196407472388676893934026921),(1450,599233708111389553770578165932),(1452,183623811121199),(1453,119857170497679),(1454,131956025983003),(1464,14631002247),(1466,4496506894),(1469,131952939434096),(1470,1099011914909302966),(1472,108203104088588605979025455),(1474,139104463233197),(1475,157234122432526),(1477,1053910490579599466),(1480,139103456174248),(1483,8855491099955487432747),(1485,12482469904),(1487,139100771663923),(1490,119858311528538),(1492,139100771680424),(1506,1080994214576505000),(1507,9298212957725321977899),(1519,1090000315997306989),(1532,15906201768),(1535,1094477526070411414),(1544,1925166),(1555,8590417944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575820 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12e425d80c5002d 0x1764018867f013e 0x19f406b867700ea 0xdc511403186fe) (w 0x5c54c84af067e 0xc433784b90976 0x151203ac5d90cfa 0x1a0c0e081710182)) (q (w 0x19b4331806113b2 0x191400086690ce6 0x148c29087810cce 0x8dc33a86770cfe) (w 0x4334867d0466 0xcf4077409f88de 0xe941e08a230ce2 0x9ac2858661073e))) (q (q (w 0x85c0ed83530c7a 0x27c23786670256 0x14843b885970c4a 0xc433780010cd2) (w 0x1d433a867d0a46 0x309a03ac46b0cfe 0x19ac33e867f0a46 0xcfc077407580ea)) (q (w 0x1c204fc3c11446 0xc433788cf065e 0x25c040407180ea 0x416c80b31412) (w 0x117c02f85c3063a 0x28c3ab82af1536 0x191401b803110ca 0xc403880d312b6)))) (q (q (q (w 0xda038c46d00ea 0x11b404f8075875e 0x27e018866f00e2 0x28c23780250ccd) (w 0x19dc49782af0ce2 0x288c1d7809f08d6 0x96038866f0062 0x64c10384bd0c41)) (q (w 0x10b4253867d0132 0x183c27989fb07ca 0x12e43d385e71032 0x227444b85d30ba2) (w 0x941b583330712 0x11ac33b83c505c6 0x198c49782af059e 0xe7c33a80170cda))) (q (q (w 0x288c1d786710f76 0x27c038866f0062 0x18740688660804b 0x17c338846b0cee) (w 0xc8204cc0310c8a 0x19bc02f8099067a 0xf04322831f0552 0xc40388025076a)) (q (w 0x1a43f8402588da 0x2b9442640698a5e 0x26942ff84f880e3 0x34c01b8ae310ca) (w 0x3061e2856c8133 0x30a021c0430ce1 0x19d4333812b07fe 0x4334847108e6))))) (q (q (q (q (w 0x30e01286790a4e 0x261406480b50ce1 0x1db433f86611602 0x19dc33e85270ca2) (w 0x9433c81c900ba 0x30c0128679064e 0x15dc1a940c58cfa 0x121446884651426)) (q (w 0x19c453180b5075e 0x224c33f86611306 0x11d433a83ff064e 0x19e401880c50262) (w 0x30c33b8001004a 0xb4a061c6450cfa 0x20a429788d112c6 0x273a062c0011212))) (q (q (w 0x19c4068892f055e 0xebc1da80750c8a 0x19e40188661018a 0x19c2069c0c3004a) (w 0x19e433f8525122a 0x34c3228661004a 0x213426389b681af 0x2564290878101ae)) (q (w 0x149401880c30cde 0x9433c80d30cfe 0xa1c3b140d78c8a 0xd0c4328a130702) (w 0x4018866f109a 0x35c01b80d70186 0x1c603880368187 0x19e433f85250b7d)))) (q (q (q (w 0xf0418f80d3004a 0x30e01880c30c8a 0x1fb41b487570085 0x23f4318855b055e) (w 0x198433f8645019e 0xc433780710a5e 0x10e18f80c30cd6 0xe6c038ca410165)) (q (w 0xdbc1b4892f012a 0x18c447882af05b2 0x19843228791019e 0x10c18f80250062) (w 0x256061866b0002 0xc24228848f0661 0x10e0128043012a 0xebc33f85250f8d))) (q (q (w 0x28c199859b0ce2 0xabc3f6836f06d2 0x33c5c386310ab6 0x1984322832700be) (w 0xc402183c1073e 0x30c33580250cf2 0x2df434d85d88063 0x403484cb00da)) (q (w 0x19f42938c268087 0x19e4061866b0062 0x269400b4031804a 0x1b602f864c80d3) (w 0x25639281110ca5 0x24242648bc51491 0x34e08e827f0002 0x35e26e88011115)))))) (q (q (q (q (q (w 0x8f2088c1d71751 0x193437286d902de 0x3ea08fc1310d0a 0x49606782390ae2) (w 0x5c3ed89930991 0x136c3868bc7164e 0x94c135860d0256 0x6ac07e855b0f5e)) (q (w 0x59c091854501aa 0x1cbc58b81290212 0x934463816f0e16 0x412099c0010262) (w 0x149427f8b970946 0x1ebc30682530266 0x3541e380fd0ab6 0x42429c85450bc2))) (q (q (w 0x4a409181ab02ce 0x1c2c3978b170256 0x4c412688c702de 0xd6c3a140d58002) (w 0x157429d812481fb 0x1b943478aeb0152 0x19dc385872f0002 0x6a437c80fd1022)) (q (w 0x32407d867681fb 0x25b449e8b8b03b6 0x49600086e509f6 0x1d24291835b0e8d) (w 0x5943a180fd024a 0x258403a852e81fb 0x496000827f06fe 0x13b4117823101a9)))) (q (q (q (w 0x2b6405480f70f4a 0x19dc347865705d6 0x1cbc00086e50352 0x1d2409286f90e16) (w 0x3f423c86a50a4a 0x15640b140d582ca 0x9f418640f78002 0x197c292865881fb)) (q (w 0x7ac0ef88088267 0x86c10c81230252 0x1bb429286e6826b 0x149438841398002) (w 0x224392413b8e3a 0x258407283330686 0x4292867904c6 0x1634047408982ca))) (q (q (w 0x202403e809d0196 0x48c05482310422 0x1e942ae80d70252 0x724054805d0206) (w 0x1cdc38d874f0cfe 0x4cc09c80010112 0x1cc4292873680fb 0x1f61bf807c8113)) (q (w 0x1c9206bc0a90185 0x109c4d2850f074a 0x2e041f381db002e 0x14941dc873b043a) (w 0x72456a413d8002 0x4f409fc74f0e82 0x2bbc1fe84b90bb2 0x3541bf84f909ee))))) (q (q (q (q (w 0x156c3e8807f0272 0x40c2ae88330a76 0x4fa09ec13300ba 0x35c09e413f80ba) (w 0x9ac13e8287061a 0x49409c807f00fa 0x1d3203ec16501aa 0x1baa07dc0fb1306)) (q (w 0x4f600086e70a4e 0x119435686c101f6 0x3941dd890901a6 0x76c0ff84ad0192) (w 0x25b449e89550186 0x50c016858704fe 0x6a4000807d09c2 0x16aa03ec0d502ca))) (q (q (w 0x14c1a883131672 0x23c13d80f101ea 0x20242d1809d0196 0x13b411881170a9e) (w 0x14940b4816f0212 0x1e9409481230aba 0x157c2a4855b0aaa 0x14e02e80a90206)) (q (w 0x10c1b983f71089 0x14c1088135002e 0x1e942ae85530a76 0x2f1c054805d0206) (w 0x19ac343864f1362 0x1bbc5cb802f0a4a 0x1f446386f50de2 0x5c40b781090002)))) (q (q (q (w 0x11b437b405381aa 0x14ec10d812b00fb 0x17411c81030aba 0xd6c335864f1022) (w 0x14c06a816f0352 0x2b6c291874081a7 0x4ac4b6835b08da 0x4276821b03b6)) (q (w 0x14ec069805302ca 0x3c602e81030aba 0x2b6c10e81db0d65 0x14ec000846d0bb2) (w 0x14c02e81030aba 0x1cfc1e28b2481eb 0x5c236800115b6 0x1574419847901ea))) (q (q (w 0x14c11c805d0206 0x5a411885390bde 0x424078823501aa 0x3d427d856681eb) (w 0x153c029823908f2 0x42406a81690462 0x14c1ad80f1046a 0xa3c1488ae881e3)) (q (w 0x1cdc5cf84ec81eb 0x1cd207dc5230472 0x59407880fb06b6 0x3c6069805d00a6) (w 0x3ee33f85230cf9 0x30e06980f10185 0x157429d80770431 0xc540ed80c901fe))))))) (q (q (q (q (q (q (w 0x13a03bc96d127a 0x34c061807706b6 0x286203bc05302ca 0xf02061c9b50222) (w 0x116c1628841006e 0x34e49888570936 0xa2c125815f12c2 0x1bb413f8a090186)) (q (w 0x1b741ad86eb0a46 0x436c80c38002 0x3c406b807681e3 0x59406a816f00a6) (w 0x3c403b80a90cd6 0x59406a816f00a6 0x57c50480d280a7 0x414589610496))) (q (q (w 0x83203bc27f06b6 0x148c37540d383ae 0x2a401840d58dda 0x160429d82190223) (w 0x19aa09ac05d035e 0x13f411e80a901ae 0x14c09c801b0266 0x7f20a3c0d3037e)) (q (w 0x50a0a9c0010296 0x54c017802d047a 0x51c06981bf00a6 0x35c27e814282a7) (w 0x3920afc1bf027a 0x52c1bf80e58c5a 0x14c000815302be 0xca069c14701a6)))) (q (q (q (w 0x2d520a3c0570c4e 0x54e00081fd0502 0x18b40a98763110d 0x54e00081fd03fe) (w 0xeec5fc81250085 0x132c2648a0b02aa 0x13b433c41258492 0x4d609a805d0392)) (q (w 0x14c092813d0286 0x32405a4155845e 0x261447e86d90dbe 0x4342864d0c82) (w 0x2cc49f89a0816b 0x62c02480050102 0x11b403b81f904be 0x54c24e81050ffe))) (q (q (w 0x33c12b40058002 0x156c3d780050db2 0x13b436e8685016a 0x5540828067013e) (w 0xa341178153093a 0x76c02981a90002 0x13b406a400581a6 0x402780fb00ba)) (q (w 0x4e409a81328093 0x8bc024c04906b6 0x34c0ed8053051a 0x149439d4005800a) (w 0xfbc27940778e82 0xdfc443836f095a 0x27c13e80ec813f 0x41bf8aef061a))))) (q (q (q (q (w 0x2ae407e409f89c2 0x1384000809f03fa 0x34e02e8132813f 0x3b609c80d70b26) (w 0x7ec049809b110d 0x27c03b812b01da 0x14c00084e10272 0x26fa04fc00503b6)) (q (w 0x2c02076cacd066a 0x4dc0a182510f62 0x14c14380ed005e 0x26c0fe826b03b6) (w 0x4002827f03f6 0x1404f828300de 0x20a04fc35b00df 0x7ec0fe809308da))) (q (q (w 0x4116827d0107 0x3b604f806f000a 0x160a07ec11d0509 0x2a411c805d15b6) (w 0x12407d80c3009e 0x406a40c38002 0x3f412c80c281ab 0x11b400281db00a6)) (q (w 0x27e04f806f01da 0x20a061c3af0731 0x27c037800104fe 0x1741eb4005800a) (w 0x3ec06a804f0256 0x1cfa027c05306b6 0xd6c23687410a46 0x1741bc404f809e)))) (q (q (q (w 0x20e054866a80df 0x18aa04fc07301fd 0x3b618a80d58002 0xe6a03ac0750a3d) (w 0xb8c5d283af01c6 0x279c17a80610be2 0x2afc009800f15a6 0x13c249807480c3)) (q (w 0x1d6027831501aa 0x182076c0ed009d 0x116c07681bf0c7a 0x140d4844308ba) (w 0xc544f64061809e 0x18603a8061009e 0x16c44f3806f15a5 0x9ac13f828300eb))) (q (q (w 0x186027805300c2 0x14fc01281610169 0x3b618a81b30b0a 0x1fea07dc1610061) (w 0x2a403e8b1308da 0x1a12012c12b004a 0x94078864d00de 0x9fc0c4806701da)) (q (w 0x14c0d4800104d6 0x96030811d009e 0xf041ef837309d1 0x11b4248842f0dc6) (w 0x147c28e84430972 0x1bac0eb828d045e 0x1b7a03ec001062a 0x1f41cf83af112a)))))) (q (q (q (q (q (w 0x15743f6881f0eca 0x3b405a86850ab6 0x1b9403383150002 0x18402780530002) (w 0xebc3df407d804a 0x1061738040816b 0x7740f38853100e 0x1a343fd81c10432)) (q (w 0x1ce439687070dee 0x51400084c5159e 0x3b4094812b020e 0x157429d855b045e) (w 0x3ec2af87bd035e 0x1408e828d0c7a 0x9403e81d70352 0x14c033804f00c2))) (q (q (w 0xb842fe402588da 0xf2429a8a290866 0x1cc0f3812b0252 0x2a427681b30ad6) (w 0x207c3de81170a8a 0x1ac4398870f0cf2 0x9b40e4855b0abe 0x1bc11e8b87032a)) (q (w 0xbc0168143019e 0x92431e813d0d4a 0x14c0d4811d028a 0x8bc27d8025000a) (w 0x7a40a3404f851a 0x14c02b879f1362 0x36441e4061804a 0x1b9a03ec7e102ba)))) (q (q (q (w 0x15c030879f08fe 0x354092801700fa 0x110c28f83af0776 0x9400280530002) (w 0x1f82030c04f051a 0x7243cf811f0192 0x6a400086e70c9a 0x366012800500a6)) (q (w 0x1ffc53184f100f9 0x25b431e819d0f42 0x85404a40ed8002 0x51c21881b305c6) (w 0x157c4d8881f0f7a 0x15c019879f0ab6 0x50204ac02500a6 0x234423b85430596))) (q (q (w 0x13c427783d10782 0x3a428f80d5024a 0x35614683af10d6 0x2543a185890cad) (w 0x364019855f0f7a 0x3b406a805300c2 0x940278005051a 0x25144b640338352)) (q (w 0x18600084ce809f 0x20e00080830db1 0x20c02981bf0c71 0x161429f80610206) (w 0x13c02981bf035e 0xce0d480050066 0xca40ec815b0f45 0x13e01284e10352))))) (q (q (q (q (w 0x2ec5c385250df5 0x14943a140618036 0x98c03040838e92 0x161429f804f0332) (w 0x1402981bf035e 0x182027c0250066 0x160c2c280d70a7e 0x9409c80530366)) (q (w 0x14042818a9680c3 0x5c0ef8a84812b 0xf0c1fd84ef0962 0x9940648095085e) (w 0xabc17388530df6 0x1d3c0118b590632 0x7242aa870f0cf2 0x13742e185f50ab6))) (q (q (w 0x85403b829d0206 0x484091812b0252 0x4cc00d810b00c2 0x8bc1948049031e) (w 0x224041804f051a 0x14c01984e10272 0x1542019c025000a 0x2bbc1b987c501ee)) (q (w 0x138413e8b7b0036 0x19e438781330112 0x2232024c2dd05ce 0x12437d81e903ce) (w 0x4a40838211042a 0x1c3c09c812b00ee 0xdfc577404985ce 0x1bec13e8b7b009f)))) (q (q (q (w 0x10c4217804904a2 0x20c270826b00a6 0x1ebc09c812b00ee 0x190a024c025103e) (w 0x2114064819f109a 0x6c5778095070a 0x140d4827d16f6 0x41c044813b09c2)) (q (w 0x4ac03b81290246 0x19e438781330272 0x25ea00dc0250e9e 0x214c0f4856b007a) (w 0x9bc12a82510a8a 0x124225801b0df6 0x9ac029870f0e9e 0x41c04180890066))) (q (q (w 0x4e409581290246 0x207c3d78555004a 0x14fc0b081388037 0x72433f81af0b0a) (w 0x4cc029801b0a4a 0x7240b1401b804a 0x6c2bf855b035e 0x9402980010266)) (q (w 0x12629287248037 0x291200dc01b00c1 0x412a825103d2 0x120c18d4061802e) (w 0x1e9c59681af055e 0x202c2ce81210f7a 0x1f9c00b81e904a2 0x2dec5c888b3157e)))))))) (q (q (q (q (q (q (q (w 0x14c000804f13ce 0x9fc1358025000a 0x13e019801b0506 0x6bc26281c90771) (w 0x14c00080958366 0x11ec5c040bb804a 0x1b6405086f7085e 0x20cc03086fb0df2)) (q (w 0x15fc2c087af103e 0x17643f380170176 0x140298001009e 0x6c13f826b004a) (w 0x6a423b40058066 0x105403a404f804a 0x9ac0298005009e 0xcc00d828304fe))) (q (q (w 0x14c0378142800b 0x14017802d004a 0xcc135801b04fe 0xc2002c067004a) (w 0x33c12b859f1642 0x9606786268037 0x155c26489870085 0x149438040338002)) (q (w 0xdfc178404f8df6 0x1caa029c29b0542 0x236457540498092 0x7a41ec83d30946) (w 0x1be238800480c3 0x7a40bb803f0631 0x17842f78b250796 0x80c2a685390af2)))) (q (q (q (w 0x20cc3d3821d0436 0x8c0e281c10a76 0x160c2ae855f0d62 0x4ac08185250f4a) (w 0x34c03b80a9027e 0x1421280890266 0x1f401b80e48047 0x41bf80c5075e)) (q (w 0x26c416b403f86b6 0x12041c040758002 0x1d40f4806705e2 0x136c0188023007e) (w 0xdfc00b835b00de 0xb3c240804a8143 0x19c513892f054e 0x14c00b807503d2))) (q (q (w 0xcc050837f089e 0xc40378023007e 0x1e6a025c4db06b6 0x10dc156839b00e2) (w 0xd14467851f08ae 0x113c050804b075e 0xcc000837f00a6 0x1bc0118005007e)) (q (w 0xce26d835b0062 0x12e1dd8515120d 0xcc41e781871069 0x2a3402180ef144e) (w 0x12c467837f00a6 0xcc1418287029a 0x1bc011803f000a 0x8e26d835b0062))))) (q (q (q (q (w 0x13416c8bdf0911 0x1448089cf0622 0x72411e8165019e 0x437186d90c9a) (w 0xa8c42280428067 0xcdc04740438996 0x33c05281ed013a 0x9b40f18252809b)) (q (w 0xce1ed803280a7 0x10c01984710dc5 0x157c29e87bd0f4e 0x21c401f86d9170e) (w 0x1b7437381390d0a 0x140d480010046 0x2b8c426402386b6 0x149c33c4033806e))) (q (q (w 0x180c3a6403f8cfa 0x2a408181c90aba 0x4ac0a1805d01ba 0x1bc011813d034a) (w 0x14011846b007e 0x8e4228b4a800b 0xc1c360877d09a9 0x2a402f848d0556)) (q (w 0x4640a1802d08ca 0x147c352813d007e 0x1ffc239846f141e 0x14098828d0002) (w 0x17600288788087 0x7a400b8805096d 0xe7c0e38333005e 0x14ec10c81db01a2)))) (q (q (q (w 0xebc36083230aba 0xa34117802d0086 0x14098803f0152 0x76c03e805d027a) (w 0xc8c2ae853b0432 0xfc01686c10152 0xeec1d7805d027a 0xfe146822f0086)) (q (w 0x73c0e981d103e9 0xfe0028131007e 0x43400e80210639 0x14e430b82250856) (w 0x1e9c26d8061009a 0x206c13880530abe 0x1ebc12b81730212 0x2aec0a480d10ab6))) (q (q (w 0x187c2ae853b043a 0x760f48387049a 0x52400e86730481 0x2aec10e82710212) (w 0x14ec40d825700a6 0x187c2ad855d0f5e 0x934068838709b6 0x2ea44f3401d83d2)) (q (w 0x73c54584fb003a 0x44418a814b002e 0x760028131007e 0x4c401f8a8b0b61) (w 0x4c40e7801d000a 0x4459401d800a 0x4c401f81cf1516 0x7455f4021800a)))))) (q (q (q (q (q (w 0x4c40e78a8b0042 0xfa00ec03f000a 0x1cc28d4021824a 0x5c18a811106da) (w 0xa3401081ad00aa 0x4c400e803f0002 0xc540008051000a 0x1cc575401d807e)) (q (w 0x44379867100ae 0x10e00086df0d16 0x2cc01380290379 0xab4444879b068a) (w 0x13c4230819d0782 0xebc43582a50a3e 0x6b400b8043016a 0x7400081cf0042))) (q (q (w 0x860028131007e 0x2cc1d788430735 0x2e9426884f101c6 0x2ea4507800f0026) (w 0x2a2c000802113b6 0x4c401f8315003a 0x18344a84021800a 0x5c2ad80c303d2)) (q (w 0x2e9457584b901c6 0x283c007801302b2 0x199445985b113ce 0x40108a3d1752) (w 0xfc00e83151516 0x4c423980050262 0x14608401d800a 0x9e144801c8043)))) (q (q (q (w 0x3c004806b0379 0x140988ac314ee 0x2600e8283004e 0xe6c30a80c90ae9) (w 0x8c1998303094a 0x9ac07480e7119e 0x92418a802104fe 0x2400e804b08ea)) (q (w 0x7a425c80050262 0x289a007c4cb002e 0xdfc46780ef151a 0x12c23a84cb001e) (w 0x5340028131003a 0x21ba007c0090492 0x26004800f06fe 0x17c08c82e30b29))) (q (q (w 0x2b1c36086a50286 0xd1c0fd89a508de 0x2400e827f0002 0xccc01084750bb2) (w 0x12da007c0050262 0x156c3d7825303b6 0xb408880cf01fe 0x11d42ec801d04d6)) (q (w 0x4c4004800f0042 0x14098846f000a 0x444067809e801f 0x9c004805d005a) (w 0x1732004c00f002e 0x239c057806d0666 0x2bbc25c8017151a 0xdfc43787db06ce))))) (q (q (q (q (w 0x33c36e82490042 0xa0c459805d027a 0x7400080090d0a 0x3e00284aa8013) (w 0xccc064842911f9 0xc2c513839b078a 0xa9c4b580170972 0x534079886f09f2)) (q (w 0x193c1bf80230096 0x1be400083150492 0x176414189e70de2 0x2400786f70042) (w 0xba007c01d04fe 0x9fc004800f08de 0x260028131003a 0x5a007c6b3002d))) (q (q (w 0x11bc270401d8962 0x8600480050262 0x214c40381730081 0x33c0ee81e716ea) (w 0x98c093812f009e 0x14ec08581db0436 0x17c2ad855d1116 0x63c23980830d02)) (q (w 0x4c41178329050e 0x4e40888089000a 0x1dc099802100fe 0x122011c00900ba) (w 0x12dc1998623134a 0x1cc129801703b6 0x9ac010807f019e 0x20c4028023051a)))) (q (q (q (w 0x156c3f687af08e6 0x44400281310d02 0x2402e81330272 0x26945ad8268804f) (w 0x29f42568347037a 0x241c27c830b02ae 0x13c49a837f061a 0x1740108805004e)) (q (w 0x4c4011828d0012 0x140988475000a 0x240e7830c8047 0x4c401181d100ba) (w 0xa640244023800a 0x1e4426b805f091a 0x233c27b84f9063e 0xa140c1825d0106))) (q (q (w 0x8403f875f0152 0x66c19481330272 0x2400281310046 0x13e40198366804f) (w 0xca409d8021077a 0x9c00480230336 0x7a40128898804f 0xa32012c02302ca)) (q (w 0x9c0118a8b11d6 0x9e00281310042 0x7c403b805b0235 0x2241e0831f08ea) (w 0x181c00d818f0266 0x1c6c2af87a7045e 0x156c3d7825504ea 0x33c09c81111132))))))) (q (q (q (q (q (q (w 0x1fc0b2817b0106 0xca40bc804f0042 0x140988023004e 0x176404c401b8012) (w 0x6c012801708ea 0x5e402781390222 0x9c194817b00fe 0x4c401080090046)) (q (w 0x841bf805d000a 0x1482004c76d000b 0x70c3b7401b800a 0x1bac33e80a9000a) (w 0x40ff402190b6 0x2682011c0070042 0x16e404d87191332 0x9a401080bf0046))) (q (q (w 0x8e4ba80168043 0x226a012c0050edd 0xd0c00b4027800a 0xb624e81fe8053) (w 0x1392017c00509c5 0xd0400b4033800a 0x1062568016807f 0x5a021c0050a11)) (q (w 0x127440a404983f2 0x13647c80168097 0x249a027c0051189 0x143b84053893a) (w 0x15e00284e680ab 0x1da202dc0050f71 0x14448405d800a 0x186357801680bf)))) (q (q (q (w 0x5a035c0051141 0x127446a406f8eae 0x1ce45c801680e3 0x24e203ac9a7002d) (w 0x242c00b4077893a 0x1fe002877680fb 0x280a041c8c9002d 0x2a6c00b4089893a)) (q (w 0x26654c8016811f 0x5a04dc49d12f9 0x144ec409d95c2 0x28600289d4813f) (w 0x5a052c49d12c1 0x12745c240b585fa 0x25e04b80168177 0x1a0a01bc037002d))) (q (q (w 0x1df400b40bf800a 0x33e2838016818b 0x173a069c49d01d5 0x1448940d5893a) (w 0x3660028b3281af 0xb4a06ec0050931 0x2ffc00b40e3893a 0x39e24e894081cb)) (q (w 0x5a074c0051579 0x1449640818102 0x3b600288fe81d7 0x5a01ac035002d) (w 0x219400b40bd817a 0x3c624e862c81df 0x1e200bc0c7002d 0x5fc1334005800a))))) (q (q (q (q (w 0xa44ff40798106 0x31e06e86e48107 0x112025c04b1051 0x10241d483a70b56) (w 0x1160a880eb021e 0x1b94022846f0dcd 0x1bb436d869d0dc2 0x186c312802f08e6)) (q (w 0x1bb4543887d00aa 0xeec34283730096 0x1a7a022c37f0dd6 0x35c36f848505de) (w 0x594073404b90e2 0x1b9c3e680c90b12 0x4c4236801b004e 0x210402580070c9a))) (q (q (w 0x1141dd86850dba 0x9fc06a809a81d7 0xa038c0710402 0x2c0425180cd0196) (w 0x183c373846b015e 0x16c3bd823b0a7e 0x1bb4543887d00ba 0x12c326801900e2)) (q (w 0x21041be837b0062 0xdcc36e86db0d3a 0x4c41dd824d0d0a 0x1b8c1bf86eb008a) (w 0x14fc320401981d6 0x6600c86d900ba 0x9a022c5e700bd 0x24c04e404b81a2)))) (q (q (q (w 0x1c603a8069012e 0xa441f86dd1081 0x1a402480291426 0x20fa03ac5d900e2) (w 0x1341d686ad0bae 0x1a4014837f1082 0x176c03a407380e6 0x211404780cf0d3e)) (q (w 0x12401486dd107e 0x23a024c07100d2 0x1ce070807d00e6 0x13203ac0710dba) (w 0xa40308049075e 0x1cc1cc404980ea 0xa436e80710092 0xaec05a85d88093))) (q (q (w 0xa436e83710572 0x28c03540738092 0xa41cc80c900e6 0xb341fa82bc80e7) (w 0x1a7c048837101de 0x3141cc804700e6 0xd7a023c0490052 0x284a039c0470dba)) (q (w 0x176421e80810122 0x1cc03780ef07ea 0x11e0148049008e 0x3d2024c1110049) (w 0xfaa037c05d0b82 0x11bc362812b008a 0x11b43838295051e 0x1be03786c480e7)))))) (q (q (q (q (q (w 0xc5c23e8473014d 0x20cc3d3881907ca 0xa44147805b00be 0x1c3c383806f052a) (w 0x1be037847500e6 0x1be03780010db5 0x18e03180db0201 0x10141f282c1005d)) (q (w 0x14e21d8052805f 0x2022039c11100d5 0x1bc29a407580de 0x206037853680fb) (w 0x26ca047c06f10e5 0x1bc4d6409180de 0xe0378002812f 0xe62037c0010c81))) (q (q (w 0xd403840a78052 0x10b40c9809080e3 0x291a048c2e314ae 0x3240134045808a) (w 0x2ce05987e4816b 0x282065c0010db9 0x44c00740a18152 0x6f409840a9822a)) (q (w 0xec01e80d8819b 0x33e0bc8130807b 0x35608481070365 0x1b62032c0651645) (w 0xec448d406f80de 0x36615782b715d2 0xec0c8807d0171 0x2b407c80bf013e)))) (q (q (q (w 0x444037403b8156 0x1ac3408b9a80df 0x14fc037805d0a7e 0x4c2037c00100ba) (w 0x6a40c540b98306 0x3ae0c0813081b7 0x4c2077c1cf0261 0x1dc09840f3900a)) (q (w 0x3d64f2813080ef 0x4c207bc9f70261 0x2a4c09840f99516 0x2f605e813081f7) (w 0x4c2010c0210261 0x1e409840fd82fe 0x3fe340865680f3 0x2ea2082c24d00dd))) (q (q (w 0x41e037827f01f2 0x9a403b80f113fd 0x2e4037410980de 0x386070806e8173) (w 0x1ba06fc0df00dd 0x994037410b84be 0x44e134806e821b 0x1ba067c0cf00dd)) (q (w 0x9fc03740eb81d6 0x46613e806e822b 0x1ba08dc25900dd 0x8c037411d84ba) (w 0x1de03b806e8047 0x1ba08fc93d00dd 0x22403741259432 0x49e2ed806e8113))))) (q (q (q (q (w 0x1ba094c96d00dd 0x574037407b80f6 0x296052806e825f 0x1ba098c82900dd) (w 0x39403740e381c6 0x39e073806e81cb 0x1ba01ac03500dd 0x2f403741338fc2)) (q (w 0xe0828002817b 0x1ba010c02100dd 0x1e403740fd81fa 0x1e6082809080df) (w 0x129a01dc1050075 0x2ac0428087015e 0x1a40858082810b 0x1c400b80a88107))) (q (q (w 0x18420f40178052 0x264014801709b2 0x1bb454384a0802f 0x169439f4061815e) (w 0x21e08d809a80e3 0x2463718b070dd9 0x26637183630dbd 0x26e39d83630e49)) (q (w 0x2a608f80cf020d 0xe41e2800500f1 0x17c40c87410e92 0x1600d878100c6) (w 0x2e407e834513fd 0xe460881088073 0x14c1cd403980ee 0x43c32f4053875e)))) (q (q (q (w 0x1a0407f865d0cb2 0x21e4044826b0222 0x14fc307805300c2 0x17402d8333067a) (w 0x1c07380b913fe 0xe6201cc0770072 0x2f201fc3ab007e 0xac02685d9024e)) (q (w 0xa405380c306be 0x4ca01cc039007e 0x33c6088879010e 0x40c06b8010807f) (w 0x1c8a008c05d0a7e 0x136390872b160e 0x1a0400280c10ca9 0x14fc088806501fe))) (q (q (w 0x1602f881900ba 0x26a026c04d0e49 0x14408880ff000a 0x17c40c805d0a7e) (w 0x166088165009a 0x14fc08180110609 0x14602c801180ba 0xe401f88790009)) (q (w 0x1b4088821c800b 0x484089801103b6 0x4600d8597019a 0x3bc3cc801301cd) (w 0x14008c0510022 0x15c39440058072 0xac221837301ba 0x12e4020851f05aa))))))))) (q (q (q (q (q (q (w 0x1ec01b806f045e 0x59408a8133024a 0x1e6405c80550c36 0x13a009c0cf1586) (w 0x3ec063402b8222 0xac36f86ed0dce 0x76c08d828d045e 0x2b0c3cc8013001e)) (q (w 0x33c0b280050072 0x1643c80b90bb2 0x3e0888239009d 0x1b94342887f0dd9) (w 0xc400780138dbe 0x1742ea811303b6 0x8401c8c11023e 0x2443734005800a))) (q (q (w 0x3b4038400f8dca 0xdcc00c84a10062 0x38c35688d10666 0xebc507851f0972) (w 0x1952010c05b0c1e 0x2dc32c8657160e 0x84039800e8057 0x33c0b280c910f2)) (q (w 0x8605c8005023a 0x1ac08880990dc9 0x2e402f88190042 0x8600280c902ca) (w 0x8406f802d0251 0x43c3734031800a 0x44437586e50dda 0x32403580a504d6)))) (q (q (q (w 0x1401880211822 0x454052403190f2 0x1cc00940218042 0x1742ea80050192) (w 0x8601080311822 0x147c062830712dd 0x1a400b8875075e 0x30442ec80e10052)) (q (w 0x3da00bc0050042 0x4bc0988b710082 0x1ac0518035006e 0x44400940298192) (w 0x1742ea806b0052 0x176400b80050192 0xaa002c0211822 0x3c08880250d02))) (q (q (w 0x17429f810710f2 0x30440028165019e 0x1a3a00bcc110212 0x34434b868d160e) (w 0x3c088806b16ba 0x33c0838879009a 0x5c008800502ca 0x111405b400f9822)) (q (w 0x1ac0128b5d01fe 0x14fc2ea80130222 0x7425c808300ba 0x2b0c07c826b0236) (w 0x304443c80cf01d6 0x28c04e401181e6 0x1b458780cc802f 0x6c2cb802500b2))))) (q (q (q (q (w 0x5c08981db0037 0x4c088801a802f 0x3d400b805d0baa 0x44011811303b6) (w 0x140078c110152 0x404088806c800b 0x32402e853f00d6 0x162558001000a)) (q (w 0x17c3de80670129 0x2682007c00502ca 0x44c00380f10126 0x402003c00f01ce) (w 0x36a007c0250076 0x2ec016846b001a 0x1a006c11f0266 0x28433a401188d6))) (q (q (w 0x1c00680048027 0x14fc06a800e801b 0x3e02f87bd00ba 0x5e0ef8233042d) (w 0x1f420383d5022d 0x5c40b483c51702 0x2fc0078085015a 0x179c3de802501aa)) (q (w 0x4ac00b860f00be 0x14033805b0a76 0x5c40408b348037 0x2fc04280ad029e) (w 0x16c3078025013e 0x17c2f3812b07ce 0x1c43a38067003b 0x1423c801b0d72)))) (q (q (q (w 0x171404783388037 0xb2420685e90bda 0x21f401980e9069e 0x186c0918213042a) (w 0x8605684bb00aa 0x1d411b814f0065 0x8400b81b10366 0x940808085015a)) (q (w 0x15430d805d0a7e 0x183c29d805f0f7a 0x1ce439686ab00b6 0x1cfc3a080670976) (w 0x5e23c80050036 0x168402183010115 0xe0468003040a 0xc096801f00fd))) (q (q (w 0x14fc0128101007a 0x183c251862500ba 0x17c2f3802f00b6 0x1b9403380550c36) (w 0x1bb405786eb150e 0x1a7437086e300c2 0x4402d860f002e 0xe0068007000a)) (q (w 0x142128067001d 0x72008c0050026 0x1ef406a800f078a 0x136c23c806700be) (w 0x29c4012400f800a 0x440028067001e 0x432007c0070006 0x130c25181db0232)))))) (q (q (q (w 0x183c370818f012e 0x204058401180b6 0x6c400f82c3029e 0x22ca009c07f008a) (w 0xf4009801101a6 0x11e40128101010a 0x14fc376869d09b6 0x183c02f87bd00ba)) (q (w 0x1b9405786e300b6 0xc007846b00ce 0x2d40038005001a 0x19c0024003800a) (w 0x21a457440078092 0x141b782af01b2 0x9c2e080a30192 0x64002805d004a))) (q (q (w 0x19c00380030dca 0x360018471000a 0x1b9c00289210c99 0x11b423886ed0dca) (w 0x400680070006 0x28c06480e48003 0x40028af50202 0xe004800500ce)) (q (w 0x11c342804b0dbd 0xc0008005000e 0x2001c00b0003 0x400180b3002a) (w 0x80cb041e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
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
  intro h15 h31 h39 h55 h59 h61 h79 h80 h90 h95 h96 h107 h112 h114 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u96 (R u80 Z819 80) 96) 112)
  have u76 := (R u112 (R u96 (R u80 Z822 80) 96) 112)
  have u72 := (R u112 (R u96 (R u80 Z823 80) 96) 112)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u43 := (R u107 Z2170 107)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u111 := (R u127 (R u112 (R u107 Z2414 107) 112) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have good : Claims4 f s2575820 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z1286 u90 90),Z2653,Z3826⟩,⟨(R u1 Z415 1),Z1535,Z2876,(R Z3942 u78 78)⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u34 Z1922 34),Z3191,Z4064⟩,⟨Z1063,(R u107 Z2257 107),Z3539,Z1063⟩⟩,⟨⟨(R u1 Z104 1),Z1370,(R Z2696 u114 114),Z3866⟩,⟨Z472,(R u98 Z1730 98),(R (R Z2933 u59 59) u61 61),Z3985⟩,⟨Z917,(R u39 Z2015 39),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4127⟩,⟨(R u82 Z1115 82),Z2336,Z3596,(R u82 Z1115 82)⟩⟩,⟨⟨Z218,(R Z1420 u32 32),(R Z2751 u125 125),Z3891⟩,⟨(R Z587 u16 16),(R u34 Z1801 34),Z2971,Z4017⟩,⟨Z964,Z2096,Z3339,Z4157⟩,⟨Z1185,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3686,Z1185⟩⟩,⟨⟨(R u39 Z310 39),(R Z1494 u95 95),Z2799,(R (R Z3918 u76 76) u78 78)⟩,⟨Z664,Z1862,Z3089,Z4042⟩,⟨(R u82 Z1012 82),(R u98 Z2157 98),Z3465,(R u82 Z1012 82)⟩,⟨Z1241,Z2604,Z3774,Z1241⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z1299 18),Z2664,Z3830⟩,⟨(R u1 Z423 1),(R u96 (R u80 Z1646 80) 96),(R Z2882 u55 55),(R Z3948 u78 78)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1942 98),(R Z3199 u61 61),Z4092⟩,⟨Z1071,(R (R Z2297 u47 47) u61 61),Z3547,Z1071⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1390 u95 95) u123 123),Z2710,Z3875⟩,⟨(R u15 Z518 15),(R u98 Z1736 98),Z2946,Z3998⟩,⟨Z934,Z2027,(R (R Z3290 u32 32) u48 48),Z4131⟩,⟨Z1129,Z2349,Z3632,Z1129⟩⟩,⟨⟨(R u65 Z239 65),(R u96 Z1438 96),Z2761,(R Z3899 u72 72)⟩,⟨Z618,(R u34 Z1813 34),Z2991,Z4024⟩,⟨(R u18 Z972 18),Z2109,Z3395,Z4161⟩,⟨Z1192,Z2512,Z3715,Z1192⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z1499 u95 95) u125 125),(R Z2805 u114 114),(R Z3923 u76 76)⟩,⟨(R (R Z668 u78 78) u79 79),Z1872,(R Z3095 u59 59),Z4047⟩,⟨Z1027,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3491,Z1027⟩,⟨Z1248,(R (R Z2619 u55 55) u59 59),Z3793,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1343,Z2678,Z3839⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1666 1) 34),(R u119 Z2888 119),(R Z3957 u78 78)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z1959 39),Z3220,Z4096⟩,⟨(R u18 Z1077 18),Z2309,Z3570,(R u18 Z1077 18)⟩⟩,⟨⟨Z146,Z1397,(R (R Z2724 u55 55) u61 61),Z3880⟩,⟨(R u107 Z558 107),(R u39 Z1752 39),(R (R Z2960 u123 123) u125 125),Z4009⟩,⟨Z938,(R (R Z2060 u72 72) u103 103),Z3321,Z4145⟩,⟨(R (R Z1154 u31 31) u55 55),Z2361,Z3639,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z261,(R (R Z1469 u31 31) u61 61),Z2778,(R Z3905 u72 72)⟩,⟨(R u15 Z622 15),(R u98 Z1836 98),Z3003,Z4030⟩,⟨(R u18 Z985 18),(R u34 Z2122 34),Z3432,Z4165⟩,⟨(R u96 Z1213 96),(R Z2539 u114 114),Z3737,(R u96 Z1213 96)⟩⟩,⟨⟨Z363,Z1508,(R u127 (R u119 Z2843 119) 127),(R Z3930 u76 76)⟩,⟨(R Z692 u16 16),Z1898,Z3113,Z4052⟩,⟨Z1039,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3498,Z1039⟩,⟨Z1259,(R u119 Z2627 119),Z3803,Z1259⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1364 u31 31) u59 59),Z2691,Z3854⟩,⟨(R u65 Z450 65),(R u98 (R u65 Z1692 65) 98),Z2897,Z3981⟩,⟨(R u82 Z901 82),(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z3224 u125 125) u128 128),Z4100⟩,⟨(R u82 Z1103 82),(R (R Z2325 u111 111) u125 125),Z3582,(R u82 Z1103 82)⟩⟩,⟨⟨Z194,Z1404,(R u119 Z2730 119),Z3884⟩,⟨Z573,(R u107 Z1781 107),Z2965,Z4013⟩,⟨Z952,(R Z2086 u43 43),Z3328,Z4153⟩,⟨(R u119 Z1162 119),(R Z2380 u78 78),Z3668,(R u119 Z1162 119)⟩⟩,⟨⟨Z300,Z1478,Z2788,(R Z3914 u72 72)⟩,⟨(R u15 Z632 15),Z1852,(R (R Z3017 u90 90) u114 114),Z4034⟩,⟨(R u82 Z1007 82),(R u98 Z2145 98),Z3460,(R u82 Z1007 82)⟩,⟨(R Z1231 u72 72),(R u34 (R u18 Z2561 18) 34),Z3756,(R Z1231 u72 72)⟩⟩,⟨⟨(R Z377 u16 16),Z1520,Z2859,(R Z3936 u76 76)⟩,⟨(R u15 Z735 15),(R u34 Z1906 34),(R (R Z3122 u123 123) u128 128),Z4060⟩,⟨Z1051,(R (R Z2244 u43 43) u48 48),Z3521,Z1051⟩,⟨Z1280,(R u119 Z2639 119),Z3813,Z1280⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1290 18),Z2654,Z3827⟩,⟨(R u1 Z417 1),(R u96 Z1541 96),Z2879,(R Z3943 u78 78)⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u98 Z1932 98),Z3192,Z4083⟩,⟨Z1064,(R u112 Z2261 112),Z3540,Z1064⟩⟩,⟨⟨Z113,Z1375,(R Z2697 u114 114),Z3868⟩,⟨Z512,(R u98 Z1731 98),(R (R Z2934 u59 59) u61 61),Z3986⟩,⟨Z922,(R u39 Z2017 39),(R u63 Z3265 63),Z4128⟩,⟨(R u82 Z1120 82),Z2338,Z3602,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u96 Z1425 96),Z2753,Z3892⟩,⟨(R Z588 u16 16),(R u34 Z1802 34),Z2972,Z4018⟩,⟨Z966,(R u107 Z2102 107),Z3341,Z4158⟩,⟨Z1186,Z2488,Z3688,Z1186⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R (R Z1495 u95 95) u125 125),(R Z2800 u114 114),(R Z3920 u76 76)⟩,⟨(R (R Z665 u78 78) u79 79),(R u39 Z1866 39),(R Z3092 u59 59),Z4044⟩,⟨Z1021,(R u98 Z2160 98),Z3467,Z1021⟩,⟨Z1242,Z2610,Z3786,Z1242⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u18 Z1303 18),Z2665,Z3832⟩,⟨(R u1 Z424 1),(R u96 (R u80 Z1649 80) 96),(R Z2883 u55 55),(R Z3951 u78 78)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1943 98),(R Z3200 u61 61),Z4093⟩,⟨Z1072,(R (R Z2299 u47 47) u61 61),Z3553,Z1072⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1392 u95 95) u123 123),Z2719,Z3876⟩,⟨(R u15 Z524 15),(R u98 Z1739 98),Z2947,Z4005⟩,⟨Z935,Z2030,Z3317,Z4132⟩,⟨Z1141,(R u112 Z2356 112),Z3633,Z1141⟩⟩,⟨⟨Z244,(R (R Z1444 u76 76) u90 90),Z2762,(R Z3900 u72 72)⟩,⟨(R u15 Z619 15),(R u98 Z1826 98),Z2992,Z4026⟩,⟨(R u18 Z974 18),Z2115,Z3399,Z4162⟩,⟨Z1201,Z2513,Z3729,Z1201⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z1500,(R u127 (R u119 Z2834 119) 127),(R Z3924 u76 76)⟩,⟨Z679,Z1877,(R Z3096 u59 59),Z4048⟩,⟨Z1032,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3493,Z1032⟩,⟨Z1251,(R (R Z2620 u55 55) u59 59),Z3795,Z1251⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1349,Z2681,Z3840⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1668 1) 34),(R u119 Z2889 119),(R Z3958 u78 78)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1965 39),Z3221,Z4097⟩,⟨(R u18 Z1083 18),Z2311,Z3575,(R u18 Z1083 18)⟩⟩,⟨⟨Z158,Z1398,(R (R Z2726 u55 55) u61 61),Z3881⟩,⟨(R (R Z559 u76 76) u79 79),(R u39 Z1765 39),(R (R Z2961 u123 123) u125 125),Z4010⟩,⟨Z941,Z2064,Z3323,Z4147⟩,⟨(R (R Z1155 u31 31) u55 55),Z2363,Z3641,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z262,(R (R Z1470 u31 31) u61 61),Z2779,(R Z3908 u72 72)⟩,⟨Z628,(R u98 Z1837 98),(R (R Z3013 u90 90) u114 114),Z4031⟩,⟨(R u82 Z997 82),(R u34 Z2125 34),Z3434,Z4166⟩,⟨(R u96 Z1217 96),(R u34 (R u18 Z2551 18) 34),Z3738,(R u96 Z1217 96)⟩⟩,⟨⟨Z366,Z1509,(R u127 (R u119 Z2847 119) 127),(R Z3932 u76 76)⟩,⟨(R Z693 u16 16),(R Z1899 u103 103),(R (R Z3118 u123 123) u128 128),Z4055⟩,⟨Z1043,Z2223,Z3500,Z1043⟩,⟨Z1273,Z2630,Z3806,Z1273⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z1366 u31 31) u59 59),Z2692,Z3858⟩,⟨(R u65 Z452 65),(R u98 (R u65 Z1694 65) 98),(R Z2911 u128 128),Z3982⟩,⟨(R u82 Z902 82),(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z3225 u125 125) u128 128),Z4101⟩,⟨(R u82 Z1107 82),(R (R Z2326 u111 111) u125 125),Z3591,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1410,Z2736,Z3885⟩,⟨Z574,(R u107 Z1792 107),Z2966,Z4014⟩,⟨Z960,(R Z2088 u43 43),Z3333,Z4154⟩,⟨(R u119 Z1168 119),(R u112 (R u80 Z2474 80) 112),Z3680,(R u119 Z1168 119)⟩⟩,⟨⟨(R u39 Z307 39),Z1479,Z2793,(R Z3915 u72 72)⟩,⟨(R u15 Z633 15),(R u39 Z1854 39),Z3071,Z4036⟩,⟨(R u82 Z1009 82),(R u98 Z2148 98),Z3462,(R u82 Z1009 82)⟩,⟨Z1235,Z2594,Z3763,Z1235⟩⟩,⟨⟨(R Z378 u16 16),(R Z1522 u32 32),Z2870,(R Z3937 u76 76)⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R u34 Z1910 34),Z3177,Z4061⟩,⟨Z1053,(R u112 (R u107 Z2250 107) 112),Z3524,Z1053⟩,⟨(R Z1282 u90 90),(R Z2644 u123 123),Z3816,(R Z1282 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1293 18),Z2655,Z3828⟩,⟨(R u1 Z420 1),(R (R Z1551 u78 78) u90 90),(R Z2880 u55 55),(R Z3944 u78 78)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1936 98),Z3196,Z4084⟩,⟨Z1069,(R u112 Z2266 112),Z3542,Z1069⟩⟩,⟨⟨(R u65 Z125 65),Z1381,Z2700,Z3873⟩,⟨(R u15 Z513 15),(R u98 Z1732 98),(R (R Z2935 u59 59) u61 61),Z3992⟩,⟨Z924,(R u39 Z2018 39),(R u63 Z3266 63),Z4129⟩,⟨(R u82 Z1121 82),Z2339,Z3613,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u96 Z1427 96),Z2755,(R (R Z3895 u72 72) u76 76)⟩,⟨(R Z590 u16 16),(R u34 Z1810 34),Z2977,Z4020⟩,⟨Z970,(R u107 Z2103 107),Z3343,Z4159⟩,⟨Z1188,Z2499,Z3697,Z1188⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R (R Z1496 u95 95) u125 125),(R Z2802 u114 114),(R Z3921 u76 76)⟩,⟨(R (R Z666 u78 78) u79 79),(R u39 Z1867 39),(R Z3093 u59 59),Z4045⟩,⟨Z1023,(R u107 Z2200 107),Z3488,Z1023⟩,⟨Z1245,(R (R Z2615 u55 55) u59 59),Z3787,Z1245⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1311,Z2670,Z3835⟩,⟨(R u1 Z426 1),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z2884 u55 55),(R Z3955 u78 78)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1948 98),(R Z3201 u61 61),Z4094⟩,⟨Z1075,(R (R Z2300 u47 47) u61 61),Z3559,Z1075⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1393 u95 95) u123 123),(R (R Z2721 u55 55) u61 61),Z3877⟩,⟨(R u15 Z529 15),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2948,Z4006⟩,⟨Z936,(R u112 Z2051 112),Z3318,Z4141⟩,⟨(R (R Z1151 u31 31) u55 55),(R u112 Z2357 112),Z3635,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z247,Z1447,Z2767,(R Z3901 u72 72)⟩,⟨(R u15 Z620 15),(R u98 Z1827 98),Z2994,Z4028⟩,⟨(R u18 Z981 18),Z2117,Z3403,Z4163⟩,⟨(R Z1203 u32 32),(R Z2537 u114 114),Z3733,(R Z1203 u32 32)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z1506,(R u127 (R u119 Z2837 119) 127),(R Z3926 u76 76)⟩,⟨Z681,Z1886,Z3111,Z4049⟩,⟨Z1037,(R (R u107 Z2220 107) u123 123),Z3495,Z1037⟩,⟨Z1254,Z2623,Z3799,Z1254⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1355,Z2682,Z3841⟩,⟨(R u65 Z447 65),(R u34 (R u1 Z1669 1) 34),(R u119 Z2891 119),(R Z3959 u78 78)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z1971 39),Z3222,Z4098⟩,⟨(R u18 Z1087 18),Z2320,Z3578,(R u18 Z1087 18)⟩⟩,⟨⟨Z159,Z1402,(R u119 Z2727 119),Z3882⟩,⟨Z568,(R Z1770 u43 43),(R Z2962 u123 123),Z4011⟩,⟨Z948,Z2070,Z3325,Z4149⟩,⟨Z1156,(R u112 Z2367 112),Z3644,Z1156⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),(R (R Z1471 u31 31) u61 61),Z2781,(R Z3912 u72 72)⟩,⟨(R u15 Z630 15),(R u98 Z1839 98),(R (R Z3015 u90 90) u114 114),Z4032⟩,⟨(R u82 Z998 82),(R u34 Z2134 34),Z3452,Z4167⟩,⟨(R u96 Z1223 96),(R u34 (R u18 Z2557 18) 34),Z3739,(R u96 Z1223 96)⟩⟩,⟨⟨Z372,Z1510,(R u127 (R u119 Z2850 119) 127),(R Z3934 u76 76)⟩,⟨(R Z694 u16 16),(R Z1901 u103 103),(R (R Z3119 u123 123) u128 128),Z4057⟩,⟨Z1044,Z2239,Z3506,Z1044⟩,⟨Z1274,(R u119 Z2632 119),Z3809,Z1274⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1367 u31 31) u59 59),Z2693,Z3860⟩,⟨Z460,(R u98 (R u65 Z1695 65) 98),Z2912,Z3983⟩,⟨(R u82 Z906 82),(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z3226 u125 125) u128 128),Z4102⟩,⟨(R u82 Z1109 82),(R (R Z2328 u111 111) u125 125),Z3594,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1414,(R u119 Z2738 119),Z3886⟩,⟨Z585,(R Z1795 u103 103),Z2968,Z4015⟩,⟨Z961,(R u107 Z2091 107),Z3335,Z4155⟩,⟨(R Z1176 u95 95),(R u112 (R u80 Z2476 80) 112),Z3682,(R Z1176 u95 95)⟩⟩,⟨⟨(R u15 Z308 15),Z1481,Z2794,(R Z3916 u72 72)⟩,⟨(R u15 Z634 15),(R u39 Z1855 39),Z3085,Z4037⟩,⟨(R u82 Z1010 82),(R u98 Z2151 98),Z3463,(R u82 Z1010 82)⟩,⟨Z1236,Z2597,Z3765,Z1236⟩⟩,⟨⟨Z406,(R u96 Z1528 96),Z2871,(R Z3938 u76 76)⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u34 Z1916 34),Z3188,Z4062⟩,⟨Z1057,(R u112 (R u107 Z2254 107) 112),Z3536,Z1057⟩,⟨(R Z1283 u90 90),Z2647,Z3817,(R Z1283 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1297 18),Z2656,Z3829⟩,⟨(R u1 Z421 1),(R u96 (R u80 Z1644 80) 96),(R Z2881 u55 55),(R Z3945 u78 78)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1937 98),(R Z3198 u61 61),Z4091⟩,⟨Z1070,Z2276,Z3543,Z1070⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1389 u95 95) u123 123),Z2707,Z3874⟩,⟨(R u15 Z517 15),(R u98 Z1735 98),(R (R Z2938 u59 59) u61 61),Z3997⟩,⟨Z926,(R u39 Z2021 39),(R u63 Z3269 63),Z4130⟩,⟨Z1126,Z2348,Z3620,Z1126⟩⟩,⟨⟨(R u65 Z238 65),Z1429,Z2757,(R (R Z3896 u72 72) u78 78)⟩,⟨(R Z591 u16 16),(R u34 Z1811 34),Z2978,Z4021⟩,⟨(R u18 Z971 18),(R u107 Z2106 107),Z3363,Z4160⟩,⟨Z1189,Z2511,Z3703,Z1189⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R Z1497 u95 95) u125 125),(R Z2804 u114 114),(R Z3922 u76 76)⟩,⟨(R (R Z667 u78 78) u79 79),(R u39 Z1868 39),(R Z3094 u59 59),Z4046⟩,⟨Z1025,(R u107 Z2211 107),Z3489,Z1025⟩,⟨Z1247,(R (R Z2616 u55 55) u59 59),Z3789,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1341,Z2673,Z3837⟩,⟨Z429,(R u34 (R u1 Z1663 1) 34),(R u119 Z2886 119),(R Z3956 u78 78)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1955,(R Z3202 u61 61),Z4095⟩,⟨Z1076,(R (R Z2302 u47 47) u61 61),Z3560,Z1076⟩⟩,⟨⟨Z141,Z1394,(R (R Z2722 u55 55) u61 61),Z3879⟩,⟨(R u107 Z554 107),Z1746,(R (R Z2959 u123 123) u125 125),Z4008⟩,⟨Z937,(R u112 Z2054 112),Z3319,Z4143⟩,⟨(R (R Z1153 u31 31) u55 55),(R u112 Z2358 112),Z3637,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z249,Z1455,Z2768,(R Z3902 u72 72)⟩,⟨(R u15 Z621 15),(R u98 Z1828 98),Z2997,Z4029⟩,⟨(R u18 Z983 18),(R u34 Z2119 34),Z3405,Z4164⟩,⟨(R u96 Z1210 96),(R Z2538 u114 114),Z3735,(R u96 Z1210 96)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z1507,(R u127 (R u119 Z2841 119) 127),(R Z3927 u76 76)⟩,⟨Z689,Z1887,Z3112,Z4051⟩,⟨Z1038,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3496,Z1038⟩,⟨Z1256,(R u119 Z2626 119),Z3800,Z1256⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z1363 u31 31) u59 59),Z2690,Z3849⟩,⟨(R u65 Z449 65),(R u98 (R u65 Z1689 65) 98),(R u119 Z2892 119),(R Z3960 u78 78)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3223,Z4099⟩,⟨(R u18 Z1094 18),(R (R Z2323 u111 111) u125 125),Z3579,(R u18 Z1094 18)⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z1403,(R u119 Z2729 119),Z3883⟩,⟨Z569,(R u107 Z1780 107),(R (R Z2964 u123 123) u125 125),Z4012⟩,⟨Z951,Z2083,Z3327,Z4151⟩,⟨(R u119 Z1159 119),(R u112 Z2369 112),Z3665,(R u119 Z1159 119)⟩⟩,⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),(R (R Z1473 u31 31) u61 61),Z2787,(R Z3913 u72 72)⟩,⟨(R u15 Z631 15),Z1850,(R (R Z3016 u90 90) u114 114),Z4033⟩,⟨(R u82 Z1000 82),Z2140,Z3458,(R u82 Z1000 82)⟩,⟨(R u96 Z1226 96),(R u34 (R u18 Z2560 18) 34),Z3741,(R u96 Z1226 96)⟩⟩,⟨⟨(R Z374 u16 16),Z1519,(R u119 (R Z2855 u103 103) 119),(R Z3935 u76 76)⟩,⟨(R Z695 u16 16),Z1905,(R (R Z3120 u123 123) u128 128),Z4059⟩,⟨Z1048,Z2243,Z3519,Z1048⟩,⟨Z1277,(R u119 Z2633 119),Z3810,Z1277⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1369,(R Z2695 u114 114),Z3861⟩,⟨Z471,(R u34 (R Z1729 u2 2) 34),Z2920,Z3984⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u90 90) u114 114),Z2011,(R (R Z3227 u125 125) u128 128),Z4125⟩,⟨(R u82 Z1113 82),Z2329,Z3595,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z213 1),(R Z1415 u32 32),(R u119 Z2739 119),Z3890⟩,⟨(R Z586 u16 16),Z1799,Z2969,Z4016⟩,⟨Z963,(R u107 Z2093 107),Z3337,Z4156⟩,⟨Z1182,(R u112 (R u80 Z2479 80) 112),Z3684,Z1182⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1490,Z2795,(R Z3917 u72 72)⟩,⟨Z663,Z1860,Z3088,Z4040⟩,⟨(R u82 Z1011 82),(R u98 Z2154 98),Z3464,(R u82 Z1011 82)⟩,⟨Z1239,Z2598,Z3773,Z1239⟩⟩,⟨⟨(R u1 Z414 1),(R u96 Z1530 96),Z2874,(R Z3939 u76 76)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u34 Z1917 34),Z3190,Z4063⟩,⟨Z1058,(R u112 (R u107 Z2255 107) 112),Z3538,Z1058⟩,⟨(R Z1285 u90 90),Z2652,Z3823,(R Z1285 u90 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
