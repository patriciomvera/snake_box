import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2542921 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 14631067738) (lf 548871) (lf 548871)) (lf 1417261) (lf 13758980237) (lf 139104597278908)) (node (node (lf 1171471) (lf 138551351017536) (lf 1171471) (lf 1171471)) (lf 133603213598867) (lf 119311441748119) (lf 3309861)) (node (lf 118209782145159) (lf 1531963) (lf 139103053652125) (lf 3391835)) (node (lf 352291) (lf 106115221553312) (lf 7315529777) (lf 9663873040))) (node (node (node (lf 4764917767) (lf 12482723886) (lf 4764917767) (lf 4764917767)) (lf 15906349229) (lf 6510223433) (lf 3162371)) (node (node (lf 114910844690577) (lf 133055269191766) (lf 114910844690577) (lf 114910844690577)) (lf 12685090997) (lf 66526426865689) (lf 3277107)) (node (lf 3959644179) (lf 102816283967642) (lf 106994141352965631956762658) (lf 3457383)) (node (lf 1876149) (lf 56630687899719) (lf 133605831098546) (lf 136349106503696))) (node (node (node (lf 110510650499207) (lf 117659958689846) (lf 110510650499207) (lf 110510650499207)) (lf 35737416622097) (lf 133605092925651) (lf 3211529)) (node (node (lf 82814444134824463330082835) (lf 16643981408) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 101167352135846) (lf 50033349713947) (lf 3244349)) (node (lf 981870491076804746) (lf 106115557187765) (lf 1612345298024710182) (lf 3457393)) (node (lf 3288670247) (lf 5973286921) (lf 139104664576181) (lf 868376))) (node (node (node (lf 13624254603) (lf 15369453626) (lf 13624254603) (lf 13624254603)) (lf 63225878454323) (lf 7852433429) (lf 3490073)) (node (node (lf 116560313360530) (lf 16241279082) (lf 116560313360530) (lf 116560313360530)) (lf 66524816023593) (lf 68725987057755) (lf 3342661)) (node (lf 8117288054694580748428) (lf 7084401006900703232156) (lf 1630362445917470762) (lf 3449251)) (node (lf 12416524425) (lf 13758980235) (lf 136905574121688) (lf 10469818396)))) (node (node (node (node (lf 1335431) (lf 1335397) (lf 1335431) (lf 1335431)) (lf 4094042157) (lf 15906611405) (lf 1056863)) (node (node (lf 3154239495) (lf 1876035) (lf 3154239495) (lf 3154239495)) (lf 8929061900174174208146) (lf 118761685926038) (lf 3309863)) (node (lf 117659959222406) (lf 32439015923739) (lf 6510338139) (lf 3375457)) (node (lf 1400995) (lf 811075) (lf 1657395038864932912) (lf 9664053264))) (node (node (node (lf 13355786375) (lf 14630469678) (lf 13355786375) (lf 13355786375)) (lf 26941189349391) (lf 14027432081) (lf 3260675)) (node (node (lf 7674638256168252850316) (lf 14630559834) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 9002857885867424759956) (lf 66526426767385) (lf 3424567)) (node (lf 6107389979) (lf 35738222026781) (lf 827491) (lf 3391851)) (node (lf 56628003282983) (lf 14430052551) (lf 66528306159669) (lf 1335320))) (node (node (node (lf 1812045835) (lf 15369420854) (lf 1812045835) (lf 1812045835)) (lf 4362477613) (lf 133605092909203) (lf 3244303)) (node (node (lf 10403111059) (lf 868453) (lf 10403111059) (lf 10403111059)) (lf 1515577) (lf 12765570287405265141786) (lf 3375425)) (node (lf 1286173) (lf 103916399665309) (lf 7047274537) (lf 3359091)) (node (lf 7046832169) (lf 15638012103) (lf 9298262528114529304756) (lf 10469269532))) (node (node (node (lf 13624369291) (lf 136351925076026) (lf 13624369291) (lf 13624369291)) (lf 63225610002451) (lf 14832836821) (lf 3490077)) (node (node (lf 1677910023) (lf 138554706460786) (lf 1677910023) (lf 1677910023)) (lf 94300641405253634983526424) (lf 53332555767837) (lf 3162443)) (node (lf 8117414157133615890572) (lf 35738222010417) (lf 8389501035) (lf 3375485)) (node (lf 32438747504683) (lf 1679437) (lf 136904768684216) (lf 138548935098396)))) (node (node (node (node (lf 89070240874630) (lf 1335402) (lf 89070240874630) (lf 89070240874630)) (lf 11879686315) (lf 1712331) (lf 8658067553)) (node (node (lf 79174434898054) (lf 16643981379) (lf 79174434898054) (lf 79174434898054)) (lf 7852171315) (lf 1777753) (lf 3309867)) (node (lf 10330573028832560988168) (lf 1414162721943142426) (lf 778327) (lf 3514795)) (node (lf 10773348927599370633250) (lf 1679561) (lf 1666395641519816786) (lf 9664225296))) (node (node (node (lf 11208417415) (lf 835630) (lf 11208417415) (lf 11208417415)) (lf 1360113478899417102) (lf 63228026200147) (lf 3350935)) (node (node (lf 1812111379) (lf 133055537627226) (lf 1812111379) (lf 1812111379)) (lf 1396146674501828646) (lf 119311374647496) (lf 3211577)) (node (lf 102814874558611) (lf 68723570860077) (lf 1876195) (lf 3178861)) (node (lf 56628003266567) (lf 1646665) (lf 68727597867061) (lf 12885426200))) (node (node (node (lf 2885804043) (lf 136351656640566) (lf 2885804043) (lf 2885804043)) (lf 106114751766673) (lf 1089990970819895442) (lf 3522833)) (node (node (lf 14161240211) (lf 16643981413) (lf 14161240211) (lf 14161240211)) (lf 35737953558553) (lf 120410684874907) (lf 3506497)) (node (lf 10478164980977407000588) (lf 139100906021021) (lf 8121032745) (lf 3506547)) (node (lf 89464347826477860678582280) (lf 15638143177) (lf 66528305946681) (lf 102265050841116))) (node (node (node (lf 9887797121271134789642) (lf 119859653066816) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 92487031319405306755432466) (lf 14832803989) (lf 3440927)) (node (lf 47832447000599) (lf 106115288719529) (lf 68725718491165) (lf 3162451)) (node (lf 157236471218198) (lf 106115557171377) (lf 8389501005) (lf 3473789)) (node (lf 58827831894059) (lf 5167996941) (lf 14020102025498824900700) (lf 12215148598)))) (node (node (node (node (lf 1543626759) (lf 16644333688) (lf 1543626759) (lf 1543626759)) (lf 12685025453) (lf 1630351) (lf 8658034753)) (node (node (lf 10035389090457605750792) (lf 14362124374) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12416622771) (lf 53332287348761) (lf 3457327)) (node (lf 3959660571) (lf 103366643826858) (lf 12987084341976450662480) (lf 3342691)) (node (lf 1482921) (lf 1876173) (lf 134706483585203) (lf 9664503824))) (node (node (node (lf 1122313) (lf 16912449582) (lf 1122313) (lf 1122313)) (lf 35737416622125) (lf 102157552558725185994768402) (lf 3514795)) (node (node (lf 5570224147) (lf 1876064) (lf 5570224147) (lf 5570224147)) (lf 101717107957927) (lf 1794139) (lf 3440955)) (node (lf 120409073885339) (lf 68723839311917) (lf 57731273482279) (lf 3285391)) (node (lf 100616656707719) (lf 5973352521) (lf 139104933028083) (lf 786456))) (node (node (node (lf 5033517067) (lf 117660227125306) (lf 5033517067) (lf 5033517067)) (lf 105564995911824) (lf 6241853525) (lf 3211543)) (node (node (lf 46732801187861) (lf 868454) (lf 46732801187861) (lf 46732801187861)) (lf 66524279136281) (lf 120410617757850) (lf 3195205)) (node (lf 121506840682651) (lf 139101174472877) (lf 128108407095464) (lf 3342709)) (node (lf 15637749927) (lf 58829979607051) (lf 13872528070710125068344) (lf 119857237147676))) (node (node (node (lf 95118293082253) (lf 12885737536) (lf 95118293082253) (lf 95118293082253)) (lf 133603213615283) (lf 12617996333166656897046) (lf 3178789)) (node (lf 5838659591) (lf 136902151184553) (lf 139103053766861) (lf 3490135)) (node (lf 10805805200) (lf 869298094524989600) (lf 138554371768524) (lf 3441023)) (node (lf 90068884532266470469812234) (lf 7315496973) (lf 139104664527069) (lf 12886237248))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 786467) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288703019) (lf 14832771277) (lf 139104060407996)) (node (node (lf 1140973579) (lf 14362001475) (lf 1140973579) (lf 1140973579)) (lf 6863008549520194945170) (lf 119311441649815) (lf 3326245)) (node (lf 100065692762246) (lf 33539064487979) (lf 1135028616763703500) (lf 3490139)) (node (lf 417827) (lf 581699) (lf 7047094321) (lf 85771570872336))) (node (node (node (lf 4765048839) (lf 12885426222) (lf 4765048839) (lf 4765048839)) (lf 15906218125) (lf 53331750363153) (lf 3187075)) (node (node (lf 6493974569610265067656) (lf 136353804124246) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16443187381) (lf 66526963769417) (lf 3309875)) (node (lf 6107127827) (lf 1548349) (lf 106994141370980030466244642) (lf 3539303)) (node (lf 1026919682631073954) (lf 56630687883271) (lf 2007157) (lf 138548129792016))) (node (node (node (lf 109962438189190) (lf 119858981978166) (lf 109962438189190) (lf 109962438189190)) (lf 4362477615) (lf 133605361361107) (lf 3227913)) (node (node (lf 10134659219) (lf 16912449632) (lf 10134659219) (lf 10134659219)) (lf 101167352135830) (lf 12765570287955625001034) (lf 3277117)) (node (lf 981886983818403986) (lf 106115557187757) (lf 1908841) (lf 3482023)) (node (lf 3825541159) (lf 7047028745) (lf 139104933028053) (lf 16241279000))) (node (node (node (lf 10403045515) (lf 12483084346) (lf 10403045515) (lf 10403045515)) (lf 63225475784723) (lf 14564368595) (lf 3522841)) (node (node (lf 1237015) (lf 16643981418) (lf 1237015) (lf 1237015)) (lf 66524816023577) (lf 53332555816989) (lf 3162439)) (node (lf 8117414157133615939732) (lf 9298010295745849426076) (lf 1630362445917274154) (lf 3506553)) (node (lf 15637881001) (lf 120410282221707) (lf 136905574121656) (lf 10469851164)))) (node (node (node (node (lf 1204363) (lf 835619) (lf 1204363) (lf 1204363)) (lf 7315267629) (lf 14832738445) (lf 25636634718)) (node (node (lf 9961448974183116652550) (lf 835651) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 1482805) (lf 972895731106496662) (lf 3326247)) (node (lf 48929945346057) (lf 1414163272303001642) (lf 794719) (lf 3408225)) (node (lf 1466531) (lf 598083) (lf 1657395038596497456) (lf 100065222246416))) (node (node (node (lf 10134610055) (lf 786478) (lf 10134610055) (lf 10134610055)) (lf 26941189316623) (lf 14027399313) (lf 3285391)) (node (node (lf 7674638256168252850312) (lf 15369715802) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1499191) (lf 103972048106303450790821912) (lf 3473719)) (node (lf 50031738707987) (lf 68723839311931) (lf 860261) (lf 3441003)) (node (lf 56628540153895) (lf 13490512007) (lf 68727329415253) (lf 376856))) (node (node (node (lf 2885787659) (lf 12214648886) (lf 2885787659) (lf 2885787659)) (lf 35737416572945) (lf 133605361344659) (lf 3326223)) (node (node (lf 12013723795) (lf 1876074) (lf 12013723795) (lf 12013723795)) (lf 35737953558581) (lf 121510733439179) (lf 3408193)) (node (lf 51129237069845) (lf 139100906021045) (lf 66527500755017) (lf 3391859)) (node (lf 3825541129) (lf 13490512009) (lf 9298276040562678857908) (lf 10940022812))) (node (node (node (lf 13624500363) (lf 138550948364346) (lf 13624500363) (lf 13624500363)) (lf 63225878437907) (lf 16443449557) (lf 3522845)) (node (node (lf 3691192343) (lf 138555109113976) (lf 3691192343) (lf 3691192343)) (lf 94300641436780481642561560) (lf 68725987057741) (lf 3195211)) (node (lf 1812127759) (lf 1441222253865304120) (lf 7315742797) (lf 3391869)) (node (lf 58827026571307) (lf 5436448843) (lf 2072701) (lf 376867)))) (node (node (node (node (lf 1105927) (lf 16241279011) (lf 1105927) (lf 1105927)) (lf 12684992683) (lf 1712327) (lf 8658067521)) (node (node (lf 1187857) (lf 16912449603) (lf 1187857) (lf 1187857)) (lf 4094107701) (lf 53332287348821) (lf 3359023)) (node (lf 1269787) (lf 103916399648939) (lf 53332555800657) (lf 3539297)) (node (lf 1384611) (lf 1745097) (lf 1666395641519816754) (lf 117657408552976))) (node (node (node (lf 13355901063) (lf 868398) (lf 13355901063) (lf 13355901063)) (lf 1360113478899384334) (lf 63228026216531) (lf 3416479)) (node (node (lf 3422724115) (lf 136354072559706) (lf 3422724115) (lf 3422724115)) (lf 1396146674501828630) (lf 136354006221012) (lf 3277113)) (node (lf 120407060603027) (lf 68723570860061) (lf 1908965) (lf 3244397)) (node (lf 56628540137479) (lf 5436416071) (lf 112434528969722038816768052) (lf 548888))) (node (node (node (lf 5033287691) (lf 138550679928886) (lf 5033287691) (lf 5033287691)) (lf 106114751733905) (lf 5973385299) (lf 3490067)) (node (node (lf 14161436819) (lf 16644874360) (lf 14161436819) (lf 14161436819)) (lf 66524816023607) (lf 120960977617098) (lf 3522881)) (node (lf 10478164998020038606868) (lf 106115557138589) (lf 108807751456828358694338600) (lf 3539315)) (node (lf 11879653543) (lf 14564270217) (lf 66527500640313) (lf 105563585773596))) (node (node (node (lf 86321394720907) (lf 12885688384) (lf 86321394720907) (lf 86321394720907)) (lf 102816619602099) (lf 1761367) (lf 3473695)) (node (lf 3691175955) (lf 136902151184567) (lf 105181121517887267174711324) (lf 3293523)) (node (lf 157236471218190) (lf 106115557171361) (lf 8389500973) (lf 3359103)) (node (lf 58827026554891) (lf 6241787981) (lf 14020102025498824900668) (lf 12482723875)))) (node (node (node (node (lf 2617368583) (lf 16912449571) (lf 2617368583) (lf 2617368583)) (lf 11879686285) (lf 114362766901390) (lf 1056865)) (node (node (lf 10035389090457605734408) (lf 15369683030) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 12685058227) (lf 66526426882073) (lf 3506479)) (node (lf 6107144219) (lf 103366643826842) (lf 1859683) (lf 3359079)) (node (lf 1876137) (lf 1876181) (lf 134156727894226) (lf 9664512016))) (node (node (node (lf 9740205143287027277830) (lf 102266795671606) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 3288719405) (lf 102158438002440724053245970) (lf 3547567)) (node (node (lf 3422773267) (lf 835680) (lf 3422773267) (lf 3422773267)) (lf 101717107957911) (lf 51133398278219) (lf 3473723)) (node (lf 120409073868947) (lf 68723839311901) (lf 1612345848116297798) (lf 3375473)) (node (lf 100066833784994) (lf 7047094345) (lf 136905641320661) (lf 827416))) (node (node (node (lf 9597722763) (lf 119859250413626) (lf 9597722763) (lf 9597722763)) (lf 1466419) (lf 7852466261) (lf 3277079)) (node (node (lf 10182981059645553156114) (lf 16241279078) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 35737953542169) (lf 1810525) (lf 3227973)) (node (lf 86322065875085) (lf 139101174472861) (lf 59930565173291) (lf 3252619)) (node (lf 12416589993) (lf 12175256454401242972170) (lf 13872528070709319761976) (lf 10469769244))) (node (node (node (lf 112710479126669) (lf 12885770304) (lf 112710479126669) (lf 112710479126669)) (lf 102816619585683) (lf 12617996333166656798742) (lf 3195173)) (node (lf 5838921751) (lf 864792845495992488) (lf 121510733389981) (lf 3539287)) (node (lf 12886220956) (lf 106115490054320) (lf 130307430383788) (lf 3473791)) (node (lf 102815948431499) (lf 14027432139) (lf 139104664395965) (lf 14362001443))))) (node (node (node (node (node (lf 1138823) (lf 1335392) (lf 1138823) (lf 1138823)) (lf 4094009387) (lf 15906513101) (lf 1139544861982818492)) (node (node (lf 3154255887) (lf 14630469699) (lf 3154255887) (lf 3154255887)) (lf 8929061901273753084066) (lf 118211661586583) (lf 3162407)) (node (lf 117657878806662) (lf 33539064487963) (lf 995415378645057692) (lf 3244381)) (node (lf 811043) (lf 614467) (lf 1657395038865129552) (lf 9663963152))) (node (node (node (lf 10134560903) (lf 548910) (lf 10134560903) (lf 10134560903)) (lf 8707709976289488486540) (lf 5436416017) (lf 3195139)) (node (node (lf 7674566190327676371080) (lf 138552827412566) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16443220149) (lf 53332287234073) (lf 3359031)) (node (lf 3959644171) (lf 35738222026805) (lf 15302680738) (lf 3342697)) (node (lf 1368103) (lf 12027664485213765386246) (lf 68727597867123) (lf 10469212184))) (node (node (node (lf 1138699) (lf 12214599734) (lf 1138699) (lf 1138699)) (lf 3288719377) (lf 133605361377491) (lf 3244301)) (node (node (lf 10403094675) (lf 835685) (lf 10403094675) (lf 10403094675)) (lf 101167352037526) (lf 12765570287955625000986) (lf 3309885)) (node (lf 981886983818403978) (lf 106115557187741) (lf 8121032807) (lf 3506545)) (node (lf 2751782921) (lf 14027399367) (lf 139104933028021) (lf 16643981336))) (node (node (node (lf 11476787339) (lf 12483117114) (lf 11476787339) (lf 11476787339)) (lf 32439284424723) (lf 14832804051) (lf 3244315)) (node (node (lf 1677910035) (lf 16912449642) (lf 1677910035) (lf 1677910035)) (lf 66524279021593) (lf 68725718605853) (lf 3211591)) (node (lf 8117414157133615939724) (lf 9298023808193998979228) (lf 1630361895557480490) (lf 3187075)) (node (lf 15637749897) (lf 14698504331) (lf 136905573990584) (lf 133051376877596)))) (node (node (node (node (lf 1335435) (lf 1335398) (lf 1335435) (lf 1335435)) (lf 7315365933) (lf 15906480269) (lf 8658067577)) (node (node (lf 9731956875) (lf 868419) (lf 9731956875) (lf 9731956875)) (lf 3825639475) (lf 118761685827734) (lf 3424553)) (node (lf 48932092846103) (lf 1414163272303001626) (lf 6376087639) (lf 3440993)) (node (lf 1859747) (lf 630851) (lf 1990771) (lf 102264245534736))) (node (node (node (lf 11208351879) (lf 827438) (lf 11208351879) (lf 11208351879)) (lf 25841409253391) (lf 1728595) (lf 3293443)) (node (node (lf 1204243) (lf 14630568026) (lf 1204243) (lf 1204243)) (lf 31339772796951) (lf 136903762043093) (lf 3506487)) (node (lf 50031738707979) (lf 33539064504349) (lf 893029) (lf 3457387)) (node (lf 30239724199943) (lf 14430036103) (lf 68727329415221) (lf 12214255640))) (node (node (node (lf 5033271307) (lf 12214681654) (lf 5033271307) (lf 5033271307)) (lf 4362477609) (lf 981902380739747986) (lf 3457297)) (node (node (lf 14161207443) (lf 16241279077) (lf 14161207443) (lf 14161207443)) (lf 31339772813337) (lf 121510733439131) (lf 3440961)) (node (lf 51129237069837) (lf 103916399599773) (lf 66527500754985) (lf 3424627)) (node (lf 7046897705) (lf 14564335817) (lf 2039929) (lf 10469359644))) (node (node (node (lf 7453250302387237781643) (lf 12885450816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 92484965266054652776169490) (lf 14564368533) (lf 3359007)) (node (lf 5838675991) (lf 106115288719541) (lf 53332555702301) (lf 3244363)) (node (lf 157231907782670) (lf 1441222253865304112) (lf 7315742765) (lf 3416479)) (node (lf 58827831877675) (lf 6241755211) (lf 68727329235005) (lf 1335342)))) (node (node (node (node (lf 1006706695) (lf 16241680498) (lf 1006706695) (lf 1006706695)) (lf 11611234445) (lf 1663175) (lf 1056889)) (node (node (lf 44533509398543) (lf 119861129461846) (lf 44533509398543) (lf 44533509398543)) (lf 7852204085) (lf 53332287348809) (lf 3408175)) (node (lf 1946378259) (lf 103916399648923) (lf 12987084341976450695256) (lf 3162467)) (node (lf 1417379) (lf 1876169) (lf 1666395641519685682) (lf 119856431841296))) (node (node (node (lf 13356032135) (lf 16241279022) (lf 13356032135) (lf 13356032135)) (lf 1360112928808026126) (lf 63227757748243) (lf 3449251)) (node (node (lf 1812127763) (lf 138553095848026) (lf 1812127763) (lf 1812127763)) (lf 1396146674501730326) (lf 136354006221000) (lf 3359035)) (node (lf 102814874558603) (lf 68723839311925) (lf 1941733) (lf 3309933)) (node (lf 88859811084653856798556166) (lf 5973286983) (lf 112434676543674628493180980) (lf 14362001432))) (node (node (node (lf 2885902347) (lf 105565599039546) (lf 2885902347) (lf 2885902347)) (lf 105564995944616) (lf 6241820755) (lf 3178773)) (node (node (lf 1220629) (lf 16912449637) (lf 1220629) (lf 1220629)) (lf 31339772715033) (lf 120960977617050) (lf 3547567)) (node (lf 10478164998020038606860) (lf 139101174472885) (lf 136904835670185) (lf 3277173)) (node (lf 12416524455) (lf 8560262142083443769480) (lf 13872528070710125199448) (lf 10469531676))) (node (node (node (lf 95117487743115) (lf 12885729344) (lf 95117487743115) (lf 95117487743115)) (lf 133602945179827) (lf 48934106587159) (lf 3490079)) (node (lf 5838659603) (lf 136901614297257) (lf 139103053766869) (lf 3359063)) (node (lf 157236471185422) (lf 106115557105825) (lf 110016824868412175078228012) (lf 3383707)) (node (lf 58827831861259) (lf 5436448781) (lf 14020102025498824769596) (lf 12483584058)))) (node (node (node (node (lf 4764852231) (lf 16912769148) (lf 4764852231) (lf 4764852231)) (lf 15906250925) (lf 1712209) (lf 1056833)) (node (node (lf 97317584773263) (lf 14362132566) (lf 97317584773263) (lf 97317584773263)) (lf 12148170901) (lf 66526963769429) (lf 3522863)) (node (lf 32437539397643) (lf 103366643761306) (lf 63229100089443) (lf 3408231)) (node (lf 1482925) (lf 125358554317000) (lf 134156727894194) (lf 9664544784))) (node (node (node (lf 9740205152083657170950) (lf 105565330604086) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 35737416622121) (lf 102158438020455122562727954) (lf 3383707)) (node (node (lf 5570256915) (lf 868448) (lf 5570256915) (lf 5570256915)) (lf 101717107859607) (lf 51133398278171) (lf 3506491)) (node (lf 120409073868939) (lf 95509714816837451367415836) (lf 1612345848116297766) (lf 3408241)) (node (lf 92370185240710) (lf 5436416009) (lf 136905641320629) (lf 1875992))) (node (node (node (lf 10403029131) (lf 12483035194) (lf 10403029131) (lf 10403029131)) (lf 32439284441139) (lf 7852499029) (lf 3375385)) (node (node (lf 99516339626131) (lf 16643981414) (lf 99516339626131) (lf 99516339626131)) (lf 66524816023605) (lf 53332555817045) (lf 3260741)) (node (lf 121508719730843) (lf 139100905971869) (lf 58830516477995) (lf 3375481)) (node (lf 11879653513) (lf 12175328511995280900106) (lf 136905641238713) (lf 10469810204))) (node (node (node (lf 918828891648401546) (lf 133053792796736) (lf 918828891648401546) (lf 918828891648401546)) (lf 133603213631667) (lf 12617996332616565440534) (lf 3227941)) (node (lf 84023517546404981246148614) (lf 1116994424628740264) (lf 139103053766813) (lf 3211609)) (node (lf 1335331) (lf 106115490054304) (lf 7315726417) (lf 3506559)) (node (lf 102266125508770) (lf 14832738507) (lf 139104597410012) (lf 14362632278))))) (node (node (node (node (node (lf 1204359) (lf 1876003) (lf 1204359) (lf 1204359)) (lf 7315234859) (lf 14027432077) (lf 1139544861982818492)) (node (node (lf 3154239499) (lf 786499) (lf 3154239499) (lf 3154239499)) (lf 8929043885775664726162) (lf 118761685926086) (lf 3211559)) (node (lf 117659959222418) (lf 33539064422427) (lf 1135028616360984732) (lf 3318163)) (node (lf 1368227) (lf 680003) (lf 1657395038865129520) (lf 10939924496))) (node (node (node (lf 11208302727) (lf 14362001454) (lf 11208302727) (lf 11208302727)) (lf 26941189349415) (lf 6510223377) (lf 3227907)) (node (node (lf 7674638247921714299016) (lf 14630518874) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16443154581) (lf 66526963769369) (lf 3408183)) (node (lf 6107127819) (lf 35738222026797) (lf 1876069) (lf 3359083)) (node (lf 30239724216359) (lf 12027736542807803314182) (lf 66528306159701) (lf 286744))) (node (node (node (lf 1006739467) (lf 12214640694) (lf 1006739467) (lf 1006739467)) (lf 35737416605713) (lf 120410953375891) (lf 3326221)) (node (node (lf 14161191059) (lf 1876070) (lf 14161191059) (lf 14161191059)) (lf 100617260679318) (lf 12765570287955624935450) (lf 3350935)) (node (lf 981886983751221386) (lf 139101174472891) (lf 7047274569) (lf 3539313)) (node (lf 3825606697) (lf 14564270279) (lf 9150688575524852891828) (lf 16912449560))) (node (node (node (lf 11476885643) (lf 133053390143546) (lf 11476885643) (lf 11476885643)) (lf 63225878470707) (lf 16443416787) (lf 3391773)) (node (node (lf 30238247673875) (lf 136355683172466) (lf 30238247673875) (lf 30238247673875)) (lf 94298575369917379513745432) (lf 68725987057749) (lf 3342663)) (node (lf 8117414155484147122316) (lf 1581121) (lf 1941613) (lf 3219847)) (node (lf 1400875) (lf 119860459298954) (lf 1121530463204868280) (lf 136349911810076)))) (node (node (node (node (lf 1335443) (lf 868387) (lf 1335443) (lf 1335443)) (lf 7315234829) (lf 8707854109071898132620) (lf 1056893)) (node (node (lf 9731956871) (lf 16241279043) (lf 9731956871) (lf 9731956871)) (lf 4094074931) (lf 118211594469526) (lf 3162411)) (node (lf 10330573028832560988180) (lf 1414163272302936090) (lf 778331) (lf 3490145)) (node (lf 368681) (lf 11953940565911115726914) (lf 64329148424243) (lf 105562780467216))) (node (node (node (lf 13355835527) (lf 1876014) (lf 13355835527) (lf 13355835527)) (lf 1360113478899417126) (lf 63227757764691) (lf 3326211)) (node (node (lf 1543675923) (lf 14630600794) (lf 1543675923) (lf 1543675923)) (lf 30239992635415) (lf 136903762043081) (lf 3522871)) (node (lf 85232590957988797898440714) (lf 68723570860085) (lf 958565) (lf 3539307)) (node (lf 56628540203047) (lf 117661167575174) (lf 68727597867093) (lf 12482723864))) (node (node (node (lf 1812062219) (lf 133053121708086) (lf 1812062219) (lf 1812062219)) (lf 4362477585) (lf 1089988771796639890) (lf 3490065)) (node (node (lf 12013756563) (lf 16242221170) (lf 12013756563) (lf 12013756563)) (lf 35737953558569) (lf 121510733373595) (lf 3473729)) (node (lf 51131384569877) (lf 139100906021037) (lf 8121032777) (lf 3473779)) (node (lf 7046766601) (lf 15638077641) (lf 66528306077753) (lf 100066027552796))) (node (node (node (lf 9887797121270329483274) (lf 117660629778496) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 92487031301390908245950482) (lf 16443482325) (lf 3408159)) (node (lf 30238247673863) (lf 136901614297269) (lf 68725987057693) (lf 3342667)) (node (lf 1288081172219478030) (lf 1441222253865271344) (lf 68726792478765) (lf 3441021)) (node (lf 32438747488267) (lf 7315497035) (lf 68726792364093) (lf 12214255651)))) (node (node (node (node (lf 2617319431) (lf 16643981347) (lf 2617319431) (lf 2617319431)) (lf 15906218155) (lf 1663119) (lf 8658034785)) (node (node (lf 10035389090457605750796) (lf 14362083414) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 7852236853) (lf 66526963769431) (lf 3440943)) (node (lf 1946378251) (lf 846779546229620890) (lf 12987084341976450695248) (lf 3309923)) (node (lf 1417385) (lf 1745101) (lf 1666395090623021106) (lf 9664462864))) (node (node (node (lf 7305658333200028598407) (lf 16643981358) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1450033) (lf 63228026183699) (lf 3482023)) (node (node (lf 3422740499) (lf 827488) (lf 3422740499) (lf 3422740499)) (lf 1396146124410372118) (lf 136354006204616) (lf 3391803)) (node (lf 120407060603019) (lf 35738221912093) (lf 2007269) (lf 3342701)) (node (lf 88859811120682653817520134) (lf 7047028807) (lf 112434676557187076642734132) (lf 14630469656))) (node (node (node (lf 5033385995) (lf 12482797626) (lf 5033385995) (lf 5033385995)) (lf 97318323159184) (lf 7852433491) (lf 3277077)) (node (node (lf 46731190542357) (lf 16913309820) (lf 46731190542357) (lf 46731190542357)) (lf 66524279136297) (lf 120960977551514) (lf 3178821)) (node (lf 103914654638235) (lf 106115557073053) (lf 136355080077480) (lf 3309941)) (node (lf 11342766217) (lf 1663051) (lf 13872528070710125199416) (lf 117658213859356))) (node (node (node (lf 112709673787531) (lf 15369502784) (lf 112709673787531) (lf 112709673787531)) (lf 102816485367955) (lf 12617996333166656897094) (lf 3522847)) (node (lf 3691175943) (lf 136902151184565) (lf 121510733455517) (lf 3424599)) (node (lf 106113677893777) (lf 106115288670369) (lf 139104127393965) (lf 3408255)) (node (lf 90067113590792198824411146) (lf 7315628109) (lf 14020102025498287898684) (lf 12885426211)))) (node (node (node (node (lf 2617434119) (lf 12214255662) (lf 2617434119) (lf 2617434119)) (lf 12684992653) (lf 6510223437) (lf 8657838145)) (node (node (lf 97317584773261) (lf 14362165334) (lf 97317584773261) (lf 97317584773261)) (lf 16443154611) (lf 53332287332377) (lf 3162419)) (node (lf 50031738724379) (lf 846779546229620890) (lf 106993846205060452603936802) (lf 3424615)) (node (lf 1876141) (lf 1630279) (lf 134156727763122) (lf 133050571571216))) (node (node (node (lf 92918464454791) (lf 12214362166) (lf 92918464454791) (lf 92918464454791)) (lf 3288719401) (lf 120410953392339) (lf 3178761)) (node (node (lf 5570453523) (lf 16241279072) (lf 5570453523) (lf 5570453523)) (lf 100617327796375) (lf 51133398212635) (lf 3522875)) (node (lf 837755303000948874) (lf 95509714830349899516968988) (lf 1612345848116068390) (lf 3441009)) (node (lf 1384489) (lf 7047159881) (lf 139104664576213) (lf 835608))) (node (node (node (lf 11476770955) (lf 12483076154) (lf 11476770955) (lf 11476770955)) (lf 63225610018867) (lf 6241820693) (lf 3424537)) (node (node (lf 116558702747794) (lf 16912449638) (lf 116558702747794) (lf 116558702747794)) (lf 35737953443865) (lf 53332555817037) (lf 3293509)) (node (lf 103914654638221) (lf 139100905906333) (lf 1630362445917470794) (lf 3424633)) (node (lf 15637815465) (lf 14698520779) (lf 136905641107641) (lf 15369207836))) (node (node (node (lf 918828892453707914) (lf 136352327729216) (lf 918828892453707914) (lf 918828892453707914)) (lf 133602945163411) (lf 119311441748167) (lf 3260709)) (node (lf 118209782145171) (lf 1116998273120764072) (lf 139103053717661) (lf 3359067)) (node (lf 319523) (lf 106115489988768) (lf 7315726385) (lf 3539327)) (node (lf 94569476931722) (lf 15906480331) (lf 139104597409980) (lf 14630469667))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20aa476c445090d 0x15d2477c797048a 0x93c41148f18a5a 0x90c3c748f3848a) (w 0x14ea479c8f30f12 0x14f247ac3830712 0xe7247bc17f030a 0x21411848f9879a)) (q (w 0x23f63ba871a91f7 0x1b24336c7750cd9 0x22ec2a288c091ff 0x240e25387be9203) (w 0x1dd436449058a8a 0x24260948170920f 0x242e45988690a12 0x1b4a486c0650121))) (q (q (w 0x240c45d46d38c76 0x18e4368490391ba 0xc6a487c67506de 0x1d843af49118226) (w 0x1cfa366c6cd1227 0xdba48ac75f0ec2 0x4a442e4917849e 0x246e1e684b69233)) (q (w 0x1d7248ec7750d25 0x1d84386491f8cda 0x248628c875f8ebe 0x1752491c50b0a31) (w 0x4a443149258a8a 0x19b43844927915a 0x18f43b9860a9253 0x24b63ba875c9257)))) (q (q (q (w 0x1c24497c7750ee5 0x24ce28c89318c16 0x1e6a49ac7750d69 0x18dc3904937884e) (w 0x1d7249dc5411273 0x24f6305892f925e 0x241c349493f924a 0x24b649686a48d27)) (q (w 0xb0a4a0c4a70f69 0x1dd439d49438592 0x182c2c58773128b 0x10a4215839c928f) (w 0x19de31d86769293 0x1d6c399494b82e6 0x15d61c785750db6 0x1d14327c7110c9d))) (q (q (w 0x25360d7822e8e67 0x1ee24a7c91d0e75 0x9f418c49518936 0x2556121836e92a7) (w 0x18e44abc77d0c15 0x1d0c33949598cea 0x38c161495b8d32 0x15040d282c692bb)) (q (w 0x2586213851892bf 0x8924b1c12902e5 0x194046805b04b2 0x229a02dc00d0346) (w 0x8c212cc50b0a1e 0x174c2c5496583e2 0x1c2439d836f0a32 0xa0400849678d92))))) (q (q (q (q (w 0x1d9434f49698316 0x64413786790d3f 0x25b616982b092d7 0x17ca4b7c2a30b95) (w 0x25c630685b1065e 0x25ce11f85510b0d 0x12324bac0270085 0x1c6a1e2c3c5079a)) (q (w 0x24542c3471b928a 0x18342b485450bb6 0x25164ad8172922b 0xa0a4bbc0eb02e9) (w 0x85c2ff49798532 0x24d4364497b8426 0xdb447f817492fb 0x22041a2886a92ff))) (q (q (w 0xd6c1a888549303 0x1c4438749819302 0x1aa24c2c6d11307 0x24a428b46358c6a) (w 0x1dac3b686ca8d53 0x1c243ba86fe930f 0x26263b686b68dff 0x2004008498b8cde)) (q (w 0x263640e80109003 0x423fcc7f90021 0x1fd4008498f900a 0x264631886e08feb) (w 0x182a4c9c683071e 0xf7c26b47798ef2 0x26141b6499589f2 0x265e31b8698930b)))) (q (q (q (w 0xad24ccc6cf0466 0x2c0a1499b8592 0x1dd43524143828a 0x1a9649682b4828b) (w 0x1b224cec6cd0bb1 0x157a0a2c2b5028a 0x1ab24cfc5290a5a 0x268633a82b50c72)) (q (w 0x268e29a85370bf9 0x19c437bc7610ded 0x1bd63ba86f4934b 0x424d3c6350ce1) (w 0x1d0c3bd47f18fe2 0x8cc4d4c60b0d32 0x1a7631d869c9357 0x21bc42082d31145))) (q (q (w 0x26be27c839c935b 0x1daa4d8c6f50e11 0x18e433a49b38eda 0x26de0ec81a2936b) (w 0x23024dcc1df0bc5 0x26ee422887305a6 0x64435887670cf5 0x8cc31c869a937b)) (q (w 0x18ac35046398cea 0x68a315c67f04e2 0xe3a33ac89b0ffa 0x14dc2ff47fd8dae) (w 0x20740d149bf8a6a 0x18c4341481d91ae 0xf9426b46318322 0x27062dc85e48d07)))))) (q (q (q (q (q (w 0xd0c1bd82110631 0x14dc2de89b69387 0x16f60c385e50bd2 0x14c44dbc5370b39) (w 0x271e1a3831a938b 0x2726119891d0e11 0xb1a4e5c4470911 0x1a9a4e6c1870316)) (q (w 0x273e15b830d1312 0xdb24e8c5b90b39 0x1db438049d39332 0x275e2dc85e093ab) (w 0x2766308860d1181 0x276e30a861b1181 0x5d20b6c63902d9 0x18e634c86370ce6))) (q (q (w 0x22b234cc3e509a5 0xca43f449dd8866 0x241c3b949df8656 0xcec483c60b06da) (w 0x218c19487e093c3 0x1f8c19d88e493c7 0x279e2a2853e93cb 0x162a487c90f02e9)) (q (w 0x26f4174471b8e36 0x1fb400842e991a2 0x26f64e680108fdb 0x2736288850b112d) (w 0x22f24f4c50b1175 0x142c45f89eb8a3a 0x27be28588b893db 0x229a402c50b1009)))) (q (q (q (w 0x166a4f8c7db0236 0x8ca4f9c5310a6e 0x61c0de46398c72 0x1df6388877c837b) (w 0xc624fac95902e9 0x178a4fbc34104e6 0x1d024fcc5330a6e 0x139445349fb8c6e)) (q (w 0x1c9a4fec7db1186 0x7c418747278eea 0xbf2500c33313ff 0x2172501c197033a) (w 0x26641b74a058636 0x161a4ccc6090482 0x1d843a64a07929e 0x282609c81788e9b))) (q (q (w 0x6ea3a4c7750e91 0xeb401b41bb83aa 0x17d44c3836a9417 0x210c0d788ac941b) (w 0x26660d78998941f 0x28461ea843f0739 0x284e3a5876d0d4d 0xc6a50ac75d0bb5)) (q (w 0x7fa50bc2990542 0x286618d83210426 0x19e450dc7650c41 0x7cc50ec1910006) (w 0x169c2ec4a1f83d6 0x288e28588bc9443 0x1d2a512c4a70bb1 0x1d243ae474b8eda))))) (q (q (q (q (w 0x28a6364836c944f 0x28ae47182d310f5 0xdb2516c2d10f69 0xa517c2310d26) (w 0x1cf2310c6230c42 0x24b42ed46239366 0x1db434a492d856a 0x28ce23285069463)) (q (w 0x28d616882d30f89 0x20da4bec97d061d 0x8d251bc86903e2 0x18ec35f4a39835e) (w 0x1afe2d285f48c77 0x1502512c2d91449 0x24d43b44a3b835e 0x28fe190885c947b))) (q (q (w 0x2852520c2d306dd 0x9142c54a158a8a 0x15142ed4a43884e 0x1b3e31b86ce948b) (w 0x1d02523c5a30bf9 0x1802367c36f0d9e 0x1ed2524c5a30646 0x142c3dc4a4b85b2)) (q (w 0x293e2858844949b 0x26ba528c2d10f71 0x294e26989af89ea 0x20ac4778a070461) (w 0x20140084a078c12 0x295623585c6900b 0x291a52bc29f0c01 0x20aa523c5910ace)))) (q (q (q (w 0x2143cb4a598a16 0x29762d1860094b7 0x4ec26a4a5f89b6 0x134c1d489ae94c3) (w 0x29963a1872c94c7 0x99c1864a678d76 0x29ae3b6872894d3 0x299e1878a670ac1)) (q (w 0xc3a536c51d0ac9 0x29be31983230d6e 0x8c2538c63b0615 0x28c4394494f929e) (w 0x28c62b282310e53 0x1b5c378c7650de1 0x1ba63b286e894e7 0x29d61c783db0dae))) (q (q (w 0xc8450cc1891431 0x245e304891694ef 0x291253cc3470c01 0x15a42fb4a458c12) (w 0x29f616c887e94f7 0x136253fc50b10e5 0x15a42c44a81888a 0x1c7e3b0871e9507)) (q (w 0x2a1620d83a90739 0xe72543c3330fa5 0xd420d4a8988d2 0xff426a4a8b805a) (w 0x2a3e1ef839c951b 0xb2416c82c51079 0x2a4e1d6848e9523 0xbfa54ac25b058d))))))) (q (q (q (q (q (q (w 0x7c442a4a97832e 0x17a415185c89533 0x14e42b04a9b8bc2 0x1a543968587045e) (w 0x18f431986370e76 0xc3c35a86b70d76 0x7c430483330ad2 0x18de24d85d88c67)) (q (w 0x21ea31ec25b0641 0x157a35ac8790a3a 0x78c2ac472d948e 0x6f2523c5e10bca) (w 0xb1c54ec2c303aa 0x1ea63d48010953f 0x2a861c082a106fd 0xe3c0018a1b0dad))) (q (q (w 0x9741328a1c8daf 0x6bc38d853c9437 0xa942e5471b8a8a 0x182438d4aa38bf6) (w 0x64e0c980108e37 0xdfc1be81db05f9 0x178429b8a9a954b 0x2aa60f88a66954f)) (q (w 0xe74235857b0bf9 0x2ab613e83209557 0x642557c3430639 0x8641be49939326) (w 0x11ac2fe4ab18702 0x2ad62dc85fc9567 0x1452292c5310a49 0x1c443a24985930a)))) (q (q (q (w 0x2ade13e82c68e8b 0x135455cc46f0b35 0x78c2f24abb8886 0xf1c24441e38bc2) (w 0x2143c54abd891e 0x180441c4abf903e 0x18ae31581909583 0x2b0e201840b014d)) (q (w 0x5c4562c9290a29 0x134c08984db158f 0x1362564c4451502 0x3b40b84a8d951a) (w 0x9f42d04acb8a22 0x2b3e3b6866e959b 0x24be305892f0bb1 0x24c428a4ad18b4a))) (q (q (w 0x2b564ea877695a7 0x1844270860b0986 0x262c1874ad78a12 0x5d24c5c1191596) (w 0xdaa56cc2b3134e 0x171a56dc6130676 0xdaa56ec29f0b32 0x165a4cec619133a)) (q (w 0x157a56fc5650612 0xf2c0214ae18ad2 0x2b8e0f080298052 0x2424380cacf0e01) (w 0x182a567c129098e 0x2b963a1877b8ef6 0x24a428c47218e42 0x2ba608c817095cf))))) (q (q (q (q (w 0x151425389210bb5 0x2bae07687b89243 0x1bfe26286ff0a29 0xf7431786c70ddd) (w 0x1d143874aed8006 0x1d1613e859c8e1f 0x2bbe2a384210b09 0xaca578c3230639)) (q (w 0x26940ba4af3934e 0x124449949a588f2 0x2b9e573817095eb 0x145257bc95902e1) (w 0x136c5694af9894e 0x2bf60e981bc95f7 0x1db457fc7770c15 0x2bda581c76b1603))) (q (q (w 0x2044fa4b058252 0x182c3be86f8960f 0x13bc569477d88f6 0x20e41a887cc9613) (w 0x2b04585c4e109c6 0x13845694ac189c2 0x2c3e07687aa961b 0x1eaa560c4db1581)) (q (w 0x1db43bb4b11894e 0x2c0c2f8476b8ed6 0x1b86370838e8eef 0x1c862a287210a75) (w 0x1be2589c4990f55 0x3ec3be46f98e22 0x182c3b585f68efb 0xc4431d877e8ed7)))) (q (q (q (w 0x1b4c56d4b158c16 0x1abe36a86ae95b7 0x2c5e30582b30efe 0x122258cc0f105b2) (w 0x209a58dc4870066 0xb241c04b1d9626 0x1d065728740963f 0xfc0534ae58b0a)) (q (w 0xd401982c4807f 0x2c8e17a85e89643 0xb0416180310379 0x2c9e0948b14964b) (w 0x176a594c0fb02e1 0x1c1c3ab4b2b927a 0x2cb61c785b50dbe 0x2b4a597c5450a75))) (q (q (w 0x11e2598c7ab0932 0xb02599c70d0dee 0x1b6c1c74b3585e2 0x1ade58086b68db7) (w 0xa9418d4b01861e 0x2ce60948310966f 0x1dd459dc7090a2d 0x122e1cf848a8eeb)) (q (w 0x1dce30587750ee5 0x7642ac477589c2 0x131a59fc2c5167b 0x12dc2444b418252) (w 0x1b7e36f838e9687 0x166c2d0829f0b95 0xe3c4c8868a968b 0x82e10585748d17)))))) (q (q (q (q (q (w 0xe3a2bac75f0ba9 0x1c44381499194e6 0x29ce09e84d88e07 0x20c25a3c0fb0565) (w 0x24fc41847218e42 0x2d2e35b830c9693 0x13125a6c4db0ee5 0xc6a56ac60b15aa)) (q (w 0xb441b74b4f868a 0x2d4e5a4883696a3 0x2d5616180310581 0x25d25abc2f30bc9) (w 0x634292497583ae 0xa260c582888a4b 0x17222e3c5370b8d 0x62c14345c98a6e))) (q (q (w 0x7f60c481fc850f 0xa120ffc18903fd 0x62c14142858316 0x25be29b896e8507) (w 0x15ea2e5c5370b95 0x14cc2ab457b8a6a 0x156629985588aaf 0x25e22bcc5350af1)) (q (w 0xd9c47949798316 0x6ee0c381ba96b3 0x2b7252ac53714a9 0x11bc5514add8a6e) (w 0x249630a89249547 0x248a2dac52f0b69 0xe141ee4b5b8c3e 0xf6e1c283da87bb)))) (q (q (q (w 0x154a0fcc18103f1 0x14bc2db45538a56 0x16ce29785b28b6f 0x9ba138c18304e1) (w 0x60c136426f8306 0x10f61c3843c84db 0x10ea21cc3870871 0x6040fb443b870e)) (q (w 0x6de0bf81b683ef 0xe9a0dac17f0369 0xe0c1d243a78706 0x14860c28520874b) (w 0x148a28fc1850a3d 0x142c4bb4523830a 0x289630b8a2492ef 0x2582484c50f1211))) (q (q (w 0x18544b949618c36 0x2d7652588a292e7 0xba24b5c18312d5 0xb8c54842e9902e) (w 0x2bb61c28aec9523 0x261250fc181143d 0x142458649858c3e 0x2b9e2858ae6961b)) (q (w 0x1dd237fc5090dfd 0x185c49047758a16 0x259e30c89669243 0xa316c62d0005) (w 0x1894001462f8c5e 0x189e31380028c4b 0x302001c6290005 0x19e40c840c18ca6))))) (q (q (q (q (w 0x194e33d81908c53 0x64233cc67d0321 0x1a040c8467b8cfe 0x74634681d08323) (w 0xe3a33ec6d9071d 0x1dfc305438f8dba 0x199e3b686668c17 0x74232fc7610cbd)) (q (w 0x1d0c32641d18ec2 0x198638886608c9b 0x302334c7110cd1 0x1b5432840c18e22) (w 0x198e36a86628ca3 0x1c52335c6d50cd5 0x1d94371467f8eca 0x1a163b286848d03))) (q (q (w 0x1baa346c7650d1d 0x1d9c312468f8ece 0x194e3b386528c4b 0x190a33ec7670cf9) (w 0x1d6c31346438eb6 0x19e63ad86788c4f 0xa36ac75b0db5 0x1ce433d40038e72)) (q (w 0xe3e39c838e8cf7 0x18b236cc7070de5 0x1c1c36f462d8e0e 0x191e36386468db7) (w 0x18ba325c6c70c95 0x61c008462f8d8e 0x6360c68010830f 0x420bec17d0021)))) (q (q (q (w 0x62c00841898312 0x6560ca80108317 0x42363c8090021 0x205400846dd901a) (w 0x1b8e3e580108dbf 0x42375c8190021 0x1e1c00846f39022 0x2600481a28023)) (q (w 0x68a006c00d0345 0xe24290400f801e 0x147e1c4851e8347 0x68a290c3890a45) (w 0x14a428f41a38a52 0x148629485208a3f 0x2a8a291c46715b9 0x10142bd47078a6e))) (q (q (w 0x1c562888b288e23 0x2c3239cc50f159d 0x14443be47438c22 0x1d8630887748eb7) (w 0x25e23b2c29d01c1 0x14942cd47678576 0x1dd6069859c8edb 0x1df600680090315)) (q (w 0x1dd62cd87750899 0x264a3bfc3d70835 0x15a42f847878772 0x202603381fe8f97) (w 0x203618d8319033a 0x204600380cd153d 0x205618d80670281 0x206600580d114ed)))))))) (q (q (q (q (q (q (q (w 0x106a551c92b0d91 0x1b4c1b64acf873e 0x2c363a0858895bb 0x2b2a594c62d0d45) (w 0x135a5afc957136a 0x46c38a43e387c6 0x2ae62328ab896c3 0x2d8e2ce84670b41)) (q (w 0x20cc5708a650ef5 0x2d9e110857a96cb 0xce43184b698c02 0x2db61ab837e96d7) (w 0x11325b7caa306dd 0x7243184b71819a 0x188e31185f296e7 0x1b361b786cd0bb5))) (q (q (w 0x3400780090fd9 0x2dde216859e96eb 0xc6c18c85771011 0x5ca5bdc60316f3) (w 0x15a43b54b7d8102 0x96c4a1476b9066 0x2dfe1a386029287 0x2425c0c5691619)) (q (w 0x4043f64b8380c6 0x1641ed4b8581fe 0x2e260e982c0970f 0x11e4089842d09a9) (w 0x1be40768acb1717 0x2ab25c6c957136a 0xdaa50cc27d1432 0x119c3004b8f9546)))) (q (q (q (w 0x2e4e0718af69723 0xdea5cac3510c01 0x168c2c84b978592 0x2c6c06487ec9733) (w 0x13540348b9b8912 0x15c44c94b9d89a6 0x86412b4b9f8ae6 0xe9a5d0c38106fa)) (q (w 0x17f25d1c62f0dce 0x2e9e2e18ba596d2 0x12225d4c11309ad 0xcac4834bab885a) (w 0x20460698810975b 0xdfa5d7c2a50b8d 0x3140704bb1846e 0x123a5d9c16902ca))) (q (q (w 0x2ebc301402f805e 0x20bc5ba4baf8bfa 0x10ee4c8843a96eb 0x264626d8b0b0c05) (w 0x2c2e27f85010739 0x2aca5dac397096d 0x1322559cbaf08d2 0x10b42434bb795be)) (q (w 0x121c06684509773 0xa542da4bbb891a 0x11042cd4bbd8bb6 0x2ef42ea4bbf8b7e) (w 0x2f062e0859c977b 0x10f25e1c2e10321 0x10f623b847b0172 0xdfa5e2c2ad04d9))))) (q (q (q (q (w 0x1c142794bc782ee 0x2c3c23c44f38daa 0x164405f84388e0b 0x100405244398b26) (w 0x2f261e384b6961f 0x3fc2cf848f08d6 0x162c1fb820a9797 0x157a105c5450b0a)) (q (w 0x2e721f6c3f707da 0x18c43924b9d888a 0x2f362d287ca8e4b 0x2f3e190834f03fd) (w 0x14525e8c3470639 0x13bc28a4b339666 0x2f5614d828697a7 0x2ed25ebc321063a))) (q (q (w 0x1aa40b84bb58722 0x2f66364836e8d53 0x2f6e26b80d1089d 0x20625eec1290991) (w 0x15c42c2481981a6 0x2f7e0718baa8ae3 0xdaa5f0c27d0581 0x1d62524c92f1492)) (q (w 0x13dc1ce4be38c62 0xbcc1bd4be589f6 0x10b41eb872c97cf 0xa22396c4d509ae) (w 0x2fa616382c50532 0xe725f5c4910bc9 0x2a6a5f6c4af095a 0x100c47c4bef88de)))) (q (q (q (w 0x17242f248f988d2 0x2f6e5ed84d297e3 0x2fce04c810b02e9 0x13525fac32b06d5) (w 0xcac1b64bf78266 0x2fee1ad860297f3 0x2ff62e282ef0bc5 0x2ffe2e2834b0c01)) (q (w 0xc6418e80cf050d 0x18a434681f69803 0x1de43a6859083ef 0x301613d82c69807) (w 0x1722603c5430a7d 0x44c57b42a5854a 0x15640cc85c89813 0xd741af8b749817))) (q (q (w 0x7d421b862e86bb 0x26443708821176e 0x209441684df09ba 0x157c2b385650fd6) (w 0x2dd607181709323 0x24ac38485151055 0x1682606c491176f 0x8843004c0f8896)) (q (w 0x304e07581709823 0x305620483ff09a5 0x2fb260bc4f91569 0xe7260cc445182a) (w 0x9f418d4c1b8806 0x2fb460c8c16983b 0x30661a1837a982f 0x40a60fc27d1649)))))) (q (q (q (q (q (w 0x16453a4c21800a 0x17c42b085ab14eb 0x30961ef8bda9847 0x309e1cf851d0a75) (w 0x16ac2d681c11325 0x2bbc2c283eb040a 0x14f42b085f10b0e 0x1dac28e856916ca)) (q (w 0x1c7c53588331062 0x1de457f873b0ed2 0x1fac412882d1256 0x70641c8543106a) (w 0x1da42f885691065 0x17842d188391256 0x170c52341c18382 0x6cc40f45ad8726))) (q (q (w 0x208c1ec82f30c5e 0x160c2be836f0abe 0x10c421b86e10a2e 0x168c2f485910592) (w 0x291c2a1854707d2 0xea429d8541073a 0x14742d68bbb073e 0x1d3453588331062)) (q (w 0x2bfc36487090e3e 0x20b4417892b0ef2 0x20d425c87eb104a 0x6ce4158c0d0382) (w 0x706047808d0fd9 0xf763fe86e907b9 0x16442cb82910b6d 0x6cc59888268863)))) (q (q (q (w 0x2e9c1ce41b39056 0x30961cb8c24974f 0x20b45b285691845 0x29ac4958769104a) (w 0x2b4a611c83315fe 0x1b942c8867d08b6 0x8c24383a5085a 0x20b429d853d073e)) (q (w 0x1d3438f8827104a 0x298c2434c298ef2 0x168c1eb8591085a 0x150c2be85e10abe) (w 0x108461188391852 0x1d345358517083e 0x24ac3bc8aff0e12 0x20bc41388330a3a))) (q (q (w 0x20c459888351052 0x6ce606882b0366 0x1622531c11316f9 0x2f9426b4b318e1e) (w 0x11dc01083a696fb 0xea45dd402188f2 0x1d7c28a43a78726 0x30365888ad28ebf)) (q (w 0x15b42c382030ac1 0x14f436d81c30322 0x107c2d385a90bb6 0x20b45a485450842) (w 0x1cec28e87eb104a 0x1de438f892b0eba 0x2d264188aff14d6 0x18c2611c67d0dc9))))) (q (q (q (q (w 0x14f2614c249049a 0x20aa615c54d0356 0x6ce0d98837181a 0x25aa606c0fb02e9) (w 0x5dc1be4c2d851a 0x30c6179837c985f 0x30ce36d87570b65 0xf7c2658b691569)) (q (w 0xf945644b698b72 0x1352564c0e3170a 0x116c6194b85819e 0x3fc2444c33852e) (w 0x16ec2cd4c358892 0x30cc2f84c378882 0x82433d4c338bee 0x16142c487550a92))) (q (q (w 0x116c14b841f0b66 0x1da457785f11866 0x15a4495876b0e76 0x20b441c88311066) (w 0x163441587eb104a 0x20a23b5cbb70366 0x106c1eb8b690986 0x1c0c21387890382)) (q (w 0x10b449589571676 0xf3c2cd859d01a6 0x178452385250792 0x20bc41b876b0b72) (w 0x2edc24881b31056 0x14f401183a48367 0x2edc58881b28ed7 0x14943ba41b39056)))) (q (q (q (w 0x2cee14d82829623 0x1c12136c6a104d9 0x96c2cb46a1885a 0x2da636d87568e0b) (w 0x27ec2b08aef14e9 0x2bfc3bd8b6514d6 0x15a4412882d0a3a 0x13ac27388311066)) (q (w 0x20d441581b309c2 0x2e4c5494a759072 0x135408981330fda 0x1f3426d84450d32) (w 0x13844148a7509de 0x1fb641581b31072 0x13525b2c44b17ed 0x14404546a18d42))) (q (q (w 0x158c350811302e6 0xe7c1d1841b07ae 0x70432586f1087a 0x10843c486e10ffa) (w 0x2094416856912c2 0x2d942c684eb09ce 0x26d426d84ef0f9a 0x2bfc53589570df2)) (q (w 0x24ac3848519083a 0x13844148a751066 0x209c41888390366 0x209c589882b0fda) (w 0x11420e0c82b0fda 0xffc30143a388c6 0x14f4011853a887b 0x12ec2af89910afa))))))) (q (q (q (q (q (q (w 0x17ac28e8b490862 0x29ac4ab87031062 0x1de438f8aff0e96 0x20b421086db0eae) (w 0x20ac26f84dd104a 0x1c2428c88330366 0x20d441581c11256 0x128c105464b9052)) (q (w 0x2dd4244420b8a26 0x168c2c8842d097a 0x14ec41b85430bc2 0x147424881b30e42) (w 0x2bfc3a58957136a 0x1a8641887790e3e 0x14f42a28bb90861 0x1a043ab83a50046))) (q (q (w 0xe7c1da87fd0db6 0x17ac412882d0d42 0x6cc26e84df0382 0x147424888271056) (w 0x1de438f8aff0e96 0x20d432588331062 0x1c0c5ee46a19052 0x15d428c478992ae)) (q (w 0x1fb62d185948aeb 0x20ac3508b130c95 0x18bc0fa88208c97 0x10e44118435068e) (w 0xc8c2d1802306da 0x180c2fe853b0a7a 0x157c2b385810afa 0x1ff41eb86f10aca)))) (q (q (q (w 0x10b422a84d30dc2 0x136c3f58825105a 0x1a8628e83ed0972 0x1174378cb690861) (w 0x2d2421086a10b22 0x1d2c38f851907da 0x1de4364870914d6 0x20cc28e892b15fe)) (q (w 0x6cc4158825105a 0x20c432581c10bd6 0x1a645cd46a1906a 0x1dae3b5853a9323) (w 0xea43908a47106d 0x164420d85a3073e 0x20bc4c8842d09a2 0x17f42028b668e43))) (q (q (w 0x10b42c885a30c02 0x298c58e89910e42 0x26d4535874b0e5a 0x20cc28e895715fe) (w 0x192c41886a10922 0x6cc26d882b106a 0x16e45a9464b8382 0x23f43b546a18b46)) (q (w 0x125c10585210e76 0x18c2105c5450946 0x6fc41185d705ba 0x17f41ae835b0b46) (w 0x16142b3856d0c06 0x1de449589130e76 0x136c3f585450416 0x704325858d0bd6))))) (q (q (q (q (w 0x1b8428984e30f9a 0x1ff4340867f1062 0x137441688250946 0x82e0d9882b09be) (w 0xbd42408b3f0bc5 0x12fc186435d83c6 0x96c57f87891312 0x16741918821085a)) (q (w 0x136c3008ac10b36 0x20ac0d981c10c96 0x82c41b44bf8a4a 0x192c0e085b90d42) (w 0x14861cb857a8417 0x82e414820b097d 0x14642ed858306dd 0x24ac4c189130d92))) (q (q (w 0x289225fc9570ef2 0x2b2440f8171123e 0x168c1d4848f01c6 0x14945df859b096e) (w 0x135441b81130f56 0x2e742228491182e 0x6cc26d882b105e 0x1c8610581c10c96)) (q (w 0x109c4b0870f0b15 0xc545a588208e1f 0x96c2bd89950226 0x18042ce83230442) (w 0x2c7429286a10bfa 0x704325820b0e42 0x6ce0d984db1056 0x11da0e0c43308f1)))) (q (q (q (w 0x10cc4d2420b8866 0x24ac50a464b81da 0x11141d484868d43 0x1dae040841a8e43) (w 0x17923c4c25b0581 0x11ac2f147ab8b8a 0x1fae0758ad88f9b 0x6ce415861b0365)) (q (w 0x17fa410c0d3089d 0x8dc1bd4829843a 0x20be23585c89057 0x2cc44b0491f8bc6) (w 0x47c2624991884e 0x28562a1858a934b 0x298e01880cd030d 0x1f3a53ac3ad0919))) (q (q (w 0x1384271885306a2 0xcec27789849583 0x2b6617188509593 0x83417082930321) (w 0x2c7619985f69627 0x2cc62a78551173d 0x18ba59fc0bb12d5 0xdaa5a4c121024a)) (q (w 0x18a25a9c2dd066a 0x6425b3c239047a 0xc825bac239047a 0x1fc25c9c31d0536) (w 0x2e6e424800f001a 0x2e6a5cec2e10c61 0x118c2cd4b9b8012 0x2ee61ce8bb788d6)))))) (q (q (q (q (q (w 0x11325eec0ed0f59 0xa6c3004bf788c6 0x2bb60298aec9873 0x30ee26b80d109a5) (w 0x12d25b8c46316e1 0x2ef2259c4b30726 0x21245cd44b596d2 0x2db61288b6c96d3)) (q (w 0xdf2098c13102c5 0x187c4ab4b9b86a6 0x2a40ee8028977b 0x3740984c3d814a) (w 0x90c2a286cc81bb 0x59406281688263 0x30fe48989248d9b 0x3106047808d0fe1))) (q (q (w 0x310e3f88969181d 0x311618e80cf0631 0x2802623c74310a5 0x143c0b9411f823e) (w 0x18c4024c498236 0x2a5654a8a4e9897 0x2a52626c2c7149d 0x1d241198597035e)) (q (w 0x2a563a3873b0d3a 0x106a554c3331551 0x313e1d68a930056 0xccc5008a3d14f5) (w 0x18043a68b98947b 0x106a5ccc3230e56 0x1352628c3ad011e 0x1a945224c53935e)))) (q (q (q (w 0x1a964f48a59035e 0x273407f81011009 0x29ac3a5872c948b 0x1cac38f853c8e5b) (w 0x106c6278b8298ab 0x121c26984d911f2 0x2fbe5f785e09707 0x2a6e54d8c0b148d)) (q (w 0xa1a605c5a30bcd 0x19e43764c57853e 0x316e31e859698b3 0xb242c88a130569) (w 0x284e2f085e90b46 0x298e2438a630919 0x201262ec46909a9 0x28f442e813d0276))) (q (q (w 0x44c26d8be50fb6 0x294c26c84d31186 0x123c54983a9082a 0x9644e689ef0c12) (w 0x317e5118a590a16 0x201462788f91635 0x27bc26780c9027a 0x318662f8259139a)) (q (w 0x230452682d90d49 0x293c352c49117da 0xf9420a8a45090e 0x27344f78a8d09b2) (w 0x317c071850b04b2 0x3196046880498c7 0x23e45c1841b189e 0x3244e689ef0906))))) (q (q (q (q (w 0x318c12c84cf18be 0x1f6c51e88c29707 0x121c1d48be5135e 0x136c630885d1706) (w 0x9644e689ef0c12 0x44c5118a590a16 0x1a9458d4b8398c6 0x291440283df149e)) (q (w 0x3245c1869909a6 0x27bc62f80e318c6 0x1a962858259139a 0x159c2b48ab31185) (w 0x249451385909707 0x23bc54a8586944f 0x106c5458c510102 0x1804110857b080a))) (q (q (w 0x168c2d288c3175e 0x23044808b83144e 0x22fc21f842d0c12 0x120423f84910a16) (w 0x27b45118a5909a2 0x273412c86a5088a 0x266453f4a2793d2 0x2417a82f9149e)) (q (w 0x150c2f182c90542 0x1e5c4778a950b0e 0x106c5458c510102 0x18042b384050aee) (w 0x22fc21686090bfa 0x2964268848108fe 0x964352844513da 0x142c4f78bed13d2)))) (q (q (q (w 0x3024ccc9cd144e 0x189c06b80e504c6 0x1bb43ed86d50cf2 0x7ac42e83db0272) (w 0x157c2b081f103e6 0x200c45b88870972 0x44c28588bf085a 0x11144f68a2314b2)) (q (w 0x27a44e682590d4a 0x3063a78a650ea2 0x18241a3836d14fd 0x27fc42e40d78646) (w 0x15fc301832301ae 0x15242a380c10ace 0x29644f481130a16 0x1d4c31d86d31446))) (q (q (w 0x6bc1628a4e81af 0x24e406b853d034a 0x168c2ef85910e9e 0x120445f842d1332) (w 0x1a9422289ed14b2 0xfa400989e904b2 0x293428589ef17da 0x158206bc9cd144e)) (q (w 0x29942c3853d044e 0x19e630489fb1272 0x27a40d281af1899 0x1074628475194b2) (w 0x1cec2c3858511de 0x96c3a8853d11fa 0x182433c874f0b2e 0x296428588bf085a))))))))) (q (q (q (q (q (q (q (q (w 0x1a9422289ed1446 0x26664f489cd04b2 0x7ac2b08729045d 0x1d4437086310476) (w 0x164412d82910b56 0x15242a380c10b2e 0x35c46185691332 0x289c5f683e9149a)) (q (w 0x22dc44389ef0026 0x142c45f842d1006 0x288c52c84d10902 0x964352844513da) (w 0x180a060c9e9139a 0x8c4461869514de 0x1e5c47780850c66 0x7c41ce84050852))) (q (q (w 0x106c42e87db079a 0x2014031813d026e 0x27a452c8a230182 0x10fc223850b13de) (w 0x134408989cd08fe 0x135a060c2590d4a 0x35e0608259082e 0xdc2af81a518a9)) (q (w 0x20141e989011706 0xf7c1f2839d17da 0x27b406b84d707ae 0x27bc0608a2313d2) (w 0x10fc22284470a16 0x2734240847f04b2 0x7c44a740c18d4a 0x17fc46140d79506)))) (q (q (q (w 0x2a0c19185670b46 0x1cec18785610b22 0x24744c48a6b0e96 0x18240f882310d2a) (w 0x1a9422288bf085a 0x105e28589cd04b2 0x6bc38d8a131181 0x217409e8a45149e)) (q (w 0x1e5c4778085082e 0x10b420e83cf0856 0x9643528445117e 0x38c0898a590a16) (w 0x18ce4e683a9091a 0x1c6e20d802b1895 0x111c1d4848d0c66 0x18ce4e682590d4a))) (q (q (w 0x1a9422384850e35 0x230a38dc9cd04b2 0x2aa42b08a671732 0x21743ed856703e2) (w 0x17409e8137081e 0x1c6c24683ad100a 0x296445f8447085a 0x27b4319839d0226)) (q (w 0x135c4f48a23088a 0x2734352843f0182 0x1c6e28589ef04b2 0x291452781af02d9) (w 0x21420b885d027a 0x12343cb88ef01c6 0x1c6c20e84130852 0x44c4f68633073a))))) (q (q (q (q (w 0x135c4f48a591446 0x10fc222850b13de 0x30412c89cd0d4a 0x230a20bc41102db) (w 0x1c74535872d15c2 0x29644f681af0a7a 0x105c1ea854313d2 0x12345228025149e)) (q (w 0x288c1ce88050752 0xf5c1ef83e509a2 0x111c4f780c102da 0x1a9422288bf087e) (w 0x30628589cd04b2 0x29640f88bd710b9 0x273422284470a16 0x96435280c1099a))) (q (q (w 0x2fb42f0416d83ce 0x14f42d185431202 0x1a5c3a5871f0b22 0x106c0408a390d2a) (w 0x27bc4ca89af0752 0x133422288bf085a 0x27a452c81af0a16 0x96435280c10996)) (q (w 0x2045674417939a 0x1a7438f82350a82 0x15a42b0872f0e56 0xaac0b684171186) (w 0x27a452c81af0a16 0x96435280c10996 0x16a20bc50b117a 0xbd452285f90bf6)))) (q (q (q (w 0x17a424685e105e6 0x150c4808bed17fa 0xea435284cd132a 0x3044f78259135e) (w 0x28fa02dc50b139a 0x165c0f381f104b6 0x1a743a582350bf3 0x10b429e87230e3a)) (q (w 0x288c06084cd117e 0x1a94222850b13da 0x18ce4f489cd04b2 0xc84477896510b9) (w 0x1d445228065011a 0x1a743a5859704b6 0x22fc21687230e3a 0x27b451180c1099a))) (q (q (w 0x273412c86a5088a 0x2964285808113d2 0x29fc56e87528d2f 0x98c19183470b2e) (w 0x21743188625063a 0x7c40f581f3044e 0x22dc443860903ce 0x133445f842d1006)) (q (w 0x1a9422289ed1446 0x142c0608259139a 0x98e4f481b10352 0x1a94223808f18c9) (w 0x54238dc9cd04b2 0x199c02b804d01b2 0x1a541ed867d0c62 0x8c451883ef0ada)))))) (q (q (q (q (q (w 0x98c38d88ef140e 0xe9437286e70d1e 0x6a40d886970a76 0x20452c805b0c66) (w 0xec41d487db0836 0x14444f789af09fa 0x200c45b88870972 0x105c5278a2309b6)) (q (w 0x27a4222850b13da 0x96435280c10996 0x316c42e404d939a 0x19e40f381f10e9e) (w 0x133445f842d140e 0x142c4f68a230182 0x273412c86a5088a 0x1c6c0408a5913d2))) (q (q (w 0x29fc56d875280af 0x96c16482f30b2e 0xd7202dc2c7058a 0x2a2c0de81990b92) (w 0x12bc27d87db00b6 0x24045f7848117da 0x10b44f780570a86 0x105c52788bf087e)) (q (w 0x15a44f4844513da 0x132c511804d1186 0x1a944e682590182 0x19e43b840578a16) (w 0x23044808569179a 0x106c1d4847f1536 0x27bc3048a5900ae 0x288c26d88bf087e)))) (q (q (q (w 0x132c4f4844513da 0x273412c86a50182 0x136285804d1186 0x8c443982f302d9) (w 0x1d4c369869d122e 0x178416485a30b22 0x18242c589010bd2 0x23e420e88bf085a)) (q (w 0x296404288ef079e 0x27b4511842b0f2e 0x100c1ce89e9088a 0x1a9421f80c1009a) (w 0x273428589ef04b2 0x1d242fc823080af 0x15c3a3873b0d3a 0x2144f48a2313da))) (q (q (w 0x22fc2168a5911de 0x10ac3cb84cd088a 0x10fc0608403073a 0x27bc12c89cd0d4a) (w 0xe72026c50b009a 0x12241e38a8d18ba 0x25f41b64057891e 0x135c205806c80b7)) (q (w 0x3660a2836e8183 0x306a0a2c0cb0315 0x54626c84d708ca 0x16842cd829f0505) (w 0x9662b785f282db 0x1682131c4450b41 0xd76222859b053e 0x168220bc2051439))))) (q (q (q (q (w 0x15be222835d0506 0x22f206cc2d101b1 0x294442245f983e2 0x2a4c231848c8c13) (w 0x17e442e4633875a 0x75414482c28bf3 0x199e5f481bd0332 0x287233cc9251181)) (q (w 0x1412347c1b10352 0x1a5630085ff0812 0x18f234bc2450f19 0x18f611782b703ce) (w 0x161a352c5250b41 0x17942a185a30c46 0x27e446946238bd2 0x1c7634686288e37))) (q (q (w 0x1c8e1c18c230749 0x8ba394c74b0b29 0x99c158472b8d3a 0x1d261218b508e5b) (w 0x2872349c693045d 0x12323a7c3890a52 0x1ba3a8c3d10792 0xa92037c6270c8a)) (q (w 0x88c03642a58bf6 0x16942eb4223842e 0x1dc60f3806c8ea7 0x135a402cbcf0635) (w 0x245e539844f08ca 0x1e224a7c4db09ad 0x18ec117830b034a 0x119422747898d3a)))) (q (q (q (w 0x26660d788ba92fb 0x27361ce844318a5 0xe4c27a8b9118a5 0x974197830a93d3) (w 0x7c428e8560865f 0x27be1e483ae93db 0x6da4ffc5690be5 0xeba343c6250d0e)) (q (w 0x14742c94a07878e 0x288e2dc87449427 0x26aa4d4c9a90469 0x1d0c43849ab835e) (w 0x26664cc8844944f 0x182a3a4c61d0e91 0x2436f4a3194e2 0x1fd251cc8cf001a))) (q (q (w 0x3c430800d0012 0x13342328450947f 0x17fc23785c6948b 0x3c3fc4a4d8c06) (w 0x293e43b8009001a 0x25be2ce8b6312dd 0xc623afc75f0bb1 0xd3c6004a518542)) (q (w 0x299e232844c94b3 0x17f2537c97b03fd 0xa645284a719822 0x138427187e894a3) (w 0x1f9c25387a494ff 0x22cc25387b6952b 0x248621389209553 0x68a56dc5770bfd))))))) (q (q (q (q (q (q (w 0x2256ec6310e32 0x2d0a5a8c2f705f2 0x2d0e1c8839708a2 0x22d25c1c1fb0639) (w 0x29fe53f87d909de 0x2e463d185a50f3d 0x20a25ccc2870641 0x16e42ff4baf8b72)) (q (w 0x2fbe28e884a979f 0x28c055840700fd 0x30461a0837c8147 0x2dda60dc4090af5) (w 0x29fc4fe4b778b46 0x29fe17c838093fb 0x306e2ff8c1b0c01 0x40e2448b1b0205))) (q (q (w 0x2c2c20189af0a09 0xf4459e440388de 0x17a2611c5e30bca 0x17242358393167a) (w 0xfcc3c34c4b9846 0x161410481c70526 0x183c2c385f30be2 0xf0400b803c8b0b)) (q (w 0x1e1e2a285868be3 0x2dc5e24c4d8486 0xd1c1bd4bc5851a 0x31563408628989f) (w 0x100e2ff84030c05 0x165a62dc069027d 0x187c5694c5d8e9a 0x318624c8c5f809a)))) (q (q (q (w 0x1352631c2f9189d 0x15a45724c658272 0x2fb45fb4ae58c1e 0x31a60f8856098cf) (w 0x16d2635c96f0585 0xbcc60c4c6d8eb2 0x230c30b88ea98df 0xd7c30349d993b2)) (q (w 0xbcc1604c719616 0x187c1688b6e98e7 0x147449d877a98eb 0x31de24d87ae9277) (w 0xbcc2f44c7990d2 0x254624b895098f7 0x25443e284991181 0x25064a0889698fb))) (q (q (w 0xa2263fc2f10701 0x320614f859901a6 0x320e63e89411145 0x1f02642c29f0581) (w 0x22fa643c8bd0932 0x61a644c7c30932 0x32c1444c8b801a 0x1bca646c2c50582)) (q (w 0x232c5a8800d001e 0x17a25a8c2f905ee 0x320a647c4870792 0x27f2648c4910bd2) (w 0x1f3a649c4db09aa 0x2f744204c958232 0x1b84043862e97bb 0x1c4610e8710992f))))) (q (q (q (q (w 0xa925b8c48116e1 0x34452242a588de 0x2cf62998b3c948b 0x17c24a0c9511281) (w 0x184c5fc41c5838a 0x25462878b408be3 0x372541c60f1505 0x3c3be40dd8692)) (q (w 0x1afe30686be8efb 0x70253dc60f14f5 0x143c4b141c18a1a 0x2d0602681b292c7) (w 0x30325a9c60d16a5 0x142c5de4bf98a22 0x1d3e0c2874e977b 0xdaa606c6151899))) (q (q (w 0x12bc6474c4d8c3e 0x2d164f98b44991f 0x16b221dc3870875 0xe141ee45ad8736) (w 0x28f63078a3c87bb 0x308a4f4c39b13d1 0x67c6384c2393f2 0x24fe30a893e98e3)) (q (w 0x2832568c60d15a1 0x14b45cf4a0d8c26 0x264630d8990973f 0x192a598c52b1661) (w 0x5fc347464b8a1e 0x15d630b85748d1f 0x188a288c51116bd 0x1c08446238c1e)))) (q (q (q (w 0x186c5774107820e 0x82e286820a8213 0x2f32286c4af074d 0x184c5d64aef8c2a) (w 0x4c630e813096bf 0x241a06bc60f01ad 0x85c2bd4bad8652 0x189c324808a979b)) (q (w 0x19265018c188117 0x326603484cf07cd 0x167251fc861147d 0xba64dcb630b96) (w 0x1c09f402f8056 0x3ac3d74c9d800a 0x1352650c83b193f 0x8344c94ca389b6))) (q (q (w 0x329e28e853c994b 0x1452654ca0306f5 0x1d8c2778cab9306 0x32be176837a995b) (w 0x32c614480070379 0xb9a659c02b0589 0x23aa173c6530d62 0xf8a329c8df0a8a)) (q (w 0x154a1f1c9cd135e 0x23f459745538e4a 0x151447346b18e76 0x1514471472591b6) (w 0xd8430049cd91b2 0x3400786ea996b 0x264265bc8d30012 0x70444b49918ad2)))))) (q (q (q (q (q (w 0x122265cc8bf114e 0x5640bc4cbb88ce 0x32fe064831a997b 0x27dc404c8090635) (w 0x25ba4fbc341033a 0x149464d4cc184fa 0x1642662c27d1987 0xcc0824cc78866)) (q (w 0x10962128b9e9993 0x332e60f81d317c1 0x234c46785a511ad 0x26342d28a38999b) (w 0x24006800f0dd6 0x1ccc04c4ccd999a 0x34007818c8e67 0x1df2667c5310012))) (q (q (w 0x3c0c34cd184e6 0x172266ac00d19a7 0x8140fb4cd788ce 0x1b0e33d86c283ef) (w 0x50266cc5a510a1 0x336e622831d00d2 0x2a6a66ec0ed0381 0x15142eb4cdf88de)) (q (w 0x338e222859a99c3 0x18ba672c4451635 0x135a08bc117022a 0x168c6714ce78272) (w 0x33ae4fd8a8299d3 0xc8418e834d19a1 0xd24139831699db 0x9441298cd0862f)))) (q (q (q (w 0x33c6064832099df 0x9f45f080310585 0x6e466882c299e7 0x30a43704cf58062) (w 0x148c522860099ef 0x123c1e38a8899f3 0x14842e343c78912 0x15ea290cc1b149a)) (q (w 0x133c66d4a89982a 0x32ce0168cb2899f 0x336e1e783cd0bd1 0x172267dc3ab0835) (w 0xc5a67ec27d04e6 0x9ec18c4317826a 0x148410e8a4c99ff 0x340e1eb84d89a03))) (q (q (w 0x2b32651c42d1945 0x2c0c35f4d058902 0x2ddc2fa46bf8c1a 0x247c63d4b03898a) (w 0x2dde08082c4923f 0x20be2f1882f0bd1 0xb6424d80f11259 0x341e13382b2925b)) (q (w 0x1d12684c34b0635 0x1ac5404b37966e 0x3c3d44d0b80ce 0x1ef400487bd001a) (w 0x3400486f29a1b 0x622687c8cb001e 0x326a688c00f0012 0x344e17982f1199e))))) (q (q (q (q (w 0x5e268ac5b90bc5 0xd1c18c4d1786b6 0x346e13388649a33 0x347607d80eb0f69) (w 0x347e41d81f11099 0x1b8c4c784e31001 0x3c004898e9a43 0x17403e498f801a)) (q (w 0x24ca03ec16902c6 0x46c3e84d238c2e 0x1ebc07688589a4b 0x2f7668e8bdc9a4f) (w 0x6bc68ec0eb0f7d 0x8c44ad89629a53 0x263e45c898e9a57 0x3400780090db9))) (q (q (w 0xdf2697c8c71a5b 0x3c51c4d3186aa 0x159c1eb85629473 0x34d60428d2a9a67) (w 0x2372395c72b0c15 0x34d269bc851035e 0x111402b4d3583e2 0x34e6307877a80af)) (q (w 0x105a69dc0fb0569 0x34f6119822f00a2 0x303269fc8f10b0d 0x8ba367c2430d9e) (w 0x90c1b64d4183ce 0x3516168836a9a87 0x14bc0e182950321 0x3526043862c9a8f)))) (q (q (q (w 0x243a6a5c6f91971 0x18026a6c241010a 0x229444a87d709fa 0x14dc29985e09a9f) (w 0x9560ed82548bc3 0x2dba6a8c56918d1 0x7ec4a94b6f85a6 0x9f42cf4d538686)) (q (w 0x355e128837e9aab 0x1c3254bc19d152d 0x2140b9470d8cbe 0x24f42eb4d598252) (w 0x356e27386da927b 0x2daa626c2e31899 0x107c3704335866a 0x15c620f857096d7))) (q (q (w 0x1d626aecc830bb5 0x1440fc4d5f9852 0x13ac27386e09ac3 0xa546af85b29ac7) (w 0x8bc6b082329abf 0x356e2758d5a9ac3 0x2b726b2c58d1919 0x6da6b3c5a50b62)) (q (w 0x35a611782310036 0x23c20dac01f0369 0x162c2c3841f040e 0xc9c1928b9c9ad7) (w 0x2e76121836d12aa 0x35a26b6cc83125d 0x24926b7c6290d0a 0x1a145698d6908ba)))))))) (q (q (q (q (q (q (q (w 0x1b84314869d093a 0x7c45ce83270c16 0x255417082dd06da 0x35c65328560973b) (w 0x358a6b9c4e10a2d 0xa40534d758c5e 0x12742518b9e8053 0x35e609286209aef)) (q (w 0x34e26bdc1190fad 0x2e3a6bec5691ae2 0x2d8c2264b8f8a16 0x2f7415a4d7f8b42) (w 0x26cc4ea8b029b03 0xd4c1ab86749607 0x183c2138d729b07 0x361607b86209ae7))) (q (q (w 0x2bc00c83b90dad 0x17d41fa804708c2 0x5cc0b885150a2e 0x260c3b4815502a6) (w 0x1af449a8669136a 0xccc08c84ef061a 0x1aa2023c6110a16 0x1844285812909c2)) (q (w 0x54e20f8cf6815f 0x16da1fac4e31349 0x1a14314445788ae 0x1a160268d6c8cd3) (w 0x180267bc4270b11 0x99c5a54d6d8b72 0x1af42718caa9b0f 0x362630a8ce09957)))) (q (q (q (w 0x2d7a6c5c3590ce9 0x7c444f4d8d8486 0x6bc44e4d8f845e 0x1b2448e8d8f1b23) (w 0x210442c82430be2 0x363e43788a5104e 0x364e4da89770f69 0x1e4c15a8177163d)) (q (w 0x8d411b808502d6 0x1f5c44e81af045e 0x227c0f8830f0232 0x18446c98956963f) (w 0x7c45d8822e9b27 0x99458a4bb18646 0x69c5d84d958242 0x18843c9862902ee))) (q (q (w 0x364c0438089010a 0xccc19887d71b2a 0x227c0f8832f163e 0x21043fd88991106) (w 0x1abc34e8d8f104e 0x225c308860b0c76 0x2c7e42c804d114a 0x2ec611a816b056d)) (q (w 0x161a6bcc1211af1 0x35e43144d8f8ad2 0x2ec419881ad034e 0x1a7458a830b065e) (w 0x364e305863b0d5e 0x36126cac4db14f5 0x69c50d4d8581e6 0x69e0f481ef035a))))) (q (q (q (q (w 0xdf2525ca4b0569 0x7c45184d9785ee 0x274444f825b1463 0x178c2a1853d0a36) (w 0x1de438f81af0b72 0x187c5c74d999082 0x21045168897171f 0x164c22b8596945b)) (q (w 0x28b6516886e88af 0x6411e80871435 0xad41818235045e 0x182c34e86af12da) (w 0x2274193861f035e 0x21bc51688a3135a 0x2104413804d112e 0x220c44c87fb10b2))) (q (q (w 0x366e6bc8b14935b 0x35b427f84fd1621 0x117437f44ff8b72 0x168c2db8d4f08b6) (w 0x6431680b90b2a 0x8cc3ac81ef060e 0xda40c88631045e 0x99c39682b7059e)) (q (w 0x1a7435784ff1142 0x6bc57f860b0e96 0x17ac3fd88991106 0xc8c44b861f009a) (w 0xca43eb8325064e 0x28b44d6889d0b9a 0x209c420885910de 0x5ac52544ff963e)))) (q (q (q (w 0x227c0f8830f046a 0x182c4c4869d0d5e 0x362a2dbc1af15fe 0x16dc44e49ad86aa) (w 0x16a42c945b78c2e 0x28b638b81910a3e 0x209c42085b710b1 0x16de44b88a3009a)) (q (w 0xac412d852513a1 0x1abc0d78d990592 0x227a525c8410c16 0x22841338b119462) (w 0x292e30d88411496 0xe4c1cb8ab9174d 0x2164525889c9a9f 0x2c7c2db8827009a))) (q (q (w 0x2246a445b7912e 0x8240f4822e9497 0x228c30b8d5c9a93 0x2e5c4518545112e) (w 0xc8c181822f046e 0x8d25cbc1af1226 0x7c46aecb1502d6 0x1abc5cb82b7113e)) (q (w 0x185c30587790d3a 0x6bc44b804d1146 0x362e0698282972f 0x15ec4e8859b033a) (w 0x2f3c6b684090a4a 0x2c7c42c8b970b72 0x21042db832309fe 0x1a746ae4b97904e)))))) (q (q (q (q (q (w 0x2d743964d5d8c16 0x228c30b860b0d5e 0x1cc434083a496bb 0x14fc2c58d6b0842) (w 0x39c17547318c36 0x152433d8d3d0d66 0x6bc11980190e62 0x35740f8882b0526)) (q (w 0x352439682b70592 0x1a74357871f0e76 0x186c30587791256 0x22841338b5d0b9a) (w 0x226444181af172e 0x209c42088590ff6 0x225c0268b1f0bd6 0x16dc19184ff06ce))) (q (q (w 0x68c525871685d7 0xbae175889c89ff 0x31b22dbc6af1b01 0x8c2359c63108b6) (w 0x1bf4255471792b6 0x1346c644ab8cfa 0x209c42c88a50dfb 0x20ae0f8830a8e63)) (q (w 0xc3c18580bb1859 0x2c7e28e8d7c8617 0x312a398c73110dd 0x17fa5aecc23053e) (w 0x165a5cbc2a30542 0xf445854c2d8a3a 0x31b64e08d151ada 0x17142ac83d10bc9)))) (q (q (q (w 0xa6c60d4bfd97fa 0x25526a4c19d0b8a 0x9d45e04aa39546 0x357626d86009783) (w 0x175c2ed845b0b69 0x107c2108b9c9ad7 0x90c4834b9d92ce 0x1b243ae8b9c9b03)) (q (w 0x2e76121861f1256 0x18c4135875908ad 0x8bc0e180530d1e 0x265c1b7856512ca) (w 0x1dec3648a6b0e96 0x228428e892b15fe 0x7c43fd88991106 0x35b427e87749b33))) (q (q (w 0x1f5c6cc85b91a9e 0x241c1938329064a 0x17ac44d889d0a4a 0x1dd644f82430b9a) (w 0x251a6a7c5c51835 0x29ac2b249478a8a 0x2e726ccc51d15fe 0xaac3fd88991106)) (q (w 0x209c42c88a305d6 0x2e760268897113e 0x225c413861f1b01 0x3676191886f009a) (w 0x209c6ce877510b1 0x225c30f804d173a 0xb02398c73110de 0x32323bac29b0542))))) (q (q (q (q (w 0x38c1624b9d8b8a 0x35626cec175034a 0x2b1630884e1158a 0xfe4025820f00dd) (w 0xc3c2fb80e501d2 0x18ec4d98ae902aa 0x1c4c38586770cd6 0x19d2025c1190666)) (q (w 0xbb41788d831aae 0x360a037c2eb0e62 0x1bc1be838104a6 0x16943f4406f8e62) (w 0x289c44041558fca 0x19ae594827087f3 0xc6c190821306c9 0x189c332812e944f))) (q (q (w 0x5d44ad8234825f 0xe0c1c3847c8ccb 0x60c05d866a92b7 0x2ca6125836e8cd7) (w 0x1b0c19e4d9f859e 0x1b0e1658628867b 0x2aba3f6c7ed0bc9 0x2b1a6d0cc190422)) (q (w 0x11bc67e4ac78236 0x368e24c87b088df 0x178c23483d10961 0x2b643d644698bca) (w 0x29f43d84ad9946a 0x740974a35946a 0x11e423d80bd009e 0x19dc37a8acb02ea)))) (q (q (q (w 0x1bd607687130e12 0x131253ec00d1a21 0x325a688c70308ea 0x10dc22983eb0112) (w 0x19dc26284c71892 0x182c56989d50772 0x46c2718aff0ee6 0x255c6888af6992f)) (q (w 0x138c5634d1195a6 0x1be425e8478958f 0x12f64ab8ad315ee 0x1b5a6d2c9f3119d) (w 0x202418c4da7883e 0x28e64678a389013 0x268a6d4c1870581 0x13843ca4dab8a0a))) (q (q (w 0x22a42794dad8f46 0x13b427486e09b5f 0x36ce0948d109b63 0x257612d895d15d1) (w 0x36d6297852b0ba9 0xb12321c6430c89 0x36de0d286458592 0xdba6dcc3070461)) (q (w 0xc3a6dbc2331b6e 0x1b4435e836d0452 0x36f628984c49b77 0x369a6dfc1230dad) (w 0x125468887730246 0xfac2634d118926 0x137c57f877313aa 0x369e6688b24898f))))))) (q (q (q (q (q (q (w 0x50203cc07902c9 0x34220a0c005000e 0x2e0a0b2c00d19a2 0xcd46b14b83869a) (w 0x1400381469a13 0x8961918224828f 0x1e26e0c1291075 0x90469a407986be)) (q (w 0x34d60c58da886bf 0x3f26d4ca3711c5 0xa3417446598cb2 0x18641218b6e85d3) (w 0x360630e8d809b87 0x278267eccfd0bc9 0x138446f49e18c3e 0x285639d8a149b8b))) (q (q (w 0x2da65b482d3196d 0x34004800f0dc5 0x372627e86029b8f 0x1b825d6c61f1759) (w 0x13844574dcb89ba 0x4b43164dcd91ca 0x26043e9412b8256 0x26066888ad2825b)) (q (w 0x2154593c1f1164d 0x2ce2688c25b04fa 0x138c3e94b3983e2 0x49c1ec84c89b9f) (w 0x374e1088a7c9ba3 0x14826eac1af194d 0x13042cb4dd7868e 0x21946ac879c9bb3)))) (q (q (q (w 0x218c67088689bb7 0xd641aa8cb69bbb 0x6741aa8c1a9bbf 0x1f9c08f88b29bc3) (w 0x47e43488e311d6 0x23ac3f381191401 0x1d1c5414de390d2 0x6640ce82569bcb)) (q (w 0x35ee6bd88589bcf 0x355a6edcddb115d 0x3b425e4de98686 0x2144fa44bd8932) (w 0x11546d74deb8f26 0x3400488009b5f 0x2b1c3f34ded801e 0x3b43e24def9166))) (q (q (w 0x15440bf86869be3 0x1a1e122858b0466 0x21a26f6c8ab1bd9 0x36741194df3894e) (w 0x19dc3288bf29b3b 0x37d653e8d1897e7 0x37de3e384a711d5 0x1eba6fcc9fd15a5)) (q (w 0x13bc3f34df39be6 0x37f61f38cfa9bf7 0x37fe3e384991149 0x29fa6fdcdfb11d5) (w 0xe02700c25302ee 0x2f8448f4e0382ee 0xbc40cc81d303be 0x381e5688a389c0b))))) (q (q (q (q (w 0x35d2704c7751919 0x108404380890242 0x2f1e1ab8bc69aeb 0xde2705c71b0ef9) (w 0x383e0bb8e0d84a2 0x1de457b86f71715 0x2e3626d8b8c9717 0x2f1e3f18bc71a1d)) (q (w 0x24ca5c6cb8d15a5 0x22a457b89f51aea 0x138442d87ff110a 0x26426bacb8d01da) (w 0x17ac6d68dcd048a 0x38461ad8c2e9323 0x1562709c77d13a1 0x385668a89c107a2))) (q (q (w 0x27045db85550961 0xbcc60f4e179a2a 0x2c0648a18983f 0x33cc1618e19820a) (w 0x35d445a4e1b84fa 0x12645c684bd15a6 0x2e3624c8b8c9aeb 0x108408c8daf08f1)) (q (w 0x216c44286f707e6 0x2bdc56987791266 0x37240bc4daf897a 0xdf41bd8251043a) (w 0x244c22e84b49c3b 0x151449f842107e6 0x387e6918ad30ef2 0x35d42f58b8d1b5d)))) (q (q (q (w 0x2ada6bac0ed0932 0x27dc6614daf8056 0x307e13e8c1f1c43 0x5dc4c84e239aea) (w 0x334445a89fd1562 0x2e3459284bd15a6 0x35d424c82f313f2 0x169449f88ac9c4b)) (q (w 0x12f445a88b11166 0x12647118e25171a 0xc6c08985109c47 0x369a712c34704fa) (w 0x369e1a389bf1c3a 0x2dfc66885771799 0x44c26d8bd10636 0xd1c4df8af715a6))) (q (q (w 0x3b424c8d751c46 0x6e422581049c47 0xbc459a82c30b42 0x13f454486029c4f) (w 0x306c1298c8102f2 0x2a260cb837d06f6 0x27f44c88345185d 0x2e3425e8ad3116a)) (q (w 0x35d471182f10932 0xc6c4f488209323 0x208609c84fd18ca 0x1ffc44286f512c1) (w 0x52425e88210f2a 0x313c1be825302f2 0xc044c883471c4a 0x126471182f11aea)))))) (q (q (q (q (q (w 0x2edc5a246f588e6 0x2b4c2f68a309323 0x228c641889f125e 0x35a5c6c8a510b2) (w 0x1e4c11b8085084e 0x1f5c6c1817706f6 0x9d43be80471562 0x220c3fd8b2504b6)) (q (w 0x2e32617c89b1132 0xb24179896f04b6 0x91406b4b8d8a4a 0x1ba06bc085084e) (w 0x35c3c9806f82ee 0x389c12d80470fae 0x227c2928b8d185e 0x1fec441889910b2))) (q (q (w 0x9440534b8d914a 0x23e402e80630086 0x56409f8c9d02f2 0x2a3c2228a8109a6) (w 0x323c61b855918f6 0x98c3be8ab104fe 0x30be1ae844513e6 0x2ae4476841509a5)) (q (w 0x30ba61bc445176e 0x149461b8b4505e6 0x94c0bc4c2f888a 0xd8c1be837b193b) (w 0x30c26bac1970332 0x2a04269815902ba 0x323c6ba8a8f088a 0x27cc2928c37168a)))) (q (q (q (w 0x5120aec2f1088a 0x57461741458d32 0x15620aec6f5171a 0xbcc5ab85e3095e) (w 0xdec10d8166951f 0x87c1bd4b8d86ae 0x5e2617c251014e 0x2ac46178503171a)) (q (w 0x246c1c883950efa 0xd4013848d096e 0x51c0808cb3058a 0x1c2457c811e828f) (w 0x27f4337866d1312 0x4a425386fe823f 0x207451f8cb709c2 0xd5c7074ab19bda))) (q (q (w 0x32045b88b56971b 0x94c7018d7496af 0x127c252843a985f 0x2ce42628515017e) (w 0xfac4c489d50e12 0x1ce4057866f0cda 0x2be09484e11212 0x2e344c18d730f25)) (q (w 0x11c59c87d70d7a 0xb0c12d82750efa 0x216444f80af01c6 0x1fec44188991136) (w 0x2fe2c68895114a 0x146428a84271b59 0x1e3459c879c8e73 0x18ec0ba80850f2a))))) (q (q (q (q (w 0x30de39c87130cee 0x360e43581291169 0x19dc4d981710bea 0xc8c28a87130e16) (w 0x9445c68be713fa 0x156463d8491186e 0x1df45ab85a3191e 0x2c94547825b04ea)) (q (w 0x1e82385c9f901c6 0x129c647c8e301ae 0x30dc6d6cdf31bee 0x28fc29380ae9c07) (w 0x1df46f68d0f103a 0x37cc5748a949c1f 0x47e4fe811f15a6 0x9d47018e0f171a))) (q (q (w 0x163437a8b2504b6 0xd4c6454e0382ba 0x383e5c6817706fa 0x57405f870b1c05) (w 0x1e82385c0e30dea 0x37dc2538aa91ae6 0x38454781469c07 0x6f454986331902)) (q (w 0xb0c13f8275058a 0x57437a80bf0e16 0x2164057889e817f 0x2be44a88a51132) (w 0x2db20a3c52512dd 0xaec0a3470b82ee 0x1f5a0a3c0bf05e6 0x14543c9804b0e16)))) (q (q (q (w 0x19d464184e1158a 0x22943fd888310b2 0x9143ca404b912a 0xc440b581290462) (w 0x1ce25b6c69d0c76 0x7c45b647399c06 0x574498873896db 0x31ae2928c6a9c07)) (q (w 0x27ca6fcc70b1bf1 0x2ac63be8ab1085a 0x10c57183d30919 0x10a45dc848c95c7) (w 0x29a209c4130856 0x26f4571808d00ea 0x282c1e984b695c7 0xeb4319808f091a))) (q (q (w 0x67c128841315c6 0x31ac13f82b91562 0x51c02585251c06 0xbcc176815d0dea) (w 0x12042d0404b817e 0x65c59a85bd0a4a 0x55c03640bf85e2 0x64c20a841902be)) (q (w 0x121c0ef8be714fe 0x2d5c61b849118f6 0x65c0fe80bf04b6 0x2fe07f810101c6) (w 0x2143ca81290f19 0x19dc0a3c17502e2 0x2bc05f87390e26 0x5742c686f501c6)))))))))) (q (q (q (q (w 0x12c1788c2f1aea 0x1e4c6488ac4815f 0x2fe44a88a510b2 0xf84247841900d9) (w 0x16f46118bed1902 0x2fc701819b032e 0xe041bd815f02ae 0x7640dc81d3137a)) (q (w 0x2bc16182c504fe 0x1bd46ba8c2f03fa 0x12c178819702ba 0x2be0cc8cc28097) (w 0x2dc205fc2ed1a25 0x31ec5668e1b088a 0x76466282c30a4a 0x27dc60f82f1166a))) (q (q (w 0x32ba025c04b04fa 0x2e8412b817906a6 0xbcc5924157833a 0x13bc08c8a3c82bb) (w 0x1fd44c686f30dc6 0x1f5c0bb8dea82bf 0x220c44c8859008e 0x30c454788a50ff6)) (q (w 0x32c144829b053e 0x12c37a815d04b6 0x381c65b415d81c6 0x25640a342b9903a) (w 0x10566fc82b886a7 0x2bda371cde311c5 0x1e8a39cc06f1af6 0x2143cf87a115a2)))) (q (q (q (w 0x38c6d6895902ea 0x1074014841a9417 0xf9404680751266 0x1054128870b02be) (w 0x28dc58f40298572 0x240c473807591c6 0x4040148df7094e 0xbb4505873901fe)) (q (w 0x12c37a8b250592 0x1b8a014c15d01c6 0x19b44c4870915f2 0x134c0b884db0cde) (w 0x106c03684850226 0x4040af811f07ca 0x27c050809d02ee 0xdf40fe81570e72))) (q (q (w 0xa243ba819d195e 0xa406582bb057e 0x12c37a80e302ba 0xb0c5ae82c48053) (w 0xae204ec2f313f2 0x1f9a04fccb7094e 0x205c46888eb008e 0x1f5a050c8691122)) (w 0x2b4c3c984ef00de 0x216444f8c8301ae 0x11f914a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(16,846849518089057878094811643976),(20,343036697254685605380560473710123987361817),(23,118211594018951),(31,62870636635062723996123271),(35,309515236545801054768156917789),(37,5111768917316736522899228599902233),(38,95),(43,8966144560948835467414),(45,38688024574646132289126426),(55,7896075760540889260118),(58,74960263567918360622325854),(60,76472675437228434505547921),(62,544755279439118145865691332752),(69,163421989087055435124835434502),(78,9298280542510689738902),(79,41875712504023942633178392107294326809),(80,76171477058537498595827762),(81,435806883542358030672054009992),(87,1135043461848121513),(95,76171292622637906039029932),(96,66196252698791761784455307),(107,4612167956917790302225),(108,38688024552122086167093270),(110,8117409665079062012051),(129,972895731106365586),(131,14362787991),(132,1657384043413250121),(139,15089733908563463725062),(143,41875712434703229958439534336534036527),(149,122407096840672632358789126),(150,7084400972808057208860),(151,1825580289944514897476308764278790),(152,4464575984982204809263),(160,119857237680263),(161,119859250954395),(162,8117553796211331489926),(163,86446239720610825192726550),(168,8412701700842472407194),(169,16617317549041412627748213487919570978),(170,9298248970029465772060),(171,7121271975400785117328),(178,626466575550026989830371754123),(182,8966135548799832473746),(190,80273610948643),(195,91819019944070),(196,94018043199622),(197,98416089710726),(198,124804368777350),(200,14905419600110310195234),(201,92918531571846),(202,95117554827398),(209,194621209362531),(211,2028404386284037923464322595741730),(217,770094),(218,10847144907794660253719),(219,10847144912192706764806),(221,12416630951),(222,11275657350),(224,12618090910408166268950),(226,1188999232510689289),(232,127243279689435022388150280),(241,136905573990569),(251,2028392006581302911773276692037642),(252,10994736881380184383498),(254,12483657899),(255,11544125578),(261,12618090910408166268998),(273,8744666513181148037259),(274,8707655931444491026493),(298,105565532856492),(300,114852675792886373519163437),(305,1094498968963571890),(310,14757656497436332810258),(311,11289920813158069854226),(312,11289920815357093109778),(321,837769598330101906),(322,1089973376620331187),(323,1089971177462849682),(324,1089973376486105234),(338,134706416558269),(371,2028399433919380983149711151349784),(372,614054529363309102048473317400),(373,117660227911766),(389,52174511276858908223245567086349860904),(395,6899906541816393212043),(407,11585118260682304167978),(410,123617277192009961460531234),(414,2515266397298923014271456770277404),(425,65893320006381431368835094),(430,1094498968963571893),(431,3948013095078022471697),(455,14794739153262386675778),(465,1089990971155439762),(466,1468220762355195910),(467,1089990971088363721),(482,118211527385238),(483,8412710711340798935190),(493,1486237360156401674),(494,32040223946946570214768650),(497,76473524235186243129000075),(502,1630361895557636173),(506,104575662488404121520398365),(508,9298140903428007329856),(513,9335115476167445512380),(521,73450656274818061231636625),(523,16616688737389691836617105506075492358),(530,2535571096775453897606653429432337),(536,921139219441970303187357958226),(540,916177787583101432530488442964),(541,282280555275775397087943393298),(542,1139531665762771132),(555,921139219441970303187357696050),(564,1121530462466654392),(567,9298262516566905512115),(581,972895731106103367),(597,2434136767347830231678982132613144),(601,16644776150),(602,4192714342501109059612010883309064809450373186),(606,4722803383716654276633),(607,38690090776634818109644856),(611,4722803383716654194714),(615,66800641758581733673107611),(633,2515266406971510306941989988876316),(639,282281160218219465731658104847),(646,1121529362753708233),(648,70374582861849),(655,194620672491619),(656,9335169527058145902764),(657,136355885244595),(658,227),(681,2434149150677748454006948261855266),(683,16644907176),(684,15638003880),(695,73450582456316567458594962),(696,13577380167728990265421),(698,36574286156395327020269648),(700,16913375436),(701,15906472108),(706,4237642504136466479389822913818292476390613026),(726,139104932790485),(729,13724918087124272185396),(730,13724936101522781667380),(731,15975844238212045660198),(734,9187573042176412975271),(739,1117027414004367540),(740,1135041812513849524),(741,1135043461982617780),(752,16711983320),(760,1441220604597854256),(764,102261024219179),(772,100062001111097),(773,28992077918),(784,14351864145614343323654),(785,75263602093181566812913712),(786,14499438098204019736582),(787,14647012050793696149510),(788,14315123789751604543522),(789,2312442300355490579888528234397714),(790,14942159955973048975366),(791,15089733908562725388294),(792,15089887040847405711394),(793,118211795402887),(794,3449143),(795,113643749955257344492765209),(796,3468204084480583057422),(797,3547451),(798,6288294749438710112992674367979542),(801,2203913),(802,100616455241785),(803,3350797),(804,9150454358104572559533),(805,4243161012903637884942),(806,3481873),(807,3514641),(808,3547409),(809,138555109113961),(812,118477903405421912725274630),(815,3449113),(816,3514649),(817,3547417),(818,3468199578132176617486),(819,8929061901821495361670),(820,10884029392041627942946),(821,282270278373146871828672757766),(822,3383583),(826,963869287847886934),(827,3547423),(828,13873068499915758108760),(829,14794739135668052885538),(830,14499591248083033849922),(831,3187043),(832,3187015),(833,120960977158283),(834,9150548901257060188216),(835,275397879770156431349675893717267875500446951940374534),(837,10884029409635961733186),(838,3186987),(839,2089335797133173826439968242941962),(841,1445681871819456550),(842,9335151499467107565724),(843,837748699420827695),(844,120960977617035),(846,3547439),(847,3186995),(848,4722911475055714828344),(850,16309174450),(852,38689205319407381120237590),(855,3547447),(856,1661894789866209350),(857,2515308503280075520234416035397666),(858,105560834596928),(859,21140340830),(863,4612231017210527318076),(865,960671696029278924051612762146),(867,80273610948709),(870,8117414157133615882380),(871,38690090826179360269467695),(873,3547457),(874,14647165200672710262850),(875,2028448957264014187361744988487686),(876,3318099),(877,14942313105852063088706),(878,80273610948710),(879,1089951383434608754),(880,15052993570294320398402),(881,94909975115756512467681327),(884,3187019),(885,1116972981198831736),(888,503638508511097500995821946896978467684418),(889,80273610948714),(890,477900168243207539112190271513),(891,3449175),(892,3514711),(894,68723839295535),(895,38689205310399632647012378),(896,2842911),(897,3514715),(898,1666430276136091730),(899,136355885326525),(901,106114483200145),(902,2892057),(903,38689463587336311984750609),(904,15906513073),(906,157236001693722),(907,1292559484488859662),(909,15369437304),(910,11031603344631304355874),(911,3449191),(912,1094495120471548105),(913,30226318708690562383929350),(914,136355683123305),(915,3383659),(916,1878064824006098994),(917,4722789847626051567654),(918,11437499272096421175334),(920,117660630597718),(921,13614057440757258764296),(928,24764219486),(929,68725987041368),(930,1099011914909311159),(932,1441187618577834009),(933,3416435),(934,3449203),(935,29922832695026112912244742),(936,128107534688406),(937,113643749973274493660758072),(941,576509136654090295),(943,316949224343182218854402818104),(944,68725987041360),(946,116560246251666),(947,837771247530205330),(949,114362766901263),(950,16376553682),(952,7453178238195995861035),(953,576514084926357584),(954,103916131229862),(955,4722929496601989464156),(956,28186771550),(957,28455207006),(958,1026919683100868776),(959,114362498007115),(963,13577380165530235494448),(964,1072111691360620170398830813226),(980,80273610948632),(981,1139547609419415733),(997,14020102025498824892508),(998,1121523865128444088),(1013,3468240117676453863438),(1014,111834825765780588316999730),(1016,819735405792378934),(1018,837749804301860922),(1020,864771402066083904),(1022,14315123807345938333762),(1024,981864992377716826),(1026,1139513522008572042),(1028,103366643826860),(1030,103366643851442),(1032,14161469587),(1034,65893393987040003142942866),(1036,14161502355),(1038,1135006073687965820),(1040,76473487301162949479456925),(1044,1139544858761240749),(1045,11585037196439035723823),(1047,9298280542513306992820),(1142,1094495120471548102),(1143,9664462897),(1144,13429788191944845393964),(1145,12886081585),(1146,196819561537603),(1147,196819561537571),(1148,125359158403281),(1149,1360113478899417105),(1150,3383655),(1151,2629919),(1152,16643858528),(1153,16643833945),(1154,66527500705881),(1155,576512433712496688),(1156,157236270161942),(1157,86447346669393527331102742),(1158,94017909022854),(1159,38689094508318756312367118),(1160,103366643826715),(1161,3449209),(1162,37783396456964790304571440),(1163,599229175598864247485581377675),(1164,102261024579611),(1165,136354006204625),(1166,3383599),(1167,623997044361371742119478616244),(1168,36573806509522561362239505),(1169,1585337444088873040),(1170,1693419988130259032),(1171,119859250511899),(1172,2892063),(1173,27717009502),(1174,38690090808156164995727385),(1175,4722911482202540408888),(1176,23690477662),(1177,576514084926324816),(1178,3383611),(1179,79171683098705),(1180,3481959),(1181,38689869460746878073749542),(1182,4722911482203211546680),(1183,544999333499224152),(1184,14362288217),(1185,100615380738099),(1186,166582320054286),(1187,4722911475055714762800),(1188,125358554357905),(1189,238050575859726),(1190,11142297321521979711530),(1191,120410080493661),(1192,1558296054712582203),(1193,1094478076094898346),(1194,1441222253865271343),(1195,28723642462),(1196,19261292638),(1197,1540282755446235158),(1198,86444985328475523921633309),(1199,108205613165563492789141574),(1200,1585320401457315857),(1201,157236270161934),(1202,11142315338119512449038),(1203,124523823969273488976912432),(1204,1094477525801844870),(1205,282280554095039643588122443794),(1206,11437526296992653131814),(1207,9298276039463032791218),(1208,14020088512500382261301),(1209,1657391190573965353),(1210,13423141001),(1211,1288082823433101326),(1212,837771247731761298),(1213,139104596893867),(1214,1089992620221554834),(1215,38689094508320955335622670),(1216,174241189181094296831908329615223142039558),(1217,3514721),(1218,29319919527920163474604080),(1219,3121473),(1220,3416379),(1221,3210003717241516040217),(1222,1134987379708313724),(1223,98967590600800),(1224,9298276039463033053394),(1225,2028448957264014187371642338213922),(1226,139102919434394),(1227,3481903),(1228,100062000963623),(1229,1396217593001721878),(1230,4464634531777360658488),(1231,199018786103370),(1232,1292563883072208918),(1233,16980418780),(1234,104575551798932480008347677),(1235,2547999),(1236,4722789847075960176654),(1237,38689426680315922522431502),(1238,9335016377732847435862),(1239,1139536064883155144),(1240,2892119),(1241,3416445),(1242,3514655),(1243,133606032556210),(1244,1121530459983323305),(1245,1116998272918749241),(1246,824241204979908742),(1247,16980418748),(1248,1139547611231617208),(1249,869297544769192109),(1250,16309330098),(1251,1139516821147631770),(1252,1589797059895279630),(1253,986407080079573139),(1254,16643866729),(1255,18136064257745605194104854),(1256,1139547611231699122),(1257,38688024574640084908032014),(1258,3416411),(1259,1139547611231748312),(1260,16913465473),(1261,2031745),(1262,981847947531182163),(1263,1134992872366907451),(1264,4612122919272651816989),(1265,837755299443515453),(1266,1134992875118403645),(1267,1612355193964904486),(1268,1139531116543705242),(1269,63228831621216),(1270,109412029912708484048576559),(1271,128107467563142),(1272,119857237196827),(1273,16309330130),(1274,70375052591118),(1275,869297544702107826),(1276,16711983288),(1277,3481969),(1278,138553096110173),(1279,14020102025498824892476),(1280,94905289007684416478355482),(1281,136351858475181),(1282,846774596816076858),(1283,119311374540934),(1284,986391133537132688),(1286,4612208486566060326968),(1287,981884780365078567),(1288,38552236809435220029373140682057236616),(1289,13651113095330943262770),(1290,1855611148171870256),(1291,102816753819802),(1292,1094477526070411402),(1293,16616688732438838669006218255830958086),(1294,2028404384168011861222355525255174),(1295,2170465435547780508135207559380998),(1296,113643749955256794804297784),(1297,9335174031210079281335),(1298,13872496542762679066649),(1299,76169411027718040785748122),(1300,1855553419583389744),(1301,1116998267818156087),(1302,549957784193497929607120731413282958934050),(1303,38688024574640084908064782),(1304,38689574254271261716135983),(1305,1135028616293875868),(1306,136352327213111),(1307,1116994970223206443),(1308,1089970077414260850),(1309,13208332681418425950255),(1310,37782879880552540019073050),(1311,837768498281513018),(1312,11806492734451232464944),(1313,13577380156183648002065),(1314,133055739748507),(1315,1121530462936432840),(1316,6490997537324055928356931486883896),(1317,14942159963120948363279),(1318,9335169527061367193780),(1319,864790096045736000),(1320,102816753819818),(1321,9335079442422691348680),(1322,1117027414004408500),(1323,1139531664621740211),(1324,76473487157030168680571050),(1325,79171280035855),(1326,139102986403957),(1327,139100838338653),(1328,990912328639144083),(1329,972895730300936330),(1330,3481963),(1331,995415378779332754),(1332,11585073225236054728730),(1333,3416427),(1334,13355960682153647882282),(1335,139104596877450),(1336,139104597278893),(1337,986403780672577675),(1338,118761685434503),(1339,102816283836554),(1340,1139544860908855483),(1341,1711436585058926652),(1342,1026919682631098536),(1343,1121502421899878560),(1344,1094495120404332698),(1345,1657393389530382384),(1346,68916704772863041969143950),(1347,7084252354570109820987),(1348,626463855688316311495035478185),(1349,114362766647431),(1350,120410617782426),(1351,9187577545226888601768),(1352,7084297404314104045593),(1353,118211594076295),(1354,1116978476005138460),(1355,136352328261805),(1356,7084387452663326171179),(1357,76171514204266814009671880),(1358,824256599552082054),(1359,100617260548230),(1360,106115020226720),(1361,576512433712463919),(1362,9150454358654328406176),(1363,9298280542513307254996),(1364,1117012560865607769),(1365,76472970796834135580672172),(1366,1094477526070542490),(1367,869297544030929050),(1369,9335169527061367455961),(1370,1139547611231781084),(1371,1094477526070509718),(1372,133605831188693),(1373,1094498968963555482),(1374,118211594494102),(1375,100065222246415),(1376,57128644878783260614418486),(1377,8154384215269987958920),(1379,38689205319406831901319190),(1380,37782510954694209209499677),(1381,157236001456153),(1382,1094498968359362743),(1383,114362766442567),(1384,4612231017210527285304),(1385,576514084926357592),(1386,4722789871818260496410),(1387,563003285842837578),(1388,136351656190009),(1389,1139544859902181549),(1390,282281160255261575416230772770),(1391,7505387856700126030729720984199195),(1392,1630371791766306890),(1394,563008784273490000),(1395,4722803380417380696086),(1396,1288081174434127894),(1397,6443163671),(1398,32039338462675541940101126),(1399,14020088512500852416604),(1400,102815746965565),(1401,1292563883072307222),(1402,977351494393905232),(1403,70375052623894),(1405,995365892903387224),(1406,11879637126),(1407,27918336094),(1408,4722789854223926640666),(1409,69290938346567771454956415572857290778),(1410,576512435457318934),(1411,78623672090646),(1412,4722929486155689426973),(1413,1139536064882999453),(1414,576520132240212016),(1415,62871706699349633019265160),(1416,529877025908745654205073997871),(1417,1000292125770471208420668547106),(1418,4722789853673566847002),(1419,4722789852024635015190),(1420,38690090763120168722120729),(1421,118761685926023),(1422,114852675792881974466011165),(1424,109413756493959),(1425,1121523865061089449),(1426,101167352135848),(1427,38689574254288304146366511),(1428,11806492703664302792721),(1429,4722911475605470642232),(1430,2515308503280075497729613917339700),(1431,1612355193965133894),(1432,309521583849251543470790049826),(1433,316941969976585270539126980630),(1434,869295345343209638),(1435,73450582312183786861117594),(1436,11585037213481465954351),(1437,851282596369686674),(1438,15638003879),(1439,282280554095039643588122443803),(1440,46),(1441,74962330022141614280065170),(1442,9298276039463033012434),(1443,1396163716999209010),(1444,15089733922307694616582),(1445,4722789854223926706202),(1446,995365892903387216),(1447,869297544366366874),(1448,1121502422503882858),(1449,1441220608355999797),(1450,101167352135815),(1452,9664208945),(1453,1585320401054597185),(1454,76171514204266811861917863),(1455,563001634830377008),(1456,1288079527045947421),(1457,133605831123122),(1458,1094495670428213395),(1459,117269494144196338226946082),(1460,74960116241692341310070841),(1461,123314123386402266510065730),(1462,1072121965791452526180091420695),(1463,4722911470105966075952),(1464,119861331779735),(1465,123616539322239865447612450),(1466,122105197422654854925770786),(1467,968375087236694151),(1468,9335119967121279770802),(1469,9335043405927614472370),(1470,8412701696994047139994),(1471,1139540462862344379),(1472,4722929491653247500336),(1473,842268248611438731),(1474,990912328639078547),(1475,1486237360156401707),(1476,828762948696940713),(1477,66499000329221324648669206),(1478,869295894763380881),(1479,53330676514872),(1480,9298248963432396005392),(1481,102816485294234),(1482,1139544860908806301),(1483,139104060121269),(1484,73146911988722732079726738),(1485,869295895300276381),(1486,626472924550667999259517182118),(1487,309517956149306867213540851746),(1488,869295894427861136),(1489,252561531298705554139634548742),(1490,139104597278924),(1491,9335174022963339559112),(1492,120960977551387),(1493,118761685434451),(1494,3579091724402713559069),(1495,9335174031207529062573),(1496,767614100285683728870908674075),(1497,66498742345067554189582476),(1498,16644776141),(1499,133605831155925),(1501,8929206035155875692742),(1502,28723388481),(1503,1139544311555875029),(1504,1139544311555612853),(1505,1000292125438272184708288053282),(1506,1378133375638200343),(1507,58337312416998296243748892),(1508,136354006204615),(1509,614091709735945522443162370195),(1510,15906472107),(1511,1139547611231781052),(1512,1139516821147566234),(1513,106390195055573523063570461),(1514,1089975025887764626),(1515,8929066404872709161106),(1516,1855553419583356976),(1517,8929215044004330766538),(1518,14362787863),(1519,118761684885527),(1520,1094477526137757862),(1521,13761721467540317995042),(1522,1026942225773822109),(1523,1121502422705299632),(1524,8929061901822569136274),(1525,136905573728345),(1526,1121521666105204940),(1527,819718361281486902),(1528,76171514204260216671240372),(1529,1072084487061781021328693927950),(1530,11806492736650255753272),(1531,981904030141407378),(1532,157236001693710),(1533,1139540462862344349),(1534,9335173998771600531624),(1535,1139547609687875765),(1536,8929070911221921120426),(1537,4722888963654916227154),(1538,842273746773524627),(1539,1612416766616059942),(1540,85220741857302),(1541,1121523865061097589),(1542,13577348633185682464815),(1543,1094498968963268755),(1544,869297544769216672),(1545,1288081174165667865),(1546,130306826453197),(1547,76473745663674071132086487),(1548,869297544769175725),(1549,139104597016748),(1550,1094478076094898330),(1552,100065692762251),(1553,136905573728423),(1554,1089992070801309901),(1555,13208765036330985783399),(1556,15089887047994768236578),(1557,13208413748962376736809),(1558,13651108587333000773682),(1559,9298028310144627318929),(1560,1121502422705299616),(1561,4237315833064303522959802078134545244209348674),(1562,1094493471136735379),(1564,1139544860908757171),(1565,120960977551507),(1566,7674741838959682371724),(1567,1896081971361931352),(1568,819735406262214710),(1569,601707171482019217629267410998),(1570,103366643761299),(1571,9297978721614217019446),(1572,157236269916174),(1573,76171514204266811861926055),(1574,11806461196059701379097),(1575,1139516821147680944),(1576,968388282651123847),(1577,9335079442422691332250),(1578,12064621012759039246370),(1579,1103514961828012178),(1580,12212194965348715659298),(1581,914332989407846546),(1582,1896078671618916402),(1583,53332488683585),(1584,436899747228819481),(1585,9335174003719671251113),(1586,990912328639144093),(1587,75264044968212307621019794),(1588,13355929156955920621615),(1590,76473745663674069051441309),(1591,9187347846252058771629),(1592,9335151509361906786461),(1593,1121502422369714342),(1594,3579091724402445123609),(1595,837736057117794362),(1596,1116994968142667834),(1597,1121523865061171383),(1598,16643727447),(1599,869295345208991904),(1600,134704335896755),(1601,16644751449),(1602,1103483076057931942),(1603,7114268759),(1604,133048558100567),(1605,68915413320611904489668742),(1606,8929061902373466046630),(1607,74958714041416167811670063),(1608,127557711626329),(1609,1135022565288525917),(1610,819740898048262171),(1611,21269980657280401685159126346219405341),(1612,121509726740635),(1613,9298276039463032750258),(1614,869292046204280988),(1615,102258474147863),(1616,102266795671575),(1617,120406858768467),(1618,18112759891526742782501747786997104674),(1619,13208386729564038815782),(1620,9150454358654328373421),(1621,95207631098035764162396189),(1622,113945981428164955405484061),(1623,869298094457921712),(1624,8929061900174174257319),(1625,101167351849095),(1626,626471412470831097305934168220),(1627,1116991675178483832),(1628,103372086783084842814472214),(1629,1103500670391722134),(1630,121506840666256),(1631,846779546229465235),(1632,76171477315281164759933111),(1635,13651113095330339184727),(1636,117661100073106),(1637,1094477526137757873),(1638,76171477310752275358351477),(1639,124806650757288),(1640,8412557571359201657000),(1641,68915413320611904489603206),(1642,8412526040113757872262),(1643,1135041812513841332),(1644,9150404784419448447030),(1645,136903225057464),(1646,12618090910408166268953),(1647,623997044472097261801946415304),(1648,13872528070710125191224),(1649,1099011914909573335),(1650,1094495120471548039),(1651,990912328102273181),(1652,1094498968963571829),(1653,1914098568290500656),(1654,68915671624569631903293594),(1655,68915893003520062491336849),(1656,842270998262898835),(1657,1094477526137757831),(1658,68915671629080378624761991),(1659,13577380158382671265809),(1660,76473708765672976156090523),(1661,936859786657513607),(1662,623997043402050974995499638963),(1663,846779546565165203),(1664,9335169527058145902769),(1665,120410617364555),(1666,73450582447309368270971031),(1667,11437499272096421175318),(1668,20771215915288153484462613428554760226),(1669,1094495120404078731),(1670,98967590600728),(1671,98967590600810),(1672,40379195047750879291899892309837742127),(1674,1139547611231748280),(1675,1139516821281710224),(1676,1139516821147631786),(1677,837732759723499571),(1678,6845554711),(1679,837769589873303595),(1680,8043483057952845250653),(1681,544988887534731344),(1682,837755298705260571),(1683,117660226895895),(1684,30239724199959),(1685,3357573160184586780686),(1686,1026919682631073894),(1687,98967590600806),(1688,1139516820946329760),(1689,1630433370859986986),(1690,828762946549137542),(1691,1116992771199459367),(1692,28455182430),(1693,1396163716999208998),(1694,3367548648892260790728930442054176270729756678),(1695,7464827993182615970489868801671212),(1696,1360181098931675174),(1697,1441222253865304111),(1698,11806492703664571342873),(1699,14905496164052754554914),(1700,139104932503731),(1701,129666223359703027364331542),(1702,38689094508318756245258257),(1703,1139547607540342956),(1704,13356005718149585920047),(1705,8965986917367544127627),(1706,1099011913835569335),(1707,869298093786661009),(1708,10551960998558575222801),(1709,122408351372412926619615298),(1710,139104597016669),(1711,2434178864865468816027776591470626),(1712,747805852612901954708832616486),(1713,123315045737123898500644930),(1714,6863017558368784269427),(1715,2535600817310809674953263623241762),(1716,747804643539490373091471999016),(1717,7627107077052457967525339045756980),(1718,1139547611231649980),(1719,411078048925814595148352666896638757109794),(1720,1914089222441812010),(1721,12987070831177568575505),(1723,2535600814892773518725530872250402),(1724,14351864159359312551942),(1726,563008783870836778),(1727,8966135553199758000274),(1728,51681409073199),(1729,1135026965348057115),(1730,14351864157160289263626),(1731,38689869402176441069002778),(1732,1693419988130259000),(1733,950361788171845811),(1734,563001634830377007),(1735,13577380167729191649328),(1736,963817602948653095),(1737,174245343079428345645767602044337928880162),(1738,1711489362825142332),(1739,1121502422705283232),(1740,38689869460746878073782314),(1741,7890174276882748849167238816874502),(1742,747802228713698161562254434318),(1743,11806492703664235683857),(1744,869297544769151130),(1745,864744460742484032),(1746,15369650290),(1747,76472638633827124853006504),(1748,136351925076011),(1749,9335083945472697139356),(1750,623996740063485132656571965465),(1751,8965959893569615552647),(1752,123314123386407213708361757),(1753,38689205319407381858934843),(1754,1693423836756484184),(1755,6491118844266153752437046743785486),(1756,91276150149420264703877134),(1757,1059715361652860161445872222223),(1758,856683827105006567344938033178),(1759,16617195854582279560451134473835200518),(1760,837769592356388891),(1761,544987236320862255),(1762,1134963187700703323),(1763,8412526040113757782044),(1764,1139540462795194525),(1765,1010189298781447905144931418178),(1766,1135026959979126877),(1767,7084252339178893434944),(1768,12765628835850292445195),(1769,1026919682966642856),(1770,108203104088588605979025455),(1771,76473708765663080484339884),(1772,111829881506892948152139803),(1773,86446239720610825998417967),(1774,113648177466575609580175416),(1775,9335169500120178032760),(1776,139104597057717),(1778,1945623765682094128),(1779,12148154512),(1780,869297544030847121),(1782,981883686357368922),(1783,5030577370715572562877469703208982),(1784,136347495620631),(1785,1116994968679555130),(1786,626466575771405937512113602728),(1787,1135043453861503065),(1789,9298275991627162722397),(1790,65894131933376787627720839),(1791,1135024762163830873),(1792,1121502421430018193),(1794,76171513983567890065268905),(1796,8929075414271926919334),(1797,6789212565475876470904),(1798,7121289990348513476753),(1799,4624867290104531573915252033724550),(1800,1139516820946133137),(1801,626472924476817994559859818664),(1802,1139547611231355048),(1803,76473745663672971284644009),(1804,8966081492959718727814),(1805,1094492369746067639),(1806,9335038895730917310637),(1807,21270163250965454466994218360239751234),(1808,76171477315263022818058418),(1811,601707171482140820869540626601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2542921,get4 s2542921 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2542921 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb0c16281571961 0x21a464788ea82af 0x24bc2138b9082bb 0x55c164815d1266) (w 0x12c014809d1b5a 0x554277865282af 0x1de4489892f0bb6 0x55449287e082bb)) (q (w 0x21ac0f888e482ab 0x244c0aa84ef02bf 0x28428a87790e56 0xdec0bb82371262) (w 0x123414d849106fa 0x6f400380350512 0xb0c162825b034a 0x14540ae8dfa8143))) (q (q (w 0x37ec51e88e282ab 0x37dc2538a950232 0x1c2c49881551be6 0x28416482ed013e) (w 0xa404e811f02ae 0x1b82014c04b0dea 0x27620f8421093e 0x23ac473807511b9)) (q (w 0x8d402a817280eb 0x255c30589b50d3a 0xd433340a1810e 0x27b208fc81117d2) (w 0x1e7c3d1878d0ad2 0x260c53589610f3a 0x348c4ab8aff126e 0x66c6178c4b00ea)))) (q (q (q (w 0xbc40258199191a 0x204424441578052 0x2144fa80e30cce 0x7646488c7b0f42) (w 0xbc40cc8c8d0372 0x129c1788c2f0922 0xa6025802902ae 0x30620abc27313ed)) (q (w 0x322a0aeccd119de 0xae60ae82c11386 0x15641c983d117e1 0xbcc5928273123e) (w 0x333449288c6882b 0x1ce61398cb719a2 0x1e8449b8b911249 0x1ce40cf815c9263))) (q (q (w 0x5520aec415164a 0xb24176809f0e16 0x1d744ab898302ba 0x24c204fc4151256) (w 0x260c3ae809f12c2 0x105449989571256 0x1fa04fc0290096 0x29c26b840107ca)) (q (w 0x20420e84db13fa 0x5e44fa893315a6 0x31cc1a2831501c6 0x2f9c53f81e5058a) (w 0x664702891f1896 0x556178819b032e 0x64c03f8025014d 0x135c40883e507be))))) (q (q (q (q (w 0xdec1a289fd09aa 0x204042893104a6 0x38c57b89f50226 0x24cc20e82f1032e) (w 0x24ac3ae8ad309b6 0xc5434189fc82bb 0x9ec4de837b068a 0xb1416181b903a6)) (q (w 0x55456984db02ba 0x12c014809f05e2 0x162420f8722813f 0x158411682290a82) (w 0x224471851d0ad2 0x1cec46880e313ea 0x1c7c57f8a6b1256 0x147447141558ef2))) (q (q (w 0x2a7c12d859702bb 0x1224246842d075a 0x239c57f874b02aa 0x10546fb8c831206) (w 0x127c24880290096 0x1bd404f84a7094a 0x237c50988e48327 0x1da43a585f511d2)) (q (w 0x96c649892b15fe 0xc8c1a2831508ce 0xdec2d185c918e6 0x124470285e51896) (w 0x1726178819b0332 0xe7c0d2893b11c5 0x239c0aa848d058a 0x17246fb8c831206)))) (q (q (q (w 0x1294253819305e2 0xa404f8491093e 0x2a7a014c6f50096 0x2162025c77d0012) (w 0x13340a0409f9622 0x24669415582b2 0xd5452b4193801a 0x387433a45c98512)) (q (w 0xc8c04f4739935a 0x1ce4713825b1512 0x225239cc5251782 0x24c642c8739160a) (w 0x5124d6c3591c39 0x26b43be8a890e0e 0x98c67189f30b72 0x20a460d4145888a))) (q (q (w 0x27045b8859a9053 0x2b1c45649ad8b72 0x23d425a49ed8fc2 0x24fc2a28db508ba) (w 0x1d7438f841f0842 0x2b4c49587791266 0xd4c7088def13da 0x24c40808145135a)) (q (w 0x16342f585251782 0x1a1445144b581c6 0x32dc49f86dc8d0b 0x24bc6f74931801a) (w 0x98c1a989310e16 0x168c29b86850202 0x14942d0859d1022 0xbb417982f10576)))))) (q (q (q (q (q (w 0x1bd407184b50592 0x2f2424744b58052 0x2efc2dc86858912 0x149439c8ce3088a) (w 0x227c59388948e73 0x16e4611493190b2 0xe441f38a8a93e7 0xeb453184b71236)) (q (w 0x18454244b7800a 0x104c04680a700ee 0x246e68b837a8827 0x75c0e983810826) (w 0x12dc4de81bd0336 0x1ce44988bbf13e6 0xb1412d827f0a4a 0x12d401486f50586))) (q (q (w 0x227435088a29263 0xb1c25b8a9e937b 0x218c490878c896f 0x1c4c5b6892190d2) (w 0x25641a985151bb6 0x306c300870b09b6 0xe646d5495986b6 0x256434a83590efa)) (q (w 0x111425b825b1902 0x14944de8bbf0d0a 0xb2417682f305e2 0xa437a84b51262) (w 0x2c940e9837a8733 0x96c19184b58582 0x19bc4c48b39061e 0x51455481291212)))) (q (q (q (w 0x37cc6d488e30202 0x38c24889c11906 0x1b020a2c5251782 0xa3c19f84df0daa) (w 0x2ce418783f5098a 0x2424337898913aa 0x804554842d0252 0x238c65b82630b42)) (q (w 0x37cc44888d11b52 0xbcc17882bb1906 0x38c2928bc1028a 0x1e820a2c5eb06ce) (w 0x26d40e98d590826 0x1af44ba86eb037a 0x2efc59c83a9075a 0x96c13f8aa9091a))) (q (q (w 0x1ce46418df311c6 0x270438d82c3058a 0x2b6a209c5250922 0x111425b839d1902) (w 0x12342448bbf0752 0x320c4698ddf196e 0x2f0420982f305e2 0x129425381450a4a)) (q (w 0x1bd41cc8491093e 0x119430341458052 0x11440ce83550af6 0x34c64082891686) (w 0x2c9400382888733 0x171464681d9037a 0x1c8a209cc7b0bca 0x14ec3eb81b109d2))))) (q (q (q (q (w 0x1e4c2be806f0a7a 0x1c7c213841f18d2 0x2b4c28e842114d6 0x227c57f87791266) (w 0x2264450889d10b2 0x2a3c2e2828880df 0x1a640c344b7964a 0x106c1f08bec8afb)) (q (w 0x27d420e8d210102 0xa942be893315a6 0x308c0e98be706b6 0x120425b8199191a) (w 0x38c08080ff0906 0x20aa25bc41313f2 0x219c45887e51956 0x2244fa457d91c2))) (q (q (w 0x1154370862f01d2 0x16540c283890a52 0x1d2c210857d0b26 0x2bfc4998ad30142) (w 0x74c5f3832306b6 0x2b406781bd132a 0x32041f482891526 0x308c5f685a30b8a)) (q (w 0xb0c162825b034a 0x27e4209806f096e 0x135c1f281868143 0x2bdc2e481130582) (w 0xa26071810101fe 0xb0c2e488111709 0x45c3e842898512 0x23d422e86e11692)))) (q (q (q (w 0x10842a2893f11ee 0x2246f789ed1b6a 0xd4c57b89f51c22 0x1de438f892b0eba) (w 0x12de4998ad307e6 0xe6c1cb81971555 0x123c34281bd0752 0xb141cc8a930912)) (q (w 0xa2425b80e30586 0x2840378ad309b6 0x27d40448b488143 0x10b424480e315ee) (w 0x1b6c37087570862 0x1d2c634856507de 0x238c57f851d14d6 0x224440b88d11b52))) (q (q (w 0x320c6f9890311ce 0x129425384130513 0x17ac0508491093e 0x12142408a108143) (w 0x44c01c899509aa 0x19840718af70222 0x32ec2e3403992ae 0xd64300839994aa)) (q (w 0xe64d180390096 0x27b2209c17702c5 0x104a25bcdef0d42 0x44c06a84b706b6) (w 0x198457b810f06a6 0x35656984db12ae 0x201c4448c970fbd 0x12c51c8ded1b6a))))))) (q (q (q (q (q (q (w 0x35741ad83591bbe 0xe406a80e30732 0x2b4c3ae841d09b6 0xb24037892b1266) (w 0xbcc178855705da 0x129c14440398142 0xe4248849f094a 0x1bd40a280a105e6)) (q (w 0x62201cc0290bd6 0x12e5bf837f02aa 0x2b3410b82111022 0xc6c033852503fe) (w 0xd1c037c27d12a6 0x1802050c0290072 0x2dfa06ac399078e 0x84410e8ced02b2))) (q (q (w 0x12220a2ccd102f2 0xc645e882bb19f2 0x29346418c4f042e 0x33420aacd010a42) (w 0x313c16182c503a6 0x2c92144c347137e 0x164c3c9825b04a6 0x24cc28e874b084e)) (q (w 0x228444e889f15fe 0x2c9415c814486a7 0x30c45f382f3137e 0x26fc5854145868e) (w 0x2c1c20d42b9868e 0x2dfc2bd871107fe 0x31ec25784830572 0x65c12981df02f2)))) (q (q (q (w 0x38c08080ff028a 0xd1c5f38c3102ae 0x14345858b7e828b 0x33bc70e821d02f2) (w 0xd4c0a282c30512 0x2f9c61888290b46 0x5161a389bf05e6 0xaec67c80d51379)) (q (w 0x85c164831917a2 0x14845268c4f0aee 0x26fc0ab81451a02 0x109c5f94145868e) (w 0x33bc3c9860b010a 0x15646d38b250a1a 0x2f9c63d823703be 0x12441a389bf05e6))) (q (q (w 0xe437a80a1028a 0x12440ab81550052 0xe41a380a1028a 0x12a014c6f50052) (w 0xc6c108821701a2 0x9f46a98953159a 0x9144e44039868e 0x95a025c08512c2)) (q (w 0x2e6c68640a1843a 0x55635b86e2828b 0xae633789891401 0x1e021a9c01f0d0d) (w 0x1ebc3e387c101ae 0xde611b837881af 0x290a1ccc29b1649 0xd40de44b78a8a))))) (q (q (q (q (w 0x1e944ae80468aaf 0x11e3d987a70f76 0x5dc5c68c2f0289 0x2c946588c8c828b) (w 0x51401480d68afb 0x46415c40d78052 0x1f0406b87a5008e 0x11e01487af0f8e)) (q (w 0x35e3c68a310f39 0x1cec19183790f0d 0x231c2b4892b1462 0x1df46878a3f103a) (w 0x2c9412d82751c16 0x218c51888d8828b 0x21a451888e28573 0x171e2d289fe86f3))) (q (q (w 0x74411980150075 0x19040c881a9047e 0x175c33e86db0b62 0x127425184b70ae2) (w 0x2cac39d875d0d3a 0x1514495860b0ef2 0x1e9c3dd82c90f7e 0x80417987c50f66)) (q (w 0x1f1c17882ed1a1a 0x11e01480470077 0x8cc092812106a5 0x91421389f502e6) (w 0x7464ab89b5010a 0x1efc1a9c73b096d 0x31b42e4c7c51256 0xd6c70887810f7a)))) (q (q (q (w 0x31ea33ec029008e 0x8cc248891d142a 0x21464681a50096 0x379c33e85c9084e) (w 0xdec70882370f02 0x11e014804706b6 0x1cec34e84b703a1 0x1c2c3c0892b0c16)) (q (w 0xbcc17887c51a1a 0x1ecc3d7804705da 0x1f02023c0290556 0xb0c12d831103e2) (w 0x2bdc30580e30c76 0x1ebc02387a50232 0x292c351404b8052 0x2dc196817304de))) (q (q (w 0x255c58a8b01136a 0x16343e081f115ee 0x4643d987a70556 0xa43d780470f4a) (w 0x1efc347872a83a3 0x21c5258191047e 0x2c540b980b704c2 0x2bdc4ab81f1136a)) (q (w 0x8040e887c30f82 0x12c17682f11a1a 0x1ecc3d787a50232 0x11c01487bb0f4e) (w 0x12e122870e808f 0x74657489090fb1 0x16f2196c1f114d9 0xb0c70d85251a0a)))))) (q (q (q (q (q (w 0xbcc13e8be11386 0x13bc53d87c0896f 0x1da419183450f4a 0x1054702892b17ce) (w 0xa43e387c5096e 0x15a43bb4415808e 0x270c0578d0c896f 0xd4a057c27d02ae)) (q (w 0x5dc3c083539256 0x1efc023834506fa 0x12dc3e045bd8052 0x13bc05787c30b4a) (w 0x173402385bd0f4a 0xec20a80290f8e 0x2514118403b8052 0x16f63ef8dc6815f))) (q (q (w 0x2f422e4c3431c19 0x2841088b7f02b2 0xdf40bc8c4f04ae 0x2bd463d4257868e) (w 0x19f41a987c48cfb 0x95c0ef84270f7e 0xec62780290f02 0x336c2014257808e)) (q (w 0x19f667b87a086a7 0x94412981571a19 0x11c0148c4f04ae 0x91405742578076) (w 0x254c18d81e70226 0x1a1e042834704fa 0x159c12284271619 0xbcc1a38687149a)))) (q (q (q (w 0x95c01d804705da 0xe629280388d0f 0x2a4c3df8c830d41 0xaec67c813d0f52) (w 0x1edc18c8bd1188a 0x1f0c5268c97042e 0x1e0438587a50072 0x1e9c3d987c50d0e)) (q (w 0xbcc1788d0d0f76 0xd1c12b82c905da 0xa602380290076 0x1e0a01cc3e51a69) (w 0x321c44f403b884e 0x1ebc24c8858808f 0x1e9424c87d684af 0x1ade02587a28d0f))) (q (q (w 0x1b063c084990f25 0x24fa35bc6530d6d 0x24843d746d58b4a 0x1c461fe8c988deb) (w 0x2e0a39cc17f1a8d 0x14241fa47d9826a 0x20462858ae887eb 0x32fa490c50f1ba1)) (q (w 0x9cc59b49318196 0x256630e8954928b 0x1e1a2b8c60f0ae1 0x14246b947878c2a) (w 0x154e295855292bb 0x359a0fbc18103ed 0x60c0d349bd830a 0x142e28586a8834f))))) (q (q (q (q (w 0x1c3a354c61d0d9d 0x60c50d46cf8c36 0x27262848ac68e1f 0x208248fc2f3123d) (w 0x133c18e482186a2 0x27564fc8c4a899f 0x325a4f6c9f916b9 0x14bc4de45098a12)) (q (w 0x27de30c8b6e937b 0x34424ffc60f1701 0x15a43ce450f8a1e 0x85c53e4a0b8b0e) (w 0x28563be8df49423 0x1e3412285450d9d 0x32ba367c86310d2 0x135a50dc3551bce))) (q (q (w 0x8440ff4a3d8072 0x295e1298c7e9487 0xf1a531c2ed1a61 0x15a445e4a6d948a) (w 0x16bc1728424950b 0x176c2c3858b0b62 0x2146ce42e58baa 0x2e8a212c79711de)) (q (w 0x11ec0448087086a 0x3b42a7817508f2 0x31f43dc893f0baa 0x1d7440188c1110e) (w 0x1bdc30586771256 0xa446085a50ef2 0x2a3e57589f49513 0x225c4618a89117d)))) (q (q (q (w 0x4e45a74a898052 0x3554383831a9557 0x2e2c42e842d04fa 0x44c4f8811908f2) (w 0x1f6c4ab8af70df2 0x2140bb87969563 0x1ee407689f51562 0x2a2444b8ab19906)) (q (w 0x2f345264ac58052 0x26541a3815717a2 0x46465c811310ba 0x1ee43ed80ed1596) (w 0x2143cb81771906 0x255c4da86f9151e 0x375a563c029112e 0xd1c5268bd1042e))) (q (q (w 0x2ac45638ac495b7 0x2a3a558c029112e 0xa4547c797010a 0x161c1148560958b) (w 0x247c2b4851d0a86 0x2ba442e81571176 0x1ee43ed80ed13ea 0x29944da8ac502ee)) (q (w 0x22f43bd895713f6 0x22fc46188971562 0x26d42124ac58052 0xbcc3bd8957132e) (w 0xc6a212c0291562 0x21741a38c4f19de 0xbcc4fc81130232 0x1ee40768af70fb6)))))))) (q (q (q (q (q (q (q (w 0x2ac4562842502ee 0x386a212c029112e 0x2a3c44b4ac585e6 0x3b45744a8f8052) (w 0x2a3c0bb87b90fb6 0x2b1442e8957136a 0xa45588425112e 0x7c4122879c884b)) (q (w 0x15a43a08786951f 0x216c27287d08e83 0x2cac56886529563 0x1fa40428c48958b) (w 0x3232563c7a3116a 0x61c6394ae383a6 0x382c004800d001e 0x27e42e683411c0a))) (q (q (w 0x247a0c3c21905e6 0x383a48fc19903be 0xd8c6468009001e 0x8644fc8ba10732) (w 0xe0448f8c31030e 0x3e544842505e6 0xe040148ae3131d 0x298c1be834706b2)) (q (w 0xdfa0c3c425001e 0x10940078a631a02 0xe661ac898e86c7 0xa40c382f106c6) (w 0x61e212800f14c6 0xd6464681d30325 0x27e46188381068e 0x3c531818705e6)))) (q (q (q (w 0x2404595400f884a 0x1a2a0c3c8c11906 0x158c6b483eb0712 0x15a40f88a831aa2) (w 0x153c2d78d0f0327 0x299429585510a8a 0x2cac49789fb132e 0x343451f849b1a72)) (q (w 0xaac40e8cb70cea 0x64a1b1c2ed0592 0x15442a2854f0b5e 0x2cac4978db50ca6) (w 0x29ac495875d0e76 0x15463bd899715fe 0x2b72345c49b0d41 0x35444b989710a52))) (q (q (w 0xb240c34a898ad2 0x61e014842506fa 0x2b7645e8a3110b9 0x2b8e435874110c9) (w 0x1cec3ae849b05c9 0x2394407888d0f82 0x15145718a311256 0xde411b809f0572)) (q (w 0x96c2128a5701ae 0xdc466581d3166a 0x27e0c38323001e 0x332c04f84250289) (w 0x3c0c3821906e2 0x35e4ad8882813f 0x2fe13e8343017d 0x21a4164891510c5))))) (q (q (q (q (w 0x216463c886510d6 0x109404f8381017e 0x2caa0a2c00f030e 0xfb436d42b98592) (w 0x16bc4de8a7b0322 0x24bc3b48a6b0b62 0x15142a7892b15fe 0x8040a2823f0572)) (q (w 0x1fcc51f886518f2 0x21a4435885f10ae 0xb24550832310b2 0x27c1c080bf05e2) (w 0x5160078187084a 0x230445e89411229 0x262c3f442b99176 0xb96452815f0f8e))) (q (q (w 0xb9416480290571 0x514178836306ae 0x27c1c0800f017e 0xae621281870646) (w 0x1e043ce868b1511 0x1da439d87930f0a 0xb9657f8a6b1256 0x25c405d852912d5)) (q (w 0x28c40f8830f1aa2 0x13c458e43638ad2 0x6442a78b310db6 0x126c2d885af1656) (w 0x23245e387c10c6e 0xd8c44f880f111a 0x24ac3b4875d05ca 0xb9657f8a6b1312)))) (q (q (q (w 0xbc465b835702a9 0xa4459f4155817e 0x1f1c31b8a31061e 0x235445288e502be) (w 0x8fc11d815505ca 0xc8c2c682ab048a 0x1d7417882c91542 0x2fc57f89891256)) (q (w 0x3c0c384250702 0x3e04f81450572 0x74c59a825b15b9 0xdf419183470702) (w 0xa4212800f05e2 0x27c1cc8186813f 0x3c2128a630052 0x27e13d818a801f))) (q (q (w 0x9b205fcc7710b1 0x2b1439241458006 0x3c0d941559656 0x176c65687d0830f) (w 0x218c37a854502ee 0x9b6434886b10ba 0x2c2449b81770fc1 0xae646f88bb1266)) (q (w 0x22f2172ce1f11bd 0x23041b8c8c30e82 0x6cc1bcc0291176 0x8dc1bc4399846e) (w 0x16414981f686f3 0x15842f985d70386 0x26cc489853d0abe 0x1cf439f88fd0e4e)))))) (q (q (q (q (q (w 0x14742d285870e76 0x20d441985450ad2 0x20b441b88391062 0x7de180823706f2) (w 0x22fc46185c71179 0x230449587690052 0xde6014837b0646 0x230c2d289011279)) (q (w 0xb2401488bf084b 0xa40fb83791182 0x109446041f78366 0x9f47104425917e) (w 0x171e122879a89e3 0x6ca0fbc4f103ed 0x74c2be437986f2 0xe641bc44f1991a))) (q (q (w 0xae648182b886f3 0xf6a1ccc6e70749 0x151c4c946378972 0x6a44c9468b8a92) (w 0x109237ac56b0dcf 0x5542d287c3094e 0x1c96495875d0bae 0x15143928df70849)) (q (w 0x240c1bc82c902aa 0x1d41bc82c902aa 0x338c558407583ee 0xde62f985f70b46) (w 0xd8c1bc81770d2d 0x8ec1c0837b0646 0x15a43c38973046e 0xa445e43638b1a)))) (q (q (q (w 0xaac01488c306c6 0x1cec305863b0a4a 0x2bfc535892b0ed2 0x1d40fb81870366) (w 0x2a24198878886c7 0x163411b81b303e2 0x138445d44259016 0x17cc2d18ce3115a)) (q (w 0x10941bd832314f6 0x24ac4fd8a650ed2 0x236469c85690c16 0x61c1b188df10c6) (w 0xd8e03a81f70a4a 0x13942f98ce91159 0x1e22212c333163a 0x2a14461472583e2))) (q (q (w 0x12840c781928e4f 0x1efc2a88a890952 0x231446f886311b2 0x1da453583711016) (w 0x24ac57f869d0e76 0xaac0d980290c16 0xb2403a858d03ee 0x9b20c7c363046e)) (q (w 0x64e164885d1be6 0xdfc191835706f1 0x1d429281870326 0xbb451f8569031e) (w 0x64e0fb836305e2 0x244c2ed84a710b9 0x7dc3d781930ede 0x64e2a283630592))))) (q (q (q (q (w 0x1e02136ca950fb5 0x258a1b8c4a7084e 0xdc44538797012a 0x2c74136409582ee) (w 0x2b942b4809513fa 0x144c1ab898e812b 0xdfc1918a7b13fa 0x175c2d18ce3012a)) (q (w 0x19dc3ae87690b0e 0x24ac3508ae513f6 0x15a40c98d390c16 0xb2403a8525030e) (w 0x63c1b182f105da 0x129c45e40958a8a 0xb2404a87c10d42 0x37dc461409586c6))) (q (q (w 0xb2404a86a10327 0xd5c696409586c6 0x10943f082b906fe 0x23642b4892b0ed2) (w 0x25446f88c710c6 0x1d40fb8525030e 0x63c1b182f105da 0x230420a883680eb)) (q (w 0x379c278407580ea 0x63e5cf8584812b 0xc320fbc44509a5 0x12445d5426d8232) (w 0xaec67c80d48573 0x30642bb8a111a32 0x14845268d01032e 0xd1c4df815715b6)))) (q (q (q (w 0xd1c0378075030e 0x7c458a406f80ea 0x217445e825b0232 0x6647088b250fb6) (w 0xa41bb84f1012a 0x94452d40958366 0x21744c788bd12ca 0xbc4305869d046e)) (q (w 0x1d404a8a6309e2 0x25603781b30052 0x31a429e85a90de9 0x14742eb84a10952) (w 0x22f410089010d42 0x22dc44388030f72 0x263c45f88bb1182 0x244c57f8a6b10ba))) (q (q (w 0x1c8a06ac7790e3e 0x12a4074852d0ad6 0x2ba46348b2f0942 0x28e42de851d0d42) (w 0x343c6978cb71a1a 0x29ac4ab89b5147e 0x55e3bc871f15fe 0x32bc16482f101a9)) (q (w 0x1bc0d9802906f6 0x240465340d5812a 0x1c7c45f88bb117a 0xdcc7048779034a) (w 0x1bc0d9802901aa 0xb24178815681ab 0x298c1c0835b06b2 0x1d404a80d506fe))))))) (q (q (q (q (q (q (w 0x1bc0d9800f08e6 0x96c6cd8628812b 0x1e1c16082930ada 0x6940d481b10bae) (w 0x1c94395891313f6 0x7c430587790ef6 0x221c40188bd1202 0x217445d88c1116e)) (q (w 0x55e5c48b2481ab 0x8dc41485a301a9 0x1bc0d9802906f6 0x96c59c40d580ea) (w 0x168c671859d114e 0x1de431d89130bae 0x230445e89010c16 0x354164852510ba))) (q (q (w 0x1bc0d9800f0052 0x464580400f812a 0x217445e87db03e2 0xc8c1ad81b30052) (w 0x3e03a806f001e 0x19d465b8497131d 0x1d605f886880df 0x19f204ac3591aad)) (q (w 0x2fe47588e30ad2 0x1d743e185450ea5 0x24ac25389031bee 0x9fc5e540d582aa) (w 0x272a0c3c449186a 0xb8c09841b181fe 0x1b743fc87a905db 0x29c039817a86af)))) (q (q (q (w 0x75c0de43638156 0x220436a887c83af 0x1b543e1437390f2 0xdcc17187c70f7e) (w 0x320c007815506e7 0x14944a28c9a82ab 0x2a7455b437784fa 0x105670c837984fa)) (q (w 0x109c3c7442582aa 0x23cc3678b5f1a46 0x21c2250c1b30d6e 0x12a63a1885b1b1a) (w 0x36d4254889305c9 0x135a172c92b0eba 0xb94254c3e515f6 0x6cc641800f0b1a))) (q (q (w 0x106a278c155084a 0x5ec691841d187a 0x320c25082e5026e 0x17403181b30b1a) (w 0x55421284f100d2 0x112c352405d801e 0xb9402e835704fe 0x1094007858d0366)) (q (w 0x2b3a02ecc8302aa 0xdcc06a4155883a 0x9ec07f8a9e86e7 0x1f042b48584884b) (w 0x37dc47a88f70f76 0x1744253849d1206 0x1cec3b4871f0ba6 0x24ac3bc80d506e6))))) (q (q (q (q (w 0x30241bb40d5801e 0x35413e8a9f01c6 0x134c034835686e7 0x136c222818709aa) (w 0x16340078ad305ca 0xdcc0d9805d01aa 0x2d7c5a98c2880bb 0x27ec36485710dc2)) (q (w 0x1ecc3d88d391256 0x37dc48287bb0f4e 0x129c24e84a31be6 0x176007837300ba) (w 0x301206ac13716f9 0x1ec20c3c27b153a 0xd3c0b242e5894e 0x10ac20d4357863a))) (q (q (w 0x136426b8485135e 0x21dc1b9c08d07ca 0x10840448dbe8943 0x27d457b85a709be) (w 0x13c649f8ad31a46 0x21d443684a110e2 0x1514025878f0fee 0x387c02280e30366)) (q (w 0x128643a886d0bd6 0x4f43e989c910e1 0x1fe408284a1026a 0x128607187b1094e) (w 0x2c13d80c91009 0xd8a250c8790942 0x107457e81d7011a 0x1e3c3508d231522)))) (q (q (q (w 0x129c43c85450096 0x12843fc81b30f62 0x21c409d880483af 0x9ec212886f097a) (w 0x75e3d881d70016 0x5961ab81fb02c9 0x75e02e800f03ad 0x4c402582e30f01)) (q (w 0xb8c6a643578a8a 0xd5e1ab87bf0f36 0x1f0a250c66d02e9 0x1ecc3d387bb09e2) (w 0x159c30244f18f6e 0x168c26d8323181a 0x24fc56989070e76 0x2a8a289c2431256))) (q (q (w 0x144c2a8c7bf05c6 0x15c60eb805d0366 0x1e943db85090f85 0x14263dd87a70f66) (w 0x147420f87230a75 0x1f044b3871f0112 0x1f0c495877913ea 0x36022c2c7bb0486)) (q (w 0x161413e831b0646 0x128c24e84a7092e 0x214250458581c6 0x90c1b8878112ce) (w 0xc8c5144371894e 0x5c428489530cda 0x44c09a813d00ce 0x129c12180e30b0a)))))) (q (q (q (q (q (w 0xc745e6860480cf 0x1424228835108ca 0x26541ce44a19686 0x16f621f85858752) (w 0x122425387bd0942 0x12862488c83091a 0x128409a813d0a11 0xde42448a9f0a46)) (q (w 0x241421287a900ce 0x12442538c831206 0x75c0d9805d0ae2 0xc6c13d818880cf) (w 0x19144ac41d7863a 0x1a4c1b644a1834a 0x15c613d88048a13 0xb8c3dd87b31c3d))) (q (q (w 0x278c6c046058262 0x2c141b988708c8b 0x1514253804b0f1e 0x21dc43c88550f62) (w 0x1634278404b81c6 0x13c6098860505c6 0x18164318b051159 0x13c46f98b051551)) (q (w 0x1ef41b944f18c0a 0x38c1ab813105c6 0x1ef41b983708c0b 0xdca1b8c0e3094e) (w 0xdc41ab8605118e 0x3c082804b09e2 0x19c0d9805d0bd6 0x12e07180450016)))) (q (q (q (w 0x135c21684db1665 0x10846e5435789b2 0x146428a862f06e3 0x1ec41b9c4a701ca) (w 0x1c244da89630112 0x2c144958957098e 0x1fdc42a88710252 0x1140d9886d10ea)) (q (w 0x19f628981b28c0b 0x10b44b387031b79 0x1224094892b12ae 0x12446f98c831552) (w 0x19f60d982430cfa 0x260c5ad841f06e5 0xb8c07489590da2 0x231448187bf115a))) (q (q (w 0x13c433e880b1116 0x19f602281b30bd6 0xb8416e852d1949 0x303420f88f511ee) (w 0x1cec4b3871f12b2 0x24ac3bc8d810d92 0x1812349c5450486 0x19c025800f0cfa)) (q (w 0x16f4246460580ba 0x124424b87310912 0x12a643b84a90b7b 0x12242468445023d) (w 0x144c24884970e62 0x278c4c2411f8366 0x90c34184db09fa 0x12a408f88c70b7a))))) (q (q (q (q (w 0x174007804b0c0a 0x1462025c0670366 0x3f424b8db306e2 0xdcc31780030cb6) (w 0x26d44b18089010e 0x24ac4ab84c70e12 0x21ea001c129160a 0x135c07ec3d7065a)) (q (w 0x21b428a8e1f09b6 0x29ac495870910ea 0xc43882e515fe 0x21b40d985eb0556) (w 0x2b442a87f710ea 0x3c43c800f0ff2 0x12e025806700ba 0x127470f85a7127d))) (q (q (w 0x303447a86930a5a 0x251c39d871f0842 0x1514121892b0ef2 0x15440d985eb023f) (w 0x12e0d9804b00ba 0x107420d8c2710f5 0x21d44368d231c3e 0xb943bc871f0a8a)) (q (w 0x1a403188790bd6 0x21d4436800285cb 0x30ea001c0ad0fee 0x136c001887101fa) (w 0x21b42f58ad31c3e 0xe57f8a6b10ea 0x124424b84890e61 0x324068800301fb)))) (q (q (q (w 0x6cc15582e50ff2 0x13c2001c87910aa 0x2f0c4ac42e581c6 0xc9426e84210db6) (w 0x348c26386c9064e 0xcb64958d8115a6 0xc02282e50cf9 0x17ac0d9800f0096)) (q (w 0x1912172c06700ba 0xc08f82e5026e 0x6cc00780670096 0xcb2172c05d0bd6) (w 0x218c462888b1016 0xcb62f581b3023e 0xcb445681330c89 0x1b7406480d101fa))) (q (q (w 0xc08985eb023e 0x3c02e80670096 0x167a001c2e50366 0x373c438404b8882) (w 0x19e27e84d480bb 0x1dc207ec4fd0d05 0x2b842b0808d07ae 0x238c03985690a3a)) (q (w 0x1cec53587e7017e 0x239c4958aff13c2 0x90c46e88eb06ee 0x115c2b68be2817f) (w 0x239c471851d0ac2 0xa4c12d827d03ce 0xc8c4ac831b063a 0x36043648a6b0e96))))))))) (q (q (q (q (q (q (q (q (w 0x234440b892b15fe 0x2fc2f58165037e 0x2fe41b88dd11a6 0x2fc6c0832303ad) (w 0x363447540bf906e 0xb7c3478d3c823f 0x258c04487c501ca 0x234444888171216)) (q (w 0xc9c02288370486 0x22cc434887f064a 0x182c34e8957136a 0x24ac36489591b02) (w 0x3f441b800f10fe 0x20dc1218bad0fce 0x47c434800f10fe 0x2fc434883711ba))) (q (q (w 0x3f6001800f10fe 0x8bc2a48a371a7d 0x292c34787350322 0x4a44b184c7010e) (w 0x2b44688891102e 0x26d4495873b1b1a 0xc9c305869d12ae 0x90c4348d81064a)) (q (w 0x47e007887f106e 0x239c4718da91b31 0x13f461d8b6507ae 0x1f9c475811f1166) (w 0x20dc1218bad1b1a 0x1bac434800f10fe 0x21fc46e80bf01fa 0x10ea05fc00f0006)))) (q (q (q (w 0xc9434540fd8172 0x27ec1b6858b064e 0x4ce1938630823f 0x19b4364811f0ce5) (w 0x6ce13f8c0e823f 0x1c0c56982b90989 0x3e44c041d792ae 0x224440b88a315ee)) (q (w 0x38c0eb427f91a2 0x138c13f81d795ee 0x4d409e87e71166 0x2fc02281130006) (w 0x108424a893284ff 0x3d426e86d68573 0x131c4858db301f2 0x234444888171166))) (q (q (w 0x255c4da80450226 0xba215cc8690572 0x2d2c5c78249049a 0x1f9c5658329175a) (w 0x255c4da82b9026e 0xae643481131146 0x9fc15c811303ad 0xaac007887f017e)) (q (w 0x1b9a0ebc0031166 0x10841178327064a 0x26d408f89971b76 0x8ba08fc2430ce6) (w 0x24d44cb86c90942 0x2a7c12d8b390d76 0x47c48580e30486 0x20dc6d482431a56))))) (q (q (q (q (w 0x23744688891102e 0x137c26e88690226 0x9fc45981d711c6 0xc007887f017e) (w 0x2d2c0718942823f 0x1f9c1948af7171e 0x4dc007887f10d2 0x44c001827f023e)) (q (w 0xc94137411f817e 0x3240678a9e83af 0x2fc001811f0dd6 0x60c0c285968007) (w 0x32617187b6817f 0x21ea08fc4331859 0x9fe43c887d1276 0x292215cc2e11651))) (q (q (w 0x30e2172c92b0d92 0x3442d042e9853e 0x29c465a432d819e 0xdce6608cf286e3) (w 0x1c31984511525 0x12e2df804a86ef 0x15c21b0c3611835 0x4f448b443b8276)) (q (w 0xb8c35444a18016 0x13162238a608953 0x1282278c2430b0d 0x337c523451387ca) (w 0x2ac10d807e8a33 0x15a4311407f814a 0x1f3c500883a8437 0x31c0704551909a)))) (q (q (q (w 0x167e026892a8ae3 0x1ef22deca351079 0x255a2dfc84901d6 0x2dc4b54605809a) (w 0x18ce0268b5e8c47 0x26a2322c04d15a5 0xad232dc04d035e 0x1d9a16bc2d70356)) (q (w 0x1784523467d8196 0x1a4e0268b4c8d17 0x17fa352c04d0ee5 0x2c5c41e421f843e) (w 0x1682354c04d0b7a 0x5b6244816d0196 0x1ade02689a102e1 0xdba35dc2dd0c51))) (q (q (w 0x13428a46cf95b2 0x1b461298a7e8a2b 0x1f9c428811b1825 0x350a36ac04d0f8a) (w 0x6bc3c546e7930e 0x25a453b46eb8f36 0x122e216848a8deb 0x32373c6e714f5)) (q (w 0x1d243e347238fb2 0x1cd611b8d408e4b 0x1cf630d860f1185 0x1de239fc2970679) (w 0x1344fb4741809a 0x306c41486488ea7 0x205468c4649868e 0x13456a4767868e)))))) (q (q (q (q (q (w 0x1dc66678e128edf 0x1d7a3b9c2c91c21 0x1340b8475f809a 0x5d6026817482e3) (w 0x5ca23bc04d08ed 0x1340b74173809a 0x1de6026896082df 0x145a261c04d0985)) (q (w 0x13423d4517809a 0x11f6026847c88f7 0x132223cc04d08f1 0x1344b344c9809a) (w 0x1ea6026897e8f13 0x18e23ecc04d13e9 0x1344874639809a 0x20b60268ad0902b))) (q (q (w 0x2c5a418c04d15d1 0x13458c4833809a 0x20e6026892e906f 0x2bfa305c04d0c15) (w 0x1343bd4859809a 0x224e0268b148ef7 0x8247ac04d15ed 0x1344994021809a)) (q (w 0x24060268ac891fb 0x24ea482c04d1349 0x134601490f809a 0x15d60268574922b) (w 0x24fa48bc04d18e9 0x134609492b809a 0x1dde0268776925f 0x2d2a35fc04d0d7d)))) (q (q (q (w 0x1346914933809a 0x24f60268d389277 0x28c249fc04d1af9 0x1344ff4941809a) (w 0x241e02689069287 0x364a4a2c04d1605 0x1346cc4957809a 0x1cae026872a92b7)) (q (w 0x26aa4b0c04d1b65 0x1342634967809a 0x25c60268b00898f 0x2fca4bfc04d1a99) (w 0x1344a54981809a 0x12f602684bc9297 0x1faa4c2c04d1b85 0x1346c047eb809a))) (q (q (w 0x264e0268d86930f 0x2ba4d0c04d1c3d 0x13401440af809a 0x1a8602686a08053) (w 0x199225bc04d096d 0x1340e84665809a 0x51e026814683a3 0x2caa4d2c04d17a5)) (q (w 0x13458449a9809a 0x35e02680d69357 0xa007c04d001d 0x13413f4003809a) (w 0x12fe02684be84ff 0x2c124a3c04d128d 0x1341ab49bd809a 0x13602682e486af))))) (q (q (q (q (w 0x18e2172c3170e45 0x19dc0b84317835e 0x11ee37c847a8e47 0x78a4e4c2751c15) (w 0xccc41545bb8b76 0x220443d87d310aa 0x262e0f8898a9397 0x27860b889091a49)) (q (w 0xc5e42083171139 0x30024fac0850f25 0x27de627834705ee 0x1b824ffc08502e9) (w 0x1792500c49f094a 0x5ca514c2ef190a 0xfdc2c44a3191fe 0x107c384873b0a2e))) (q (q (w 0x28d60808a7487ef 0x156251bc4270131 0x4640b94a3f8ea2 0x292609c8cec948f) (w 0x1c5e042871702e9 0x2f622a80bd0dad 0x1b5a531c1c3045d 0x105a22fc45f0162)) (q (w 0x2d402a801f0386 0x5d40b982330462 0x105e14986770d3a 0x23c60f885f111e1) (w 0x35ba2a9c1cd0aa5 0x105c1b64a7194c6 0x5c220bc6d306de 0x2c6072810f0162)))) (q (q (q (w 0x29d6369869d1b6d 0x29fe1c082531471 0x2162544c6770c15 0x1b4c3054a919366) (w 0x59c2368764952b 0x2c18e831b00be 0x7c44494765826a 0x13630c804c953b)) (q (w 0x21c247dc24511f5 0x9ec6784aa18382 0x2ac61918d949547 0x2702388c7110835) (w 0x1dba4d6c9ad182e 0x1be41054ac58866 0x4a408d812c9593 0x2b4621984c8825b))) (q (q (w 0x1f1a264c7010991 0x1874439470181da 0x29446004ad38c36 0x1db62dc876c94a3) (w 0x12860ff806b0941 0x2b561068207061d 0x2e622decad90b79 0x7f256dc00b00d6)) (q (w 0x2f7c2ca44a18942 0x2b8e2cf8bd895bb 0x1f62572c08502e5 0x44c47a4ae98102) (w 0x136257ac4d515d7 0x2a541b54af787ca 0x7444f0885a952b 0x17762ee8b2483a3))))))) (q (q (q (q (q (q (w 0x27862c9874d0e81 0x1cea06cc0eb01b1 0x14ea57cc58b0b3e 0x3b423c43a18742) (w 0x26d40b8449b8936 0x2516272894495f7 0x17ca23ec6f908f9 0x2b4c3024afd9522)) (q (w 0x2c061218ae295ff 0x1592394c72910b1 0x24ba581c181030a 0x2a4453d4b058236) (w 0x2c1e4fa81729523 0x3002584c3450639 0xbdc33a8dd3175e 0x185430788a3114a))) (q (q (w 0x2c360ed82eb1136 0x5c2588c4e10a29 0xd0c33a48ff91fe 0xbdc1bd4b158682) (w 0x2c66532877a962f 0x2bf22ddcbb70b75 0x168c57ec5690c1e 0x2c7e5ee87d8963b)) (q (w 0x2c9e29e89390ef5 0x23d206cc24301b1 0x2c541be4b298236 0x1a74357863c962b) (w 0x2c561298b148c7b 0x6bc43780d90f69 0x366413861b1082 0x23d258acb150701)))) (q (q (q (w 0x227a595c0f3022a 0x1cac4418899143e 0x2cac52581910476 0x1fec44c82cd05aa) (w 0x1f5c04481af1106 0x2cae58a87b502ee 0x1cd6627873517a1 0x13bc4d2809d0a2d)) (q (w 0x265c4c18735114a 0x44c08b86ab0d5a 0x2f7459586b7056a 0x2c540bb87d70f6a) (w 0x186c4fa808901b2 0x220c3fd889905d6 0x225c4138841035e 0x225c30d8b1e813b))) (q (q (w 0x378204ec89d013a 0x45c5b540d9853e 0x1aae1dc849f0112 0x13d41cb8393174d) (w 0x2c5606982868e6b 0x2c0258fc4270a2d 0x2741648b2b8c3a 0x44c50b4b33904e)) (q (w 0x94c586867511ea 0x2f741a3837f1bd2 0xbac04e8b3310de 0x1f5c30d8b28961b) (w 0x2f745868177112e 0xc5a586cb3310de 0x209c3c9824513ea 0x2c365868bdd062f))))) (q (q (q (q (w 0x320c44b89db0a29 0x2f345bf8bcf09b6 0x44c4c18bd1132a 0x2f7415a86b70d5a) (w 0x209c420889d035e 0x21bc1a3809d0592 0x2c3444a82eb1666 0x225450184a0913b)) (q (w 0x27444e8a51161a 0xbac599886f068e 0x1a9435586448943 0x225c30d87d911ea) (w 0x2dfc38584db0fae 0xbe417b8a1114fa 0x1ed45ee83170942 0x226c44187fb1132))) (q (q (w 0x27444e8a51104e 0xbac599886f068e 0x8745e78a5085d7 0x16dc30543178422) (w 0x183c04e82c91082 0x210204ec2eb114a 0x27604e88271b22 0x19aa175c28f0c55)) (q (w 0x6746a744a1859a 0x1aae16c88388b6f 0x119426680d10899 0x1ed64cb877a889b) (w 0x8cc11a8a8f0d2d 0x114c02986d68d2f 0x131c48289510172 0x26d40b980190e06)))) (q (q (q (w 0xee408c88f50c0a 0xf6a1dcc6a50c8a 0x7b450e43eb87d6 0x5cc18780510032) (w 0x262430289b511ea 0x1254370405190b2 0x76c6e944538926 0x2162249c37f06fa)) (q (w 0x26c40e046d79312 0x1a923ebc4991246 0x1812413c61109de 0x16943bb447b88f6) (w 0x91c12586ba9083 0x1352123c36d06d6 0x2a9a125c4d318b6 0x23d235dc75100ae))) (q (q (w 0x2b4c42c475195a6 0x227658c8564912b 0x229643482d310a9 0x1ee23dac7b50465) (w 0x99c4494837906e 0x2546121822e920b 0x23844d8c1f10e55 0xc940c84a1d90ce)) (q (w 0xc34192862894a3 0x1b0a547c16b1b0a 0x2a3c47a88331af2 0x2b4c305863b0e1e) (w 0xfec58746c386ce 0x7fc637828687f7 0x2a3e18e831b1486 0x28e2553c0eb1379)))))) (q (q (q (q (q (w 0xdfc1be81db0546 0x24a64948170961b 0x136231cc0850c71 0x1462519c4d71466) (w 0x1cf43ec4b0f8902 0x2440318aae9633 0x1df460c821119de 0xaec4fc802b04e6)) (q (w 0x2440318bd09653 0x2c646318cef121a 0xaec4fc808101c6 0x1f62048c02b1652) (w 0x244569808101c6 0xe4c1e88cfc921b 0x9cc13e882f0ab2 0x2ca628e89e09633))) (q (q (w 0x2a3c6188cef1411 0x9ec13e8347189e 0x27ac45d4a0984e6 0x11be237846893d7) (w 0x113c547c4630bc9 0x1cf447a4b3399ae 0x2ccc26a811301c6 0x11bc13e827b04e6)) (q (w 0x2cd615d809f0202 0x145452180ab0d81 0x11a42fd84cf0822 0x21426a84d909b6) (w 0x23d43ec89830226 0x27e439a844f0c0a 0x2824410817b15a6 0x9ec13e89f9166a)))) (q (q (q (w 0x40415d8cb301c6 0x11e2055c09f004a 0x1d0437b86451946 0x133e1218a82889f) (w 0x44c2378b3309a9 0x38c139827b11ea 0x2b4c080827d0576 0xa4c4ac45fb813e)) (q (w 0x1d644f58457130e 0x1d0436481170e9a 0x20843ed859f11ea 0x2b4c43985fb0bd6) (w 0x4c071825b0b9a 0x9f445f8803110e 0x45e04f81010156 0x11bc599873d15e9))) (q (q (w 0x2ac45c81171412 0x38c139827b04fa 0x2d0404f81010576 0x1ec43eb886e8157) (w 0x162c121887d10e2 0x2b4c4918c910a86 0x1d440968870822f 0xc8c05388f306da)) (q (w 0x15642f5860303be 0x100425885e91536 0xe441cb83fd07fe 0x45c20e841b07ce) (w 0x27ec30586d313f2 0x2b4c30289830ef6 0x40401980ab004a 0x38c15d809f1966))))) (q (q (q (q (w 0x27ac2cb411784fa 0x229c21987410e9a 0x96c08b88bf112e 0x2b4c13e80ab0202) (w 0x2b1208bcb41013e 0x22fc44b88a713e2 0x1cf41a2802913fa 0xff613e8c4f06f6)) (q (w 0x19bc248874b0fd9 0x10cc04281750c96 0x225c3dc88a70f2e 0x186c014446f917e) (w 0xff4677846f0bf7 0x2ac071825b1682 0x45c4fc810104fa 0x2c6204fc2bb013e))) (q (q (w 0x7fa055c27d123e 0x21ba08bc0a7042a 0x41210ac87d1542 0x284c45743fd97da) (w 0x284c3f1446f9162 0x11be237811b0fca 0x11bc3f0811b1159 0x2b4c44a88f50e96)) (q (w 0x21cc39384f088df 0x2d6448344f195a6 0x1b0623384508c97 0x179239ac5010ec9) (w 0x162a3b2c3a30d82 0x22b23ebc53f0456 0x1c7c27887d71b8a 0x167c3a087d90e76)))) (q (q (q (w 0x4d44fe47d7873e 0x30451947ed827a 0xa447a89f10072 0xc541a2873d1682) (w 0x24400280e30626 0x24615d827b013e 0x2441bd81df1631 0x9cc15d827d105e)) (q (w 0x374c17281788123 0xd1c1be8c4f13f2 0xff439a81788183 0x1406081df18f6) (w 0xd1c1be8c4f13f2 0x9ec0488c4f19de 0xaec4fc809f04e6 0xf2438881648123))) (q (q (w 0x3064fc8cdb0aaa 0x3044d78b0b08dd 0x17942d185e913f2 0x59c26b846e8183) (w 0x44c18e805f00d6 0x28f202fcad311ea 0x17a172c005027a 0x170c06080e301c2)) (q (w 0x38c12d85e50b46 0x9f413982bb0122 0xeba02fc27b013e 0x101420140c18906) (w 0xe441f080c10836 0x27e4002805f07fa 0x17e13d82bb013e 0x30403684070835)))))))) (q (q (q (q (q (q (w 0x141fe839107c2 0xa94172846e8183 0x38c06085e50b46 0xc4c18a89f906a2) (w 0x27c048825b00be 0x2ba413e827b0576 0x17e0488ad301c6 0xe45398b0f09ad)) (q (w 0x27e4002813d0a26 0xff421483628073 0x145c27843c9800a 0x121c1b1841d0fae) (w 0x150c4fc80e30792 0x1cec57f8983105e 0x4143b28ad30b3e 0x282c3d14363800a))) (q (q (w 0xd8c47987d9010a 0x7942cf873b0072 0x9ec58c81df0aaa 0x150c569809f01c6) (w 0x2d0413982bb105e 0x243402f827d0122 0x1f1c1218d8e8073 0x23cc571405f8f82)) (q (w 0xbd44f682c48123 0xe4139827d0efa 0x77e30b875e813f 0x79645984bd1145) (w 0x258a139c0e302e1 0x291a13dc605136a 0x250445e43639512 0xff647786388793)))) (q (q (q (w 0xf2442e44038f2e 0x96c49943c98052 0x2582203c0e30586 0xeec2a9446f89c2) (w 0x75450b8a7c8907 0x1f6c08c88f48aa7 0x1d7e0bb873590ba 0x22f239ace010e69)) (q (w 0x2d0442e88ef1362 0x3c1798b250e6a 0x6940718b410052 0x8644e442bf857e) (w 0x295c61883811c12 0x1d7c63982f30b9a 0x1cd600780e30052 0x1c5a3afc5b91051))) (q (q (w 0x21743cb88bd03e2 0x38c5f382370052 0x2d0415f8735001e 0x1f5e4fe8a7a8e6b) (w 0x1cd41e4c3230791 0xafc0078c7304b6 0x86470542bf9682 0xe040e98ba08e6b)) (q (w 0x295c14d87349043 0xbcc2e68c310702 0x74c1288e0a8703 0x1cd41e4837a8e6b) (w 0xb0c12d82c50b9a 0x2d0400782f3057e 0xf2414f8c228793 0xbcc15f82c3058a))))) (q (q (q (q (w 0x2143da43c9801e 0x6941e4879711de 0x3c17982bf058a 0x37a15fcb410052) (w 0x1eac154846d0186 0x3352061c5c506aa 0x3021aac25304a2 0x92c0a18d35011a)) (q (w 0xbcc4fc81050902 0x1ee44c588968183 0x17ec42e88bd0fb6 0x2c8c15280c101fe) (w 0x2d040fe8c2313e6 0xc8c1ac8cd503b2 0x3844061835506f6 0x31cc16180310e7a))) (q (q (w 0xc615f82f313f2 0x276c39e82f317f9 0x9445f340c1857e 0x3043be40c386b2) (w 0x1cf406182f313f2 0x30615f89db0062 0x168c45f89eb0b25 0x38c1628c2313e6)) (q (w 0x1ae44da874d1062 0x1f6c08c830d0d7a 0xdec191861b10ba 0x5dc39e80c104a6) (w 0xbcc018825b0702 0x2082018c2bf13b6 0xdec1ad82c502f2 0xbc401882c503a6)))) (q (q (q (w 0x74c48d88208183 0x12c2061c2f10062 0x66c29289ad0b76 0x323468a89c107a2) (w 0xbc40cc80c10186 0xafc4ed82bf0e7a 0x30e4ed82be8183 0x286c07fce150af9)) (q (w 0x30c060803105e6 0x3062e28de08063 0xc615f80310e79 0x23d2061c9d9001d) (w 0x27ac4f04143880e 0x20a445f825b0b46 0xbcc5f38ccb02ae 0xc41a3800f0052))) (q (q (w 0xd4c388400f9682 0x8746d08cb316fe 0xa240e98557037a 0x26fc0ab8039058a) (w 0xc41a38be705e6 0x12d2007c00f13b6 0x2ae1798be70156 0x27c1608b1d1845)) (q (w 0x27e405583230686 0x230c45e80c305e6 0x3c39e8b410052 0xe4162400f8062) (w 0xd40198ab68053 0xb60168dae8063 0xd655182131261 0x84c2a98ccf136d)))))) (q (q (q (q (w 0xa840ea827d155a 0x5cc4a2866e8073 0xdac3e988711102 0x7fa055cad31462) (w 0xd60058aa3006a 0xb0c16380391839 0xd41bc403984fa 0x12644804035800e)) (q (w 0x1e3c3c087a30f06 0x23cc4fa80850f2e 0x21ec6f288808187 0x23cc06189d31296) (w 0x134420d841d1292 0xdcc2ef848d1afe 0x2b4c191834f069a 0xe408981a5006a))) (q (q (w 0xc45a08acd16c6 0xa8c29b8009005a 0xb1c16181d50b3a 0x30c057415784fa) (w 0x180c20d894911e6 0x35fc226813909a2 0x14dc5668b630226 0xb4018827d0b3a)) (q (w 0xbfa057c95303ce 0x28440578a350bbe 0xe401a815712a6 0xa8c29b82c703aa) (w 0x2d0413e82c30b3a 0x149400783790073 0x19cc675887a815f 0x55e5698171102a)))) (q (q (q (w 0x30c0ab88151101 0x106c20e894911e6 0xb4080814109a2 0x44c0718ad30062) (w 0x1494566827d16c6 0x1fb42858a5a805b 0x2ac20d841d1292 0x4f40348063090a)) (q (w 0xb240168195020a 0x14945928acd16c6 0x38c01a8ad31682 0x44c0cf81970646) (w 0xd3c13e834d144e 0x1dd2016c00f033a 0x350a018c199037a 0x2143d440ab91fe))) (q (q (w 0x2524479879710e6 0x14dc0018b410836 0x2b342ce8a23090a 0x18c1b2804b0a4a) (w 0x3c569813500d2 0xc4016832301c6 0x12e057841504fa 0x12c3fc80ab1681)) (w 0xd40078ad30226 0x12e19180af01c6 0x2f8417a800314b5 0x2ae5178509034a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1116993321895460961),(4,1026919682631073927),(6,1026919682631073931),(7,1581239),(8,657604719695413264),(16,103375185313602399407587400),(20,9187320823005027131558),(22,8965968902969034645655),(23,118211594018951),(24,103916131229830),(26,133603213631635),(28,73450582334703984155213959),(29,702640713217220636),(31,62870636635062723996123271),(35,14362165337),(37,8965968902969034498182),(38,9335043359741414219832),(40,174242352316368503129464844244816872292370),(43,8966144560948835467414),(45,38688024574646132289126426),(46,8043645193034236928064),(47,111230473140076964957511704),(51,1139531116342124698),(55,9150548929847785488473),(58,1117010367815032890),(60,76472675437228434505547921),(62,544755279439118145865691332752),(63,515044717463179285298995609736),(69,163421989087055435124835434502),(72,864770301882802232),(74,1139516820207960209),(78,14362787926),(79,76171514141193877023252652),(80,130304007536784),(81,435806883542358030672054009992),(85,2709795103241446061037463151115227557274181674),(87,133603213631638),(88,10552798666439797186579),(94,16617236416925606785221221818539524102),(95,203417369329699),(96,139104932602037),(100,981851245260578873),(106,8412701696994047139979),(107,188030850195478),(108,139101174407347),(110,8117409665079062012051),(126,282280555275775397087943393303),(127,76473745406944700699934888),(129,972895731106365586),(131,14362787991),(132,1657384043413250121),(139,62870636644069923250847880),(143,111829881547431942942285874),(149,122407096840672632358789126),(150,7084400972809869197339),(151,1825580289944514897476308764278790),(152,4464575984982204809263),(153,1012665177679282912195445588002),(161,6789226048229694988314),(162,1338782651207984607975840436797446),(163,10552519497144875737110),(168,8412701700842472407194),(169,16617317549041412627748213487919570978),(170,111060204527687),(174,1116958686003912803),(175,1135009369000632363),(178,76472970648196653763477643),(182,73450582442805770187129014),(183,157231907782670),(184,19193348118),(185,19193348110),(186,19193315342),(190,80273610948643),(195,842273745699758214),(196,94018043199622),(197,98416089710726),(198,124804368777350),(199,284383374490713565741235274140450503101979439223078946),(200,14905419600110310195234),(201,138555109113945),(209,194621209362531),(211,247607957310063223079140941863),(216,986407080079843475),(217,1094498968963309715),(218,10847144907794660253719),(219,10847144912192706764806),(221,12416630951),(222,11275657350),(224,12618090910408166268950),(226,1188999232510689289),(232,1288149352678916118),(235,757653760826863226768471777298),(239,4464634536726975152184),(241,136905573990569),(242,74961444560363843251609625),(251,1094495670428688586),(252,10994736881380184383498),(254,12483657899),(255,11544125578),(261,12618090910408166268998),(266,846824134927031085112714854422),(269,75263602093181566745804848),(271,1139544861982433421),(273,8744666513181148037259),(274,8707655931444491026493),(291,7870367246532081557997141132328977),(293,8117553796211801292946),(298,105565532856492),(299,963872581348958266),(300,114852675792886373519163437),(305,1094498968963571890),(310,1414163272303001629),(311,11289920813158069854226),(312,11289920815357093109778),(313,19194372122),(317,70374851567630),(319,8929088893177320439846),(321,837769598330101906),(322,1089973376620331187),(323,1089971177462849682),(338,134706416558269),(348,11806492734451232350225),(363,11437526317883373985814),(370,66499000594983187062603915),(371,2028399433919380983149711151349784),(372,139102986346675),(373,2312442301262406305528384630046738),(374,4464575984982204735513),(389,52174511276858908223245567086349860904),(395,626472922447491476327232839853),(406,133605830647955),(407,11585118260682304167978),(410,123617277192009961460531234),(414,2515266397298923014271456770277404),(427,542278793643060787966204633110),(430,1094498968963571893),(431,3948013095078022471697),(432,76473560966526660678877340),(433,70372703838222),(440,76473561092630749182853276),(443,1089990971020722311),(455,14794739153262386675778),(460,1837515931799576582),(464,13208337187768711700553),(465,1089990971155439762),(466,1468220762355195910),(467,1089990971088363721),(476,2596396046595116626748401967710237),(482,118211527385238),(483,8412710711340798935190),(493,1486237360156401674),(494,32040223946946570214768650),(497,76473524235186243129000075),(501,1486237360491945994),(502,1630361895557636173),(506,12765583798204147130397),(507,1855553421731012656),(508,9298140903428007329856),(509,7564079388915934544008),(510,5313094664633652002833),(513,648571126053912598),(521,66498041368780108440174737),(523,8782600301256811104263360223657998),(530,968376736503980166),(536,921139219441970303187357958226),(540,916177787583101432530488442964),(541,9335038892432046579850),(542,1139531665762771132),(550,121510397894811),(551,66194370797589734380724246),(553,123314123386405015691821122),(555,921139219441970303187357696050),(559,16617236399593237087901235419493253126),(564,1121530462466654392),(567,4722929486155488092219),(571,1540279456911474758),(572,1540279456911474710),(573,576509136654090262),(574,1932092074401251350),(577,297137347494756763937762803746),(581,972895727079022663),(585,8412584595705812050080),(589,1540297598853333017),(592,18942837722587165978532398015749111814),(596,4464598511226678796313),(597,2434136767347830231678982132613144),(601,16644776150),(603,576529479565664348),(606,576514084724989977),(607,4722911471756777103416),(609,1558296054712647754),(610,990912328974688403),(611,576514084724908058),(612,1292583126337929242),(615,13577366647032892629039),(632,13577938650916423729199),(633,2515266406971510306941989988876316),(639,282281160218219465731658104847),(646,1121529362753708233),(647,4929100957977402257311998371430447),(648,70374582861849),(649,1089991520709730443),(650,1585337444088905816),(651,1585337444088905808),(652,76171514204266814345248968),(655,194620672491619),(656,9335169527058145902764),(657,136355885244595),(658,227),(680,777482566437148365988521435162),(684,15638003880),(695,73450582456316567458594962),(696,116562393989269),(698,4464634540575601393744),(700,16913375436),(701,15906472108),(702,8929061902373466046632),(706,76472970792329436978536602),(719,3383424),(726,139104932790485),(729,13724918087124272185396),(730,13724936101522781667380),(731,139104932561077),(734,136352328237113),(735,15369420823),(739,79171682705455),(740,7121285486748886106257),(741,1135043461982617780),(750,9187582058721449492648),(752,16711983320),(760,1441220604597854256),(764,102261024219179),(770,3506304),(772,100062001111097),(773,3539072),(784,14351864145614343323654),(785,282280554095039643588122443799),(786,14499438098204019736582),(787,14647012050793696149510),(788,14315123789751604543522),(789,2312442300355490579888528234397714),(790,14942159955973048975366),(791,15089733908562725388294),(792,15089887040847405711394),(793,68723839295536),(794,3449143),(795,1486308278656393226),(796,216198623187353617),(797,3547451),(798,1072112596985051201050039861270),(801,2203913),(802,70375254491224),(803,3350797),(804,9335169528157993132214),(805,79173427667004),(806,3481873),(807,3514641),(808,3547409),(809,138555109113961),(812,118477903405421912725274630),(813,4722830383870988599310),(815,3449113),(816,3514649),(817,3547417),(818,211692274780913678),(819,8929061901821495361670),(820,10884029392041627942946),(821,282270278373146871828672757766),(822,3383583),(826,963869287847886934),(827,3547423),(828,13873068499915758108760),(829,14794739135668052885538),(830,102266997989527),(831,3187043),(832,3187015),(833,120960977158283),(834,1117010919316668566),(835,963856088674541596),(837,136905573990600),(838,3186987),(839,2089335797133173826439968242941962),(841,121504625598544),(842,9335151499467107565724),(843,11142671169219251716110),(844,120960977617035),(846,3547439),(847,3186995),(848,576527279669837880),(850,70375254491216),(852,74960485185556818520588310),(853,4722911482202137485337),(855,3547447),(856,1661894789866209350),(857,2515308503280075520234416035397666),(858,105560834596928),(859,252231818252861462),(861,41875732751783013835124621889850523798),(863,563016481593065532),(864,1103514964244193426),(865,136123914217843328727649065152279419633670),(867,80273610948709),(870,8117414157133615882380),(871,11807033199945849511984),(872,1121502421430042769),(873,3547457),(874,10552654602935479500891),(875,2580608),(876,3318099),(877,14942313105852063088706),(878,80273610948710),(879,1089951383434608754),(880,15052993570294320398402),(881,94909975115756512467681327),(883,38690238395622303004590127),(884,3187019),(885,819734300173066256),(888,503638508511097500995821946896978467684418),(889,80273610948714),(890,1094477524124123270),(891,3449175),(892,3514711),(894,68723839295535),(895,38689205310399632647012378),(896,138546787311639),(897,3514715),(898,1666430276136091730),(899,136355885326525),(901,106114483200145),(902,2892057),(903,2028404386284037923462673126735878),(904,995409880146993294),(906,157236001693722),(907,216198623455789073),(909,15369437304),(910,11031603344631304355874),(911,3449191),(912,1094495120471548105),(913,29058351126),(914,11807051182454293848111),(915,16912326752),(916,576524531696025650),(917,576487143736950822),(918,11437499272096421175334),(920,117660630597718),(921,13614057440757258764296),(924,1819518574713471015),(926,2064513),(927,2515308499047396165929477815418908),(928,3440768),(929,68725987041368),(930,1099011914909311159),(932,1441187618577834009),(933,3416435),(934,3449203),(935,29922832695026112912244742),(936,12885114902),(937,66524816007216),(941,576509136654090295),(943,1139547611231387825),(944,68725987041360),(946,9187568539678109270162),(947,76472601740338977031028882),(949,114362766901263),(950,139104933011666),(951,576511335945879578),(952,76473745663674068514472104),(953,1139516819134095417),(955,576529479565672540),(956,193520556769297),(957,3473536),(958,1026919683100868776),(959,114362498007115),(963,1657391190574424112),(964,15200662105623265550384),(997,14020102025498824892508),(998,1121523865128444088),(1003,114857251004273410274320444),(1004,8590114830),(1013,252231819058159630),(1016,819735405792378934),(1018,837749804301860922),(1020,864771402066083904),(1022,14315123807345938333762),(1024,981864992377716826),(1026,1139513522008572042),(1028,103366643826860),(1030,103366643851442),(1032,1288082823701569558),(1036,14161502355),(1038,1135006073687965820),(1043,68725986951197),(1044,139104597016753),(1045,11585037196439035723823),(1046,563016481593032760),(1048,157234122432534),(1049,576491542320398358),(1051,4722911471206954098738),(1052,576527280542253112),(1056,4722929499351238410332),(1068,3408000),(1097,576493191252230170),(1098,3408064),(1102,576519582752784426),(1106,9150449853946866901047),(1142,1094495120471548102),(1144,60486364449180741304786930597185814571),(1145,12886081585),(1146,8590147606),(1147,196819561537571),(1148,125359158403281),(1149,166029410254865),(1150,70375254458448),(1153,16643833945),(1154,4722884429266077171738),(1155,70373106745392),(1156,157236270161942),(1157,86447346669393527331102742),(1159,4722884455657577693222),(1160,103366643826715),(1161,3449209),(1162,576524531696156754),(1163,436884901674221593),(1164,102261024579611),(1166,3383599),(1168,1558304301049856011),(1169,1585337444088873040),(1170,1693419988130259032),(1171,119859250511899),(1172,23689642006),(1173,66528238952536),(1174,38690090808156164995727385),(1175,157233853972505),(1176,103366643605651),(1177,576493741612089370),(1178,3383611),(1179,79171683098705),(1180,3481959),(1181,66526963761232),(1182,3473533),(1183,68726658187306),(1184,4722848401019082522671),(1185,68726658039856),(1187,576527279669772336),(1188,125358554357905),(1190,11142297321521979711530),(1191,120410080493661),(1192,1360122824748253222),(1194,1441222253865271343),(1195,21270183481367067735327128900281384994),(1196,175926222979119),(1197,4722884455657577725994),(1198,1585335794821455889),(1199,108205613165563492789141574),(1200,4722803382617142648891),(1202,11142315338119512449038),(1203,4722830383871055749134),(1204,1094477525801844870),(1205,282280554095039643588122443794),(1206,11437526296992653131814),(1207,9298276039463032791218),(1208,576493741612023834),(1209,1657391190573965353),(1210,13423141001),(1211,1288082823433101326),(1212,837771247731761298),(1213,139104596893867),(1214,1089992620221554834),(1215,4722659247634904170513),(1216,130869503854043088608698382),(1217,3514721),(1218,66524816007215),(1219,4362567727),(1220,3416379),(1222,1134987379708313724),(1223,98967590600800),(1224,9298276039463033053394),(1225,4722884429816101527578),(1226,139102919434394),(1227,3481903),(1228,100062000963623),(1229,1396217593001721878),(1230,4464634531777360658488),(1231,199018786103370),(1232,2596455474971368953490505170878530),(1233,16980418780),(1234,12987084357369814777885),(1235,2547999),(1236,576527279736946744),(1237,576529478290440221),(1239,1139536064883155144),(1241,3416445),(1242,3514655),(1244,1121530459983323305),(1245,1116998272918749241),(1246,70374851567638),(1247,16980418748),(1248,1139547611231617208),(1249,869297544769192109),(1250,16309330098),(1251,1139516821147631770),(1253,777502514082242013876017578031),(1254,16643866729),(1255,18136064257745605194104854),(1256,1139547611231699122),(1258,9298280542510085734567),(1259,1139547611231748312),(1261,2031745),(1262,981847947531182163),(1263,1134992872366907451),(1265,837755299443515453),(1266,1134992875118403645),(1267,1612355193964904486),(1268,1139531116543705242),(1269,7718330464),(1270,9298280542510085726375),(1271,128107467563142),(1272,119857237196827),(1274,963849490866233359),(1275,626472924439766858985140256938),(1276,16711983288),(1278,138553096110173),(1279,157233317068817),(1280,123314123386405014953541657),(1281,136351858475181),(1282,846774596816076858),(1283,119311374540934),(1286,4612208486566060326968),(1287,981884780365078567),(1288,1067478468093370536),(1290,76472970675220451356410024),(1292,1094477526070411402),(1294,73146874852003912710742054),(1295,2170465435547780508135207559380998),(1296,113643749955256794804297784),(1298,13872496542762679066649),(1300,1121515066753458342),(1301,1116998267818156087),(1302,549957784193497929607120731413282958934050),(1303,38688024574640084908064782),(1305,9298145413631751454874),(1306,118761685704839),(1307,10035465651651271049224),(1308,1089970077414260850),(1309,13208332681418425950255),(1311,128107534418070),(1312,11806492734451232464944),(1313,11879669898),(1314,133055739748507),(1315,157234122432526),(1316,68916852234211894783967389),(1317,14942159963120948363279),(1318,9335169527061367193780),(1319,864790096045736000),(1320,1000285777286429109445917474850),(1321,9335079442422691348680),(1322,1117027414004408500),(1324,76473487157030168680571050),(1326,139102986403957),(1327,139100838338653),(1328,990912328639144083),(1329,11142090152090762821673),(1330,3481963),(1331,995415378779332754),(1332,11585073225236054728730),(1333,3416427),(1334,73148424797396405465604246),(1335,139104596877450),(1336,411078048925822023393198867443441444667426),(1337,986403780672577675),(1338,1072111387911986405949902807054),(1339,102816283836554),(1340,1139544860908855483),(1341,1711436585058926652),(1342,1026919682631098536),(1343,599221316474133020535635976306),(1344,1094495120404332698),(1345,1657393389530382384),(1346,8389501024),(1347,7084252354570109820987),(1348,2351232),(1349,114362766647431),(1350,120410617782426),(1351,1121530461929758904),(1352,576529478961561660),(1353,118211594076295),(1354,70373106745400),(1355,136352328261805),(1356,7084387452663326171179),(1357,76171514204266814009671880),(1358,4722848400468722704410),(1359,100617260548230),(1362,9150454358654328406176),(1363,576510784042360857),(1364,1117012560865607769),(1365,986394433817034909),(1366,1094477526070542490),(1367,869297544030929050),(1368,1711489367120257131),(1369,9335169527061367455961),(1370,1139547611231781084),(1372,133605831188693),(1373,1094498968963555482),(1374,118211594494102),(1375,100065222246415),(1376,57128644878783260614418486),(1377,8154384215269987958920),(1379,86447494243329625943932975),(1380,15827824379233628250182),(1381,157236001456153),(1382,1094498968359362743),(1383,114362766442567),(1384,12765664862997775466522),(1385,1572993),(1386,1414190210337841178),(1387,563003285842837578),(1388,136351656190009),(1389,73147502307052189104947339),(1390,111833608276130740463616023),(1391,7505387856700126030729720984199195),(1392,1630371791766306890),(1393,70373106712624),(1394,157233317101585),(1395,4722803380417380696086),(1396,9597616150),(1397,10402922518),(1398,32039338462675541940101126),(1399,14020088512500852416604),(1400,102815746965565),(1401,1292563883072307222),(1403,120410617364619),(1404,70375724154928),(1405,28789915670),(1406,68727262240828),(1407,3506368),(1408,70373106712623),(1409,199018785882147),(1410,1288079524898250777),(1411,10552501459652729757722),(1412,869297543829495962),(1413,1139536064882999453),(1414,74055635544825806093287538),(1416,12987084357369814802520),(1417,1000292125770471208420668547106),(1418,1089987120515678387),(1419,1121502422705283248),(1421,118761685926023),(1423,1585337444088905745),(1424,109413756493959),(1426,101167352135848),(1427,576517933821083686),(1428,4722888963655520280626),(1429,4362534959),(1430,2515308503280075497729613917339700),(1431,1612355193965133894),(1432,309521583849251543470790049826),(1436,11585037213481465954351),(1437,851282596369686674),(1438,15638003879),(1440,46),(1442,9298276039463033012434),(1443,1396163716999209010),(1447,869297544366366874),(1448,1121502422503882858),(1449,1441220608355999797),(1450,101167352135815),(1452,9664208945),(1453,1585320401054597185),(1456,1288079527045947421),(1457,133605831123122),(1459,117269494144196338226946082),(1460,74960116241692341310070841),(1465,123616539322239865447612450),(1466,122105197422654854925770786),(1467,968375087236694151),(1468,9335119967121279770802),(1469,9335043405927614472370),(1470,8412701696994047139994),(1471,1139540462862344379),(1475,1486237360156401707),(1480,9298248963432396005392),(1481,102816485294234),(1482,1139544860908806301),(1483,139104060121269),(1485,869295895300276381),(1486,626472924550667999259517182118),(1489,252561531298705554139634548742),(1490,139104597278924),(1491,9335174022963339559112),(1492,120960977551387),(1496,767614100285683728870908674075),(1497,66498742345067554189582476),(1498,16644776141),(1501,8929206035155875692742),(1502,28723388481),(1503,1139544311555875029),(1506,1378133375638200343),(1511,1139547611231781052),(1512,1139516821147566234),(1514,1089975025887764626),(1515,8929066404872709161106),(1517,8929215044004330766538),(1518,14362787863),(1519,118761684885527),(1522,1026942225773822109),(1525,136905573728345),(1526,1121521666105204940),(1527,819718361281486902),(1530,11806492736650255753272),(1531,981904030141407378),(1532,157236001693710),(1533,1139540462862344349),(1534,9335173998771600531624),(1535,1139547609687875765),(1536,8929070911221921120426),(1539,1612416766616059942),(1541,1121523865061097589),(1542,13577348633185682464815),(1544,869297544769216672),(1546,130306826453197),(1549,139104597016748),(1550,1094478076094898330),(1552,100065692762251),(1553,136905573728423),(1554,1089992070801309901),(1556,15089887047994768236578),(1557,13208413748962376736809),(1561,4237315833064303522959802078134545244209348674),(1565,120960977551507),(1566,7674741838959682371724),(1567,1896081971361931352),(1568,819735406262214710),(1569,601707171482019217629267410998),(1571,9297978721614217019446),(1574,11806461196059701379097),(1575,1139516821147680944),(1576,968388282651123847),(1577,9335079442422691332250),(1578,12064621012759039246370),(1579,1103514961828012178),(1580,12212194965348715659298),(1582,1896078671618916402),(1583,53332488683585),(1584,436899747228819481),(1585,9335174003719671251113),(1586,990912328639144093),(1587,75264044968212307621019794),(1588,13355929156955920621615),(1590,76473745663674069051441309),(1592,9335151509361906786461),(1598,16643727447),(1600,134704335896755),(1601,16644751449),(1604,133048558100567),(1606,8929061902373466046630),(1609,1135022565288525917),(1610,819740898048262171),(1613,9298276039463032750258),(1614,869292046204280988),(1615,102258474147863),(1616,102266795671575),(1619,13208386729564038815782),(1620,9150454358654328373421),(1625,101167351849095),(1630,121506840666256),(1635,13651113095330339184727),(1636,117661100073106),(1644,9150404784419448447030),(1645,136903225057464),(1646,12618090910408166268953),(1648,13872528070710125191224),(1649,1099011914909573335),(1650,1094495120471548039),(1651,990912328102273181),(1657,1094477526137757831),(1658,68915671629080378624761991),(1660,76473708765672976156090523),(1661,936859786657513607),(1663,846779546565165203),(1665,120410617364555),(1667,11437499272096421175318),(1668,20771215915288153484462613428554760226),(1669,1094495120404078731),(1671,98967590600810),(1677,837732759723499571),(1678,6845554711),(1679,837769589873303595),(1683,117660226895895),(1684,30239724199959),(1689,1630433370859986986),(1690,828762946549137542),(1691,1116992771199459367),(1693,1396163716999208998),(1694,3367548648892260790728930442054176270729756678),(1697,1441222253865304111),(1698,11806492703664571342873),(1700,139104932503731),(1701,129666223359703027364331542),(1704,13356005718149585920047),(1709,122408351372412926619615298),(1711,2434178864865468816027776591470626),(1712,747805852612901954708832616486),(1713,123315045737123898500644930),(1714,6863017558368784269427),(1717,7627107077052457967525339045756980),(1718,1139547611231649980),(1720,1914089222441812010),(1723,2535600814892773518725530872250402),(1724,14351864159359312551942),(1727,8966135553199758000274),(1729,1135026965348057115),(1730,14351864157160289263626),(1732,1693419988130259000),(1733,950361788171845811),(1739,1121502422705283232),(1743,11806492703664235683857),(1744,869297544769151130),(1745,864744460742484032),(1746,15369650290),(1748,136351925076011),(1752,123314123386407213708361757),(1754,1693423836756484184),(1756,91276150149420264703877134),(1760,837769592356388891),(1764,1139540462795194525),(1766,1135026959979126877),(1770,108203104088588605979025455),(1772,111829881506892948152139803),(1774,113648177466575609580175416),(1776,139104597057717),(1779,12148154512),(1780,869297544030847121),(1784,136347495620631),(1787,1135043453861503065),(1790,65894131933376787627720839),(1791,1135024762163830873),(1792,1121502421430018193),(1803,76473745663672971284644009)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2542921 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23cc05587170f1d 0x414242841b1292 0x14dc53e80e315a6 0x2d04566859d16c6) (w 0x624032806b0a4a 0x3c0258aad03ce 0x2bc0168323006a 0x228a018c27d0062)) (q (w 0x1c8c4ce86fb08f2 0x1ec4288886e806b 0x2417a8c83006a 0x44c21685a30a6e) (w 0x149450c8acd0b3a 0x1413e800f15a6 0x4041508cf30592 0xc8c016803119e6))) (q (q (w 0x1d42016c0af01c6 0x307408980e3001e 0x21c2016c0af005a 0x21e4437887d023e) (w 0x2b4c580403190f6 0x21e4594887c806b 0x1772025cad310f6 0x67452c40ab8aaa)) (q (w 0x30e09e86de815f 0x30a0a0c4971249 0x125c28a40c38276 0xa601482c08277) (w 0x10ea0abc2e51a69 0x10fc62941798016 0x13e453641898726 0x6e417a8028832b)))) (q (q (q (w 0x23c4a4871083a7 0x14d450841d58756 0x84e2dc859a83b3 0x109210ec6111349) (w 0x184c5fa427d800e 0xafe30e8d428513 0x2c42172c61b163d 0x185c00142f18c22)) (q (w 0x61e003818685e7 0xae21a1c61b07ed 0xe6c0c442b98c32 0xd3630786e68313) (w 0xc5a1a9c06915b5 0x183c25b42198432 0xd5630889aa862f 0x2f21acc615128d))) (q (q (w 0xe4c0ea40bd870e 0xd962f08a9a83ab 0x1aa21b9c61f097d 0x178428c437995a6) (w 0x81e10388f08703 0xdb21cdc4af0d75 0xbca1e4c36715a6 0x185435042f38b9a)) (q (w 0x9fe569827e87ef 0x2ff2203c60d1081 0xe540ea441585de 0xe56569850e83ab) (w 0x270a212c3ff07cd 0xcc412c443b9406 0xcc6071817484b3 0x12d61a389bf1429))))) (q (q (q (q (w 0x308a25bc1a50051 0x209c34344bf9902 0x2c9a284c8fd1bfe 0x142e45d88bf13d6) (w 0x143e3db80eb1085 0xb64288c0eb1065 0x146642287b91182 0x21722a9c3451549)) (q (w 0x229c42287b9154e 0x112414085a08aab 0x155e07587d88893 0xad42ddc28d0cd5) (w 0x229441d45dd856e 0xee627183b88bf7 0x184e30b84a70d55 0x2ad230cc6d312a9))) (q (q (w 0x1ec2110cd6d0442 0xcec435461d81d6 0xdba19dc9df0fa2 0x1b840c88c2905be) (w 0x1362255c4ab0db6 0x35230fc4d712fa 0xe7c29f40d587ca 0x6bc04085830836)) (q (w 0x19be20e865b129a 0x1a86398800f0139 0x1a82354c6b10f0d 0x1ac6248849719ca) (w 0x21ec4268a4111c5 0x78e2dc81e28d73 0x210a35dc1f112e1 0x90c2c446e79b82)))) (q (q (q (w 0x1f3c00787d28df7 0x1c8e3d282d905c6 0xc6c18e82790925 0x1cc617b8c1084f3) (w 0x1cd60e681c30a79 0x1f3c0248d850c7d 0x25c11981c502e6 0x26044da800f146e)) (q (w 0x182c3e9864d132e 0x23f404287d90c0a 0x1f2437e8245127a 0x24c01d87e90faa) (w 0x12604283628077 0x1243ed403b8076 0x162a01dc73d0076 0x1261df83c10e66))) (q (q (w 0x78c2f082a10ee1 0x1dda049cd6d1382 0x147443142a18c22 0x2fbc426436390ca) (w 0x11942668504877f 0x23f21e0c6010b36 0x7c44a64505892e 0x18fe04087ea8c23)) (q (w 0x7e2326c3bd08bd 0x111401746918d22 0x24e1108092805f 0x3752110c5bd1059) (w 0x16e423447338a8a 0x1dc649b86a48ea3 0x3c3d8849910e5 0x1dde28a88728eeb)))))) (q (q (q (q (q (w 0x2b2c10a8113089d 0x26d443787b101da 0x3c56986050df2 0x3c437877510e6) (w 0x1dd60078872842b 0x1ac426d809310fd 0x248c35283e70922 0x15a42c084011102)) (q (w 0xf5c11b8563014e 0x6940138a8b0e56 0x215443d81f1011e 0x29942cf87091046) (w 0x502358cad30ef6 0x2ad42fe887f0b46 0x2b4c6d185148283 0x22040a084db001e))) (q (q (w 0xf5c2b185670ad2 0x1f4a0a0c00f10f6 0x21c4089811916fa 0xb1c12d8395153a) (w 0x50420d8cfb0066 0x21ec0f8887910ee 0x1d74384882310aa 0xb43bd8a650b3e)) (q (w 0x23c358800f15a6 0x21c20a0c00f005a 0x2a740898151072a 0x10444a48b6304b6) (w 0x21ec29281410856 0x215443b8ad31046 0x8543ba800f005a 0x50600787f910de)))) (q (q (q (w 0x265c0f888fb0f1d 0x8560078ad30ef6 0x2d04007887b10aa 0x1e3c0898ae4858f) (w 0x1f6423a8776872b 0x136c569859f0e12 0x10b426a8085001e 0xe5453b825b0b2e)) (q (w 0x1d2c57f89b50f1e 0x21e428e8ad310b2 0xb1c5a0802d10fa 0x3c43d886f0282) (w 0x2ec07a816e872b 0xa440428921028a 0xc44388433122a 0x1d2c43c851d072a))) (q (q (w 0x2bfc42c89b50e06 0xaac5a0802d10fa 0x4c3fb886d15a6 0xb1c180878f0ff2) (w 0x3c43d886f0282 0x83462c83da8063 0x1f820a0c52d07de 0x14a428e8a71066e)) (q (w 0x5fc0e181410ac2 0x1a74118872b00a6 0xa4c3bd8a650c16 0x1e6c1f8809a82df) (w 0x1cd40e583eb07b6 0x10d43178a1f0dde 0x96c2c985970a5e 0x79c2ae81f30632))))) (q (q (q (q (w 0x1dec49c816f0302 0x2b8c14988590e96 0x26e1c289070646 0x1e7c0b7c085082d) (w 0x26c46688130387 0x70a04dc60b070a 0x10d438241c3911e 0x1cd40f38a1f0632)) (q (w 0x1dec49c851d12b6 0x1e6c0e5c8590e96 0x182c0e18ae50f22 0xc8c5718293160e) (w 0x1dec5328b03120e 0x4e4583809b133e 0x1dec53284b90226 0x29c40e581c28137))) (q (q (w 0x8044fa852d0712 0x7fc1188563113a 0xa4c191831d03ce 0x2d041558ae3120e) (w 0x2994581860b0d3a 0xf5c0078ad30ef6 0x2b4c155809b0c3e 0x2bfc4da864f0026)) (q (w 0xb400780311682 0x26e0188b410486 0x1e740b7c24102dd 0x26c44688c9101e) (w 0x2d040078ad30c16 0x10a45d2409b8062 0x23f433c88ba8397 0x168c641859f0eba)))) (q (q (q (w 0x3c569841d0396 0x10ac21489af174e 0x1a9426d89a28397 0x3c56981cb1172) (w 0x339c28441cb883a 0x1074208800f15a6 0x1c9c37d8b40841b 0x834118c00f15a6)) (q (w 0x3c569859f0e76 0x72c1188693083a 0x2b4c20e859f0e76 0xb2430c41cb801e) (w 0x94162860b1682 0x3c569804112ea 0x45e5218116841b 0xb12118ca8b0589))) (q (q (w 0x45c0208975004a 0x261c1648323063a 0x1b4c0478b4112b2 0x1060078ad30c16) (w 0x2d0408b8af1130d 0x4e402080308483 0x106018809b0396 0x8c2163c17b00fd)) (q (w 0xb1a019c41b0066 0xcc1ef8041041a 0xc40e5800f0592 0x14003809b011e) (w 0x1b4c4aa8b408067 0x1060078ad30c16 0x1c00280310066 0xe441e78dfc8067))))))) (q (q (q (q (q (q (w 0x23140b7409b800a 0x72e3cd888b1016 0x22a44668cc71131 0x242106c52f0a52) (w 0x1c018800f15a6 0x5ba048c2c9000a 0xc43c988830ff6 0x182c5a08005000e)) (q (w 0x2b4c42c874b041a 0x8c60168033001e 0xb1e3cd811f0f39 0x214446880f082d) (w 0x47e0e582c7023e 0x1ffc442816f0f29 0x2d041188ad3023e 0x14003803116b2))) (q (q (w 0x21643a5820d0c16 0xb4019800f15a6 0x47c40981c2823f 0x1c0188b591682) (w 0x1d2c106860b000a 0xb40078ad310b2 0x96c5aa411f8066 0x352a048c091023e)) (q (w 0x1e5a08fc60511fa 0x1e4c3ca8781097a 0x72e5ac8ae28387 0x1ee417181311181) (w 0xbb40f241319182 0x2b4c00280070062 0x2c4a0f2c033001e 0x30341b984210db6)))) (q (q (q (w 0x1e9c3d984dd130e 0xfcc0f287b70f8a 0xc409888fd0c8a 0x167c39d8005000e) (w 0x2b4c42c874b041a 0x4c66418033001e 0x22ec3df82e306e5 0xc4641813111ba)) (q (w 0xb45a08005000e 0xf9c388843c8263 0x170c4a4841b0482 0xc44f68c23069e) (w 0x2440478005000e 0x9c67980331642 0x74c592802919ea 0x3c01a40278262))) (q (q (w 0x1c02080308123 0x9e01382c9000a 0x1be42f0849119b9 0x1ef43a28a3915fe) (w 0x14dc0cf889b1156 0x3c01381a10a62 0x9e09881d30066 0x57c45a81291125)) (q (w 0x57c44940338c66 0x7960b7860a8263 0x4c2118cd2711e9 0x8c608982310656) (w 0xc3443282430435 0x4c4435421b8dae 0x4c608982310436 0x1cec02f8c6109e1))))) (q (q (q (q (w 0x4c426a84db0b3e 0x320414f809b01fe 0x17a42f285430ab2 0x1c018800f15a6) (w 0x2d0401386a1000a 0x17e592825b1966 0x26e42e86fd1185 0x320426a8231130d)) (q (w 0xf4467d85e307ce 0x4c612d800519b6 0x86e25885590f99 0x191426d83910261) (w 0x178c14f80ff0136 0x17c248821b07a2 0x3c5698cb3164a 0x9c00280070062))) (q (q (w 0xb24020405f9682 0x14003803100be 0x37fc118844e8083 0x90c4c386fd0066) (w 0x42436d40338d42 0x15a427383390322 0x261c1a182db18be 0x21ac43282570486)) (q (w 0x217c43187af0fe6 0x1be439d80d70066 0xd457f859f0136 0x3234071825b1c2e) (w 0x6e417a82c50582 0x14940208199037e 0x1c018800f15a6 0xce5a08027000a)))) (q (q (q (w 0xdbc1b582370449 0x1061648090806b 0x2a4c16284bf0585 0xce019805f8202) (w 0x180a048c04113f1 0x2fb42bb834f09f2 0x4041bb8cf513da 0x33cc0148b25146a)) (q (w 0x244019802703a6 0x172019cb410082 0xffc00483f918e2 0xbbc17a85df07be) (w 0x85420e805f18a2 0x2b4c42a88fd0c8a 0x12bc24888731682 0xc443b8a3517da))) (q (q (w 0x3c43d8005000e 0x31443c740098066 0x23f41ef841d084e 0x1494004803906ee) (w 0x1244080887315a6 0x3c43b8a3517da 0x1400380330062 0xce0808a928013)) (q (w 0x28b201cc9911635 0x174c0c740418db6 0x1f8202ec2dd05c2 0x167c3ae872319c2) (w 0x17e3f385a50c2a 0x7c44b2894d09fd 0x292c32d81a28123 0x8fc31481910cfe)))))) (q (q (q (q (q (w 0x7c46a880910476 0x263437e87f88123 0x1ee449688c081af 0x35dc2ba40ff908a) (w 0x236a098c57f0b02 0x3ac38b418f92ce 0x23a45e887c303ce 0x3c427818f0c1e)) (q (w 0x33c41a8245010a 0x172453f418f8f3e 0x1f0c31f80a28347 0x94c17c81e10aa6) (w 0x3c42782c91472 0x2faa051c1a31bd2 0x136c18e8645054a 0x64410084d503fe))) (q (q (w 0x5d45828a4b1162 0x20d4466888f1026 0x1f0c07588bf0c36 0x186c544800f109e) (w 0xb3416a88e7117e 0x186c28882c905b2 0x28c0bb88bf0fca 0x9dc069818f0f86)) (q (w 0x213c00580ad019e 0x236a051c25b001e 0x18d415b818f835e 0x3c42788350ce2) (w 0x182c0c7863c8347 0x20d41bd823701d6 0xa1c14c8bd5109e 0x22fa051c00f0146)))) (q (q (q (w 0x1f0c051818f8c36 0x3ac0d181708147 0x3c12d884f0f86 0x2bca051c0a30226) (w 0x68e075892f05b2 0x213a0dcc60d1355 0x74e3e1800f0aae 0x74a100cd970925)) (q (w 0x244447a41d3831e 0x2c143f28345042b 0x3ac051860b0cee 0x22c43e1800f109e) (w 0x29e40ea89ae8437 0x271c04a8b0d0186 0x17da04ac8cf068e 0x15a41a989b3129e))) (q (q (w 0xd044708a7710b2 0x23a4575831b0646 0x28c0c7821b012a 0x1e7c007884f01d6) (w 0x1f0c41a81d3010a 0xc8c54888e0812b 0x23a457584ef0636 0x2bac4e340c38c36)) (q (w 0x22fc3f2861b0186 0x3ac3cf809502ee 0x213c41a81d3010a 0x2563e180a3001e) (w 0x1902051cb0d0c01 0x2a9c3e140c38c4a 0x219c0c7800f109e 0x23ea0e9c8b1012a))))) (q (q (q (q (w 0x19cc4cb88e103e2 0x20d4075808502ea 0x254433800f109e 0x5dc38580a283ab) (w 0x242051c4fd06b6 0x1f9405188e9065e 0x29944c481190242 0x1dec42c88f5132e)) (q (w 0x223c40980eb031e 0x7c4007884f119a 0x20d40ea879f11c2 0x1f0c0e9809510ce) (w 0x2b4c5808834812b 0x1f0c04a887d05c6 0xf9427e8ce68147 0x1b7c3f2886711d2))) (q (q (w 0x6c419b83270672 0x213c45084ab0012 0x322425286c90686 0x245c16d8491093e) (w 0x2c044c386450b3e 0x233444788130486 0x21f43e18ad3106a 0x63e05188e7012a)) (q (w 0x6944748b9d0c01 0x17c442783230592 0x245c1b6836f143a 0x2b4c30586d310fa) (w 0x6c61808835012a 0x240f38cff02ad 0x136c01481a50e56 0x20d4191887d0486)))) (q (q (q (w 0x219a0abc09515a6 0xb2442781570362 0x90c5808987122e 0x21f43e18ad3106a) (w 0x136c05188e7012a 0xb4458040a3831e 0x254569887d106a 0x12dc4a841578f86)) (q (w 0x63e193820510ce 0x108447386e10c62 0xb6c26e84df132e 0x23f416482df05c6) (w 0x2c044c386450ef6 0x20d4466888f1026 0x22c404a887d15a6 0xd0c0c784aa8363))) (q (q (w 0xb2416d89970d92 0x2c044c3877b0b3e 0x233444788130486 0x25443e8ad3106a) (w 0x129c47384a5093e 0x28c3e181b11912 0x2b8a04ac157109e 0x22fa051c23d05be)) (q (w 0xc141594095812a 0x182c35780eb11ea 0x63e26d804c82af 0xcd457e82951529) (w 0xc1441941b19852 0xd9c56988f5152a 0x2b4c2e78a9483a7 0xf5c56f41d586ce)))))))) (q (q (q (q (q (q (q (w 0x13f421684d70437 0x2ac418e422580ce 0x15841eb81e709ae 0x1caa118c56915c2) (w 0x1dec49c8ca70afe 0x95e00786488483 0x2bf213bcc0d1681 0x16f414442958b4a)) (q (w 0xb1e3ab8430854b 0x2a52166c24f0c65 0x2d0216acad30b7a 0x46c3db42df930e) (w 0x137426f87fc85db 0xcbe0f8895685df 0x99c12e82650121 0x1dec197869d14ca))) (q (q (w 0x98c04a40918c16 0x11342cc8a7884c7 0xd4e4cc840284cb 0x164a1b6c61b1089) (w 0x1d04419874d077e 0x164c30d89ea872b 0xdb415986a70e96 0x271c12d8095072a)) (q (w 0x25ec2d1800f17ba 0x2bc108837b0592 0x1ee21cac00f068e 0x266435b43d18c36) (w 0x2f7447a836d0c36 0xe540898b41001e 0x2bc108837b0592 0x32a2057c347001e)))) (q (q (q (w 0x3c4bd82110b72 0x8645524395868e 0xd1c007837d06fe 0x2846544219833a) (w 0xd1c0078b7f1ada 0x20dc42240a1832e 0x191446043f18c8a 0x32f405043f187e2)) (q (w 0x2abc10c8c4f04a2 0x1db2050c0af072a 0x65c0ce82fd04ca 0xe5418c80a1155e) (w 0x2860078347015e 0x2841a385b91835 0x7fc0058286815f 0x3c2e28c011012))) (q (q (w 0x86605780a1068e 0x12d463181db1371 0x11a20edc0a10432 0x76e10c81db0532) (w 0x31623880c501bd 0x318a06fc2f70551 0x31406f84b5193a 0xc6c18c820102b2)) (q (w 0xd1c4df821903b6 0xd1c40440c58142 0x7fa0edc0a101bf 0x30040ed8c570016) (w 0x2bc0628a7917fe 0x2be0508347001e 0x136c062c6450a31 0xd1c10a825b05d2))))) (q (q (q (q (w 0x3c5ee800f13b6 0x1f620edc0af1906 0x3c0578bdd13b6 0x22ec2a280fe8403) (w 0x3fe4ed88c11332 0xfa10cc00f07e1 0x106c0e183af04a6 0xffc2068405182a)) (q (w 0x136c5bf857b0722 0x21460d85230432 0x320c1a382010102 0x2840ed84b513b6) (w 0x3c04e80af1682 0xd1c5ee821504b6 0xfe00780af13b6 0x248a050c00f17b9))) (q (q (w 0x3ec1fe40af8c2e 0x70e42289990f2e 0x76e5a0861b0bf1 0x22f2100c61b0f2d) (w 0x1d7c60042158c36 0x276c1a385b706fe 0x2b4c00781db0e7a 0x14941e0421983ce)) (q (w 0x2f3c6b6840902b2 0x2f442db8c010b72 0x3c39e89db068e 0x8640f3815995a6) (w 0x3c55241db83b6 0x315c0058a428433 0x3c41485b71802 0xa12132c75f15a6)))) (q (q (q (w 0x276c3af82650b6e 0x99639e8ad3001e 0x3c404e8bed0911 0x158439786af0566) (w 0x25e406982130a36 0x159c0ec81590cfa 0x35b45e789bf0812 0x85414c82c904b6)) (q (w 0xf4417c800f06da 0x12220accad313b6 0x12d4498897b0bbe 0xa1c58a803f13ee) (w 0x276c17c8159050a 0xa641bf81db001e 0x1cf41328ad306f6 0xa14069876c82b3))) (q (q (w 0x276c39e83471676 0x56414d8ad3001e 0x5664b7809481a7 0x29320ecc5a10129) (w 0x23ec3ce42158b1a 0x199430d899884cb 0x3c1b681db01d6 0x21720edc3d115a6)) (q (w 0x186c3ed42858c36 0xa6e0078ca08533 0x802154c61b131d 0x94c1544201810a) (w 0x2812128cad304a2 0x3ac35b81130232 0x5dc16483d10532 0x3c1b6837f06f6)))))) (q (q (q (q (q (w 0x3ac4e7425395a6 0xa6408c826707a2 0xc8c1a3835b050a 0x26644e8809504a6) (w 0x3c1b680d30a4a 0x3040ed820104a2 0x186c56989db0e7a 0x34e2e08de08183)) (q (w 0x76e1878afb0d79 0x252100cc9b0129 0x3045a042518b3a 0x5d2129ca890183) (w 0x30457442858102 0xaa6060860a8533 0x21ea174c0c10fb1 0x2be217bc881052a))) (q (q (w 0x30430242f98182 0xdb659788628633 0x19121bfcc070bd1 0x30425386ab14be) (w 0xf062228094872b 0x25213ac2750129 0x25a404a43d18b36 0xdbe060836e87e3)) (q (w 0x1142143c58d050d 0x30449143fd8b1a 0x100e060851487ff 0x1762202c5b90129) (w 0x3042ed44358182 0x113606085d4888b 0x252228c0c10bad 0x110c04a44418882)))) (q (q (q (w 0x112e22580948887 0x1622234c5990129 0x3042c344718182 0x124e06085f288eb) (w 0x17d2255c0c10a2d 0xa0404a44af8182 0xdae060836a8503 0x25225bc0c10b15)) (q (w 0x163452a44bf9502 0x13fe0608a2089e3 0x252284c0c10c89 0x2d1404a45119576) (w 0x145e06088328a2b 0x1bfa28dc0c115cd 0x3043ad45238182 0x154e2c68bba8a63))) (q (q (w 0x167a2abcbbf0129 0x30441c45598182 0x15d606087408abb 0x1dea2bbc0c110b1) (w 0x30444945878182 0x162e55c80948b13 0x30ca2ccc0c111e9 0x23b404a459b8182)) (q (w 0x167e2c68bda8b3b 0x2aca1d3c58d074d 0x1c8404a45a18b1a 0x14362c6850c8b73) (w 0x2522e0c0c1145d 0x1634333456f8ade 0xd761ae80948b87 0xd922e2c0c111f9))))) (q (q (q (q (w 0x310c04a43658b1a 0x174e2c68a448b93 0x27522eac0c1121d 0x30448a45d78b1a) (w 0x176e4e880948bb3 0x2522f1c58d1721 0x338c04a45f199ca 0xf8e1f180948be7)) (q (w 0x2522fac0c10d49 0x30449645f7979e 0x14862c685208bf3 0x2522fec58d19f1) (w 0x30449946059a16 0x18360608d448c17 0x250202bc0570129 0x304483460f8182))) (q (q (w 0x185e6b680948c2b 0x25230ccc6d0129 0x3046b5461b9afe 0x1906060872a8c7f) (w 0x36d2322c0c112c1 0x3044b346498182 0x131e06084c68ccb 0x367a333c0c112e1)) (q (w 0x3044bf46738182 0x12f606084bc8cf3 0x377233ec58d1801 0x3044c9467f8182) (w 0x1a9606089a08d27 0x26a22bec58d0af9 0x163413f46b18182 0xe060800284ff)))) (q (q (q (w 0x26f20d9c1b30129 0x3041ab46bd8182 0xdde2c6837686af 0x252289c58d0a25) (w 0x30432d432d865a 0x1b3e06086ce8cb7 0x2520b6c16d0129 0x3043b741f783ee)) (q (w 0xe062c683808daf 0x105a36fc6f50129 0x30457144178182 0x1bfe0608a748deb) (w 0x252109c2130129 0x304482470593ae 0x14606080508e2f 0x91a390c0c1154d))) (q (q (w 0x30444e42478182 0xee606083b88e47 0x4ea395c58d1849 0x304227413b8182) (w 0x11ee060847a889f 0x252237c0c108dd 0x16343b2402d805a 0x50e06081428e5f)) (q (w 0x2f5a025c58d0095 0x16341d1473d8b1a 0x3042c6850a8747 0x1ca606087288a17) (w 0x1b023a0c9c50129 0x30412c46c18b1a 0x6562c6819484b3 0x19ba30fc58d0c3d))))))) (q (q (q (q (q (q (w 0x9e404a466f8182 0x192e060864a84f3 0x2a723a2c0c11529 0x3043e5475b8182) (w 0x1aae06086aa8ebf 0x9ea28cc0c10a31 0x78c04a427b8182 0x1556060855483c7)) (q (w 0x122224c4490129 0x30435c40498182 0x28e06080a28d73 0x2520f2c0c103c9) (w 0x30435d47518ea2 0x1d9606087708d77 0x8320e5c0c10395 0x24c04a420d8b1a))) (q (q (w 0x5be060816e8127 0xd237dc0c10df5 0x163458a40358182 0xe601c80948edb) (w 0x47e060858d023d 0x2520abc0c102ad 0x30402d402f805e 0x6c606081b080b7)) (q (w 0x902282c0c10a09 0x30419742418182 0x2460608090865f 0x252060c0c10189) (w 0x26c439409581a6 0x3162fa88c28137 0x1142069c5590ed1 0x18541bc458d8b4a)))) (q (q (q (w 0x1dbe133851686f3 0x1dc62c3851d1ae1 0x1dde45384971165 0x98441582970e51) (w 0x1f9a3bdc2a90c76 0x329a1fac8c107ea 0x120c23a47938a8a 0x66420a448388e2)) (q (w 0x218c6ea883a882b 0x10840a9479f90ca 0x1e9626d850882a7 0x115a3d4cdd51079) (w 0x1ea443d47ab8eaa 0x99c3ad47a990f2 0x1ed628488448f67 0x1ed23e1c35510a5))) (q (q (w 0x21123dac49109b6 0x2b6441647cb86aa 0x2dfa3e6c8510922 0x2dea3e8c34716f2) (w 0x2fb45ff84c5050e 0xc8c4c347d59092 0xa1c3e8883d0faa 0x2fb45ff8b41098a)) (q (w 0x138c28444c59092 0x1ed424884c51086 0x21143e187cf108a 0x14223e1c7cf0922) (w 0x12440dc47d18922 0x20320dcc8510f9e 0xd1c53c84f1053e 0x1320dcc1b910a6))))) (q (q (q (q (w 0x20f442884910b7a 0x6e441e87cd10a6 0x1363da87c3108a 0x1dc42af81f507d5) (w 0x161c532884b077e 0x20fc42387fd0dd2 0x21341d884910b8a 0xe742358ba48373)) (q (w 0x16842b38bb50372 0x136c27184ed09d2 0x21241aa850910a6 0x2114026883b0922) (w 0x10b4218404d8f9e 0xf7c3aa84d3077e 0x13a44218421071e 0x17143a684db09c6))) (q (q (w 0x211c2ba83550a12 0x1f3c4228491107e 0x1345f683e90b9a 0x2f742cc404d9092) (w 0x20ec3e781190373 0x185214fc04d007e 0x160430183eb8646 0xefc1eb855f0ace)) (q (w 0x21245d383930b3e 0x161c532884d0e56 0x18c419b86148863 0xdcc17082dd02a6) (w 0x10846d8843110a2 0x211c1ff829f107a 0x134248883f0fde 0x138c42184e909b6)))) (q (q (q (w 0x1564384404d8f9e 0x21143e8804d053f 0x1f3c24887ca809b 0x15d2026c04d10a6) (w 0xc6a0e0c1c10dee 0x31c070829d853a 0x118c026813902c6 0x12441108850818f)) (q (w 0x2745ee844e8443 0x8842008bec866f 0xd24429857102c2 0x118c0638351068a) (w 0x4e44248ce718ca 0x124419b87a5009a 0x31e0268139108a 0x49c0b9805315a1))) (q (q (w 0x14241d982ef0c42 0x70407a80f91276 0x58618c8703136a 0x2ed403d8bff1765) (w 0x18021a4c351072e 0x5a423680e1054e 0x5a602683510d9a 0x56e1a8815b0539)) (q (w 0x44c2cc80e30d09 0x3741d1815b02c6 0x31c259816906a2 0x180423584f1009a) (w 0x37626d804d06a2 0x136c06e834917d9 0x12f404e804d1092 0x211406388430f5a)))))) (q (q (q (q (q (w 0x37642284910a12 0x180c5ff840d1765 0xd445f684ad0a02 0xa9c0ce807c82b7) (w 0x2ed43da860109e2 0x21241a880dd02b6 0x1eb425e809d009a 0x311c42280c71086)) (q (w 0x211424880c71086 0x31e3e8884480fb 0xdf41648a5d0ab9 0x10206ec49106b6) (w 0xa542a7857304c2 0xc8c2498b311256 0x20fc3f7884706fa 0x139c22682c9039a))) (q (q (w 0x214c66c882d09d6 0x124441e80c701ba 0x1d744288845009a 0x15d43a685590ed2) (w 0x1244495884a8083 0x1112063c8510b9e 0xd9c3ae88510b7a 0x1bd20adc5590922)) (q (w 0x173c370832716e6 0x58e2d385a903aa 0xeec0b180c70ab9 0x2d6c28483f302b6) (w 0x21442ac87090082 0x124441f87ef108e 0x1ed403e883b108a 0x1f655f82e88083)))) (q (q (q (w 0x210a063c32b0e89 0xd1413c415b84f6 0x17442cd416982ee 0x17d415085090842) (w 0x34220eac5590ed2 0x11c40e6c3bb039a 0x1bd41a1847503aa 0x7562ac873b0c2a)) (q (w 0x199213cc1190d25 0x24e42c3429d810a 0xd161fa88b2854f 0x18aa1a4c74510a9) (w 0xac415a80b70522 0xacc0da82b086fb 0x56e0ad883a836b 0x121a1d1c49707ed))) (q (q (w 0xf4e0528c3d07a6 0x98c19680cb00ad 0x1814521432d8ade 0xb242de8c4f063a) (w 0x1c1c28a884503be 0x168c2488bed10a2 0x1444424832d0be6 0x135426d8a8d0a4a)) (q (w 0xa041e081030782 0x2124292832d04c6 0x5c461f867083bf 0x168c10988511096) (w 0x17cc2ce849101c6 0xf0424784d50226 0x214c494821c87eb 0x13543e7811307ea))))) (q (q (q (q (w 0xf0424780e318ca 0xcb42ce88450922 0x38c54943f59092 0x100c384866d02e2) (w 0x4f42e485f10922 0xcb41e081df0226 0x77e42284db1092 0xfd409e83ad0b91)) (q (w 0x212419681df09aa 0x212a0efc5250782 0x213468f85690ee2 0x13ec6738853103e) (w 0xf6a1fac3df009a 0xefc3b8855f03ea 0x118c632883b1096 0x15a425c804d073a))) (q (q (w 0x29ac26d8849109a 0x10843fe86e90aee 0x171428483f309ce 0x20fc42388450922) (w 0x1dc45c3855e881b 0x15a4426884b077e 0x211c1d887fd0dd2 0xfcc206884d107e)) (q (w 0x139c2bb8a6b0b8a 0x21143a188430a12 0x11742ec43b18922 0x10cc163440d885e) (w 0xefc20684f30db6 0x52441f88470842 0x171428483f3009a 0x15d43a688450922)))) (q (q (q (w 0x21245f6809d0b9a 0xeec1d042c78762 0x8621980208743 0xec60bb84270f15) (w 0x136c2e2804d01ba 0x214c16388510a12 0x124442188450e86 0xeec0b1873e81bb)) (q (w 0x1ac42ae81c90412 0x1eb42de86cf189a 0x1b2442880dd107a 0x1714163874309be) (w 0x124442185090ab2 0x52441f87ef108e 0x13ca06ec845009a 0x16f427f86b10776))) (q (q (w 0x52441f88470442 0xfcc2ba8913009a 0x124442285090b8a 0x13402083b110a2) (w 0x171416380dd0972 0x12c2020c491108a 0x37602083970722 0x117422a83bf0b21)) (q (w 0x52441f884709e6 0x12e4020804d07d2 0x1d3424888450a12 0x12442e284210aea) (w 0x2ed40204163908a 0x1d3425d86f08443 0x15d4391842309ba 0x211c1df85c50a12))))))))) (q (q (q (q (q (q (q (q (w 0x207c68f884d107e 0x1c8a163c5cd07d2 0xf5c4268d1f077e 0x347c3b843b1903e) (w 0x103c4258567109a 0x1e2c03d841d0762 0x210c1108491058e 0x214c026850102c6)) (q (w 0x17144228041103e 0x157a03dc8450922 0x15dc53585d90976 0x168c26288430a12) (w 0x2e541df884d0ace 0x180c06e8491108a 0x134280807b06a2 0x1045da804110a6))) (q (q (w 0x17ac1fa8040809b 0x124402687431086 0x177c2784041908a 0x1ee6238844809b) (w 0xdaa06ec74d0ae9 0x11f418c416385a6 0xb1e17b887e8443 0xbde19d8a871101)) (q (w 0x9e2069c0d314f5 0x17fc1ad87df0646 0x1dc213cc5350a6e 0xb240a143b18ad2) (w 0x68416f8a4e87d3 0x2d021fac19f0336 0x362c6d2440f9656 0x293a211c1a10e82)))) (q (q (q (w 0x67c0d0819b0c2a 0xb4c24b8372885f 0x54e0a985f48863 0x10ba1bbc10106ed) (w 0xfd2217cb410486 0x10ba1fac9bf0646 0x293c1fa881d0656 0x21840cf81a10336)) (q (w 0x10be51a82f287eb 0x12442f388d316d2 0x22e429985370a12 0x66c5278b2b0592) (w 0x118e5a0819f0342 0x17bc37d81cd08e9 0x22e444488070a4e 0x293c59589870486))) (q (q (w 0x1cec0cf81a10336 0x7362318b410ab2 0x136c0e6860711ad 0x2d044c3832308c6) (w 0x66c52785350a6e 0x113a0e6c19f0342 0x73433a849901da 0x22ac27787df0272)) (q (w 0x22e44d1881d09c2 0x67c0cd83f509b6 0x1ba076c7bd0342 0x66c0d084910bc2) (w 0x22e428481cd033e 0x9e4211406f81da 0x3c25a88611092 0x66c0d0819f00de))))) (q (q (q (q (w 0x1e1c11d837c81db 0x2bbc4b981af0ba2 0x232c5a083170ad2 0x12442f088d3118e) (w 0x212440385270a12 0x66c076881d001e 0x1bc18081a1033e 0x1abc2ac87690e76)) (q (w 0x207427081cd8552 0x6840cf819b01da 0xb2416c871a84f3 0x96c3de85bf0a2e) (w 0x73427787df1556 0x3c42482791156 0x66c076881d00de 0x2d020e6c1a1033e))) (q (q (w 0x108c463851d1aa2 0x218440e893d14ca 0x3c0cf81cd01da 0x232c0cd81a100de) (w 0x3b6122829c80df 0x106a037c06f1171 0x250a0cdc08d1292 0x230c45e88730486)) (q (w 0x11943458ba50006 0x10a42158b4108ce 0x3c20d841d1292 0x38c14c806f146a) (w 0x38c174419f8902 0xb2433c41a18102 0x3c3fc80111a6a 0x9e604282e8839b)))) (q (q (q (w 0x2cf416080291901 0x1e842f28cdb0bd2 0xb2413c878105c6 0x23cc24080e30dea) (w 0x9e43c74299801e 0x106c5a08299053b 0x3c071819f0342 0x686007829c833f)) (q (w 0x51c14cc1290991 0xc7214ec7950f1a 0x68413c829d07d6 0x7341f2806b00d2) (w 0x3c2168b4111e6 0xb8c3a241a187ae 0xa6614c8908839b 0x28d406680e30341))) (q (q (w 0x1fe20d0c19f0902 0x28d400780cd081e 0x373214ec2c90902 0x28342498a850ad2) (w 0x360c28181670646 0x19b44d9817103a2 0x168c01a86c90d96 0x176c12885710af2)) (q (w 0x1b0434540358882 0xbd40068035074e 0x149419082c91452 0xe9c0ac400d80de) (w 0x78417f8043172e 0x2a5c2bd8255014e 0x21c414c8854806b 0xc84007842d001a)))))) (q (q (q (q (q (w 0x3c2088525006a 0xf8404683d7146a 0x36034806107ca 0x3201acb2b10a9) (w 0xaf424080cd01c6 0x67c14e81a10576 0x360cf829d00d6 0x22ec3dc87270951)) (q (w 0xc5d288c110e6 0x154c360872f08ca 0x2caa030ca35001e 0x230443987b905c6) (w 0x2aa035c00f0006 0x1ac2f285e908d2 0x28d40308441073a 0xf841f2806f1682))) (q (q (w 0x340cf8481019a 0x120451a800d1a6a 0x320c23c400d819a 0x9c35085750dee) (w 0x10b407181050012 0x66a006c00d019a 0x2ea42cc406180de 0x342428cc880d7)) (q (w 0x37543ce400d819a 0xa1a055c78b0f36 0x1cf453b81ff033a 0x5664ff879c820b) (w 0x5d404289430f45 0x3b446c419b84a6 0x23cc0cd884d0f3a 0xcec42a419b9682)))) (q (q (q (w 0x91431c419f85ee 0x21343ce88d9035e 0x74600681068343 0x17d2128c0e30509) (w 0x2d041a9806b09b6 0x94420d841d1292 0x340718319136a 0x1bc0e88485087e)) (q (w 0x176460587a080d7 0x2ac28e87930a86 0x15d438f80ed0f3a 0x1abc0d7899b035e) (w 0x9e43cd40ab8552 0x944055807c84a3 0x120421680e31682 0xa4405d814480fb))) (q (q (w 0x17642cb8adf009e 0xefc00982e90b32 0x1fbc41f87f1109a 0x15dc53585750e9a) (w 0xf04006807c8157 0x2b7c3d9407d83a2 0x1bcc36e87f50a3a 0x179416c8d3684ab)) (q (w 0xb240d785a30f7e 0x99c68382b70b2a 0x941ea85430f3e 0x29ac0828b4104aa) (w 0x2ac357871f0e9a 0x252415485750aee 0x33421680e300fa 0x13441eb84850902))))) (q (q (q (q (w 0xf9421f83df073a 0x7441e0800d00d6 0xa6441d406b80de 0x334610407d9086) (w 0x99c62e40ab801a 0x1b743fa851d0aea 0x1d8455442558de6 0x2e943458d830b8a)) (q (w 0x106c20e85990aaa 0x1fc213cc0e30056 0x2ac1f3827904aa 0x33436083a7085a) (w 0x12142a98465072e 0x340e8806b0902 0x1664089810484ab 0x95400680cd01c6))) (q (q (w 0x41600680cd1842 0x2243c886eb0bb9 0x1145a08abf010a 0x2443d142558602) (w 0x1e443cc87850f3a 0x94c0a342798f1a 0x51e03580e31682 0x4417480851681)) (q (w 0xadc25082b48023 0x2140d787910f02 0xba4357804f157e 0x2d0412882a90b32) (w 0x51c18080110026 0x2ac00680cd01c6 0x2b0418e4011820a 0x210c422807d0986)))) (q (q (q (w 0xa3442b866a80fb 0xadc15a863d0612 0x13c03e81af129a 0x1c0c34e86af0226) (w 0xc64154859905d2 0xde203ec013085a 0x11a419183750d16 0x8dc190831d04b6)) (q (w 0x44c2648170828f 0x22b414c8863028e 0xfec053823700fa 0xf9c5a083910802) (w 0xac628811707ae 0x3421680e3004a 0x2524055806b0902 0x74408284410022))) (q (q (w 0x1b7c3fa401180de 0x20042cc86bd0226 0x1ac06680e30022 0x299a008c1050156) (w 0xd1443440258996 0x217412286108057 0x211445e87971176 0x1ae15485f50d3a)) (q (w 0xe7203ec22102aa 0x1bc4d740ab80de 0x4160378bec819b 0x23e208bc06f174d) (w 0x1bc5f2414780de 0x9460378b0a83a3 0x1df20a8c06f02a1 0x1bc529428580de))))))) (q (q (q (q (q (q (w 0xa760378c528533 0xf8a15dc06f18cd 0x1bc67a42bd80de 0xbd603783c68583) (w 0x186202bc06f00ad 0x1bc53e42f780de 0xc260378b7c85ff 0x16120b2c06f02c9)) (q (w 0x1bc524433b80de 0xd4e0378948868b 0x27a1bac06f0735 0x1bc0ca409f80de) (w 0x35603780d4832b 0xcb20b4c06f02d1 0x11746af406f80de 0x2bf406987450c2a))) (q (q (w 0x43c3268110865b 0x11fc503437987e6 0x21ec007884c86fb 0x1c4c33b816f17f2) (w 0x135c44f84db05ca 0x203c44684d90782 0x534038416f9192 0x193c4da809702e6)) (q (w 0x1b84323831900e3 0x11c4296856d0ad6 0x126122804908b2 0x7c05a80c30389) (w 0x5d40b9809902fe 0x19dc32889810466 0x12ac02487470d3a 0x7e14f82450ef2)))) (q (q (q (w 0x42c03886430079 0x11c425b820f039e 0x2640ba87790956 0x26d44c1873b012e) (w 0x91434d891d0c9e 0x7143218070807b 0x5d43bc84ab0216 0x193c04c89b51306)) (q (w 0x8cc47d81eb0632 0xe34000838b007a 0x1c8a000c245003e 0xe241c28b4103e2) (w 0xe0c51d401f90ae 0x209444582a70712 0x12606e8596807b 0x1c601e802d107d))) (q (q (w 0x7e038801f1119 0x7c1c383890091 0x126194826c803f 0x15d412d871f12bd) (w 0xa442b4071803e 0x185437a83050592 0x15040d2801f10da 0x20fc00785750e3e)) (q (w 0x222c1c18389007a 0x7c1158824803f 0x150408082f31122 0x1664110871f1106) (w 0xe241c1857505d2 0x221c01e883f070e 0x222c03880e31116 0xf441f83890706))))) (q (q (q (q (w 0xf635a8722803f 0x1c63dc80eb0b31 0x25e29d848b0b2d 0x4fa04cc2e30f8d) (w 0x142205ac4d71876 0x2f423c40c3894e 0x34ec02785ba81bb 0x1abc38a8bf9056e)) (q (w 0x2172085c01f0cee 0x21cc3cb88c3059a 0x53625e87b0827f 0x54a063c2d1018d) (w 0xcf42718153803e 0x2cb20e2c249049a 0x83e00f84df09ba 0x42a122c5bd1655))) (q (q (w 0xaa437a80890456 0x2e8a085c0fb05d2 0x12540278123003a 0x70417485990442) (w 0x1132115c01f0866 0x9b62a5853b076a 0xffa14fc3e90e89 0x269c0b842cd8932)) (q (w 0x149413143298566 0x71c18540cf819e 0x1b4c31d83c906d6 0x7c0f28b408617) (w 0xa441dd820e86d7 0x10d4222840305e2 0x19c433689130e12 0xe0e0b8851b0652)))) (q (q (q (w 0x189a1c2c01f143d 0x7c3164387803e 0xe2e00f862e8713 0xe3a1c6c01f09e5) (w 0x7c36d438f803e 0xe7600f87fc8737 0x18821d3c01f0dc1 0x7c31243b5803e)) (q (w 0xf5600f859a878f 0x356a1f0c01f0d1d 0x7c69e43e3803e 0xfa600f8d6287cf) (w 0x36121f5c01f1495 0x7c38743f5803e 0x100600f8d7887f7 0x36c20d3c01f034d))) (q (q (w 0x7c097440f803e 0x104600f866a825f 0x1a92095c01f0255 0x7c20b4423803e) (w 0x10d600f8a00882f 0x142226c01f08bd 0x7c3614051803e 0x114e00f845288b3)) (q (w 0x22a1dcc01f0771 0x7c0f2408b803e 0x17600f805c83cb 0x512098c01f0261) (w 0x7c0484145803e 0x117e00f8d088123 0xcba177c01f05dd 0x7c0ea432f803e)))))) (q (q (q (q (q (w 0x58600f816083ab 0x145a00fc01f06f1 0xa8c026437984b6 0xa8e007843a809b) (w 0x221dc0890715 0x1e3c43d8873010a 0x272c0cf89868003 0x96c640827506e2)) (q (w 0x142bb8989153e 0x4dc266800d005a 0x291a1b8cb41001e 0x21543e9825384a6) (w 0x1f743e481e488c7 0x1fcc0f244678f06 0x119c129878d10be 0xf220f2cb4108c6))) (q (q (w 0x1a740b982539b72 0x2bfc15489b50da6 0x136c6d185088793 0xf9425f86a109ae) (w 0x3c439800f005a 0x29c10881fc88c7 0x18403983cb00da 0x1ce1f2808d06a6)) (q (w 0xb240018c230589 0x2a7c64086f5027e 0x118c006800516b2 0x1cc26b84fd001e) (w 0xb41f284d90886 0x3c04081e480e7 0x87c03640a7805a 0x9d41b0897b0446)))) (q (q (q (w 0x3c0028a9f1902 0xf9426c800d005a 0x3404680a6801b 0x110c1c880730a0e) (w 0x361f284d709b2 0xd343ce816f1179 0x2345ac85c102be 0xf9426b84db0102)) (q (w 0xebc20d40739682 0x54406a819f00e6 0xb4002800d057a 0x3c1f28463097e) (w 0x22f43ad885c801b 0x96c28382130006 0xe4c2928b4103b2 0x92c08980050722))) (q (q (w 0x341b8800b026e 0xd344324073805a 0x2202053c85510d6 0x1b243b484af057e) (w 0x96c053830d126a 0x2d041e881d90b46 0x92c26d81130a4a 0x1cc14c819f0016)) (q (w 0xb4007837107ca 0xb7a006c00d026e 0x21ea039c00f033e 0x1cc42a800f0d76) (w 0x44c007819f1682 0x136400885c280e7 0x341f2800b000a 0x29a039c073014f))))) (q (q (q (q (w 0x23434b413f826e 0x4fc039416f8102 0x4213887280e7 0x2d0432580018f1e) (w 0x200c45b836a827f 0x67e00188730f2e 0xc8c18e81fb013e 0x3c0228005027e)) (q (w 0x22ec12186a8813f 0x21cc39388c113d6 0xea41be83810006 0x3c04f8061073e) (w 0x440028a9f1682 0xf9426b8a73087e 0x340398513027a 0x1234082819e80e7))) (q (q (w 0x624008833b00c2 0x144c09e8a73132a 0x3400783e5000a 0x27e053807380e6) (w 0xea438883cd090d 0x9ca053c5d3019a 0x44c18c85c3136a 0x340058005013e)) (q (w 0x15a40ea400d80e6 0x43d187850f32 0x66c0e181a1084e 0xf94022800b0c3e) (w 0x11cc5a088f3001a 0xdac3c5407381f6 0x27e41e87ef108e 0x1e2a039c00d00e6)))) (q (q (q (w 0x72a09fc84505ca 0x2d0400082e50c12 0x8c2000c3191306 0x1e743cd82790a3a) (w 0x136c09f80010f46 0xc644c18b4109ae 0x15dc53585590ed2 0x114039809d097e)) (q (w 0x106a000c00d07ca 0x1194008833b078a 0xd5a039c4d709b2 0x1c145ee80ff18fa) (w 0x27450389ef01ff 0xf3c07f419b8c3e 0x187c0cd841b079a 0x135c0668073013a))) (q (q (w 0xf9400580050002 0xdb2000cb41001a 0x1b8c13c803b06c6 0xdf419d80d50702) (w 0x107420d839f0752 0x11945a0800500d6 0xaa431d800b0c3e 0x260c09f85750e3e)) (q (w 0x135c26d84d90632 0x99201dc00d07ca 0x2d044f587650a3a 0x23ec2f187a080d7) (w 0x54423f841a81ab 0x2d0406a837506ca 0x187c00884d708ca 0x1364154869d0016)))))))) (q (q (q (q (q (q (w 0x165c12d89c707ca 0x1cf40f3806b0bb2 0x15d434e874d0076 0x10b4000800b0552) (w 0x136400684d709b6 0x70c5a0400187ca 0x2fe412a807c8077 0x1abc09f871501f6)) (q (w 0xc6415489b51306 0x2d0400083c1013a 0x3426b84db085a 0x272000c3e509b2) (w 0x1ae2168bdd0442 0x65c10880431585 0x28cc205806d03fa 0x1434181d1019a))) (q (q (w 0x312036c00107ca 0x1f642988df0cde 0x1f406986bf11c5 0x15d438f82a90d3a) (w 0x17d4337890280fb 0x165c28c80c1077e 0x1f4191831b04b6 0x136c005873d03ce)) (q (w 0x1d3438f82a90d3a 0x106c1be83810aea 0x1b426b8151019a 0xf940028af7085a) (w 0x187a036cb41001a 0x1b41c980610752 0x1b600083e50016 0x12fc1cf800d00d5)))) (q (q (q (w 0x1b426c844300c2 0x27a000c3e50002 0x27417480a101f6 0x40468081001a) (w 0x5bc284899880c3 0x1064246873d0922 0xaa434e80650016 0x2d0400684d709b6)) (q (w 0x441f284bf0002 0x603083e509b2 0x1494089806f0371 0x1860068001027a) (w 0x1c8c377856b07b5 0x347c41d838b18d2 0x3d43f783bf109a 0x1962bb8a6b01f6))) (q (q (w 0x159c19180a70c05 0x20ec634830f10a6 0xefc4268d1f0aa2 0x18ec03181370226) (w 0x4f42bb8a6b0552 0x18e5a0800d0002 0xe2c2a383990ba9 0x218c3f9879f035e)) (q (w 0x3cc07587c10f66 0x64032809d00c6 0x16644da871f02e6 0x12e403083190aea) (w 0x4f45a08113008a 0x199a000c00d0002 0x1f3c41d88530666 0x1352006cb411a3e))))) (q (q (q (q (w 0xed41ce40458782 0x18615984ff04d2 0x329a031c44900dd 0xfcc05e4065854e) (w 0x1424027801d0766 0x1c244bb8715059a 0x3c423c89b50ab2 0x18a2035c3190df2)) (q (w 0x185437a833905c2 0x1b62ac86c916a6 0xef400a84df0899 0x444087840307fe) (w 0x13c35686611306 0x3ac3f582b30652 0x54093801e80fb 0x5c44bb840307fe))) (q (q (w 0x19844da89830222 0x163c291401581d6 0xe3c138812709be 0x195432b869f076a) (w 0x5c059846101b6 0xa44088810f0786 0xeec0308410811b 0xffc093801b09be)) (q (w 0x1c4c0b889770806 0x23432e86630cda 0x289422282b50522 0x1f400a87630d5a) (w 0x28fa00ac4a701d6 0x21ea030c70503c6 0x9043b8408d9532 0x2860728388813f)))) (q (q (q (w 0x29e438812910a9 0x1962059c3b505dd 0x138420340bd878e 0x31620b82a88183) (w 0x173435f84e500bd 0x3561f5819081a7 0x1fa2078c3c70dc9 0xf8c0c8405f80be)) (q (w 0x6340c5820081ff 0x4f62928514826f 0x29405481dd0085 0x29655e80aa8087) (w 0xe9a054c0d107f9 0xf4c02140d18c62 0x94c02783e08087 0x1a742ac86c90c82))) (q (q (w 0x90c062413f8552 0x3fe2d880fe818b 0x5462cc8bdf0dad 0xdfa035c06b0a61) (w 0xad424382c9073e 0x1bca0b7c0e30022 0x12242468447075a 0x49c1ee419b8002)) (q (w 0x122421686d715ae 0x11c252841f02de 0x13843b08491093e 0x6bc3e088c90e86) (w 0x1abc4268b4111b2 0x3c2ba871f0552 0xad43b987e2833f 0x6bc0758b050342)))))) (q (q (q (q (q (w 0xc644da884d11b2 0x239400782a90d5e 0x67e5a087c1033e 0x1244023816f0335) (w 0x201468d806e808f 0xadc089889f04b6 0x203c075859900d6 0x429287c11192)) (q (w 0x1c7c0cf88af008e 0x6bc15486af0aea 0x3c42688d91682 0x2d445cd8d0e80d7) (w 0x1f8c70081770e16 0x1e7403588e506aa 0x67c45780470ef2 0x15d438486af0e3e))) (q (q (w 0x23640d785590552 0x11e007884d1682 0x1f409482670705 0x232440780eb002a) (w 0x129c007884d05b2 0x1ae3e0804711c6 0xeec1f985ed0719 0x2894222840308ba)) (q (w 0x19b40ed89130e12 0x1adc0b881a70ce2 0x129c16c851b0652 0x184c471407d81d6) (w 0x1f04007884d008e 0x43c2ac865c82df 0x224200865501b6 0x129c16c8b41101e)))) (q (q (q (w 0x2134075804711c6 0x66e09087c1001e 0x2bc2018017003d 0x18d43848111056a) (w 0xb64338866d0cbe 0x16bc0cd4017894e 0x5d4472816f0b62 0x1ac03e8125002e)) (q (w 0x232402388e31682 0x3c42680eb101e 0x15c4209401f8f82 0xd6c03384fd13d2) (w 0x49400b8159003e 0x2324407807d0226 0x1f8c02388e31682 0x2134075806b115e))) (q (q (w 0x4ba00bc7c1001e 0x22433089b50162 0xacc3f586ad009e 0x2194555825b0346) (w 0x2d0440780eb002e 0x129c007884d05b2 0x1f8c3e0804711c6 0x199a00bc06b115e)) (q (w 0x7a406d85170176 0xe3c07f85ed0cae 0xfcc22e81cf071a 0x100c5128445077a) (w 0x1d740878111015e 0x129c16c865d0e12 0x232440784b90ab2 0x1f0402388e31682))))) (q (q (q (q (w 0x5c145800f109a 0xf0c3b7820e803f 0xbc42018a25088a 0x1974384875d0222) (w 0x232400f88af0ab2 0x129c007884d05b2 0xa2c3e0804711c6 0x544574017802e)) (q (w 0x213416c88c9101e 0x1f0402388e3001e 0x541bc8aaa802b 0x238c16c801710ca) (w 0x3c42687c1008e 0x3c42680eb0fc6 0x7bc18740158f82 0xe544328323023a))) (q (q (w 0x23944c4838b14f2 0xeec2d184db081e 0x1ac428483550aee 0x2324407893b0d56) (w 0x238c25382d91682 0x39c0778015008e 0x5e3e0800f109a 0x1d5c2da82910a2d)) (q (w 0x1c34088401f8736 0x7c1dd83c307fe 0x5c25382d90d62 0x21343e0804711c6) (w 0x13b427488c9001e 0x129c355801509de 0x21343e0804711c6 0x238c2538509001e)))) (w 0xfc7c1008e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1794187),(1,136351723864161),(4,16711606407),(6,9297996782746332479514),(7,1581239),(8,1728663),(10,106109986414620),(11,106109986414615),(15,106110523359329),(16,846849518568709254457613541448),(18,995413179554685074),(19,117660295028871),(20,1121499123901980838),(21,104581233963612967367802962),(22,12550856818),(23,986406525491798130),(24,963870935370252352),(25,118211594346631),(26,864793386929291311),(28,76171477238713925323776114),(29,100065222590551),(30,7084067697090454093866),(31,139102583791803),(32,119309226369078),(33,532377693172809476565971861638),(34,990912328974418034),(35,136902150537313),(36,1414166021082071069),(37,864754907847589938),(38,134704738541683),(40,2170465433734650055646644197867538),(43,986406526230118514),(45,2398346977998698528794),(46,4237642504136567911243672469065987764974460962),(47,1135043456009134108),(48,9335174016365933805682),(49,8338914727844826472562),(50,517972787999858726),(51,1139531116342124698),(54,117270416733627992190091298),(55,8338914727845095194738),(56,6442901530),(57,76472638732914564132978830),(58,1117010367815032890),(60,76472675437228434505547921),(61,1135007167763120182),(63,515044717463179285298995609736),(69,13903901385238838151036934),(70,864793387331870763),(72,37782879916581337575055394),(73,1139547609688113266),(74,139101174407282),(75,61484056442545548688442607980019204146),(76,1134975283938992185),(77,1135012671696666671),(78,14362787926),(79,4243233078741328805926),(80,14942015835837506338822),(81,35737282355225),(82,968390482211733654),(83,981890284365807643),(84,981901281160552563),(85,14228750536),(89,2028481148843671343907465085403142),(90,8117553791813754781834),(94,212942008510136900825406062598),(95,203417369329699),(96,4612231017211466883163),(97,66526963793945),(98,450395700019347470),(99,562985691509088281),(100,981851245260578873),(102,139103053766856),(103,986406526297202802),(104,247613398103517349159771635746),(105,5755947167478973161532),(106,247603725626923168463912583183),(107,76169410843047363365789743),(108,139101174407347),(110,3813563557349565451057300626683036591835922438),(111,1139516821147631788),(118,56628540203025),(120,1472695771055865862),(126,282280555275775397087943393303),(129,972895731106365586),(130,136903762043084),(131,14362787991),(132,1657384043413250121),(133,34457595885251622315941935),(139,1139547609688015048),(143,8043744249685446623254),(149,14942272559708702466054),(150,7084400972809869197339),(152,2535600817008836460930001193467938),(153,1012665177679282912195445588002),(155,76171477031510404481728626),(157,1585333595798208599),(158,1135043459768008818),(159,140212951839876675275122642393781386829842),(160,269898132162440588308129267722),(161,828762940777127962),(162,143617366974359995321851920390),(163,14832836817),(166,864744460876701760),(168,972895723186774042),(169,247617327702780957406186053666),(170,111060204527687),(171,274752016621166617),(172,1288108665379086358),(173,981886985562406926),(174,1116958686003912803),(175,1135009369000632363),(176,2454456318477612327352823666237474),(177,1441218405574606903),(178,9334894775043940892811),(180,7121285471904203939954),(182,68312278770055771986509938),(184,19193348118),(185,19193348110),(186,19193315342),(188,1139531114798833811),(190,80273610948643),(195,102816619348115),(196,1139531116678127770),(197,98416089710726),(198,124804368777350),(199,9334597487985141751864),(200,14905419600110310195234),(201,138555109113945),(202,76472712537912401219207283),(216,1012672735015357649503190843426),(217,1017933924591100018),(218,767611684168065468537604784168),(219,10847144912192706764806),(220,14362787866),(221,12416630951),(222,11275657350),(224,517963990832963606),(226,168796671310351851357447636595587059949602),(230,66524816048153),(233,292766415130648598),(235,757653760826863226768471777298),(236,124258908258418),(239,986406528108871734),(241,1139547609419292786),(251,990912328974811250),(252,10994736881380184383498),(255,11544125578),(259,7383589410300383460056998363914283),(261,12618090910408166268998),(262,1666451723256750181),(265,1139547610090717298),(266,9335169523759611019379),(268,1116998823077904544),(269,7505387883296789250697935456788507),(270,1585335794821431325),(272,47834259308566),(274,503678055741790088286143465109240276279323),(277,34760380886610822994083862),(280,940943845724080294949532033122),(290,1116998272918495279),(291,960738189015586725194300145681),(296,139103053611165),(297,792372901440366748789819793422),(299,1139547061542723771),(300,14020088509751536082989),(305,1017933926738837618),(310,113652235457531251960594505),(311,11289920813158069854226),(315,1657391190574424129),(317,6107389966),(318,118210050842771),(319,864754355071877158),(320,102816350888050),(321,837769598330101906),(322,98968060395688),(323,819754100241612915),(324,1441220604597854264),(330,563016481593188412),(332,1139531116342493384),(333,106115354804247),(334,1139531116342476954),(335,824194469963718682),(336,563013732344275036),(337,1116998823010779309),(338,96723216019022086316499003),(340,432),(348,1441218405574451217),(349,9187460452737296728210),(351,175926223011887),(352,6899911046515666509959),(355,9298276011418036207676),(362,1116998272918495292),(363,11437526317883373985814),(371,2028399433919380983149711151349784),(372,180238),(373,2312442301262406305528384630046738),(374,119848713805848),(375,14315123814493904920648),(377,100614307520609),(378,995413729243398294),(379,9335174000970690699378),(380,6979977264),(383,98967590625448),(388,986399382491603098),(389,8782565638935674197615565276020778),(395,68727262240860),(396,428),(406,309521281802273096545872609314),(407,309517352276634317415055220770),(408,19194372110),(410,123617277192009961460531234),(411,8080637774670934581336),(413,9335038907827155951770),(414,2515266397298923014271456770277404),(417,226505905512496),(418,8080516178031825715357),(420,864793387063525432),(425,14228791441),(426,68725987016733),(427,66196141802114400809312278),(428,66527366348848),(430,1017933926738862194),(431,3948013095078022471697),(433,102262299713594),(438,13208706492833760591930),(439,175926222979120),(441,544988887131889720),(443,981902928548782195),(450,264949393471234821048244518918),(451,1787947744971800582),(452,1823976541990764550),(453,1841990940500246534),(454,307039356319764441765379637276),(458,9334899244553942261785),(461,1824012830304206920),(462,1747451636638908488),(464,13208332681419567013961),(465,544992186270933048),(466,1468220762355195910),(467,1837523629186318408),(472,563013182521401386),(474,1751918947952836614),(476,3689785713937504026653),(479,100063276458038),(480,120410953375858),(483,1769933346462318598),(484,7083842490719061532686),(490,63140865398124028221031242144504447048),(496,255045873156951779398740230154),(497,14942425704640249831496),(499,411077715827796721407849408258558233034758),(500,15053106169082507141192),(501,1823983689890152463),(502,1630361895557636173),(504,842271545871089778),(506,1751930493898776586),(507,66527366414392),(508,9298140903428007329856),(509,247605841542286926641138581510),(510,981901281160478835),(512,1751932692922064902),(514,139104933027954),(518,517967839459205205),(519,15052993577442286829597),(520,34456525915544701768908806),(522,139104932520117),(523,130869909614858717284810766),(529,37481165033586331208130648),(530,130306759286922),(535,972895729293926497),(536,544988887064780855),(538,15052993577442018426905),(540,916177787583101432530488442964),(541,15089648340169805389834),(542,1139531665762771132),(544,118211795902578),(546,1693419987324829752),(548,1017931725836279922),(549,120410684416114),(551,8080367511959618904086),(552,1693419988130267192),(553,15052993577442018517068),(555,921139219441970303187357696050),(556,16616668450029234759063359578326515718),(559,2535548817784198423395765091368994),(564,134704335839346),(567,563003285842878523),(568,202317387923504),(570,202317388120112),(571,1540279456911474758),(572,1540279456911474710),(573,48384350666774),(577,7464223872398003729398358012690466),(585,1711436585663037500),(589,1540297598853333017),(611,53332421484570),(615,13577366647032892629039),(642,66526963753040),(644,6510313560),(645,63228898705446),(646,1121516168412733555),(647,119858981978135),(648,1017933926604423282),(650,9298276030116244635762),(652,136351656443954),(655,194620672491619),(656,9335169497370795016307),(657,3579082731499056414746),(658,227),(683,1139534964968824946),(684,413),(686,66528238829624),(698,420),(699,416),(701,15906472108),(702,6863017558368784285811),(707,424),(708,32438948806682),(709,124259646742642),(710,13872514559911175979064),(716,213014),(718,986407080079966322),(726,139104932790485),(729,13724918087124272185396),(731,139104932561077),(732,986407080079990898),(734,136352328237113),(738,6510280784),(739,79171682705455),(741,1135043461982617780),(746,517972787932479526),(747,9298280510623979987059),(748,63779392733266),(749,1139547610090455154),(761,1099002568590942322),(762,6510313552),(763,1139547610761625714),(764,4464580488031405129753),(765,9150449853955188408377),(766,76473708626048742719709299),(773,32989308665882),(774,1441187618913443865),(775,481918149437308975),(776,91277847448039477437923375),(778,4362567728),(779,1139547609687883890),(781,8338910223695174844530),(782,105557411684375),(785,282280554095039643588122443799),(788,14315123789751604543522),(792,15089887040847405711394),(793,68723839295536),(794,3449143),(795,1486308278656393226),(797,3547451),(799,931043344219167655751412285492),(800,26391433527334),(802,436899747497435195),(804,206716307021912),(809,138555109113961),(813,463901001343385614),(816,3514649),(818,463901001410535438),(819,32989308600346),(820,10884029392041627942946),(825,1441187618577784849),(827,3547423),(829,14794739135668052885538),(830,6936818044912748806259),(831,13873068538399537184824),(832,3187015),(834,1117010919316668566),(835,963856088674541596),(837,136905573990600),(838,3186987),(840,14905446625006609326090),(842,9335151499467107565724),(844,120960977617035),(846,3547439),(848,14362820694),(855,3547447),(857,2515308503280075520234416035397666),(858,105560834596928),(860,11807033205447031865392),(861,481918149437284378),(862,6107389974),(863,563016481593065532),(867,80273610948709),(872,1121502421430042769),(874,10552654602935479500891),(875,50583642456090),(876,3318099),(878,80273610948710),(883,981886985562406939),(885,819734300173066256),(889,80273610948714),(891,3449175),(892,3514711),(894,68723839295535),(895,130872972157190267312922638),(896,138546787311639),(897,3514715),(906,157236001693722),(907,517946396431958042),(910,11031603344631304355874),(911,3449191),(912,50031738937369),(913,58830449360938),(914,11807051182454293848111),(915,16912326752),(916,63779392602162),(918,11437499272096421175334),(920,1121502422638174368),(921,108203325485547936780050479),(922,1612345298024603689),(924,1819518574713471015),(926,6899902032168378056819),(929,68725987041368),(930,4362567736),(932,1441187618577834009),(933,3416435),(934,3449203),(935,29922832695026112912244742),(936,9335174019114646044786),(937,66524816007216),(941,481917599077490714),(943,1711436585663029340),(944,68725987041360),(947,76472601740338977031028882),(949,114362766901263),(950,950359589014364275),(952,517973337956999210),(954,12281708608),(955,1117012560395837527),(957,4243233067197262110767),(959,114362498007115),(964,15200662105623265550384),(969,13208413755560050876454),(975,108205723864023092169228335),(980,108205945224951976683896879),(981,990463861641951598581708652594),(985,4243233054552609906714),(1003,114857251004273410274320444),(1016,819735405792378934),(1018,837749804301860922),(1020,864771402066083904),(1032,1288082823701569558),(1036,14161502355),(1043,68725986951197),(1048,157234122432534),(1098,3408064),(1147,196819561537571),(1149,166029410254865),(1153,16643833945),(1157,86447346669393527331102742),(1164,102261024579611),(1168,1558304301049856011),(1171,119859250511899),(1173,66528238952536),(1175,157233853972505),(1180,3481959),(1183,68726658187306),(1190,11142297321521979711530),(1192,1360122824748253222),(1196,175926222979119),(1198,1585335794821455889),(1205,282280554095039643588122443794),(1206,11437526296992653131814),(1211,1288082823433101326),(1217,3514721),(1218,66524816007215),(1219,4362567727),(1220,3416379),(1222,1134987379708313724),(1226,139102919434394),(1227,3481903),(1228,100062000963623),(1242,3514655),(1245,1116998272918749241),(1251,1139516821147631770),(1254,16643866729),(1262,981847947531182163),(1265,837755299443515453),(1266,1134992875118403645),(1267,1612355193964904486),(1269,7718330464),(1272,119857237196827),(1278,138553096110173),(1287,981884780365078567),(1301,1116998267818156087),(1306,118761685704839),(1309,13208332681418425950255),(1313,11879669898),(1315,157234122432526),(1320,1000285777286429109445917474850),(1328,990912328639144083),(1329,11142090152090762821673),(1330,3481963),(1331,995415378779332754),(1332,11585073225236054728730),(1333,3416427),(1335,139104596877450),(1336,411078048925822023393198867443441444667426),(1339,102816283836554),(1341,1711436585058926652),(1345,1657393389530382384),(1350,120410617782426),(1351,1121530461929758904),(1359,100617260548230),(1364,1117012560865607769),(1367,869297544030929050),(1374,118211594494102),(1379,86447494243329625943932975),(1380,15827824379233628250182),(1383,114362766442567),(1384,12765664862997775466522),(1386,1414190210337841178),(1390,111833608276130740463616023),(1392,1630371791766306890),(1398,32039338462675541940101126),(1399,14020088512500852416604),(1407,3506368),(1410,1288079524898250777),(1412,869297543829495962),(1419,1121502422705283248),(1429,4362534959),(1431,1612355193965133894),(1436,11585037213481465954351),(1440,46),(1443,1396163716999209010),(1447,869297544366366874),(1449,1441220608355999797),(1456,1288079527045947421),(1459,117269494144196338226946082),(1466,122105197422654854925770786),(1467,968375087236694151),(1481,102816485294234),(1490,139104597278924),(1496,767614100285683728870908674075),(1502,28723388481),(1506,1378133375638200343),(1512,1139516821147566234),(1518,14362787863),(1531,981904030141407378),(1532,157236001693710),(1533,1139540462862344349),(1542,13577348633185682464815),(1549,139104597016748),(1553,136905573728423),(1557,13208413748962376736809),(1568,819735406262214710),(1575,1139516821147680944),(1576,968388282651123847),(1578,12064621012759039246370),(1586,990912328639144093),(1588,13355929156955920621615),(1601,16644751449),(1609,1135022565288525917),(1610,819740898048262171),(1615,102258474147863),(1661,936859786657513607),(1665,120410617364555),(1667,11437499272096421175318),(1678,6845554711),(1679,837769589873303595),(1683,117660226895895),(1684,30239724199959),(1689,1630433370859986986),(1690,828762946549137542),(1691,1116992771199459367),(1700,139104932503731),(1712,747805852612901954708832616486),(1714,6863017558368784269427),(1729,1135026965348057115),(1732,1693419988130259000),(1733,950361788171845811),(1744,869297544769151130),(1748,136351925076011),(1764,1139540462795194525),(1770,108203104088588605979025455),(1772,111829881506892948152139803),(1779,12148154512),(1780,869297544030847121),(1784,136347495620631),(1787,1135043453861503065),(1792,1121502421430018193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2542921 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f0402380c311c5 0x52c0a78a6880d7 0x1a9c3308989021e 0xe5203ecd070d5a) (w 0x239403e8865068e 0x5c00f806b09de 0x238c16c84a7002a 0x3c42687c1008e)) (q (w 0x169430088e4802b 0x147a00bc4db0b46 0xcf421c872d0a72 0xe6c38c840f09be) (w 0x7e0c886310db2 0x7c12f8add0565 0x5c22881c908be 0x15643ae88c9101e))) (q (q (w 0xaa435785770e96 0x21ec24e84a30922 0xc8c24b889f002a 0x160c22840178412) (w 0x7c2d48152803f 0x1ae43a280170bea 0x203c00a849d10f6 0x1d7436482ab1192)) (q (w 0x166200bc5cd0ab2 0x742ea401f8246 0x71c531401b8036 0x1f60c7850880d7) (w 0x2be5de81611591 0x7402783f301b9 0xba428486f90766 0x229c18c847b0b32)))) (q (q (q (w 0x7043ff88a9023e 0x8434082ee8163 0x171437c820b0766 0x22f2010c3190a12) (w 0x24841da4047808e 0x36e48c88a68187 0x131c5688aed02e5 0x37618c8703136a)) (q (w 0x114c07a80f90715 0x86010822b098e 0xc6401087031241 0x277446c88630252) (w 0x30a010c80b115a 0x191417780f501f2 0x242c47188170866 0x125424b80750eee))) (q (q (w 0x2bc43d40c38d42 0x1e4a073c8af101e 0xe6c1d1892b0e72 0x39c28e840d0742) (w 0x17141f985750e3e 0x5fc11a40ef8a12 0x125c21140ff8302 0x446195832c821f)) (q (w 0xc2a08ec6690369 0x90c119411f8472 0x52e32488d0825f 0x20ec3e783b91085) (w 0x53e42288470fde 0x2be3508075015d 0x29420a9c49b0f5d 0xe2412382b9064e))))) (q (q (q (q (w 0xfac3514161876a 0xa3c05b816f84de 0x66e1fa8628831f 0x67e12784270f11) (w 0x21a42fd837310b9 0x1d6c40780d48343 0x14b423a40d592d6 0x7c453841a38a56)) (q (w 0xe9c0998050834f 0x131c26e842101ea 0x213432285050d7a 0xb7417088470fde) (w 0x14609482d31376 0xc9c192824d0239 0x1f9c1338048823b 0x58a024c86910a2))) (q (q (w 0x1a240db411d823a 0x185404483eb07ce 0x44c02241338792 0x6d6284859909b6) (w 0x6de2cc8113089d 0x90c17082dd0265 0xaa434e880f06e6 0x7060bf89508267)) (q (w 0x94c07f840116cd 0x2fc05941c382e6 0x82c21980870766 0x1d3418c86f904f6) (w 0x2ce2e285090aea 0x2f205fc0e711c5 0x10b410d40bd84d6 0x46411287da81cf)))) (q (q (q (w 0x217c05741cb8226 0x2be42e88690fe6 0x19fc24e85a90389 0x17ec0d0875302c6) (w 0x22a431441cf9076 0x216a0e8c1290802 0x15b407740af815e 0x2bc0598c691166)) (q (w 0x2c405f80f50a3a 0x1a8410680210186 0xc00983771682 0x1d3418c8703136a) (w 0x8644a8a6b0aea 0x1fcc43481cf10b5 0x15643ae86c910be 0x22c3398458815f))) (q (q (w 0x1ecc38b81ed03ea 0x4a413d80f701e6 0x22cc471890b10a2 0x156436488d1102e) (w 0x2f2059c319136a 0x2ce4043805105c6 0x1af400d8b411656 0x212c3f7884302b6)) (q (w 0x2cc154863b109a 0x14601085eb015e 0x1c5c0b981f50115 0x3dc079801703a2) (w 0x9341b9832502fe 0x58c4b682b30492 0x99c3a982d3130a 0x2bc059819f00a2)))))) (q (q (q (q (q (w 0x156436485eb0042 0x15d431a8319136a 0xc9413583e08043 0x261c59c80870ada) (w 0x9ec3c98b41181a 0x217445b88c11176 0x1cec01088a7117a 0x18ec2ba871f0ab2)) (q (w 0x147404b40218552 0x1a840718491002e 0x504391401786e6 0xb741708087045a) (w 0x3146068793130e 0x21944318363006a 0x1cec42f87f310d2 0x1462ba871f0ab2))) (q (q (w 0x21c19287350281 0x261c59587230ac2 0x238c6d480c50a3a 0x1c7c468881711ba) (w 0x69a04bcb410aea 0x2be46c88c51016 0xed4103826b0b11 0x18c431487370802)) (q (w 0x151460688f70a5a 0xd0c1708087015e 0x2cac19283270792 0x14404b89870486) (w 0xaac00180131682 0x1c7c2ac873b0d92 0x29ac154869d0aea 0xe92009c4b9112a)))) (q (q (q (w 0x8c124829718aa 0x58c218867f0946 0xdb43c98c2b0ea6 0xd8c41d85fb0342) (w 0x1fcc434886510c6 0x15643ae86c910be 0x2e92011c5750e3e 0x168c21684d307be)) (q (w 0x99c27e85930b2e 0x238c42880490a3a 0x18ec2ba874d11ba 0x261408e40498552) (w 0x212c133875305a6 0x156436488c51016 0x502028c5750c6a 0x6a43918325010e))) (q (q (w 0x261c0628c0d012f 0xefc3c98b411a3e 0x156439d884d108e 0x1c7c028854511ee) (w 0x5c0e940b38aea 0x2cc13382d30862 0x8c02480510a8a 0x15d43a6871f0026)) (q (w 0x261a009c0210972 0x1cec60681f1012e 0x1e4c0b98b410ab2 0x200c46088bb0396) (w 0x4c4f588bd10ba 0x1d3453580210972 0x15d444a89b50e3e 0x17422840138632))))) (q (q (q (q (w 0x1d743b4849d0946 0x16942ac892b0e76 0x21a443588630a8a 0x111200bc85f0fe6) (w 0x194c47581930132 0xfa2010c5590eba 0x29ec0d885690212 0x234440b88dd11c6)) (q (w 0x8e2ac87690e76 0x124c14a880f0261 0x71c01185a516a6 0x8419586330512) (w 0x5c2ac86c90ed2 0x115406840178026 0x9b412c81c707da 0x29ac3a286bf16a6))) (q (q (w 0x1b243ae87690e3e 0x225419586330bb2 0x230c2d285590aea 0x200c45b88c11176) (w 0x5c4f588bd10ba 0x14c1c440138026 0x16640b987230032 0x115c13583050606)) (q (w 0xc9c31881910eb2 0x1d3418c89b5064a 0x66c17340178aea 0x16418382050b32) (w 0x1c7c39a855f0ee2 0x29a010c2930aea 0x282011c11309ae 0x8142cc819101d2)))) (q (q (q (w 0x1dc40108059060e 0x15d438f87350abe 0x39c01140218526 0x4643e984fd00ce) (w 0x1d3442a8113014e 0x8e44a8a6b0aea 0x9ac13083e11045 0x21d401e858900a6)) (q (w 0x31a45a0403d90f2 0xf40f88b408093 0x8c0b980490ada 0x151429e8319136a) (w 0x29ac35a85750e3e 0x21ec42a8879112a 0xf6009887f1102 0xb1c6c485690041))) (q (q (w 0x1d7453586b510f6 0x21d43fb8559112a 0x16942f5887910aa 0x4e009887f007a) (w 0x58c33f82970389 0x10bc41d85fb0ea6 0x108c2488075093a 0x218c43487f310be)) (q (w 0x15643ae86c910b6 0x25b2010c85d0026 0x2aa4211403d8356 0x4a445988ad1152) (w 0x86009802101b6 0x1d42ce81890675 0x21a442f84230922 0x4c431885d10d6))))))) (q (q (q (q (q (q (w 0xc94193813e8093 0x36a44c3824300a7 0x237409088d11682 0x142424885b880b3) (w 0xf04022829d09b6 0x19e0e18b4080bb 0xe3422e855d05ba 0x135421684770766)) (q (w 0x136c1f9816b01f2 0x141409d814b089e 0x12e402e86a1092e 0x1d7438486c90232) (w 0xc6437c89b50ab2 0x12402c82a90d3a 0x17600980210226 0x261c12181f100a5))) (q (q (w 0x22ec45b88bd1682 0x44c024805d0242 0x64c21140538042 0x14c46188d511be) (w 0x4c010804900b2 0x40417940218226 0x1244217405380ae 0x218c42f885d0846)) (q (w 0x1662cc8d2710d2 0x93412482970d65 0x1d4c1a483f70cfe 0x1d7402c883b0bf6) (w 0x217c01080130ab2 0x16643188690fe6 0x1763508df10b31 0xd4c62884250c05)))) (q (q (q (w 0xd7c02d87a10646 0x136c12188e31b52 0x110424885231682 0x140198a35085a) (w 0x17446088b30006 0x214439087c4800b 0x4c47588b3000a 0x582002c0590042)) (q (w 0x11a4300405b8106 0x136c0a182c30646 0x124403e85090592 0x1664071842f0066) (w 0x108c099405d85e6 0x125c12d814b0eb6 0x174350861b01ea 0xbcc00385251682))) (q (q (w 0x15643ae85990556 0x840098059000a 0x1761708622800f 0x2cac3ad8325064e) (w 0x22f445b8b41130e 0x14b460640758556 0xc9c17080af01aa 0x261c5958243064a)) (q (w 0x1c03a407d9682 0x16400280130b32 0x1742c440078042 0x2cac4238325064e) (w 0x2d044c289871a3e 0x166402c80050026 0x2d02003c021000e 0x2645954059848a))))) (q (q (q (q (w 0x1600380051682 0xf0406780330fe9 0x43c42e40078002 0x218c02480070d42) (w 0x4c002885f10d2 0xcc0c582628093 0x1760d980010782 0x1d6c35d86a303ad)) (q (w 0x1d640b88e307d6 0x1a4019818d00b9 0x15c55e80cf0532 0x1a62cc80e30782) (w 0x1f415580751681 0x5cc03486a101ea 0x166439d89b50d3a 0xaac2ac83190552))) (q (q (w 0x1d638086a080d3 0x15c01980cf1319 0x38c03a80010782 0x4c02480690b32) (w 0x1ba024c0050042 0x4c0028bdd0a4a 0x1601080490b32 0x9da010c0c90e89)) (q (w 0x21942ac873b0ad2 0x126002886910c6 0xcac09480211165 0x14024832b053e) (w 0xb5c17582b28043 0x104401e862880d3 0x48c03480f707ea 0x12440a8403d824e)))) (q (q (q (w 0x1662034c4e10e86 0x58c19c803d193e 0x216c41d85fb16a6 0x217c3f9886910c6) (w 0x156436485750c6a 0xa940098021000a 0x8400285590d92 0x21a4029885c8043)) (q (w 0x14542168152807b 0xf435085250a22 0x8400285eb0226 0xc6437c88690026) (w 0x1e0038056807b 0xfac1da8b7500d9 0x15643648b53010e 0x38c0038d2680af))) (q (q (w 0x84009803d0b32 0x1f9c27b813c800f 0x14c0e687b8807b 0x44c1e08045007a) (w 0x2d046d4811e807b 0xcac15486330556 0x15c045404591a2 0x125c40188b700b6)) (q (w 0xba41108479003a 0xc6437c85590d92 0x125c0a58066803b 0x14c45b806680a7) (w 0x10b400e816b01f2 0x44c29285110a2a 0x1b243508121024a 0xc644da85590eba)))))) (q (q (q (q (q (w 0x11416e82a90d3a 0x17ac08c803d0e8a 0x14b4249401d8656 0x4c00e403d8a5e) (w 0x7600280070042 0x25aa022c52500b9 0x3d41468203007a 0x182c33381c70ed2)) (q (w 0x18cc2ac87450b32 0xcac00e80450d42 0x1400982ab000e 0xcac16a40078042) (w 0x1600280070092 0x128c24e80fd0dad 0x22041fc84e108de 0x21c426386bd10ea))) (q (q (w 0x10b449083f4800f 0x10bc0b6839d107a 0x1a8424884a3093a 0x1c2f5810f0846) (w 0x21d43fb8013098e 0x1494053887910fe 0x215443886bd10f6 0x21cc00283190e06)) (q (w 0x1740374007800a 0x20f40d98030803b 0x1a8424b81b701f6 0x1c43f8001003a) (w 0x21cc00285250026 0x3fc20b4005800a 0x9341b740078d3a 0x4841f04013859e)))) (q (q (q (w 0x24fc40d401d824a 0x860c08185101e 0x213468f893f10a5 0x5445e4031877e) (w 0x231419788de802b 0x1ecc5d8817f035e 0x18d40f8803104ce 0xc6154869d0aea)) (q (w 0x106a022c4fd17f5 0x2041a9807f0796 0x291c27a80cd09f2 0x1e2c02287cf016a) (w 0x159447d856707ae 0x7c442583bf0ee2 0xaa434e8319136a 0x3c018857714d6))) (q (q (w 0x1e42bd40498002 0x23ec27e80450f36 0x4640d789950fc2 0x99c3d98bb10226) (w 0x15d431a81f10092 0x3c01882a90d3a 0x2040ca80728093 0x291c06680e317ba)) (q (w 0x1143e780b51022 0x1dc42b2856707ae 0x7c442583bf108a 0x15dc5358319136a) (w 0x54000800f0062 0x23ec0bb879a80a7 0x2ec408c81af0fc2 0x12402982670f66))))) (q (q (q (q (w 0x15d431a801503e2 0x1b12024c2a90d3a 0x98419f80538712 0x2b540448087016e) (w 0x52435e8b390d76 0x210c373815b0ee2 0xd9c42587ef029e 0x3c154863b03e2)) (q (w 0x2ce45078bb080af 0x12402b82670f66 0x1a7431d80310bd6 0x3c2ba82a90c6a) (w 0x33ea018c01503e2 0x112c21587f11882 0x12600084d90612 0x3c02481130371))) (q (q (w 0x12464a800c8093 0x214c2b4856307ae 0x15dc535803100de 0x540f888fb0f16) (w 0x1494154869d1682 0x112c141400d801e 0x43c42882130bb6 0x211400685eb012a)) (q (w 0x1bc350884b108e 0x14945a08031001e 0x231404888de801b 0xfec01e88d48093) (w 0x8fc11d82b7060a 0x840248611035e 0x15643b48015024a 0xaa434e85750c6a)))) (q (q (q (w 0x2fe4044871501f6 0x15e5a08319136a 0x13f40228d3309ad 0x8fc11d83fa808b) (w 0x18440d782b700b7 0x15c02287e10fba 0x20c408981250112 0x3407d871517f2)) (q (w 0x1bc350801503e2 0xc644da8b410062 0xaa434e85750c6a 0x3c292857714d6) (w 0x1d6c0c786ba801b 0x210c3f7815b0d7a 0xc400a800f0dce 0x242022c00d1682))) (q (q (w 0x4a46c187ff1152 0x14ac294853c80af 0x15d438f804900b6 0x21c0f886410306) (w 0x1d6c0b980f7055e 0xc644da80570b32 0x2ec4044805a8093 0x18440d7865b1152)) (q (w 0x7c44938129024a 0xaa434e85750c6a 0x14ac0e483fa80af 0xcfc0a4802b0c7e) (w 0x1b143ab842d0412 0xfac2ed81d90c82 0x97415782ad010e 0x3cc07b818304b6)))))))) (q (q (q (q (q (q (q (w 0x16643ad86bb02e6 0x1c0c02485eb00ae 0x156418c875d136a 0x7c42928367008a) (w 0x345a08031002a 0xae20f83d4801b 0x2dc147816f02e5 0x1d6c35d8599136a)) (q (w 0x3414d40318632 0x3cc07883a4808b 0xe12024c0fb01ee 0xadc044826904be) (w 0x15e2ba863505d2 0x1e7c2a4809f193e 0x15d438f886510be 0x218c007883b035e))) (q (q (w 0x176146841080b7 0xadc15a8089010e 0x16c022859905d2 0x20ec4318b41035e) (w 0x3400785750c6a 0xadc02e82b4801b 0x11602781af0112 0x15410183890d21)) (q (w 0x3dc0b5865b0cca 0x1244f3405581e6 0x5c4022817480b7 0x237a022c6770d5e) (w 0x1760d786eb12ba 0x9843bd84c10621 0x84a033c2a90c76 0x1c8a036c5db1b16)))) (q (q (q (w 0x1d342cb842d1a06 0x15142fc406f8aea 0x16006800480e7 0x143408285ad0155) (w 0xb2417b869480eb 0x10144c38b2b0646 0x14bc294859280f3 0x1b2437e872480fb)) (q (w 0x55c306407f8ab2 0x156436487c705a2 0x22e0d782b68107 0x1eaa04ac24308e9) (w 0x6c1c2867b04d2 0xb2c0978951040a 0x6bc2a28549057e 0x1e7c4328855006a))) (q (q (w 0x1fcc42f886306c6 0x156436482ab001a 0x1d3438f82a90d3a 0x31a200dcb410aea) (w 0x1ad43d486110afe 0x25e155887910f6 0x156436487490f81 0x29ac5a0801b012e)) (q (w 0x1a742ba871f0aee 0x1cb204cc00d0552 0x183c0d7861106d2 0x372450740a184ce) (w 0x6440d685670256 0x2cac00989510906 0x28402889e30486 0x7041918325064e))))) (q (q (q (q (w 0x2640f887b30c1e 0x6c133807d012e 0x1cec36482ab001a 0xaa4357869d0ab2) (w 0x29ac2ba874d0e3e 0x4e2f58b410aee 0x1a74006809710a9 0x29ac2ba871f0552)) (q (w 0x1daa00dcb410aee 0x1461cf83d7083a 0x28ec57084cf025e 0xd8c432886b035e) (w 0x1a742ac873b10c6 0x29ac2ba871f0552 0x4c00d8b410aee 0x6c03f8b4080fb))) (q (q (w 0x702009c07d0026 0xce4241401b8302 0x265408b407d8ad2 0x90c35c407f819a) (w 0x176c6a4806c812f 0x149400982ab00db 0x116c2d94099800a 0xf9a050c3170a12)) (q (w 0xb3c34e808901e6 0x3140d780450596 0x218c59589870552 0x2154121885f0fe6) (w 0x1cec24140ab801a 0x261c2ac82cb0672 0x2ce4c282431656 0x2ae00980ab1681)))) (q (q (q (w 0x2ac43a87f70121 0x3404c888110f6 0x2ac04180919682 0x4443e040838132) (w 0x1da401e85cd0042 0x4c063832b0ab2 0x2ac04180050132 0x1bf447240138122)) (q (w 0x1a423786a08043 0x21544408871014e 0x1ad4570403d801a 0x21ca041c87b1102) (w 0xaa01ec00d007a 0x13843b087430212 0x21ac42e885b0ad2 0x1cec42f886510c6))) (q (q (w 0x232048c5590ed2 0x1a74035408d801a 0xaa44c38b2b002e 0x213442387ef077e) (w 0x142e6852500da 0x347c41d800d107a 0x1bf400988531682 0x4c006883b107a)) (q (w 0x38c54f40179682 0x8c188859904b6 0xec444a88811312 0x21e443d808d0d6a) (w 0x245a0800d10aa 0x115a011c017000a 0x21c1f581450eae 0x1d2c149806b8112)))))) (q (q (q (q (q (w 0x2b444a8987018a 0x217c1b180350fea 0x1734009800d0fe6 0x5c00280091682) (w 0xc0c2c9406d8002 0x6fc32085a30e9e 0x15f405681a51846 0x2240438d351aca)) (q (w 0x1d2c19283270592 0x22544c38b2b0792 0x40048243001a 0x1400b84151682) (w 0x1b601185eb00da 0xec405680890709 0x21ac3fa80c50e6a 0x217c432886306c6))) (q (q (w 0x261c14985750e3e 0x190204ccb411656 0x21c46a815f07c2 0xc9c37e80af015a) (w 0x6c04c80d70792 0x261c595869d0526 0x90c009800d0552 0x24011806d1682)) (q (w 0x8e0008017000a 0x9ac19f808900a5 0xee413d83d90ada 0x1dc435d875b00ce) (w 0x1ad405388710e46 0x21e443d808d10e6 0x3442a87f710ea 0x165a029c0231682)))) (q (q (q (w 0x1ac00f8437016e 0x261c062874b0526 0xd8c01a885b112a 0x4c00687f310be) (w 0x19e5a080050b9a 0x22bc06e83b30749 0xc1c285853f05f2 0x644320854903e2)) (q (w 0x1b942ba871f07c2 0x21c04483eb078e 0x1b62ac873b0346 0x1d6c2cc80e50f81) (w 0x2365a0826b0242 0xa4c193806d015d 0x90c4c38b2b0792 0x1a745a08013001a))) (q (q (w 0x1a7400d808d0552 0x14c0338b410552 0x19e2f580538046 0x107c0c885ab0735) (w 0x13840f582a10212 0x133c4c382930e6a 0xd442d83b10ad2 0x217c432886306c6)) (q (w 0x1a7438f86fd0036 0x15d404d80530e76 0x2d0400685590552 0x8e0338023007a) (w 0x190419283270039 0x90c4c381f10062 0x1fd436e817d0d8e 0x40d986f30ff2))))) (q (q (q (q (w 0x140048013001a 0xc200ec5251682 0x21543fb887b014e 0x365a08013001a) (w 0x84c1648a8f00f1 0x24401acb2b080a 0x149400285cd1682 0x342928034807b)) (q (w 0x16002801d1682 0x146c180310041 0x3400d803d0dfa 0x4c154869d003a) (w 0x1601180171682 0x24a006c29300f9 0x12009cbf714ce 0xec447540178602))) (q (q (w 0x28ac2c6401d91ba 0x213447188e5139a 0x1dc2010c5590eba 0x8e45e88bb0e4e) (w 0x12018c3410009 0xfc400240358696 0x14e09c8004807b 0x12033c3150009)) (q (w 0xc74002406d826a 0x23618f800480fb 0x12048c31b0009 0xc84002409386a2) (w 0x26e00b81f88133 0x12053c3470009 0xc4c00240ab8502 0x2be1a78004815b)))) (q (q (q (w 0x1205ac8190009 0x2f4400240bd94c2 0x30e6278004817f 0x2f12063caaf0009) (w 0x319400240c9802e 0x3461608004819f 0xcf206ac0171ac1 0x368400240d7802e)) (q (w 0x3766f4800481b7 0x12072c27d0009 0x61c00240e782ca 0x3be12b800481d3) (w 0x12078c7670009 0x19f400240f594ee 0x3ee1a2800481f3 0x1207ecb090009))) (q (q (w 0xb400240ff969e 0x43e1518004805b 0x12014c0290009 0x5e400241118e7a) (w 0x4662248004822f 0x1208ec9c70009 0xfc0024027804e 0x47e1188004807f)) (q (w 0x12090c7310009 0x37c00241239726 0x160b4800481bf 0x152085c0170215) (w 0x5c0224055802e 0x5e00b806a808b 0x2dc05c83bf0b2d 0xe409b406b81e6))))))) (q (q (q (q (q (q (w 0xe61e0806306ba 0x294066843d0531 0x133430b4063957a 0x162c34c406780ce) (w 0x17cc1e080390b96 0x57446e403986ba 0x212c1d88852814b 0x496191807c819b)) (q (w 0x2a624485ad0151 0x213420f856907a9 0x9440b34129908e 0x22d41d888ae8257) (w 0x334426412f915a 0x213414a8852819b 0x19c109413190a2 0x1d7c3f140678bb6))) (q (q (w 0x79c03e41338fd2 0x5cc00c8598826b 0x30a00cc319136a 0x12245218a6f009a) (w 0xa1c3b680cb0016 0x22ca026c11d007e 0x1744cc40c38daa 0x34c3e3405d941e)) (q (w 0x40978b050186 0x3fc07a832300be 0xc644da80cd0122 0xdec0cb82fc80bf) (w 0xa1c0058a4303fe 0x1340f3805f015a 0x1a1c24c82ec8017 0x2f74058859913e2)))) (q (q (q (w 0x1c202fc09d1c02 0x1244020850913e2 0x46c2d1813280e3 0x1da428681510d16) (w 0x2d8434340918ab2 0x14242488091013a 0x3340bb802313fa 0x2460978319136a)) (q (w 0x2142e383b10f45 0x11c02e82350c82 0x265c18c8983019a 0xbd404e405d8b0e) (w 0xb245a380bd151a 0x96c143876d0196 0x40ff80f501b6 0x37436882fe815b))) (q (q (w 0x2d02048c1e70122 0x2c056809100ba 0x18d402681e7019a 0x37dc284400b8aea) (w 0x1da400a851914f6 0x2662026c9fd0ab2 0x2f7415b8d370276 0x2a3426d82f5013a)) (q (w 0xc644c1804d017a 0x32c05a80fd0c6a 0x3e419181310222 0x2c05f809904b6) (w 0x52026cb410aea 0x194c6ea405d8fae 0x24642988df11ca 0x214c46f8bdd0115))))) (q (q (q (q (w 0x2f45468a7b05ea 0x17c03884888117 0x1da40238c930116 0xc8c2ba86350ab2) (w 0x2f740ac405f816a 0x2a3426d82f50116 0x1da418c89b5017a 0x2d042ba86350ab2)) (q (w 0x17456340718646 0x96c065805f00e2 0x2641428323016a 0x3f406380f90222) (w 0x1da418c89b5017e 0x2d04005804d0ab2 0x1f4c58287b08017 0x24c4c3883d10e2))) (q (q (w 0x2d0457f89b50646 0x2bc00081fe809b 0x85410b852080bb 0x17a02ec05d00bf) (w 0x136005805d009a 0x2444c283b110f1 0x24e4010801d019a 0x79c0058b410b0e)) (q (w 0x1540b9401d809a 0x4944c3402185d2 0x20f4399887a809b 0x24e4026887910fe) (w 0x740058b410b0e 0x27c30e8056803b 0x6bc43d87a90a92 0x2c43c883d10ea)))) (q (q (q (w 0x1365a085871272 0x2d04121894d0f7d 0xc8c3648749026a 0x15642c38997130e) (w 0x35202acb41009a 0x1ba02ec2050e3a 0x166442181e70176 0x5c035801f00fa)) (q (w 0x105c02a83bf109a 0xaa42f5801d0b9a 0x6c00588950e96 0xa4c1918587132e) (w 0x90c0d189871656 0x2d042ac873b009a 0x13609a894c802f 0x15a02ac68d0135))) (q (q (w 0x15240f9806f8092 0x6bc1d885d50a8e 0x21d4440887b0f52 0x161c49c88790fee) (w 0x236400688de80e3 0x6c191804d001b 0x1c412189871656 0x161c4cb85590e76)) (q (w 0x8b402885d4809b 0x213406284cf15c2 0x214c41e83bf019a 0x1343f788471096) (w 0x156439d889514d6 0xb2c158404d8b9a 0x5c026405184be 0x2e00e800b1682)))))) (q (q (q (q (q (w 0xe1412f85a90095 0x27c02b806b01ee 0x21ec3d481af0a9a 0x21e443f883d10ea) (w 0x15d43a685871272 0x1942958384802f 0x8403580f7047a 0xc644da82e90cca)) (q (w 0x15d431a80510e9a 0x89c003401d8302 0x1543144021845a 0xb3c02e8950809b) (w 0x156121898712b2 0x1760ce80d901bd 0x1f12032c3b10029 0xadc07580150f26))) (q (q (w 0x1940f3808d04b6 0x18d42c389390122 0x6bc02e80310aea 0x4bc060802280cb) (w 0x29942b183d709ae 0x2bbc26d85690b0e 0x15643b488df11b2 0x22e0f381228047)) (q (w 0x17403288dd0046 0x8dc045894c8047 0x10d2032c031162e 0x25dc02781150876) (w 0x1f8449783550686 0x231446f87bf1176 0x379c0bb80651016 0x8c0908b17046e)))) (q (q (q (w 0x26d42ac803100ba 0x8e2c389970632 0x17540f983b70091 0xda40d180571baa) (w 0x6c167809712a2 0x16dc00b898712b2 0x156439d86c9006a 0x6bc2c38939132e)) (q (w 0x6042a4806e802f 0x37541db852b03e6 0x6bc2ea85871272 0x13c043804c809f) (w 0x254400e81a3040a 0x261c4ac801b059e 0x1cec36480710486 0x6bc2c389970ab2))) (q (q (w 0x5e14580170037 0xc8c00685b711b9 0x90c4c3895905a6 0x8c00b880b10f2) (w 0x362ac873b0d92 0xc402e81350199 0x10743bf8722802f 0x2cbc1ac822d073e)) (q (w 0x2042c389390f26 0xf5c56785d4803b 0x133c5708021083a 0x21442db8853019a) (w 0x90c1918081003a 0x5c41e8987018a 0x211c42583bf109a 0x1cec532800d0fde))))) (q (q (q (q (w 0x2d042ac85870552 0x34742cc400b8016 0x151c024400d8226 0x12200bcdd50baa) (w 0x37542ea85470f4e 0x24e40d780eb002a 0x5cc04385990b0e 0x340898319136a)) (q (w 0x6a00acb410016 0x340d7807100a2 0x15d431a800b002a 0x27c3e0400d9682) (w 0x29c02e80f903ce 0x1fda00ac1af01d6 0x5a00dc1810382 0x14402a4017835e))) (q (q (w 0x6c00b88c910f6 0x21c3df81af002a 0x44c2cc817301d6 0x19dc34e85590d92) (w 0x15d438f82a90d5e 0x36005800d1682 0x324149801d08ad 0x1b244ac89870486)) (q (w 0x20f42ba874d0ab2 0x1a8c426884b077e 0x166403583eb0eae 0x44c0b985750e9a) (w 0x2d0415486770016 0x562f5800d0fde 0x1dc405483ef0c6d 0x3e40f3805f0e46)))) (q (q (q (w 0x5401f80a700ba 0x21344258041077e 0x1ac1c386ed01c6 0x21c2ba874d0b32) (w 0x1fbc154867702e6 0x44c5a0800d0032 0x5542a040158016 0x8b4114847107ae)) (q (w 0x1cec066856915c2 0x29ac2ba871f0ab2 0x213442583bf0aee 0x5cc00a88530102) (w 0x44c1548677001a 0xb12005cb410016 0xcc437f400d81a2 0xd42db40158cee))) (q (q (w 0x2dc05c8728802f 0x168c0968c1a8033 0x39c0258871032e 0x2a7c3fc825b0002) (w 0x5cc071811301d2 0x26d4004800f05d2 0x1fe2010c5eb0632 0x8e0078001022e)) (q (w 0x5ec049806d0255 0x3841fe80770086 0x14341cb84290ff2 0x24007807501ca) (w 0x53443740318016 0x20400b88730062 0x21c401080850f1e 0x3c5a080090046))))))))) (q (q (q (q (q (q (w 0x90c00a40218016 0x642cc40158552 0x8141f380d7022a 0x6f44a885a3037e) (w 0xa4c01481a51846 0x2cac4c382430592 0x3c154869d0036 0x14ac29680948033)) (q (w 0x5404480190047 0x245a085eb0042 0x5600585590e76 0x47c12d8dd910e1) (w 0x5cc0718113153e 0xc644da800f05d2 0x15d43a685590ed2 0x2a0a00cc57714d6))) (q (q (w 0x8b4114827f02aa 0xf5c1d880190102 0x2d0404188790d6a 0x29ac2ac873b0012) (w 0x3c43d88810aee 0x175a00cc0150016 0xb2401481bd0332 0x640048b411656)) (q (w 0x1dd2004c00b002a 0x90c00e40158006 0x22f446089eb018a 0x156439d80231176) (w 0x3c00d8003002a 0x24154869d1682 0xb245bb40038016 0x21e43c983f7034a)))) (q (q (q (w 0x56007887f10f6 0x2542fe855b13c9 0x2942e7807d01f6 0x8bc2cb859503ce) (w 0xb0c0cb81a504b6 0xb24191800d16ee 0x1a7459589870486 0x15d43a6873b0552)) (q (w 0xcc216810106ee 0x124400a8559004e 0x1c7c0018027146a 0x240058b410aea) (w 0x2602282a88007 0xb44595400b81d6 0x21fc0d78072801b 0x2cac3d8883d10f2))) (q (q (w 0x2c43c40158b7a 0xb45a087b1107a 0x17cc03c800b8006 0x14942ab8b41080a) (w 0x2cac00540198006 0xb45a080190b7a 0xd5c01d40198006 0x78c01b8491011e)) (q (w 0x940dd82fb03c2 0x1fc1d58ba50ea2 0x4033803d132a 0x176c10980ab0026) (w 0x2f7404e8017080a 0xc0168525020e 0x2745a080150032 0x4e001802d0032))))) (q (q (q (q (w 0xaa439d8023000d 0xb4408540078ab2 0x2ca00acb410006 0x1e9c3e387c10ad2) (w 0x7da00acb41002a 0xbc1ef841b028e 0x40c01e8105075a 0xb41e0811904c6)) (q (w 0x52000c0010006 0x560018b410012 0x21142a383e30141 0xcd404a81910eb2) (w 0x261c39d82db0672 0x15a42ac8b2b0146 0x1eb4425884d10a6 0x2c00a87ef108e))) (q (q (w 0x1494000809d17ba 0x4c001802d1682 0x243df40158b9a 0x260018b41001a) (w 0xb6c19c83e107cd 0x7c34e8089010e 0xba40518b2b130e 0x212c42188530552)) (q (w 0x243f788470f5a 0xf9a004cb410486 0xa4c69480f3059e 0x1eb4086807a801b) (w 0x224011801b001a 0x1c287873b0d3a 0x15641548b2b130e 0x90c001802d0012)))) (q (q (q (w 0x54009800b1682 0x1c02c800a800f 0xcda003c003005a 0x210c3e781df00a6) (w 0x2114429807b06aa 0x4415d80608013 0x17dc00082130812 0x149408c80a70c2e)) (q (w 0x2e0018007007e 0x38c24881b50a31 0x98c031810304b6 0x4642ab80a70782) (w 0x2c001803f0a4a 0x22ea006c007001e 0x463df88dd072a 0x1e04234817701e1))) (q (q (w 0x11407180eb0d0a 0x4642ab800d01da 0x864077803f0a4a 0x441548b4100ba) (w 0xc00380a70016 0x1c08780de801b 0x212c49588508023 0x11a40818491001a)) (q (w 0x2c07785a30022 0xc01f85250232 0xaa005c007001e 0x13bc10e8827094a) (w 0x1e6c00285690fc2 0x44c46288df1176 0xba42cc8045010a 0xaa40018b4101d6)))))) (q (q (q (q (w 0x162ac87690e12 0x13843a1802b0ec1 0x4245ee80010f6e 0x1efc3dc8569008a) (w 0x2d0400287bb0f8e 0x14942e6800b001e 0x1da439d82a9008e 0x1600180070ab2)) (q (w 0x210c27081290ec1 0x1264252809d0002 0x14942e68009108a 0x15643b488530f5a) (w 0x1c005800f000a 0x1d0c45640018006 0x1646f89031176 0x320c02281b71175))) (q (q (w 0xc01c809d17ba 0x2d0415485250016 0x26003800f0002 0x1d0c09384a300b5) (w 0x1f1c3e287b900d2 0x2f74075850f0f4e 0x2400281af008a 0x2d042ba82a90e3e)) (q (w 0x3c000800b0006 0x126c04e4005800e 0x210c06781df085a 0xd543a184db0f9e) (w 0x15d437b84a70a12 0x1eb44288853108a 0xc0058001000a 0x7001e)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h55 h56 h59 h61 h76 h79 h95 h97 h103 h111 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u117 := (R u127 (R u119 (R u103 Z2846 103) 119) 127)
  have u115 := (R u127 (R u119 (R u103 Z2849 103) 119) 127)
  have u87 := (R u127 (R u119 (R u103 Z2852 103) 119) 127)
  have good : Claims4 f s2542921 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3998,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1076,(R u98 Z1938 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z300,Z4078,Z300,Z300⟩,Z1280,Z2200,Z3495⟩,⟨Z558,Z1447,Z2375,Z3735⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1657 u95 95) u128 128),(R u56 Z2875 56),(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4018 u87 87),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1120 82),(R u56 Z2028 56),Z3317⟩,⟨⟨Z399,Z4121,Z399,Z399⟩,(R u82 Z1325 82),Z2239,Z3559⟩,⟨(R u15 Z630 15),(R (R Z1499 u95 95) u125 125),Z2512,Z3789⟩,⟨(R u82 Z914 82),Z1754,(R (R Z2964 u123 123) u125 125),Z3916⟩⟩,⟨⟨⟨Z174,Z4039,Z174,Z174⟩,Z1190,Z2093,Z3352⟩,⟨⟨Z429,(R Z4139 u112 112),Z429,Z429⟩,(R (R Z1389 u95 95) u123 123),Z2294,Z3601⟩,⟨(R Z666 u79 79),Z1527,(R (R Z2620 u55 55) u59 59),Z3829⟩,⟨(R u18 Z971 18),(R u34 Z1814 34),Z2998,(R (R Z3935 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4058,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1242,(R u34 Z2137 34),Z3437⟩,⟨⟨(R (R Z509 u66 66) u76 76),(R Z4159 u117 117),(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,Z1412,Z2332,Z3641⟩,⟨Z719,Z1547,(R (R Z2722 u55 55) u61 61),Z3861⟩,⟨(R u82 Z1010 82),(R u103 Z1882 103),(R (R Z3118 u123 123) u128 128),(R Z3955 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4003,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1087 18),(R u98 Z1948 98),(R u63 Z3235 63)⟩,⟨⟨(R u15 Z317 15),Z4088,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1286,(R (R Z2219 u111 111) u123 123),Z3505⟩,⟨(R (R Z563 u76 76) u79 79),Z1464,(R u63 Z2385 63),Z3758⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1669 1) 34),(R u56 (R Z2883 u55 55) 56),(R Z3900 u87 87)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4024 u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1132,(R u103 Z2041 103),Z3323⟩,⟨⟨Z403,Z4125,Z403,Z403⟩,Z1337,Z2243,Z3575⟩,⟨(R u15 Z634 15),Z1503,(R u34 (R u18 Z2551 18) 34),Z3803⟩,⟨Z924,(R u103 Z1777 103),Z2969,(R Z3921 u76 76)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4043,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u56 Z1197 56),Z2106,Z3385⟩,⟨⟨(R u65 Z443 65),(R Z4143 u117 117),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1394,(R Z2302 u61 61),Z3614⟩,⟨Z671,Z1532,(R u56 Z2654 56),Z3833⟩,⟨(R u18 Z983 18),(R u98 Z1828 98),Z3016,Z3941⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4063,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1251,(R u98 Z2154 98),Z3456⟩,⟨⟨(R u15 Z517 15),Z4166,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1418,Z2342,Z3661⟩,⟨Z723,Z1617,(R u56 Z2755 56),Z3873⟩,⟨Z1025,Z1905,(R (R Z3122 u123 123) u128 128),Z3960⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4008 u117 117),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1103 82),(R u119 (R u103 Z1987 103) 119),(R u63 Z3267 63)⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z4099,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,(R u18 Z1297 18),Z2223,Z3524⟩,⟨(R Z590 u16 16),(R (R Z1473 u31 31) u61 61),(R u63 (R u15 Z2401 15) 63),Z3763⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1735 98),(R (R Z2933 u59 59) u61 61),Z3904⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4028 u87 87) u115 115),(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1153 u31 31) u55 55),Z2070,Z3328⟩,⟨⟨(R u1 Z411 1),Z4130,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2271 u76 76) u112 112),Z3582⟩,⟨Z650,Z1509,(R u98 (R u82 Z2577 82) 98),Z3810⟩,⟨Z936,Z1799,Z2978,(R Z3925 u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4048,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1222,(R Z2115 u97 97),Z3399⟩,⟨⟨(R u65 Z450 65),Z4149,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1400,Z2320,Z3618⟩,⟨(R Z693 u16 16),Z1536,(R u56 Z2665 56),Z3840⟩,⟨Z995,(R u98 Z1839 98),Z3087,Z3945⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4069,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1260,(R u98 Z2161 98),Z3463⟩,⟨Z522,Z1425,Z2349,Z3697⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),Z1643,(R u56 Z2767 56),Z3877⟩,⟨Z1038,(R u34 Z1912 34),(R Z3198 u61 61),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4014,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1113 82),(R u119 (R u103 Z2003 103) 119),(R u63 Z3271 63)⟩,⟨⟨(R Z378 u16 16),Z4116,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u82 Z1316 82),Z2230,Z3540⟩,⟨(R u15 Z621 15),(R (R Z1495 u95 95) u125 125),(R Z2460 u16 16),Z3774⟩,⟨(R u82 Z907 82),(R u98 Z1740 98),Z2948,Z3910⟩⟩,⟨⟨⟨Z141,(R Z4033 u87 87),Z141,Z141⟩,Z1184,Z2086,Z3337⟩,⟨⟨(R u1 Z421 1),(R Z4134 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1369,Z2276,Z3593⟩,⟨Z654,Z1515,Z2598,Z3823⟩,⟨Z951,(R u34 Z1810 34),Z2992,(R (R Z3931 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4054,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1233 u87 87) u120 120),(R u34 Z2128 34),Z3424⟩,⟨⟨Z478,(R (R Z4153 u115 115) u117 117),Z478,Z478⟩,Z1404,(R (R Z2328 u111 111) u125 125),Z3633⟩,⟨Z701,Z1541,(R (R Z2696 u115 115) u120 120),Z3849⟩,⟨(R u82 Z1000 82),Z1872,(R Z3094 u59 59),Z3951⟩⟩,⟨⟨⟨Z287,(R Z4073 u115 115),Z287,Z287⟩,Z1268,(R Z2193 u59 59),Z3488⟩,⟨(R u15 Z530 15),Z1438,Z2363,Z3722⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),(R Z1653 u95 95),(R (R Z2800 u117 117) u120 120),Z3883⟩,⟨Z1048,(R u34 Z1924 34),Z3220,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3999 u112 112),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1077 18),(R u98 Z1942 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u15 Z302 15),Z4081,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1282,Z2205,Z3496⟩,⟨(R (R Z559 u76 76) u79 79),Z1452,(R Z2376 u112 112),Z3739⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1663 1) 34),(R u56 Z2878 56),Z3896⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4019 u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1121 82),Z2029,Z3318⟩,⟨⟨Z400,Z4122,Z400,Z400⟩,(R u82 Z1329 82),Z2240,Z3560⟩,⟨(R u15 Z631 15),Z1500,Z2513,Z3792⟩,⟨(R u82 (R Z916 u66 66) 82),Z1766,Z2965,Z3917⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4040,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u56 Z1191 56),Z2096,Z3353⟩,⟨⟨(R u65 Z434 65),(R Z4140 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1390 u95 95) u123 123),(R Z2297 u61 61),Z3602⟩,⟨(R Z667 u79 79),Z1528,Z2647,Z3830⟩,⟨(R u18 Z972 18),(R u34 Z1815 34),Z3003,(R Z3937 u76 76)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4059 u115 115),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1245,(R u98 Z2145 98),Z3439⟩,⟨⟨Z512,(R Z4160 u117 117),Z512,Z512⟩,Z1413,Z2333,Z3642⟩,⟨Z720,Z1551,(R (R Z2724 u55 55) u61 61),Z3863⟩,⟨(R u82 Z1011 82),Z1887,(R (R Z3119 u123 123) u128 128),(R Z3956 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4005 u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1089 18),(R u98 Z1949 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R Z323 u39 39),(R Z4091 u115 115),(R Z323 u39 39),(R Z323 u39 39)⟩,Z1288,(R Z2220 u123 123),Z3506⟩,⟨Z574,(R (R Z1469 u31 31) u61 61),(R u63 (R u15 Z2392 15) 63),Z3759⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1714 34),(R u56 (R Z2884 u55 55) 56),Z3901⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4025 u87 87) u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1135,(R u103 Z2044 103),Z3324⟩,⟨⟨Z404,Z4126,Z404,Z404⟩,Z1341,Z2247,Z3577⟩,⟨Z637,Z1504,(R u34 (R u18 Z2557 18) 34),Z3805⟩,⟨Z926,(R u103 Z1779 103),Z2971,(R (R Z3922 u76 76) u87 87)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4044 u115 115),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1199,Z2109,Z3390⟩,⟨⟨(R u65 Z446 65),(R Z4144 u117 117),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1395,Z2307,Z3615⟩,⟨Z678,Z1533,Z2655,Z3835⟩,⟨(R u18 Z984 18),(R u98 Z1829 98),Z3017,Z3942⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4064,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1254,(R u98 Z2157 98),Z3458⟩,⟨⟨(R u15 Z518 15),Z4167,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1420,Z2343,Z3663⟩,⟨(R u15 Z735 15),(R (R Z1629 u16 16) u31 31),(R u56 Z2756 56),Z3874⟩,⟨Z1027,(R u34 Z1906 34),Z3177,(R Z3981 u87 87)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4011,Z88,Z88⟩,(R u82 Z1107 82),(R u119 (R u103 Z1990 103) 119),(R u63 Z3268 63)⟩,⟨⟨Z353,Z4101,Z353,Z353⟩,(R u18 Z1299 18),Z2224,Z3536⟩,⟨Z618,Z1478,Z2446,Z3764⟩,⟨(R u82 Z901 82),(R u98 Z1736 98),(R (R Z2934 u59 59) u61 61),Z3907⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4029 u87 87) u117 117),(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1154 u31 31) u55 55),Z2076,Z3331⟩,⟨⟨(R u1 Z414 1),Z4131,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2272 u76 76) u112 112),Z3585⟩,⟨Z651,Z1510,(R u98 (R u82 Z2583 82) 98),Z3813⟩,⟨Z937,(R u34 Z1800 34),Z2989,(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4049,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1225,(R u34 Z2119 34),Z3408⟩,⟨⟨(R u65 Z452 65),Z4150,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1401,(R (R Z2323 u111 111) u125 125),Z3619⟩,⟨(R Z694 u16 16),Z1538,Z2671,Z3841⟩,⟨(R u82 Z997 82),(R u98 Z1840 98),Z3091,Z3946⟩⟩,⟨⟨⟨Z275,(R Z4070 u112 112),Z275,Z275⟩,Z1262,Z2170,Z3464⟩,⟨(R u15 Z524 15),Z1427,Z2354,Z3704⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),Z1644,(R u56 Z2768 56),Z3880⟩,⟨Z1039,(R u34 Z1916 34),(R Z3199 u61 61),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4015,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1114 82),(R (R u103 Z2006 103) u111 111),(R u63 (R u56 Z3272 56) 63)⟩,⟨⟨(R Z379 u16 16),Z4117,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u82 Z1319 82),Z2233,Z3542⟩,⟨(R u15 Z622 15),(R (R Z1496 u95 95) u125 125),Z2488,Z3784⟩,⟨(R u82 Z909 82),(R u98 Z1742 98),(R (R Z2959 u123 123) u125 125),(R Z3912 u115 115)⟩⟩,⟨⟨⟨(R Z163 u2 2),Z4034,(R Z163 u2 2),(R Z163 u2 2)⟩,(R u56 Z1186 56),Z2088,Z3339⟩,⟨⟨(R u1 Z423 1),(R (R Z4135 u112 112) u115 115),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1370,Z2281,Z3594⟩,⟨Z663,Z1516,(R (R Z2615 u55 55) u59 59),Z3826⟩,⟨(R (R Z965 u87 87) u115 115),(R u34 Z1811 34),Z2994,(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4055,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1235,(R u34 Z2131 34),Z3427⟩,⟨⟨(R Z484 u2 2),(R Z4155 u115 115),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1406,Z2329,Z3635⟩,⟨Z702,Z1542,Z2707,Z3854⟩,⟨(R u82 Z1007 82),(R Z1874 u39 39),(R Z3096 u59 59),(R Z3952 u112 112)⟩⟩,⟨⟨⟨Z288,(R Z4074 u117 117),Z288,Z288⟩,Z1273,(R Z2195 u59 59),Z3489⟩,⟨(R u15 Z531 15),(R Z1441 u76 76),Z2364,Z3724⟩,⟨(R (R (R Z826 u76 76) u79 79) u112 112),(R (R Z1654 u95 95) u128 128),(R (R Z2802 u117 117) u120 120),Z3884⟩,⟨Z1057,(R u98 Z1932 98),Z3222,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4000 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1081 18),(R u98 Z1943 98),(R Z3228 u125 125)⟩,⟨⟨(R u15 Z308 15),Z4083,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1283,Z2211,Z3498⟩,⟨(R (R Z560 u76 76) u79 79),Z1453,(R Z2377 u112 112),Z3745⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1666 1) 34),(R u56 (R Z2880 u55 55) 56),Z3898⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4020 u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1126,(R u56 Z2030 56),Z3319⟩,⟨⟨Z401,Z4123,Z401,Z401⟩,(R u82 Z1332 82),Z2241,Z3572⟩,⟨(R u15 Z632 15),Z1501,(R (R (R Z2537 u97 97) u115 115) u117 117),Z3800⟩,⟨Z917,(R Z1768 u39 39),Z2966,(R Z3918 u76 76)⟩⟩,⟨⟨⟨Z194,(R Z4041 u112 112),Z194,Z194⟩,(R u56 Z1192 56),Z2102,Z3375⟩,⟨⟨(R u65 Z437 65),(R Z4141 u115 115),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1392 u95 95) u123 123),(R Z2299 u61 61),Z3603⟩,⟨(R Z668 u79 79),Z1529,(R u56 Z2652 56),Z3831⟩,⟨(R u18 Z973 18),(R u98 Z1826 98),Z3004,(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4060 u117 117),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1247,(R u98 Z2148 98),Z3445⟩,⟨⟨(R u15 Z513 15),(R Z4161 u117 117),(R u15 Z513 15),(R u15 Z513 15)⟩,Z1414,Z2339,Z3644⟩,⟨Z721,Z1552,(R (R Z2726 u55 55) u61 61),Z3866⟩,⟨(R u82 Z1012 82),(R u103 Z1893 103),(R (R Z3120 u123 123) u128 128),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4006 u115 115),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1094 18),(R u98 Z1950 98),(R u63 Z3265 63)⟩,⟨⟨(R u103 Z330 103),(R Z4093 u117 117),(R u103 Z330 103),(R u103 Z330 103)⟩,(R u18 Z1290 18),(R (R Z2221 u111 111) u123 123),Z3510⟩,⟨Z575,(R (R Z1470 u31 31) u61 61),(R u63 Z2394 63),Z3760⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1715 34),Z2912,Z3902⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4026 u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1141,Z2064,Z3325⟩,⟨⟨Z406,(R Z4127 u115 115),Z406,Z406⟩,Z1344,Z2252,Z3578⟩,⟨Z638,Z1506,(R u34 (R u18 Z2560 18) 34),Z3806⟩,⟨Z934,(R u103 Z1790 103),Z2972,(R Z3923 u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4045 u117 117),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u56 Z1200 56),(R Z2112 u97 97),Z3395⟩,⟨⟨(R u65 Z447 65),Z4147,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1397,Z2309,Z3616⟩,⟨Z680,Z1534,Z2656,Z3837⟩,⟨(R u18 Z985 18),(R u98 Z1836 98),Z3071,(R Z3943 u87 87)⟩⟩,⟨⟨⟨Z244,Z4065,Z244,Z244⟩,Z1256,(R u98 Z2158 98),Z3460⟩,⟨(R u15 Z519 15),Z1421,Z2344,Z3665⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R (R Z1630 u16 16) u31 31),(R u56 Z2757 56),Z3875⟩,⟨Z1032,(R u34 Z1910 34),Z3196,(R Z3982 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4012,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1108 82),(R u119 (R u103 Z1996 103) 119),(R u63 (R u56 Z3269 56) 63)⟩,⟨⟨Z363,Z4114,Z363,Z363⟩,(R u18 Z1303 18),Z2228,Z3538⟩,⟨(R u15 Z619 15),Z1479,(R Z2458 u16 16),Z3765⟩,⟨(R u82 Z902 82),(R u98 Z1737 98),(R (R Z2935 u59 59) u61 61),Z3908⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4031 u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1155 u31 31) u55 55),Z2080,Z3333⟩,⟨⟨(R u1 Z417 1),Z4132,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2274 u76 76) u112 112),Z3589⟩,⟨Z652,Z1513,(R u98 (R u82 Z2586 82) 98),Z3816⟩,⟨Z940,(R u34 Z1801 34),Z2990,(R Z3929 u76 76)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4050,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1230 u87 87) u120 120),(R u34 Z2122 34),Z3412⟩,⟨⟨Z459,Z4151,Z459,Z459⟩,Z1402,(R (R Z2325 u111 111) u125 125),Z3620⟩,⟨(R Z695 u16 16),Z1539,Z2693,Z3847⟩,⟨(R u82 Z998 82),Z1850,(R Z3092 u59 59),Z3947⟩⟩,⟨⟨⟨Z276,Z4071,Z276,Z276⟩,Z1265,Z2174,Z3465⟩,⟨(R u15 Z525 15),Z1429,Z2361,Z3716⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),Z1646,Z2778,Z3881⟩,⟨Z1043,(R u34 Z1918 34),(R Z3200 u61 61),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4016,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1115 82),Z2011,(R u63 (R u56 Z3273 56) 63)⟩,⟨⟨Z387,(R Z4118 u115 115),Z387,Z387⟩,(R u82 Z1322 82),Z2235,Z3543⟩,⟨Z626,(R (R Z1497 u95 95) u125 125),Z2499,Z3786⟩,⟨(R u82 Z910 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2960 u123 123) u125 125),(R Z3913 u117 117)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4035,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1187,Z2089,Z3341⟩,⟨⟨(R u1 Z424 1),(R (R Z4136 u112 112) u117 117),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1375,Z2283,Z3595⟩,⟨Z664,Z1525,(R (R Z2616 u55 55) u59 59),Z3827⟩,⟨(R (R Z966 u87 87) u115 115),(R u34 Z1812 34),Z2995,(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4056 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1236,(R u34 Z2134 34),Z3432⟩,⟨⟨Z491,(R Z4156 u115 115),Z491,Z491⟩,Z1407,Z2330,Z3637⟩,⟨Z707,Z1545,Z2719,Z3858⟩,⟨(R u82 Z1008 82),(R Z1875 u39 39),Z3112,Z3953⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4076,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1274,(R Z2196 u59 59),Z3491⟩,⟨Z536,(R Z1444 u76 76),Z2365,Z3726⟩,⟨Z830,(R (R Z1655 u95 95) u128 128),(R u56 Z2871 56),Z3885⟩,⟨(R (R Z1071 u87 87) u117 117),(R u98 Z1936 98),(R (R Z3224 u125 125) u128 128),Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4002,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1083 18),(R u98 Z1944 98),(R Z3229 u128 128)⟩,⟨⟨(R u15 Z314 15),(R Z4085 u112 112),(R u15 Z314 15),(R u15 Z314 15)⟩,Z1285,(R (R Z2217 u111 111) u123 123),Z3500⟩,⟨(R (R Z561 u76 76) u79 79),Z1455,(R Z2381 u112 112),Z3756⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1668 1) 34),(R u56 (R Z2881 u55 55) 56),Z3899⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4023 u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1130,(R u56 Z2031 56),Z3321⟩,⟨⟨Z402,(R Z4124 u112 112),Z402,Z402⟩,(R u82 Z1334 82),Z2242,Z3574⟩,⟨(R u15 Z633 15),Z1502,Z2541,Z3801⟩,⟨Z922,(R Z1769 u39 39),Z2968,(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4042,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1196,Z2103,Z3380⟩,⟨⟨(R u65 Z441 65),(R Z4142 u115 115),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1393 u95 95) u123 123),(R Z2300 u61 61),Z3613⟩,⟨(R Z670 u79 79),Z1530,(R u56 Z2653 56),Z3832⟩,⟨(R u18 Z981 18),(R u98 Z1827 98),Z3015,(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4062,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1248,(R u98 Z2151 98),Z3452⟩,⟨⟨Z515,Z4165,Z515,Z515⟩,Z1415,Z2341,Z3651⟩,⟨Z722,Z1606,Z2753,Z3868⟩,⟨Z1023,(R (R Z1903 u97 97) u117 117),(R Z3121 u123 123),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4007 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1095 18),Z1955,(R u63 (R u56 Z3266 56) 63)⟩,⟨⟨(R u103 Z333 103),Z4097,(R u103 Z333 103),(R u103 Z333 103)⟩,(R u18 Z1293 18),(R (R Z2222 u111 111) u123 123),Z3517⟩,⟨(R Z588 u16 16),(R (R Z1471 u31 31) u61 61),(R u63 (R u15 Z2398 15) 63),Z3762⟩,⟨(R u18 Z890 18),(R u34 (R Z1729 u2 2) 34),Z2922,Z3903⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4027 u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1151 u31 31) u55 55),Z2067,Z3327⟩,⟨⟨(R u1 Z408 1),(R Z4128 u117 117),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1355,Z2257,Z3579⟩,⟨Z643,Z1507,(R u34 (R u18 Z2561 18) 34),Z3809⟩,⟨Z935,(R (R Z1796 u97 97) u115 115),Z2977,(R Z3924 u76 76)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4047,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u56 Z1202 56),(R Z2114 u97 97),Z3397⟩,⟨⟨(R u65 Z449 65),Z4148,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1399,Z2311,Z3617⟩,⟨Z690,Z1535,(R u56 Z2664 56),Z3839⟩,⟨(R u18 Z986 18),(R u98 Z1837 98),Z3086,Z3944⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4068,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1259,(R u98 Z2160 98),Z3462⟩,⟨Z520,Z1424,Z2345,Z3670⟩,⟨(R (R u15 Z746 15) u16 16),(R (R Z1631 u16 16) u31 31),Z2762,Z3876⟩,⟨Z1037,(R u34 Z1911 34),Z3197,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4013,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1109 82),(R u119 (R u103 Z2000 103) 119),(R u63 Z3270 63)⟩,⟨⟨(R Z377 u16 16),(R Z4115 u112 112),(R Z377 u16 16),(R Z377 u16 16)⟩,(R u18 Z1306 18),Z2229,Z3539⟩,⟨(R u15 Z620 15),(R Z1494 u95 95),(R Z2459 u16 16),Z3773⟩,⟨(R u82 Z906 82),(R u98 Z1739 98),(R (R Z2938 u59 59) u61 61),(R Z3909 u112 112)⟩⟩,⟨⟨⟨Z139,(R Z4032 u87 87),Z139,Z139⟩,Z1182,Z2083,Z3335⟩,⟨⟨(R u1 Z420 1),(R Z4133 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2275 u76 76) u112 112),Z3591⟩,⟨Z653,Z1514,(R u98 (R u82 Z2587 82) 98),Z3817⟩,⟨Z941,(R u34 Z1802 34),Z2991,(R Z3930 u76 76)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4051,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1231 u87 87) u120 120),(R u34 Z2125 34),Z3417⟩,⟨⟨Z472,Z4152,Z472,Z472⟩,Z1403,(R (R Z2326 u111 111) u125 125),Z3632⟩,⟨Z700,Z1540,(R (R Z2695 u115 115) u120 120),Z3848⟩,⟨(R u82 Z999 82),Z1852,(R Z3093 u59 59),Z3950⟩⟩,⟨⟨⟨Z277,Z4072,Z277,Z277⟩,Z1267,(R Z2191 u59 59),Z3467⟩,⟨(R u15 Z529 15),Z1433,Z2362,Z3719⟩,⟨Z817,Z1649,Z2799,Z3882⟩,⟨Z1044,(R u34 Z1922 34),(R Z3201 u61 61),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4017 u87 87),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1119 82),(R u56 Z2025 56),(R u63 Z3274 63)⟩,⟨⟨Z393,(R Z4119 u117 117),Z393,Z393⟩,(R u82 Z1323 82),Z2236,Z3553⟩,⟨Z628,(R Z1498 u125 125),Z2511,Z3787⟩,⟨(R u82 Z912 82),Z1746,(R (R Z2961 u123 123) u125 125),Z3915⟩⟩,⟨⟨⟨Z173,Z4036,Z173,Z173⟩,(R u56 Z1189 56),Z2091,Z3351⟩,⟨⟨(R u1 Z426 1),(R Z4138 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1381,Z2285,Z3596⟩,⟨(R Z665 u79 79),Z1526,(R (R Z2619 u55 55) u59 59),Z3828⟩,⟨Z970,(R u34 Z1813 34),Z2997,(R (R Z3934 u76 76) u115 115)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4057,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1239,(R u34 Z2135 34),Z3434⟩,⟨⟨(R (R Z507 u66 66) u76 76),(R Z4157 u115 115),(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,Z1411,Z2331,Z3639⟩,⟨Z711,Z1546,(R (R Z2721 u55 55) u61 61),Z3860⟩,⟨(R u82 Z1009 82),(R u103 Z1880 103),Z3113,Z3954⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4077,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1277,Z2198,Z3493⟩,⟨Z554,(R Z1446 u76 76),Z2374,Z3733⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1656 u95 95) u128 128),(R u56 Z2872 56),Z3886⟩,⟨(R (R Z1072 u87 87) u117 117),(R u98 Z1937 98),(R (R Z3225 u125 125) u128 128),Z3997⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
