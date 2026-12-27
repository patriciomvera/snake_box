import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2521676 : Store4 := (node (node (node (node (node (lf 90119) (lf 1876141) (lf 14832804051) (lf 3195211)) (node (lf 918828891648401546) (lf 11879686289) (lf 68725718556701) (lf 3506559)) (node (lf 47832447000599) (lf 33539064487963) (lf 1630361895557480490) (lf 10604068894)) (node (lf 102815008776331) (lf 5973352521) (lf 3260675) (lf 14362124374))) (node (node (lf 4765048839) (lf 2751782921) (lf 119311441748167) (lf 3162467)) (node (lf 1187857) (lf 837769598262853778) (lf 139103053717661) (lf 9664544784)) (node (lf 100615985488007) (lf 68723570860085) (lf 13577380161132188991536) (lf 1876131)) (node (lf 990878240020267148) (lf 6241755211) (lf 3490073) (lf 868453))) (node (node (lf 92919001325703) (lf 58827831861259) (lf 66526426882073) (lf 3408241)) (node (lf 936845489248256136) (lf 12685058197) (lf 106390194929469984315408416) (lf 10201382936)) (node (lf 119307280507029) (lf 16980091053) (lf 112434676557187076642734132) (lf 835630)) (node (lf 87421577519247) (lf 1712327) (lf 3309867) (lf 16912449656))) (node (node (lf 10403029131) (lf 11879686285) (lf 1008925627771322520) (lf 3449251)) (node (lf 14161436819) (lf 1515577) (lf 1612345848116297798) (lf 10469818396)) (node (lf 32437539397651) (lf 1679561) (lf 139104597409980) (lf 117660227125306)) (node (lf 1335331) (lf 15101206673) (lf 3359035) (lf 1335331)))) (node (node (node (lf 1204359) (lf 30239724216359) (lf 16443449557) (lf 3293523)) (node (lf 25840603766799) (lf 32439284441139) (lf 16980386013) (lf 86871082516496)) (node (lf 47832447049751) (lf 1414163272303001626) (lf 62129722712109) (lf 376867)) (node (lf 12550627467) (lf 14564270279) (lf 3416479) (lf 14362214486))) (node (node (lf 13355786375) (lf 11879653543) (lf 118761685926086) (lf 3408231)) (node (lf 82208726765350394861289480) (lf 7852171315) (lf 6510338079) (lf 85772107743256)) (node (lf 6715326495144419672198) (lf 68723570810909) (lf 7852417075) (lf 917539)) (node (lf 1302559) (lf 7315628109) (lf 3408159) (lf 983141))) (node (node (lf 900812294115631238) (lf 102266125508770) (lf 66526963769417) (lf 3506545)) (node (lf 5570224147) (lf 1499191) (lf 15101296848) (lf 138548666662936)) (node (lf 119309428007061) (lf 9298010295745849426076) (lf 13872528070710125199448) (lf 16912449582)) (node (lf 10671538318) (lf 1630351) (lf 3457327) (lf 10671538318))) (node (node (lf 11476885643) (lf 26941189349415) (lf 14161633435) (lf 3219847)) (node (lf 99516339626131) (lf 66524279136281) (lf 1908841) (lf 138548935098396)) (node (lf 10404098780955983101962) (lf 125358554317000) (lf 1056863) (lf 12483084346)) (node (lf 811043) (lf 1728595) (lf 3309885) (lf 811043)))) (node (node (node (lf 1335443) (lf 56628003266567) (lf 16443416725) (lf 3490135)) (node (lf 87420906365067) (lf 3959873587) (lf 16980353229) (lf 100065222246416)) (node (lf 87421443301511) (lf 103916399648923) (lf 68726792233005) (lf 12482723875)) (node (lf 51131384569883) (lf 14564270217) (lf 3547567) (lf 15369764960))) (node (node (lf 11208417415) (lf 15637815465) (lf 118211594469526) (lf 3359083)) (node (lf 97316511015049) (lf 93091568025198314593337364) (lf 53332555800657) (lf 10200924184)) (node (lf 7896026205551489900678) (lf 12685107381) (lf 203416228479026) (lf 16912769148)) (node (lf 17044242358287) (lf 14832771277) (lf 3522847) (lf 917606))) (node (node (lf 1812045835) (lf 4094009387) (lf 123709622509781) (lf 3424627)) (node (lf 10134659219) (lf 1396146124410372118) (lf 827491) (lf 10469359644)) (node (lf 972878684850667668) (lf 1540280) (lf 2072701) (lf 123157516910646)) (node (lf 53328528793629) (lf 62127843418129) (lf 3359031) (lf 53328528793629))) (node (node (lf 1155085) (lf 1360113478899417126) (lf 14765605018) (lf 3441021)) (node (lf 954862087519248530) (lf 11511308765289616048152) (lf 66527500754985) (lf 100066161770526)) (node (lf 10671595675) (lf 14430052551) (lf 8658067553) (lf 138550948364346)) (node (lf 10773348927599370633250) (lf 14430150867) (lf 3178821) (lf 10773348927599370633250)))) (node (node (node (lf 1543626759) (lf 100066833784994) (lf 52232775721031) (lf 3473761)) (node (lf 10671497359) (lf 102816485367955) (lf 123709890928797) (lf 123154966773776)) (node (lf 118209782161559) (lf 103366643761306) (lf 130307430383788) (lf 14362632278)) (node (lf 121506572230805) (lf 1679563) (lf 3375377) (lf 15033368672))) (node (node (lf 1122313) (lf 58827026571307) (lf 53332287348809) (lf 3539307)) (node (lf 792713258540826760) (lf 16443154611) (lf 106390194929471084095537232) (lf 117657945423896)) (node (lf 31337759301641) (lf 139100906021037) (lf 8121131061) (lf 14362001454)) (node (lf 10551960966121102983190) (lf 14832738445) (lf 3309861) (lf 983146))) (node (node (lf 2885902347) (lf 11879686315) (lf 119311441666201) (lf 3252619)) (node (lf 12013723795) (lf 101167352135846) (lf 1908965) (lf 117658213859356)) (node (lf 1269787) (lf 614467) (lf 14020102025498824900668) (lf 12214681654)) (node (lf 18143888220177) (lf 15101206733) (lf 3506487) (lf 18143888220177))) (node (node (lf 95117487743115) (lf 1450033) (lf 53332555767837) (lf 3383707)) (node (lf 17044108140551) (lf 12416622745) (lf 59930565173291) (lf 123155906297886)) (node (lf 10537361547) (lf 1646665) (lf 3162371) (lf 868419)) (node (lf 1417385) (lf 5973385299) (lf 3342661) (lf 1417385))))) (node (node (node (node (lf 155659) (lf 1876149) (lf 16443416787) (lf 3244363)) (node (lf 918828892453707914) (lf 11879653521) (lf 68725718491165) (lf 3539327)) (node (lf 30238650327059) (lf 33539064422427) (lf 1941613) (lf 10604118046)) (node (lf 10671579275) (lf 7047094345) (lf 3293443) (lf 15369683030))) (node (node (lf 9597689991) (lf 7046766631) (lf 119311441748119) (lf 3309923)) (node (lf 44532435656719) (lf 1482805) (lf 139103053652125) (lf 9664593936)) (node (lf 118208171532423) (lf 33539064438813) (lf 13577380161132188794928) (lf 1335398)) (node (lf 990895282651873428) (lf 7315497035) (lf 3293467) (lf 1876074))) (node (node (lf 110511187370119) (lf 90067113590792198824411146) (lf 66526963769429) (lf 3441009)) (node (lf 936845489248239752) (lf 16443220149) (lf 123709890961617) (lf 10201415704)) (node (lf 101715094462601) (lf 16980091037) (lf 138554908639444) (lf 868398)) (node (lf 87421510402190) (lf 1712271) (lf 3359023) (lf 87421510402190))) (node (node (lf 10403045515) (lf 15906250925) (lf 14832787659) (lf 3473785)) (node (lf 1220629) (lf 66524279136309) (lf 1612345848116297766) (lf 10469851164)) (node (lf 32437539397643) (lf 1745097) (lf 139104597278908) (lf 123157785346106)) (node (lf 319523) (lf 123709085556881) (lf 3391803) (lf 319523)))) (node (node (node (lf 1335431) (lf 56628003282983) (lf 14564368533) (lf 3342675)) (node (lf 25840603750411) (lf 3691421747) (lf 15101304989) (lf 9663963152)) (node (lf 84023517438318590189256710) (lf 1414163272302936090) (lf 68726792478797) (lf 1335342)) (node (lf 6862900449933387776138) (lf 13490512009) (lf 3449251) (lf 14362280022))) (node (node (lf 10134610055) (lf 12416524455) (lf 972895731106496662) (lf 3424615)) (node (lf 82209907429036952849072140) (lf 4094107701) (lf 6376054815) (lf 86871619387416)) (node (lf 7895918115861830975622) (lf 68723570745373) (lf 203417436569682) (lf 1335408)) (node (lf 18144022454295) (lf 14027432139) (lf 3440927) (lf 1876088))) (node (node (lf 900812294652502150) (lf 94569476931722) (lf 53332287234073) (lf 3539313)) (node (lf 3422773267) (lf 1396146674501828646) (lf 15101264080) (lf 86871887822876)) (node (lf 119309428007049) (lf 12685090993) (lf 13872528070710125199416) (lf 102266795671606)) (node (lf 87421510402190) (lf 114362766901390) (lf 3522863) (lf 87421510402190))) (node (node (lf 13624369291) (lf 26941189349391) (lf 14765670602) (lf 3375485)) (node (lf 99516339658901) (lf 66524279119897) (lf 66528037642343) (lf 10603487262)) (node (lf 87421711769747) (lf 1630279) (lf 25636634718) (lf 12483117114)) (node (lf 1368227) (lf 5839167571) (lf 3326269) (lf 1368227)))) (node (node (node (lf 89070240874630) (lf 56628540137479) (lf 1761367) (lf 3318163)) (node (lf 9731956875) (lf 3691405331) (lf 14832738461) (lf 102264245534736)) (node (lf 100615985504407) (lf 846779546229620890) (lf 110016382146554406048989228) (lf 12483584058)) (node (lf 51131384569877) (lf 8560262142083443769480) (lf 3383707) (lf 15033221216))) (node (node (lf 13355901063) (lf 12416524425) (lf 1777753) (lf 3391851)) (node (lf 114910844559503) (lf 12416622771) (lf 53332555800609) (lf 100065759117336)) (node (lf 7896026205551422750854) (lf 12685107373) (lf 2007157) (lf 12214255662)) (node (lf 52228882915343) (lf 15906513101) (lf 3178789) (lf 983142))) (node (node (lf 5033271307) (lf 7315234859) (lf 119311441764505) (lf 3473779)) (node (lf 10403094675) (lf 101717107957911) (lf 860261) (lf 100066027552796)) (node (lf 7969822186296669536392) (lf 1540272) (lf 68727329366109) (lf 12214640694)) (node (lf 18144022437905) (lf 62128917192777) (lf 3408183) (lf 18144022437905))) (node (node (lf 15944059559947) (lf 1360113478899417102) (lf 14094516378) (lf 3473789)) (node (lf 1237015) (lf 12416639157) (lf 66528037642313) (lf 102265185058846)) (node (lf 102814874558611) (lf 13490512007) (lf 8658034801) (lf 14362001475)) (node (lf 1384611) (lf 14430134419) (lf 3195205) (lf 1384611)))) (node (node (node (lf 2617368583) (lf 92370185240710) (lf 12617996333166656897046) (lf 3490145)) (node (lf 10671480971) (lf 102816619585683) (lf 139103322218701) (lf 9664503824)) (node (lf 100615985488019) (lf 102816283967642) (lf 62129722695761) (lf 15033172003)) (node (lf 103914386137229) (lf 1663115) (lf 3457297) (lf 138553498501216))) (node (node (lf 9740205152083657170950) (lf 32438747488267) (lf 66526963769431) (lf 3309933)) (node (lf 936828446616682632) (lf 12685090997) (lf 106390194929471084095537184) (lf 123155503644696)) (node (lf 48929945346057) (lf 12685058205) (lf 8389566549) (lf 15033172014)) (node (lf 10551960966121102983182) (lf 8707854109071898132620) (lf 3326245) (lf 16912449642))) (node (node (lf 5033385995) (lf 12684992683) (lf 123709622493337) (lf 3375481)) (node (lf 14161207443) (lf 101167352135830) (lf 1941733) (lf 123155772080156)) (node (lf 17044376608787) (lf 680003) (lf 14020102025498824769596) (lf 12214730806)) (node (lf 53328528777241) (lf 14027432081) (lf 3522871) (lf 53328528777241))) (node (node (lf 112709673787531) (lf 62125695688749) (lf 68725987057741) (lf 3408255)) (node (lf 30238650343447) (lf 12416524441) (lf 1630362445917470794) (lf 10604027934)) (node (lf 12550643867) (lf 5436416071) (lf 3187075) (lf 917571)) (node (lf 1482921) (lf 6241820755) (lf 3211591) (lf 1482921))))) (node (node (node (node (lf 9518817198302440800262) (lf 1026919682631073954) (lf 14295916693) (lf 3342667)) (node (lf 1171471) (lf 97318323159184) (lf 15101305045) (lf 83572547584016)) (node (lf 47830836371475) (lf 32439015923739) (lf 68727060930667) (lf 10604183582)) (node (lf 12550660251) (lf 5973286921) (lf 3326211) (lf 14362132566))) (node (node (lf 10134560903) (lf 3825606697) (lf 119311441649815) (lf 3342691)) (node (lf 44533509398543) (lf 3825639475) (lf 9298167940976408625308) (lf 9664659472)) (node (lf 118209782210711) (lf 68723570860077) (lf 13577380161131920359472) (lf 868387)) (node (lf 990895282651873420) (lf 6241787981) (lf 3391773) (lf 917605))) (node (node (lf 92919001391241) (lf 90068884478223274941366282) (lf 53332287332377) (lf 3457393)) (node (lf 1812127763) (lf 16443154581) (lf 123709823844560) (lf 10201464856)) (node (lf 119307280507017) (lf 139100905971869) (lf 134705476960436) (lf 917550)) (node (lf 10671571094) (lf 1663175) (lf 3408175) (lf 10671571094))) (node (node (lf 11476787339) (lf 12684992653) (lf 14832787611) (lf 3539321)) (node (lf 46732801187861) (lf 31339772715033) (lf 1612345848116068390) (lf 10469900316)) (node (lf 32437673615379) (lf 1745101) (lf 139104060407996) (lf 12483076154)) (node (lf 352291) (lf 123709085524113) (lf 3473723) (lf 352291)))) (node (node (node (lf 1204363) (lf 30239724199943) (lf 16443482325) (lf 3408215)) (node (lf 25840603750407) (lf 3959857203) (lf 16980353237) (lf 10939924496)) (node (lf 87421443301523) (lf 1414162721943142426) (lf 68727060930637) (lf 12214255651)) (node (lf 1286173) (lf 14564335817) (lf 3482023) (lf 138552827412566))) (node (node (lf 11208351879) (lf 12416589993) (lf 118761685926038) (lf 3457383)) (node (lf 82209907429036952849072136) (lf 7852204085) (lf 1843297) (lf 10200834072)) (node (lf 7896026205551489900690) (lf 11658617006051033448476) (lf 203417436569650) (lf 983075)) (node (lf 18144022454287) (lf 14832738507) (lf 3473695) (lf 16913309820))) (node (node (lf 900812294652559497) (lf 1417261) (lf 66526963769369) (lf 3359091)) (node (lf 5570256915) (lf 1396146674501828630) (lf 7181492323) (lf 10469269532)) (node (lf 828746454143238280) (lf 12617973936) (lf 13872528070710125068344) (lf 12214362166)) (node (lf 18144022470681) (lf 1712209) (lf 3277107) (lf 18144022470681))) (node (node (lf 13624500363) (lf 25841409253391) (lf 120960373571738) (lf 3391869)) (node (lf 117108525703317) (lf 66524279021593) (lf 62129454243913) (lf 10940039198)) (node (lf 87421711769739) (lf 12027664485213765386246) (lf 8658067577) (lf 12483166266)) (node (lf 1400995) (lf 5839151123) (lf 3350935) (lf 1400995)))) (node (node (node (lf 1105927) (lf 88859811120682653817520134) (lf 52232775721043) (lf 3375457)) (node (lf 87420906365063) (lf 92484965266054652776169490) (lf 16980353181) (lf 9664225296)) (node (lf 118208171548823) (lf 103366643826858) (lf 139104127393965) (lf 1335363)) (node (lf 85837127537679366701088780) (lf 1663051) (lf 3178761) (lf 15033253984))) (node (node (lf 13356032135) (lf 1400875) (lf 53332287348821) (lf 3441003)) (node (lf 97316510998665) (lf 12685058227) (lf 53332555735073) (lf 102264782405656)) (node (lf 1253401) (lf 12685107357) (lf 8389599349) (lf 12482723886)) (node (lf 52228882882575) (lf 14027432077) (lf 3195173) (lf 16912449638))) (node (node (lf 1812062219) (lf 4094042157) (lf 123709622509769) (lf 3539315)) (node (lf 12013707411) (lf 100617327796375) (lf 893029) (lf 102265050841116)) (node (lf 972878684850667656) (lf 1507504) (lf 68726792364093) (lf 15369420854)) (node (lf 53328528793625) (lf 53331750363153) (lf 3424567) (lf 53328528793625))) (node (node (lf 24740957921293) (lf 1360113478899384334) (lf 1810525) (lf 3539325)) (node (lf 17044108140563) (lf 12416639145) (lf 66528037642281) (lf 10603749406)) (node (lf 10537361555) (lf 14430036103) (lf 8658034785) (lf 15033172035)) (node (lf 1417379) (lf 117661972979858) (lf 3260741) (lf 1417379)))) (node (node (node (lf 4764852231) (lf 3288670247) (lf 12617996333166656798742) (lf 3514795)) (node (lf 10671480967) (lf 819754100241744018) (lf 123709890863261) (lf 15369109520)) (node (lf 118208171532435) (lf 1548349) (lf 62129454063665) (lf 15033720928)) (node (lf 121508719730837) (lf 1679437) (lf 3522833) (lf 835685))) (node (node (lf 84122371432583) (lf 58827831894059) (lf 53332287348761) (lf 3285391)) (node (lf 7674638247921714299016) (lf 12416622741) (lf 106390194929471084095471648) (lf 10201374744)) (node (lf 84628054252200188107210772) (lf 16980091061) (lf 68727597867093) (lf 827438)) (node (lf 10551960966121102950414) (lf 14027415751) (lf 3211559) (lf 983152))) (node (node (lf 5033517067) (lf 15906218155) (lf 123709622395033) (lf 3408249)) (node (lf 12013756563) (lf 101167352037526) (lf 2007269) (lf 10469810204)) (node (lf 17044376608779) (lf 811075) (lf 14020102025498287898684) (lf 12214796342)) (node (lf 53328528777233) (lf 15101206729) (lf 3211577) (lf 53328528777233))) (node (node (lf 95118293082253) (lf 62125695688745) (lf 53332555702301) (lf 3441023)) (node (lf 47830836387863) (lf 833265998702641304) (lf 1630362445917470762) (lf 15369224222)) (node (lf 102815008776339) (lf 5973286983) (lf 3195139) (lf 983107)) (node (lf 1876137) (lf 7852499029) (lf 3342663) (lf 1876137))))) (node (node (node (node (lf 1138823) (lf 1368103) (lf 14832836821) (lf 3162451)) (node (lf 25839664226315) (lf 1466419) (lf 15101305037) (lf 85771570872336)) (node (lf 30238650327047) (lf 1414163272303001642) (lf 62129722712141) (lf 138549069316126)) (node (lf 12550627475) (lf 14027399367) (lf 3350935) (lf 14362165334))) (node (node (lf 11208302727) (lf 7046897705) (lf 118211661586583) (lf 3359079)) (node (lf 44533509529617) (lf 4094074931) (lf 6510338135) (lf 138548129792016)) (node (lf 118209782145159) (lf 68723570860061) (lf 7852548147) (lf 1335402)) (node (lf 990895282651824268) (lf 7315529805) (lf 3359007) (lf 1876080))) (node (node (lf 110512261177481) (lf 102815948431499) (lf 66526426865689) (lf 3482023)) (node (lf 3422740499) (lf 9002857885867424759956) (lf 15101296856) (lf 10201530392)) (node (lf 101715094446217) (lf 139100905906333) (lf 66528306077785) (lf 983086)) (node (lf 10671571086) (lf 1663119) (lf 3440943) (lf 10671571086))) (node (node (lf 13624270987) (lf 15906349229) (lf 14832722075) (lf 3187075)) (node (lf 86321931657363) (lf 66524279136297) (lf 1612345298024710182) (lf 10469965852)) (node (lf 32437673615371) (lf 1876173) (lf 1139544861982818492) (lf 15369453626)) (node (lf 417827) (lf 1008921229187940496) (lf 3522875) (lf 417827)))) (node (node (node (lf 1335435) (lf 56628540203047) (lf 14832803989) (lf 3424599)) (node (lf 9961376916589078724614) (lf 32439284424723) (lf 14832803997) (lf 9664053264)) (node (lf 118207768879251) (lf 103916399648939) (lf 68727060930605) (lf 12215148598)) (node (lf 51129237069845) (lf 14027399305) (lf 3514795) (lf 15033213024))) (node (node (lf 13355835527) (lf 11879653513) (lf 118761685827734) (lf 3539303)) (node (lf 114908697059469) (lf 7852236853) (lf 53332690018385) (lf 10939990040)) (node (lf 7896026202252887867526) (lf 11658900734476825231388) (lf 203417436438578) (lf 1335416)) (node (lf 18144022421519) (lf 15906480331) (lf 3490079) (lf 868454))) (node (node (lf 1138699) (lf 3288703019) (lf 66526426767385) (lf 3391859)) (node (lf 5570453523) (lf 1396146674501730326) (lf 106993846205060452603936802) (lf 10940022812)) (node (lf 972861642219094152) (lf 12617973936) (lf 13872528070709319761976) (lf 117659958689846)) (node (lf 18144022470673) (lf 62128917192781) (lf 3424565) (lf 18144022470673))) (node (node (lf 7453250302387237781643) (lf 11142049619144025096206) (lf 14765670554) (lf 3416479)) (node (lf 954862087250813074) (lf 11511025036863824265240) (lf 66527500755017) (lf 10603577374)) (node (lf 102815008792731) (lf 12027736542807803314182) (lf 8658067569) (lf 12483231802)) (node (lf 1466531) (lf 12470386349580669698066) (lf 3547567) (lf 1466531)))) (node (node (node (lf 2617319431) (lf 100616656707719) (lf 48934106587159) (lf 3440993)) (node (lf 9731956871) (lf 102816619602099) (lf 139103322218709) (lf 117657408552976)) (node (lf 118207768879239) (lf 103366643826842) (lf 138554371768524) (lf 14362001443)) (node (lf 103914386186389) (lf 1486229663507824650) (lf 3211535) (lf 15033303136))) (node (node (lf 7305658333200028598407) (lf 32438747504683) (lf 66526426882133) (lf 3457387)) (node (lf 114910844559501) (lf 12148170901) (lf 53332287299617) (lf 10201096216)) (node (lf 31338296188951) (lf 16980091067) (lf 8121131093) (lf 548910)) (node (lf 10551681742394114621454) (lf 15906611405) (lf 3227941) (lf 917610))) (node (node (lf 2885804043) (lf 7315365933) (lf 123709622509721) (lf 3309941)) (node (lf 10403111059) (lf 828762948696850582) (lf 958565) (lf 10469531676)) (node (lf 972878684850651272) (lf 581699) (lf 14020102025498824900700) (lf 12214648886)) (node (lf 53328528793617) (lf 62128917192721) (lf 3473719) (lf 53328528793617))) (node (node (lf 86321394720907) (lf 1360112928808026126) (lf 68725987057749) (lf 3359103)) (node (lf 30238247673875) (lf 12416639129) (lf 15638233256) (lf 117658348077086)) (node (lf 102814874558603) (lf 117661167575174) (lf 8657969249) (lf 835651)) (node (lf 1482915) (lf 1744981) (lf 3293509) (lf 1482915)))) (node (node (node (lf 2617434119) (lf 3825541159) (lf 12617996332616565440534) (lf 3539297)) (node (lf 711647915559436422) (lf 837768498751226002) (lf 139103322218653) (lf 9664512016)) (node (lf 118209782145171) (lf 33539064504349) (lf 13577380161132188991568) (lf 1335397)) (node (lf 846763051944411276) (lf 5436448843) (lf 3293463) (lf 1876070))) (node (node (lf 110510650499207) (lf 58827026554891) (lf 66526426882121) (lf 3375473)) (node (lf 936845489248256140) (lf 16443187381) (lf 106390194929471083827036192) (lf 15369175064)) (node (lf 84628054252200188107210760) (lf 12684992669) (lf 68727597867061) (lf 1876014)) (node (lf 10551960965571011592206) (lf 1712331) (lf 3162411) (lf 16912449648))) (node (node (lf 9597722763) (lf 12685025453) (lf 977398781112287384) (lf 3424633)) (node (lf 14161240211) (lf 100617260679318) (lf 57731273482279) (lf 15369207836)) (node (lf 32437673631771) (lf 11953940565911115726914) (lf 139104597410012) (lf 138550679928886)) (node (lf 53328528744465) (lf 14027399313) (lf 3277113) (lf 53328528744465))) (node (node (lf 112711552966797) (lf 62125695688721) (lf 68725987057693) (lf 3473791)) (node (lf 30238247673863) (lf 1531963) (lf 1630362445917274154) (lf 10604036126)) (node (lf 10671579283) (lf 7047028807) (lf 3227907) (lf 123159664394326)) (node (lf 1482925) (lf 14564368595) (lf 3162443) (lf 1482925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f0e34c827f0e75 0x9ca3e2c38d06d1 0x19e431347c78112 0x169e33c85a68f93) (w 0x1e623e5c6610b8d 0x1b023e6c79309d6 0x1f4627587cf889a 0x1ef43cb844d0d89)) (q (w 0x1ecc3e787928fa7 0x1f56330865e8f9f 0x1f5e32f86610c85 0xda23ecc38d08c1) (w 0x19e42e147db88b2 0x197c33086168b87 0x13ac2a44617897e 0x164c33b856a8cbf))) (q (q (w 0x1f7e33c865a8fbb 0x18543f0c6790ced 0x1f9625f87e38ad6 0x197c27087c90cb5) (w 0x19e42f047e789d6 0x1ec41eb869e8fd3 0x1c0c1eb86888fd7 0x1fbe2c6862c8fdb)) (q (w 0x1f8432d47f189ce 0x17423f9c56b0fc3 0xb8416d47df8fbe 0x1fde1d587c48feb) (w 0x19dc3fcc6790c7d 0x1fee2b585250cef 0x1ff61ed83df06d1 0x9c23ffc5910b61)))) (q (q (q (w 0x170c31f4801841e 0x1a06340856a9007 0x16c42b585910d05 0x172432385ac8b63) (w 0x201608881c88b5b 0x9ca403c117085d 0x1bbc3798809847a 0x14fc19085589017)) (q (w 0xe34217480d8ada 0x1fe43134387870e 0x153c3eb85208c4f 0x96c12e8560901f) (w 0x204e1a181a49023 0x131c26483ff0fed 0x81240ac47108de 0x1174265481785f2))) (q (q (w 0x206e08a81c49033 0x1d3a40ec1150391 0x207e0e28113022a 0x19aa410c7190025) (w 0xd0c38348238b26 0x209e30e861a904b 0x178a414c58b0ba9 0x1cc4009482b8cde)) (q (w 0x20be38e8012905b 0xd22418c7130025 0xd441aa883384be 0xd7c2c385f8906b) (w 0xf741b448378b76 0x132c24d84971073 0x121c41c483b898e 0x19f633e856a9073))))) (q (q (q (q (w 0xda424d83d90991 0x20f641d845d08b6 0x126e24d849706d1 0xd042b2826306a5) (w 0x205e17d8816907f 0x2106248839908e1 0x1722229c4530fb5 0x26c41747db8b1a)) (q (w 0x1c6404d80129087 0xda2422c843094e 0x12ac3c6484787b2 0x1c8400948498e0e) (w 0xf74426c3691097 0x5fc0c18012909f 0x214e33c85d090a3 0x17623efc7df059d))) (q (q (w 0x13742af48558b1e 0x1984307485789b6 0x216641485aa8c1f 0xda42a283b30abd) (w 0x2176387801290b7 0x172442fc6470cfd 0x218613a85c98ad6 0x218e17b81130299)) (q (w 0xda22e5c5910b95 0xa4416848658922 0x21a6337866c90cf 0x16d22c7c58f0b5d) (w 0x16be0f885dd0cd2 0x71a435c48506d1 0x21be0c0886d8136 0xcdc3d68731102d)))) (q (q (q (w 0x1c6410248718666 0x17c41af47198f06 0x7b40f7831490e7 0x136c26e856090eb) (w 0x205e43a881710ef 0x1cc63d687310409 0x205e17c82fb102e 0x161e0f885870b75)) (q (w 0x16ee2c4864f0a5d 0xe6c238460d8c1a 0x21e608681c490eb 0x129c37c487b82fa) (w 0xcdc18b487d8956 0x220619b831890ff 0x220e3b184a70ec1 0xb7a442c3f30859))) (q (q (w 0x174a443c1eb03de 0xa4418448899056 0x22360bf81c49117 0x21640db488f8236) (w 0x15c42b687989123 0x15cc2bb87989127 0x1f2e3e585d4912b 0xb04207819d01e1)) (q (w 0x1bbc2558738833b 0x1bf42558782912f 0x226e068819c9133 0x22760ab8155098e) (w 0xb04069819701e1 0x218c44e81c50816 0x227617b83510226 0x139244fc39b08d5)))))) (q (q (q (q (q (w 0x12ac3c548a189d6 0x189c29248a38e0a 0x229e3858012914b 0x3c2443c8870025) (w 0x666069840f0332 0x21f43bf84a90ded 0x1e4c25486fe9153 0x22b626687009157)) (q (w 0x12a4457c4cd0f29 0xadc07848b1915a 0x1bf425487909167 0x1c7425486ec916b) (w 0x9d42d681bc8e3b 0x86e0f5821a8b5b 0x1ef245bc5b10379 0x225644a87970aea))) (q (q (w 0x1d1a322c58d0c89 0xf9a45cc7390876 0x18c245dc36306ca 0x22fe32d88bd8cf2) (w 0x230628f87d70a9d 0x230e193823d0615 0x23160fc81ff05f9 0x1942463c8030a41)) (q (w 0x1fe431848c98cc2 0x19e432646318a42 0x1fe61f8842a8cf3 0xda465c5350ab5) (w 0x27400948cd86ea 0x234645e866a919f 0xda2469c6790c7d 0x174a46ac39307e2)))) (q (q (q (w 0x193246bc64f0cde 0xd22326c55b1046 0x196c2a748238576 0x236e0c281c691b3) (w 0x2376091811d0025 0x15a428284eb1181 0xacc15d83169183 0x223608e888c91bf)) (q (w 0x9dc470c7cb0595 0x92a471c291047a 0x96e18b831b04b6 0x16cc472c6670af1) (w 0x8fc473c1f1000a 0x26434942398472 0x11342a648e98de6 0x210e04e884291d7))) (q (q (w 0x193a476c5350e09 0x4740e248ef8cde 0x23ce33c865a91e3 0x235e29688d70599) (w 0x9da47ac0f30389 0x46c0e248f7847a 0x193c337862891f3 0x23ee20580f08c9f)) (q (w 0x1c1a47ec3910091 0x15e400248ed91da 0x5c40e345798af6 0x23fe18e83508af7) (w 0xb42480c5350a5d 0x5fc41749039112 0x241e33785c4920b 0x100425249098bc6))))) (q (q (q (q (w 0x243614882cc9217 0x1d1a10cc1eb0431 0x11ba487c76f047a 0xa441864911830a) (w 0x245610782769227 0x23aa2c8c5910bcd 0x1fa433545e785d2 0x245e04e81c891d7)) (q (w 0x1d8a48cc47f0aad 0x9fc292491b8636 0x247e2b4891d87ae 0xc1a490c4eb0a9d) (w 0x14cc2af4923863a 0x249e2f18912924b 0x24a635584a90d75 0x24ae3a884a90de1))) (q (q (w 0x11ac432c48d10c9 0x1f0c4638272925b 0x4a463c5690e76 0x10242a2471d8e3a) (w 0x3ec44882cc925f 0xae42b1489185d2 0x14ac28189249263 0x1cec25486ee9267)) (q (w 0x24de0448698926b 0x11d449cc5330ac5 0x24f60c3846e9277 0x1c0249fc39b08e5) (w 0x18da4a0c7950952 0x25162f289438c8e 0x15124a3c2b90a89 0x25262b2855f0586)))) (q (q (q (w 0x18ca4a5c5030abd 0x251427e494d8cde 0x253e11e89458616 0x15824a8c3370ac5) (w 0x178c1854953866e 0x15924aac589063a 0x198431a49578a06 0x194629585010ca2)) (q (w 0x247a4acc591060d 0x200c139495b8c8a 0x9cc48386329007 0x26c46746338a02) (w 0x61418d470f8e1e 0x17142c48926919f 0x249e2068564920f 0x17fa303c6670c0d))) (q (q (w 0xe5c2f885ff8cce 0x121441c495d86be 0x131c4afc4cb1073 0x258e04e88a692c3) (w 0x96a402c09d1009 0x248212dc31b03da 0x14142ae49218ad2 0xdc4228836892cb)) (q (w 0xfcc4b3c431085a 0x11541b8842e92d3 0x25b6282852292d7 0xda2315c6610c55) (w 0x1214235496f890e 0x25ce203836892e3 0xe1e1d88387085a 0x25d601680350795))))))) (q (q (q (q (q (q (w 0x14821d6c3ad08dd 0x25de13884e309f2 0xda24bcc40906d1 0x10c24bdc45108aa) (w 0x1f2c138497d86ea 0x23cc2a647cb859e 0x260614382de92ff 0x14d42a688f30a5d)) (q (w 0x9c426f84fc9307 0x18fc2e286370a42 0x17942c985890b1a 0x141418585e10bc6) (w 0x137e11e8569064e 0x15322c4c48512dd 0x178e29a85e18882 0x14ba31bc2870635))) (q (q (w 0x15a414883270c9a 0x222644482cc8c9b 0x25da499c93309f5 0x163431f85c70c5a) (w 0x17542eb85930b16 0xba427582cf0ba2 0x162e13f820f0ad2 0x21440e080330795)) (q (w 0x164e13f84de8b1b 0x1eb43d187670e7e 0x1e9c3cf869d0dbe 0x16341ee83e106d2) (w 0x121c2398159030a 0x1636235848b0912 0x704243884f0795 0x211a2e8c47308d6)))) (q (q (q (w 0xe242e843dd87ba 0x13242658487109a 0x3c008872107ba 0x16364b8858d0016) (w 0x12241a4828506a5 0x7cc0fa81f708d6 0x2640b8818510a2 0x16340e481c5013a)) (q (w 0xb6c115821a8b1b 0x4a2eac2df0ba3 0x9e41aa46af8d5e 0x213e1e08428908f) (w 0xa4444449718996 0xaec1a948899226 0x7fc142897786aa 0x23942f8498583f6))) (q (q (w 0xd422f8c35f000a 0x229427148e5856a 0x22962b484eb041e 0x13220f9c1f30025) (w 0x1194390898787ba 0x1c4a4c4c3f110a2 0x1cbc29a831b0c9a 0x20b40f681ef0d9e)) (q (w 0xbf2326c01310ba 0xbf61a98351045a 0xd24462825f06a9 0xa7418d871385fa) (w 0x3c0488065130a 0x122c24481c70c9a 0x45421184c708ea 0xfcc4c481c5024a))))) (q (q (q (q (w 0x2440e3464d87d2 0x71c03388dc9313 0x1c844288473038a 0x1934243897112f6) (w 0xe34228884c8e43 0x131c1d5806b02fe 0x1c84235846f0992 0xa7c16f406b8c9a)) (q (w 0x261442b83ab8e26 0xeaa326c45712f6 0x19341b3898510b6 0x6140b884650992) (w 0x115422b83ff038a 0x2540178431085e 0x2c09181c9005a 0x131a035c06b0012))) (q (q (w 0x117c1b3c4cb0762 0x157a1d5c36106ca 0x19361b484090a32 0x1c4e0e380d70391) (w 0x1c8606d83c708e5 0x21360bf81c5038e 0x7c2428c3330631 0xe342634837906e)) (q (w 0x10242af485b8992 0x262e1ff83f4930b 0xf1c1e1858d0996 0x1632035c84d00d6) (w 0x1e8a426c46708ca 0x1d9c3cf87a70b26 0x215c3d6873f0d3a 0x16341ff83dd0dbe)))) (q (q (q (w 0x132426383e1077e 0x5c40c28159109a 0xda2035c06b038e 0x12fa023c1fd008e) (w 0x26c0e4458d87ae 0x192630e86488b27 0x158a403c453100d 0x224348484d8912)) (q (w 0xeb4239498d8e66 0x12ac07e81b8875b 0x26461f184c8931f 0x1f862b587e10a99) (w 0x1f8c25d49938a6a 0xb3442c81bc932b 0x14041828530932f 0x266628284fa860b))) (q (q (w 0x266e014838b0095 0x267622e845b06d1 0x153a4cfc15f0371 0x185e275844d0c2e) (w 0x268634281cf0d51 0x147a30dc6490c35 0x1842324c4ed07a6 0x2164166485590aa)) (q (w 0x268e141835490b3 0x1ac24d2c34306a1 0x19ec2b549a783aa 0x26ae23f89949353) (w 0x19ea4d6c33506a1 0x15ac336c66d0cde 0xd7a4d7c5570cf7 0xf40a645f98bf2)))))) (q (q (q (q (q (w 0x26ce33585589363 0x13842b5885f0c59 0x1382316c74509d6 0x1842313c51f0c4e) (w 0x164434146118c3a 0x26d62b5830d10bf 0x1f5e32f87d70a3d 0x1a0c2edc5ef0bb5)) (q (w 0x10b24dbc56b059a 0x15624dcc4290066 0xd52336c56b0cda 0x176c16849bb85c2) (w 0x26fe2198428937b 0x86a4e0c7f30cbd 0xc616c82db0062 0x15aa4e1c1090371))) (q (q (w 0x13ac27046778cee 0x269e4d386ee938b 0x1c2c00988dd021e 0x17de2fb835e8e17) (w 0x1134216810f0d61 0x62423948dd8866 0x217e42f856a938f 0x1d124e4c1090599)) (q (w 0x18b43a049cb9382 0x272e4e587408c5b 0xc5a42fc85f0611 0x35445949cd866a) (w 0xa7e0f7829e9167 0x15122a1c4dd0a85 0x7bc14e454589ba 0x9260f68248853b)))) (q (q (q (w 0xa82125c1ed0495 0x136c28c42a183de 0x136626c84f68a33 0x258a26dc4db0a2d) (w 0x137449744f78136 0x137626e89468a2f 0x197a122c1e50489 0xd641cb465f8ae6)) (q (w 0xe5e26b854086b3 0x144a0f3c1e70529 0xd6c1f7429589aa 0x90e0f2824287df) (w 0xdba10ac1e30429 0xd5c1b6436f86ae 0x133e0f484ce86db 0x179a289c8451151))) (q (q (w 0x1c3c49545418aea 0x1c3e2b987e68bcf 0x16323f3c871102d 0x79411c458d8aee) (w 0x185e2ba86168473 0x122c1c5830009 0x15f400245858b0a 0x15fe2bf80048afb)) (q (w 0x7c2002c5810009 0x16d40f845818b66 0x16d62db81f08b67 0xac20f8c5b903e1) (w 0x17cc1af42b18b9e 0xd7e2fa835e8b6f 0x15aa2dcc6830ad5 0x19bc2d2456b8cfe))))) (q (q (q (q (w 0xac633082b08b4b 0x16822cdc6470b35 0x17bc2ce45a18c3a 0x173e33386208b3b) (w 0x18022dfc6670b7d 0x19a42be45ef8cd2 0x16ce33485b28afb 0x15fa2dbc6690b6d)) (q (w 0x19642da457f8cb2 0x1631e80048b6b 0x167a1afc63d06bd 0x184c2d1459f8c26) (w 0x17ce30986088b47 0x17da2c1c6130b05 0x17b42f545f58c26 0x16162f685848bd7))) (q (q (w 0x4a0f5c1eb0025 0x78400941f783ee 0x7b60f6801283c3 0x4a0f7c1ef0025) (w 0x1c5400941f583ea 0x17de38f80128bdb 0x4a300c6ed0025 0x1cac00946098e46)) (q (w 0x187636780128c27 0x4a310c72f0025 0x1a34009463d8e4e 0x2e00582048027) (w 0x812007c00f0409 0xd7426740118022 0x100c26e420589a2 0x13761d98518899f)))) (q (q (q (w 0x7ba323c4ab1385 0x20da32cc00f0016 0x13c441b46618702 0x1a412544ef89de) (w 0x2406d85d489e3 0x3406f825a8ccf 0x19be1b583ca8cd3 0x71a33fc6770a45)) (q (w 0x6ec377468382b2 0x26644a1856a8d1b 0x1462367c7430e8a 0x1c562b186ed84ce) (w 0x5b40e3805f0341 0x1c8e19f83528e3f 0x69406882c101dd 0x2642068c1c50342))) (q (q (w 0x1941254727893a 0x71c18b831b0666 0x1cbe2c2860a8e57 0x3c008800b114d) (w 0x19fe282867e902f 0x11ba422c063013d 0x21c620d815907d2 0x24be340858f0371)) (q (w 0x251e13c831d06a5 0x21aa4b1c2e106a1 0x14cc295486b8e7e 0xa542fa863a9387) (w 0x2540e4429584ae 0x197c45f89988c77 0x2b245fc535099a 0xb8409c835504f2)))))))) (q (q (q (q (q (q (q (w 0x26e406b88a6939f 0x141433649d1885a 0x274e09081c88cdb 0xffc23583bf0991) (w 0x21ac39f8369098e 0x143c286883690d7 0xd4412f8284906f 0x56447a49d586aa)) (q (w 0x275e07e88b691eb 0xdbe2c285fd06dd 0x11c238ac7150abd 0xbd414249d982b2) (w 0x199e070866693b7 0xd42161c2c30a89 0x277e19a89dd85ee 0xd5412f822f0509))) (q (q (w 0x278644e82f706a2 0xb0e2af82c30ac9 0xda240bc73f102d 0x26124f1c4a10946) (w 0x152a4c2c2c3080e 0x279627a8525044a 0x205a4f3c5050aad 0x23fa4f4c2fb05f2)) (q (w 0x100c16149eb85c2 0xa0c40b49ed8abe 0xd441aa8817867a 0x27be0ee868f107e) (w 0x14b429580cf07dd 0x27bc4f486b093e3 0x45c4d349ef83b6 0x10ba385c70b0246)))) (q (q (q (w 0xe8427d49a786d6 0x5e425243a18752 0x27c4067872e8753 0x151c109852b0a5a) (w 0x1ccc27084e7009e 0x26e408c836b114e 0x1cdc46e842d0852 0x110c21d84330e12)) (q (w 0x279a067c44d0d62 0x6140e242138a6a 0xc6415a829c894b 0x37c1fa472f8636) (w 0x267426348dd88e2 0x27d606e82da93e7 0x55a334c0e10cd1 0x226e1a881551136))) (q (q (w 0xda24fbc50d0a3d 0x12f2247c493091e 0x5c40e249f98fc6 0xfa41ca893293f7) (w 0xa7a499c46f08e2 0x27f616f82dd0566 0x1f124f7c83f13dd 0xc2a3e2c4070762)) (q (w 0x237423549ff82be 0x2b409d81bc91bb 0x28061a185648277 0xc5418c80dd0539) (w 0x28162c286049407 0x90a503c3cd0995 0x131a121c5810b7e 0x232429545bf8912))))) (q (q (q (q (w 0x1fdc2644a098cfa 0xa6c16f47f791ba 0xd8c1b2886a9417 0x283e1d88368941b) (w 0x71a508c333069d 0x1a3c0b88a138132 0x76c0ef86ef0da2 0x1744ae4a1583aa)) (q (w 0x21427b868c92bb 0x285e1cc88dc8d1b 0x14ac29882a9072d 0x28661b28a16872f) (w 0x1ccc02782930b09 0x46438585fd0a62 0x10a4217836d07d2 0x138c1b5837d0042))) (q (q (w 0x1ce4384873709c2 0x1c2e247847086fb 0x11aa399c10d09ed 0x17ec1b64a1b877a) (w 0x14dc27185b70042 0x272c27583d3079e 0x1cdc39e87450c5a 0x12e433e862b0e82)) (q (w 0x1d043ee8615099a 0x16da50ec4130e8e 0xdb43a285fb079e 0x138c1be8021097a) (w 0xfa4295854709c2 0x110c22680cf0d62 0x1cf450e84330892 0x1f7430a84cd0e6e)))) (q (q (q (w 0x1d0433e88c90c56 0x13f2067c4130e8e 0x7c42848521049e 0x153c27185f5043e) (w 0xf4c1e785370a72 0x1cf43a289cb09d6 0x18fc26687090e6e 0x19f431587dd0cb6)) (q (w 0x93e3a089a9129a 0x185406788b90972 0x33e3a187470fba 0x1cea1bec5b70bf5) (w 0xa0440b40cf819e 0xc5240bc35506a2 0x4240de4a1d866e 0x205e4f48816943f))) (q (q (w 0x1f9a4f4c0dd08dd 0xcdc1a883530502 0x79e2e681e69443 0x25722e6c5f50cad) (w 0x253432284fd0c92 0x13344d4856b0d9e 0x1d1428287370e7a 0x2c402446498e86)) (q (w 0x11dc32487408093 0x1d2439d80cf08f6 0x1b3e32d85488c93 0x1a340dd817f0ddd) (w 0x1cd2346c08502b2 0xfb419b85850482 0x138c299802113e2 0x146c2b2855f09c2)))))) (q (q (q (q (q (w 0x181c28084fb0a06 0x11ac2fc8873072a 0x1cdc39e83e907f6 0x13341d084750e12) (w 0xff42e683968e13 0x93c1e987090a56 0x23bc31584bf0742 0x26a433e8615129a)) (q (w 0x1d0c3a284cd0fba 0x33c39d87370e7a 0x93e3a086490aa2 0x1d1a1d0c89f13a1) (w 0x11a41e5836b0c5a 0xecc37643fd8742 0x14ac29985630abe 0x22e41d083fd07d2))) (q (q (w 0x253447789330d1a 0x133434089a90b1e 0x1d0412784330e86 0x192406784750e76) (w 0xe861b28518849f 0xf5c2c6861b0a49 0x15ec39981c487fb 0x1ac40eb86ef02e2)) (q (w 0x5ac0e145cd942a 0x1ac441f88168387 0x11d41278649142a 0x1a3a30dc73b019e) (w 0x27bc368861b0b9a 0x93c06784750e76 0x14d44e540cf8c92 0x17362438a16849f)))) (q (q (q (w 0x1d24219824f0e8d 0x11d41098746849f 0x26a4434824f098a 0x1cfc0678a0d07ba) (w 0x93e3a487450e86 0x132230dc5450acd 0xf74127862d8912 0x33e067873f141a)) (q (w 0x1d12127c5910615 0x33e06787470ae6 0x244324c183038d 0x1a3e13c834e8d1b) (w 0x722358c149034d 0x14f441b46d18132 0x2c44ea46ed8a7e 0x1bbe0aa81c9045e))) (q (q (w 0x10ba384c16b10b9 0x13d441b473388ae 0x5b4384473589e6 0x205e29a875c8e13) (w 0x22e60b281670b09 0x257624e849906d1 0x1d54008800f10b9 0x101c4b749cb8016)) (q (w 0x11c406f846a92df 0x27460b781c681bf 0x13224e5c7551395 0xbec1aa49ef87c2) (w 0xd4250ac283141b 0x288e19d8a1785f2 0x2672391c2810e45 0xcec1a84a25890e))))) (q (q (q (q (w 0xcfc19d89ca944f 0x69406981a69453 0x151e2a385569457 0x28b618c80dd0629) (w 0x28be1eb80990d21 0x6840d182650101 0xbe417d89ca84cb 0x28ce031871c9463)) (q (w 0x1c1c51ac8bf0e05 0x24843814a378e0a 0x140c27d86350faa 0x10cc2668a37130a) (w 0xba44a08467072a 0xe6422989290e0a 0x1bfc25488b51152 0x26044954a378952))) (q (q (w 0x52c119804c9303 0x52e1178354809b 0x28e649588a50e09 0x10bc466804d05ba) (w 0x22ac45488b106ea 0x1a2413f83c3079a 0x1c0a026c703126a 0x22ac45889351472)) (q (w 0x1c1c322896c8787 0xc4429885650ca6 0x2a51cc569050e 0xc5416d82bb0666) (w 0x1bcc1e182171472 0x81c1388235047a 0x25041f485cb009a 0xf34455897d1162)))) (q (q (q (w 0x22a41ba842f0f8a 0x24d4344827f116a 0x2494383404d8e06 0x192c32a896d0a56) (w 0x1a2413f804d0787 0x1f141ed83b308e2 0x10bc45a8569079a 0x24d438183e906ea)) (q (w 0x22a44be88b11282 0xf0a026c3611156 0x77436543c38ad2 0x202c055817b124b) (w 0x1c41e185cb0b3a 0x24aa038c3d70776 0x83c4c04a3985be 0x172c33c82750a62))) (q (q (w 0x21024c0c64b0c7e 0x1c1c281886500e2 0x9fc4c0896d0a46 0x21404b868907ae) (w 0xd8402683cb12ea 0xdd437c88b50ad2 0x250449a870307d2 0x22ac454897d1162)) (q (w 0x9fc4c0891e809b 0x25d404280970d12 0x1c143ec84eb0796 0x24d4458804d08a6) (w 0x1be445a87031156 0xfc41f48375085e 0xc2a026c8a912fa 0x15942c88071863a))))))) (q (q (q (q (q (q (w 0xe1c50d43c38786 0x101c42743878862 0x22a41b483f108d6 0x49c49547d9916a) (w 0x11bc06b8a370e3a 0xe6c1de84290f8a 0xfc437c83870fb2 0xf7c45488b506d2)) (q (w 0x35c38e438787b6 0x1c3c2578626877b 0x13ac2b484cd11da 0x253a257c5050e0a) (w 0xac1e54627864e 0x189a387c37512fa 0x5640c386f31162 0x230c47589648fb3))) (q (q (w 0x624379884f864e 0x15a428287d90e3a 0x25043ecc1591156 0x11d424786cb08e6) (w 0x24b4383893508d6 0xe1c3878703116a 0xef423948eb9152 0xdc421883cb0126)) (q (w 0xe1c454870f11d6 0x158c46489c291d7 0x1c1c4a7c31d0c6a 0x8f4313894509fa) (w 0xeec37986cb0a06 0x564232818902f2 0x12bc38349c387d2 0x22c403d89c31082)))) (q (q (q (w 0xdc41b489351282 0x22d404983cb06d6 0x1c0c1c388ab0df2 0x1ee45488eb07e2) (w 0x12be1ba80970795 0x23ae45483f311d5 0x12bc475807b0e39 0x9d203dc3871152)) (q (w 0x1f7c4904387840e 0xba44558935041e 0x3cc21987030fbf 0x22a421487050862) (w 0x47c093871c91d7 0x23ac49549c39152 0x10c422c89291386 0xdc403d839b0852))) (q (q (w 0x23bc49948eb9152 0x13ac3824933929a 0x28ee4e1892a9437 0x138c103820f119a) (w 0x22c449986291436 0x25c01f88ab126a 0xfcc23484630e3a 0x25041cd88a911d6)) (q (w 0x28ea01fc70300f6 0x22a42148431146e 0x1fd449048eb8736 0x13ac27087c90cb6) (w 0xfc421684331162 0x24ac37f87f59152 0x3742168a370e0a 0xdac1ba871d01ae))))) (q (q (q (q (w 0x21941f8846f11d6 0x22a445a803f06d2 0x1ec1cd83990df2 0xf1403d403f8e06) (w 0x10cc45f87049477 0x22fa51ec3f30852 0x28fe3838705089a 0x290631a862b09c5)) (q (w 0x1c744038a3f1251 0x1be445488b5147a 0x25041cd8399072a 0xfc383870300f6) (w 0x230201fc8ab1476 0x24ac174870307ae 0xfc34486f91386 0x10c421989410e0e))) (q (q (w 0x10a422989290e0a 0xea203dc8b51152 0xe6c2358473080e 0x1ee454842900f6) (w 0x1f141e5870f1089 0xea6214846b08e6 0x22a445a807b0732 0x1f64365407b807e)) (q (w 0x1c0c49a8475091e 0x1c1c45a846b08e6 0x1ec1b883751282 0x1ee03d83c51152) (w 0x147a3ecc2910a59 0x23b4275852b11a6 0x14aa403c5690e0a 0x172c1c3464f8c9e)))) (q (q (q (w 0xf5c2828806870f 0x1ec1f488b10e06 0xfc34486f91282 0xae414e407b8e0e) (w 0x211650d891e900f 0xd6415485b50c05 0x14c410585070a12 0x9c427e85010a56)) (q (w 0x18fc2e588bd0cf2 0x8f442285b58c96 0x9fc37d86eb0de6 0x8d431b8530908b) (w 0x247c31f85b50cf2 0x9fc37d86eb1436 0x140c2da85228c6f 0x119431b88448b6b))) (q (q (w 0x16d41e1463787d2 0x5640c486f3047a 0x15a4027863708e2 0xf5c1f486fb0dd6) (w 0x162c38243c384fe 0x49c07989291256 0xf0c38e804d022e 0x1a2437c8703126a)) (q (w 0x22c41f98941007e 0x1bca026c07b1152 0x14cc328823d066e 0x148c281855f0aca) (w 0x1c0c2b483d704fe 0x118c49a89330c82 0x22c4026839508d2 0xfc34486f907d2)))))) (q (q (q (q (q (w 0x10b2026c07b1282 0x23ac51b8375077a 0x22a444f846b08de 0x3743fa8704877b) (w 0xdc44e1871d06d2 0x23ac495836b06ea 0x11ac23783bd0732 0x1be445488b5113e)) (q (w 0x18621dec703009a 0x10cc2608a1b12b6 0xdc4365842903ba 0xef423a8865092a) (w 0x22d42b4870307ae 0xfc34486f91152 0x1bfc49a804d00f6 0x36401581ee807f))) (q (q (w 0x6240c3871c809b 0x123c36d884f0ec6 0x11ac3cd815908ea 0xdc41e2892d08e6) (w 0x22d42b4843112fa 0xfc25487971152 0x26e203dc941126a 0x62438e870f0f8a)) (q (w 0x22a445a846701ae 0x1f7c49443bd80f6 0x10cc22983c38f32 0xf144e184291256) (w 0x22d41d684730736 0xfc25487971152 0x1c721e2c07b01e6 0xf2c38784c18126)))) (q (q (q (w 0x22d421287c50752 0x119c03d80d71152 0x213c3cd43a9878a 0xdc424788650db6) (w 0xef43b183a90852 0x22a445a856908ea 0x24d401f84a90f2e 0xea61e281591282)) (q (w 0x26e408b84330785 0x227c4e1871d1256 0x3cc1e280d70752 0x12a4454879700f6) (w 0x26143cd407b807e 0x14aa1d4c5030a0a 0x14821dec65f11e6 0x12bc04287c31302))) (q (q (w 0x14641d983cb12ea 0x1e6c161856304ce 0xea41de85330a6a 0xfa42b487990f9a) (w 0x10cc01f84a907e2 0x24d423484230842 0x22a403d88b11282 0x9a427e42679156)) (q (w 0x1fbc4a1852109c6 0x28e21dec5690c8a 0x24d44558207041e 0x17144aa85648787) (w 0x22426f82730f36 0xecc1ed86990f86 0x1b6c1c6823d06d2 0x6240bc83cb0ec6))))) (q (q (q (q (w 0x2504133871d00c6 0x12a445a88ab126a 0x10841f883f3007e 0x1ec23481591152) (w 0x99c1e3847084cf 0x13ec1038a40878b 0xe443e683a9006e 0xe641cd83690e3a)) (q (w 0x22c41e28471072a 0x22d413389411156 0xfc41f9803f0952 0x1ec45484230842) (w 0xde01f84a90f2e 0x99e4b6823d1005 0x140c29985610f35 0x13f4295896d063a))) (q (q (w 0x2534477863f0616 0x9cc2e285c31056 0x1ec1f48569047a 0x1e621d4c03f0952) (w 0x6244e1892b114a 0x1f0c04483a90ec6 0xf341ef83a98d32 0x56449a803f0952)) (q (w 0xf164548371085e 0x137e1e5802b1465 0xfcc1b8842f078a 0x137a1e2c8a900f6) (w 0x22a403d83f3084e 0x25144a7879a89bf 0x140c11e862709fa 0x5e41dd87630db6)))) (q (q (q (w 0xdd438e80610312 0xfcc1f484df085e 0xf141b48159126a 0x1e5c45589411162) (w 0x1ec1f8803708e2 0xfc25488b51152 0xf6c1d4842e8777 0xda41dd83cd0782)) (q (w 0x25040ac88b1078a 0x11c43cb88ab126a 0xfc401f84a9116a 0xea601b88a900f6) (w 0x26643cd43bb877e 0x138c314894d1266 0x22ac49a88b1041e 0xeec1c984e90f2e))) (q (q (w 0x10bc4e180251256 0x25041b4871d06e2 0xe541cc839b08d2 0xfcc45a80370752) (w 0x12a4454807b07e2 0x1cbc3b14037807e 0xfc2548935047a 0xdc23288a907e6)) (q (w 0x138a1d4c23500f6 0x24542e3862b0f9a 0x21941b883cb010a 0xfc2548797116a) (w 0x118c4558935041e 0xeee454807b006e 0x9dc27380850cdd 0x18e431a85cb0c56))))))))) (q (q (q (q (q (q (q (q (w 0xeec3cd850509fa 0x12a43cb82c90752 0x22ac49a820f007e 0x1e5403d803708c6) (w 0x1e5a1d4c03f0952 0xeee01f84a90f9a 0x8d411e82871235 0x23bc13b83c58a62)) (q (w 0x138c31786290b96 0x250401b846507d2 0x1ec01f84a91162 0x20243b143db9156) (w 0x194049831b0f86 0x14c414383c31386 0x18bc31485cb11de 0x250401b846507d2))) (q (q (w 0x214455807b1162 0x24d401f84a90f2e 0x8f444087628787 0x1ec4a08465046a) (w 0x137e01f84a9006e 0x1ec1f980970981 0x3940ca40979152 0x161c2d2805b00a6)) (q (w 0x14242e283590b6e 0x73c13986330746 0x25c34c87c3118e 0x17ec2fe85ef09be) (w 0x8441e184e106da 0x24d41dd83db0416 0x1b6c1e580850f2e 0x219424a837906e2)))) (q (q (q (w 0x1e3c3ba887d116a 0x24ac4a084750e36 0xfc25488b10752 0x1ec01b84631156) (w 0xef433940539152 0x1f342828213012f 0x15a449a87970f32 0x22ac458894108ea)) (q (w 0x12a4029879b006e 0x1f342924053807e 0x1e5c3e183cd0ad2 0x14c1d8836907be) (w 0x22d403d83f1006e 0x396454803f0952 0x172c33c83c504e5 0x22c4072864b0c7e))) (q (q (w 0x1f0c04488ab1282 0x1e5c23283e9126a 0xec41b483df0d32 0x22a403d83f1006e) (w 0xfc2548053116a 0xfe091882e806f 0x14e3b188db006d 0x283a03dc0d903dd)) (q (w 0x39623984710802 0xb2a0cac25111cd 0x1c41a943a98522 0xc2a038c27904d6) (w 0x24521ddc2711212 0xffc217407180e2 0x24121e1c37512fa 0x210c0e343c58306))))) (q (q (q (q (w 0x274a1edc03711f2 0xf6c1e284c1813a 0x241c13943db806e 0xa44481891289bf) (w 0x1d443c9820f0a13 0x14c11e815907b6 0x71c07987950e76 0x712029c0370392)) (q (w 0x27441783c50e42 0x14e01b80530136 0x83c17088e31061 0x18f430489d50e56) (w 0x13dc04c81f303de 0x71401580850136 0x36c28981250bce 0xdc0e2802b08e6))) (q (q (w 0x9fc26f43db878e 0x18f430985e7047a 0x2740098831110e 0x5fc0e084f70132) (w 0xf6c0ac81850306 0x20c21edc085006e 0x72401b44df8522 0x20ac038451387b6)) (q (w 0x175c2e987cb0fb6 0x83c44182cf047a 0x1e1c3c28159030a 0x1ce41ed8037038e) (w 0xeea038c053094e 0x1e1c3c2823d041e 0x61418e82791106 0x71c1a8835502b2)))) (q (q (q (w 0x1ce41ed803705c2 0x3cc0388053094e 0x192441081210e9e 0xf6c02984a7006e) (w 0x8f428440538a26 0x5640c2820f1062 0x21740e3863d0c12 0x4940798649114e)) (q (w 0xdc28980530246 0xdc1ed871307b6 0x8ac14f82da806f 0x14e4fe821b03f6) (w 0x1c6108820b11cd 0x1a4a105c4cd0a55 0xdf41b6422b84fe 0x172c138437d86ae))) (q (q (w 0xd7426888e68777 0xf6e502835886bb 0x27f2253c20f0409 0x269a268c053005a) (w 0x10041fa45098866 0x14ae4e3851388e2 0x162e003800d025d 0x1e4a289c51308e5)) (q (w 0x44441745a5841e 0xa2419083068b6b 0x170e24c83dc8b6f 0x171611e84cd09f9) (w 0x8522f3c2b5053d 0xdda10ac57d0b7a 0x1d447343778712 0x1334296407380e6)))))) (q (q (q (q (q (w 0x16962d2875080eb 0x265a2dec1090835 0x25642dc45ef8212 0x3c00588308c33) (w 0x5fc43c46298ece 0x18a600886288c5f 0x1802319c29d0625 0x4437e800b001e)) (q (w 0x10342a246378dfa 0x23e231cc5650ac2 0xc52324c2df01ba 0xce4501464b8576) (w 0x97449385448ca3 0x10c0a746739022 0x1c4e408824a8e1f 0x159438ec25d0a31))) (q (q (w 0x10363898365081a 0x20c2325c2b30c95 0x113435447218306 0xf5c30b472b8dce) (w 0x5ac478461783be 0x13241da81a68f97 0x5f447847df893a 0x24404a88868feb)) (q (w 0x14d43534803824a 0x71c03283189023 0x13418b48438302 0x13343ab404d838e) (w 0x136421804c908b 0x1040aa88fb0299 0xcc41a841558222 0x21f61db85189087)))) (q (q (q (w 0xc6a441c22f0299 0xee4040489f83de 0x132a040c19f0346 0x21f42b148a58866) (w 0x10cc263487d8ac2 0xf941b448a788ea 0xe9433043e387c6 0x147c12a82250556)) (q (w 0x15bc29085590aae 0xe1400b803a844b 0xee2758520802f 0x11ba1c2c337069d) (w 0x193c270466182f6 0x22a611e84fc8c9f 0x224c3cd85750f81 0x278c1a385669127))) (q (q (w 0x13343f8856a8acf 0x1dbc22086b48fe3 0x1abc22086209157 0x10ec22086ba9163) (w 0x1b1c21e8798916b 0x113435c48c7916a 0x113435548d38efe 0x238e17a835491b7)) (q (w 0x1e2a324c11b0c91 0x1b0a473c8c711a6 0xa7a475c795087a 0x23c616e82d901b2) (w 0x23ce19f833b0c6d 0x272a47dc47508dd 0x2052481c2810506 0x11441ee49058916))))) (q (q (q (q (w 0x25ec26549078992 0x434088885c9213 0x137613184dc9227 0x28c2035c06b006d) (w 0x22d4469491b85ee 0x5e1108016916b 0x25b2110c1131225 0x4432c48d38ade)) (q (w 0x232e2b688ca8cb3 0x16f2489c56f12c9 0x44431d45bd8956 0x249e2558a1e923f) (w 0x213a0f4c1e906b9 0x8042b3435d8ade 0x5560fd81548acf 0x264a427c5731381))) (q (q (w 0x15cc4f249298ada 0x20de26a88369257 0x1bb239ac4d30e69 0x78c03846ed89aa) (w 0x134e26984ee80e3 0x4c2277c137139d 0x84a096c12d0012 0x240aa41318ae6)) (q (w 0x84e2b7826682ab 0x99e3cd81d10dd1 0x62a314c7670c51 0x202496c0070012) (w 0x3419d80e902d6 0x3a626684e28103 0x24ce14f80090435 0xbba49ac16b11f1)))) (q (q (q (w 0x1f02177c5b30bba 0x23e22d9c7b509d6 0x7122eec11b13ea 0x8a447849418226) (w 0x253e19e8350928b 0x18824aac2f306a1 0x1eac005800f0022 0x1e324adc2f312b3)) (q (w 0x179c1a849658a6a 0x25b6201842c8bcf 0x25524c0c0d7062d 0x46416d49558662) (w 0x265e19581f09327 0x269e3d585350f59 0x4431085351059 0x27064d3800b001e))) (q (q (w 0x1efa4e1c2970cb1 0x94412149c78a6a 0x273e275854a8487 0x274e0ae815b0b09) (w 0x18da2a1c4090a85 0xccc19889e58506 0xb5a4fac35106aa 0x5cc18d49fd842e)) (q (w 0xa0c4e14a058536 0x18c3004a0f8502 0x133c23285629437 0x10c41c48972943f) (w 0x192c5014431885a 0x18e41d085448c97 0xac16e43a190fa 0xac50d402d805a))))))) (q (q (q (q (q (q (w 0xe8413186389437 0x28ce13f86889463 0x232a47dc3e911f5 0x11fc33dc56d0cf6) (w 0xc7433d8704946f 0x1c1c37c847f006e 0x28e619a86cb066e 0xd54263822f1135)) (q (w 0x1cd421f85489137 0x156221fc56d106e 0x15bc29a84eb012e 0x1ac35540978a0a) (w 0x20e251dc6b90956 0x121c4844a3d8d7e 0x1afc51d8037147f 0x28ee01b86bf1072))) (q (q (w 0x1afc00780110d5d 0x18f2520c6bf0016 0x1e8c008800f0016 0x4400581ec9487) (w 0x1c61918070948b 0x1ae2523c49b098d 0x1d62524c10901f6 0x20ba525c74b047a)) (q (w 0x293600780110016 0x293e30e81dd0025 0x29460ee81db0d09 0x1d82529c5750fc9) (w 0x295635a86f301fa 0x292435980fd0e9d 0x74c0ea869894af 0x296e007801294b3)))) (q (q (q (w 0x18223c8c7911499 0x1e7c00780110016 0x140c1ca84fe949b 0xeee1dd85b894bb) (w 0x297e3ae820f0f65 0x652530c56f0ad5 0x65613a827100ae 0x7c2531c02b0389)) (q (w 0x135e26b821f055a 0x2996087811703d9 0x1d64533c20f0f5d 0x22a2534c2751012) (w 0x12744ce4a6b8a0a 0x29b622b87830db2 0x6ea537c28106a5 0x22437b4a718112))) (q (q (w 0x29d63f9854a94e7 0x156253bc4770be9 0x5b44104a798a6a 0x1340e24a7b838e) (w 0x27de1e789f6809b 0x29f623d84770bf1 0x29e253bc47b14ed 0x3b41fa4a798a0a)) (q (w 0x151e2a384b894ff 0x2a0617382e30b0d 0x2082541ca770aad 0x5ac43c4a8582e6) (w 0x1f664b287d882d7 0x262243cc94309f9 0x5bc0264a8782da 0x59c2bc4a89866a))))) (q (q (q (q (w 0x2a360af86d89517 0x2a3e282887914c1 0x1562127c24f0b71 0x132a468c4fd11a2) (w 0x12641f14a9187c2 0x2a4e2658499898e 0x1c620e1c10d0385 0xbec38c4a95867e)) (q (w 0x57c48286d8952f 0x1732482c78302b2 0xcec54a45cd86ca 0xf5c23f89f8952b) (w 0x2a662b780370efe 0x23d642f88f5136d 0x267254dc1070af1 0x9840cf4a9d87b2))) (q (q (w 0x53401388fc953f 0x9e15d82c102a2 0x1d82550c3dd0989 0xda551c74f0522) (w 0x239c3f04aa58912 0x102c0d34aa7806e 0x131c26483e3016e 0x132422d83e29553)) (q (w 0xa4442f4aab898e 0x2abe1918580955b 0x158a558c2bf1099 0xd0438c4ab3857e) (w 0x9d4042857a956b 0x9be470826e956f 0x238617382090595 0xa3e0b2828f1369)))) (q (q (q (w 0x2ae613b81b105a1 0x2ae4106820903d1 0x26d41838167064a 0x176c2e585b7051e) (w 0x1e1a0f4c5b90b22 0xa440f4828f847a 0x1e2c33e88c90fb2 0x1bdc3b087390e9e)) (q (w 0x1e343bf8571006e 0x2a2e0b28a8a83d3 0xc9410682090b02 0x26d418385b71572) (w 0x16e42c885db0b96 0x2aee4b183a88b6f 0x2a6a55ec2130f0d 0x24543c24a9b8206))) (q (q (w 0xa4418385e50fb6 0x1a5c13f8abc8bcb 0x13241e683e10f12 0x179419386d90916) (w 0x1ae451284c88bcb 0x1a5c17483e11522 0x6d40d980891112 0x1dcc2b685b70bca)) (q (w 0x1e3438b87830f02 0x1d3c3c582910dee 0x1ce43b081e9051e 0x6d611e86188367) (w 0xc040e3808504dd 0x27ea0f4c1590606 0x171c41482cf01e6 0x16042e7820484df)))))) (q (q (q (q (q (w 0x15642828788851f 0x8f418387e90cd6 0x1d3c3c3856d0522 0xc063c589650f1a) (w 0x9be107826f156d 0x18942c384f50f11 0x1f642a5823d040a 0x20ac477865b061a)) (q (w 0xea40f485d310a6 0xc9414887170f02 0xd4c13c826f0642 0xc744b183270db2) (w 0x7a63c6856d12ca 0x202444480850d05 0x175c10287db047a 0x27ec07982cd11ae))) (q (q (w 0x7a410485870c4a 0xd4c36c827904de 0xc9c192832112c6 0x1e2c4b28301063a) (w 0xa443c687170f02 0x1ce43b081b30e9e 0x7a606483ee8367 0x23bc29685310a6e)) (q (w 0x255a137c5f31352 0xc0602d84ff092a 0xcf41a08a0d0e31 0xba435c85c7869e) (w 0x1bda2ebc2cf05c2 0x56407981b10396 0x9e42eb81b1810a 0x8f4185827104ee)))) (q (q (q (w 0x20ac2e585db0f0e 0x175e10789a90b72 0x171a2f2c33d1569 0x6c435c827504f2) (w 0xea416882e105d2 0x14e429645c78522 0x17ce31181f1040a 0x1b644db82e11349)) (q (w 0x17cc2c18161018a 0x8ec11b85c7041a 0x222c0da830711c2 0x23bc2e585db0522) (w 0x175c4d485b91056 0x1d8438b87810ee6 0xdc0d987390e9e 0x171e3bf878b0aea))) (q (q (w 0x15d42dc85db1575 0x83c2ebc31d0f16 0xdc39c874f0ec2 0x171a30cc5c70efe) (w 0x1d3c01b877f0bae 0xc0436c45d78ec2 0x110c1f7430182c6 0x160415787e10a5e)) (q (w 0x16142bc82550c16 0x24340d880c51012 0x23bc38b87810ee6 0x16e42ed85cb1352) (w 0xc044f582910aea 0x253418e89b50f0e 0x6c614885751352 0x14bc31285390b0d))))) (q (q (q (q (w 0x17cc13780c9040a 0x26da137c9a911de 0x17cc2c1826f12c6 0x6c411e823b046e) (w 0x175c10682090522 0x1e2c2ba89a911de 0x1d8438b87810ee6 0xdc0d987390e9e)) (q (w 0x18642e3831d0efe 0x9be52b86f68363 0xb2c2c1820f0be5 0x8f411d823711c2) (w 0x23bc2ed81070206 0x26a42dc89b7136a 0x2240e988908597 0x20f44f786b90d2e))) (q (q (w 0xc0637b8783154a 0xb2c1f7c5730f11 0x1dcc37b89050602 0x1e2c3a787170f02) (w 0xc063c1883c8597 0x1d3c47a806b0595 0x2ac438c42cb8596 0xd441a988c5045a)) (q (w 0x1ce418082cb063a 0x1ae2165c78b07de 0x2a8c16582e9107a 0x1d3c3b087830f16) (w 0xc1a0d8c1b10366 0x133454741b3847a 0xc0623a89948597 0x7222e3c4eb0ff5)))) (q (q (q (w 0x175e2e58809010a 0x182e15a82bb05b1 0x2ea30cc99d0989 0x1f40d34145828a) (w 0x7ec01382d68d07 0x29bc38c4027856a 0x6c417982f5152a 0xd541418a948fb3)) (q (w 0x29ba3ecc7d906a2 0xbcc17a87190bca 0xa0c2f247fb8362 0x17963fd835106aa) (w 0x107a3fdc5350dd1 0x191a20fc35706b6 0x22da41ec10910b2 0x22434348538112))) (q (q (w 0x222621d86a490b3 0x1aaa448c0d50539 0x235e2098a570202 0x17e247ac00f1489) (w 0x83c430490593a6 0x24560f582d890c3 0x3c6069841101e1 0x17e2208c1ff0539)) (q (w 0xb724abc47d08f2 0x22dc2dc80f3070e 0x156c1d38294870f 0x5dc54242958aae) (w 0x274e03e81a4874f 0x2916005801114b5 0x68a1a3c34713a5 0x24524e9c0eb068a)))))))) (q (q (q (q (q (q (q (w 0x243c3dc491583de 0x17262e4827694b7 0x682542c7350a49 0x4430e4a958f8a) (w 0x184a551c00f0016 0x2ac6007800b0022 0x1fa63f4866b1195 0xbc255ac16d0c79)) (q (w 0x96447a45af8b5e 0x2aee0e886d4956f 0xe8255ec20f01d1 0x10ec3f04abf866e) (w 0x7440eb86869583 0x7fc19e887c9587 0x28ce5198702958b 0x1b9c382815f1185))) (q (q (w 0x1c1a563c76f0f82 0x8f43db426784ce 0x9fc3534ac98eda 0x2b3619e8a169597) (w 0x2b3e0fd81ff0509 0x249656189250d11 0x1db2568c8d30e0d 0x7444cf422b8456)) (q (w 0x2b560e786da95a7 0xd52546ca8d0ec1 0xccc5374ad7928a 0x2b6e429869695b3) (w 0xd44140828312b5 0xa04520495b86a6 0x2b760eb81d50d0a 0x2b7e0ea81d10d51)))) (q (q (q (w 0x2b7c35581db0d95 0x2ac63d38ab095c3 0x9d427a81e30429 0x1dba10ac27f0a4a) (w 0x167409d4ae3889a 0x77c34b413b8ffe 0x1a74522459d8d72 0x1aa40ef868695cb)) (q (w 0x76c5514a5194a2 0xd045374ae79482 0x2bae044869295d3 0x2bb6364844d0f81) (w 0x1b9a571cae30d69 0x2240de4aef88fe 0x1efc23f86e495e3 0x2bd61408ab095e7))) (q (q (w 0x2bc2577caef0f81 0x2243424af181fa 0x1bda4c7c1bb131e 0x1aaa538c69714e2) (w 0x1a1257bc1d703be 0x2bde57b868903aa 0x2be6398892912b1 0x2b9c52081db0dbd)) (q (w 0x1e2c4b2855a95cf 0x103c0774afb8f1a 0xd320d2c19f034a 0x183c438440f8502) (w 0x3f4438c67d125e 0x2bf257fc47515fb 0x10f40ea830103aa 0x2c0619b835095fb))))) (q (q (q (q (w 0x2241eb827f0425 0x7ec1a483508427 0xcfc54f4b0383f2 0x103e19f840e953f) (w 0x1f4c3dc82130d49 0x2c165718aed089a 0xd72230c36508c1 0x18f430e847f02be)) (q (w 0x2c1e418882d0c26 0x24ba563cac70f71 0x1a9a584c7d9151a 0x6f404486a51252) (w 0x4d42568b049617 0x2c142d88b0a960b 0x2f22d8c0f303aa 0x1f941e683cb1336))) (q (q (w 0x2c1c1cd809300f2 0x1e657c82810e46 0x1f3c3dc890f0595 0x1e4576844d0fa6) (w 0x16c4584811f024e 0x12b401882e105e6 0x3cc57e81d5026a 0x16c60bc846c80f3)) (q (w 0xb5414f860b06a1 0x1e603c80d905a6 0x2be216ac23d0775 0x1efa1ddc959089a) (w 0x84c3de460b9252 0x1dbc3e086a50f72 0x1f841eb88108427 0xb84109860b0fca)))) (q (q (q (w 0x84e0ea8b0513aa 0x153c3fd847f0b65 0x153e33e87d50fc2 0x243e3fd865f0dc1) (w 0xb7410d80090bcd 0x153c30545e785b6 0x1ee22a7c4bb15de 0x1cac0af8aef06ba)) (q (w 0x2b8c576844d0fa6 0xeec39187e30a9e 0x84c2f382e105e6 0x75409a84ad00f2) (w 0x296c16587bc80f3 0x84e3e087b30f72 0x1a9c34985050b89 0x9da165c6a10d46))) (q (q (w 0xb2c044858d1592 0x1fac41385cb129a 0x294c34085b91352 0x81c0ea89a30426) (w 0x1e417a81fb11e2 0x14c333842c8b8b 0x1a9404488b701e6 0x7ec478821711ce)) (q (w 0xbd44d1843305ea 0x12b403c85c5089a 0x284203cc1d5026a 0x1e7a2e2c9c3141e) (w 0x25644e189c10cbe 0x197a2f3c2971562 0x1a943f586a31022 0x179c10085c48fc7)))))) (q (q (q (q (q (w 0x1c8c2a745e78062 0x179c17082f30776 0x1f7432d8681104e 0xbac17681f08777) (w 0x2ac43058a77049a 0x1ef43bd87290f4a 0x16341ea89550f7e 0x209c32d83bb0fc6)) (q (w 0x1f944ca86810fba 0x2f21ddc07903aa 0xe640f98083004a 0x11bc23886670736) (w 0x1f8c141834f066a 0x22dc0ac80850112 0xbd40fc80f3125e 0x265423a87e5079a))) (q (q (w 0x21d205ec7dd0cb6 0xa6c443834f0622 0xb7416d82170452 0xbd44ca8475017a) (w 0x1e60ea80790776 0xdf210bc3350699 0x9ac2738523079e 0x133428284fd04da)) (q (w 0x3cc45b808d0f72 0x1f7431f87bd0f52 0x19f431589a9129a 0x14c426687b88623) (w 0xfa41ba85d5050e 0x23bc188842d085e 0x2bb447387cf1352 0x10cc0ea8135095a)))) (q (q (q (w 0x1e4226844b088a 0x2c2ea407995fa 0x27fc37343118cb2 0x23621ddc76f14b6) (w 0xcf449843d58fba 0x27a22f3c29f0a9f 0xb6c2a7829f0cce 0x1e9627583d48a9f)) (q (w 0xb640188229069d 0x84423c837c91b3 0x1f6427184e10db2 0xf3c45486970a36) (w 0xf4c4a6862b07ae 0x19f43f28995099a 0x1e243b087871352 0x7aa108c7810f0a))) (q (q (w 0x56416c84710736 0x49c08f892f0bce 0x11d40f5c54f01e6 0xb660ea8211132a) (w 0x24bc45b808d1171 0xe5c1f4842d01e6 0xe8c2fa85f90cae 0x253447788a90a02)) (q (w 0x296c3dc89a9099a 0x1f3c3be872d0f52 0x112c22688e715c6 0xb641cbc433088a) (w 0x15440ea8135095a 0x109c21188d485b3 0x56401c884108de 0x1684079892f027e))))) (q (q (q (q (w 0x25b42a240398d02 0xd042b1813f8a2e 0x11d442b80390622 0x8443f28995079a) (w 0x136417982e103aa 0x12b41cb82d905ea 0x154457e81d5026a 0x10c42b1403980f2)) (q (w 0x287c216413f827e 0x97418a888105a6 0xe8431c88e7070a 0x1e943c542119462) (w 0x287c09f87850f12 0xb8418a888105a6 0x18e41c2851504ba 0x21dc4aa8a310742))) (q (q (w 0x255410842d9866e 0xe419b82d90866 0x4d42568afd00f2 0x1bfc476884e8073) (w 0xe4382844d0e06 0x8464d28ae080f3 0x7c413d894b0075 0x14dc29c82ed0bea)) (q (w 0x213c1e983d50a66 0x11d41d2870309d6 0x1bac37a8a53132a 0x18fc22680790df6) (w 0xe438286ff0fba 0x1e603c81350422 0xb841ea84eb0e05 0x1c1422686ff00f2)))) (q (q (q (w 0x28e41a840398072 0x288c5224079895a 0x8460eb8ac30d3a 0x29c216cc2630509) (w 0x81c16a4311951a 0x23c43148a4304f2 0x288c1a8833f06aa 0xe16542852285ab)) (q (w 0x8521cbc28d0be5 0x1014459401f803e 0x4644c9842d02a2 0xad615a8030842b) (w 0x14a1d2c4eb1239 0x10b416e803501c2 0xd608c8993085e 0x386018893311e1))) (q (q (w 0x1b121e7c03111ca 0x1b0411e84cd151e 0xe435a86c90d86 0x1a8c282803a8863) (w 0x1d2222c6a70d42 0x1eba225c7b7138e 0x13663d887b514f2 0x10c416a81fb15ad)) (q (w 0xb5458183ce85ab 0x59c0b2801e85ab 0xf5c45b81bb04ea 0x163c0eb808904fe) (w 0xe5c41b401f8d02 0x14d433d855914ee 0x26a447787dd0cd6 0x7c441b8a82872f))))))) (q (q (q (q (q (q (w 0x20342828396879f 0x13ac27a83cf0642 0x112432d866b0a96 0x1b1449487dd0886) (w 0x1ab435e82e10a6a 0x290412686c70d6e 0x1ad436482f505e6 0xb5601c82d505ee)) (q (w 0xe9400f4397934a 0x1f742dc863f0b96 0x1b1c52087230d0a 0x1b141cb82f305ea) (w 0x277435b86ab0d6a 0xb5401c82c90686 0x31c1468070803f 0x13344da824f09c6))) (q (q (w 0x1b0427586c3047a 0x163c31581bb0116 0x1b1c49786810cfa 0x57c56f86b70d7a) (w 0x1ad4355801f0d52 0x21c2038c0390d8a 0xff21cbc99508ea 0xa0c55143cf84fe)) (q (w 0xeea218c33d07fb 0x7c2dc859111fe 0xc421ddc07105ee 0x3cc2a746578bca) (w 0x10ec4ca839708ea 0x7ac2198300872f 0xb541cb8657006a 0x163c03882f7003e)))) (q (q (q (w 0x10c201ac3bb0d02 0xd441aa86df0682 0xb5401a81d11586 0x7e03882f7003e) (w 0xd541a0833d13c9 0xe94382403586a2 0x1bfc38187dd0c7e 0xbdc00f80350d12)) (q (w 0x1b1a00fc2d500e2 0x14144d740718072 0xc7448987b883d7 0x2bbc3e087bd06a2) (w 0x7c3ee866b135a 0xe1a038c07105ee 0x23fc33d42d58112 0x7c4d686a908fe))) (q (q (w 0xc0601c86c900e2 0x196c2a587d10d89 0x1c429a89290fba 0xe418082e10d92) (w 0xe5e29a8a748603 0x1964098847f0dbd 0xeee3988ab11486 0x6ec04484450d3d)) (q (w 0x9e412c885102b2 0xeec1008a110b8a 0x1a0431f866b0b1e 0x26b401882970fba) (w 0x1c400f830105ee 0x2f421d8ada8063 0x1c400f80f30232 0x1a8205ec0310602))))) (q (q (q (q (w 0x112c1d284eb01d2 0x8a41a7831d09b2 0xb6c16e8287040e 0xc418082f7017a) (w 0x23bc3ee866b0c7e 0x1c433e862b1352 0xc0417b80311346 0x1c636f8aa28063)) (q (w 0x1f943f183d715e5 0x2f63ee865b132a 0x81e238890b08e5 0xc417b89ad1249) (w 0xff214bc01f0602 0xd441aa83310666 0x7444ef83bb8dbe 0xc0417b8031052e))) (q (q (w 0x26b41dd4031803e 0xc4580801e852f 0x1b0447387a48603 0x287c0c486af12fa) (w 0xc544408a2d05a6 0x1b1c31c86c504ba 0xbcc17b82f51482 0xc419b830105c2)) (q (w 0xc600f8039095a 0xc435582f700f1 0x1b9200fc01f0072 0x1e1a018c68707ae) (w 0x10f43b0403991d6 0x25144ea40798d6a 0x1efa180ca2706aa 0xc21ddc6a7079e)))) (q (q (q (w 0xf3e4ca87e508fe 0x19144a183a50595 0x84c2b587cf0fa6 0x12b41808a51017a) (w 0xb2e0168914817b 0xc063df85b30775 0x24521ddc1210c75 0xff62ee83bb0d1a)) (q (w 0x20b430e8a370c41 0x7c1fe80bc8863 0x18741938430817b 0x7221fec831105a) (w 0xb2a218c803024a 0x44c0e281c900c6 0x9c41942cb926a 0x44c165835106aa))) (q (q (w 0xa1c193885e804f 0xb6c418882d0c3a 0x72403181590bba 0x9c48f82cb038a) (w 0x2f600f80bd0226 0x12b447383cf0601 0x86c32442cb94a2 0xe3c025421b8012)) (q (w 0x20b2025c0b9017e 0x2be216dc6211252 0x71c02f81a5067e 0x5b649a82db02da) (w 0x49410d84d10391 0x5b409089fa834b 0x12b40d288e70596 0xbdc17982e1003e)))))) (q (q (q (q (w 0x10c210dc0bd05ea 0x10c447342cb911a 0x5b61dd893502da 0x2be216dc88f003d) (w 0x71c030804b0502 0x239c16d83fd0122 0xbd410d816d0776 0xbdc256801f05e6)) (q (w 0x86c16580bd05c2 0xb14078404b803e 0x2f60e08a1a80c3 0x235a078c1e309ad) (w 0xa0c57a416d8592 0xb162548ad28437 0x20206cc0d91301 0xbec44d408183fe))) (q (q (w 0xb2e2b789f68593 0xea16dc5711231 0x15cc1d2403b8ae6 0x7960f282428603) (w 0x25a121c4ab0bdd 0x74c09d4097899a 0xe962ba85468277 0x2f21c2c56d0709)) (q (w 0x15bc33f40bd81ae 0xff61698316879f 0x7b2218c0670a55 0x1ec208dc1210236) (w 0x1782225c7bd0896 0x1b143de8789138e 0x10c408d889e8953 0x71c0e288f90056)))) (q (q (q (w 0x7c025811b830a 0x494252804a8863 0x2afa025c01f0862 0xcdc4aa863904c6) (w 0x129612e88f48863 0x10c619b843106a5 0x2b3c51844d78096 0x210428c89ec8a8f)) (q (w 0x153e4ca847508de 0x5fc14f89fd03e5 0x7ca2e2c1fb0306 0x60c0bf85c50242) (w 0xd0400f84d70a9e 0x93a2a7c04b06a2 0x26411e81c702b2 0x153c4ea86291486))) (q (q (w 0xcf418e84d7003e 0x153e02583510682 0x10cc47381130ddd 0x6642f345c586aa) (w 0x44c0e282d701a6 0x8a41178a5110c6 0xcf41aa89a50506 0x175c2dc45e786a2)) (q (w 0x2b9c3148a430226 0x9e42e2854f0bce 0xd441aa833d0682 0x12c00f84ad134a) (w 0x54f89ae 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,1188999232510689289),(15,6752219970094074937391),(19,76169189653280005381365904),(22,101167351849095),(24,702640713217220636),(26,1139511871398879262),(27,1835103),(28,1008923974476578905),(29,13577348635934797389872),(31,67707778714526292569571424),(35,954875282531164297),(36,7379494858986439647366),(37,9297983242256677322799),(38,103366643671194),(41,837770146072379526),(48,134700644655253),(53,1302623),(56,810742502202245148),(57,16616688715103144019930474951534026758),(58,1666395640982986802),(60,7896044216647773003834),(61,98416425255046),(64,815238954265763984),(75,309521583996834513707027890223),(94,85222285762590),(103,770094),(104,66498742214450520209424524),(108,103366643605651),(111,14765605011),(112,837770698043064488),(114,1026935627563204762),(116,1612347497450889254),(120,1819518574713471015),(141,117660295028895),(150,963870386419859607),(152,14020088512500718198876),(157,8782516118010110126727959729545230),(159,626466576583166272741574082710),(162,65591900248762061748813964),(165,12349415561),(170,6789163014883785252999),(181,87421711753363),(182,711652309847171095),(202,3367548648892260790728930442054176270729756678),(204,121508115734677),(206,121508719665298),(210,968376186748338335),(216,117660227911766),(217,11585037196439035723823),(218,38689574254271261716135983),(225,716158662683549838),(240,80273610948643),(242,247606446115881703097323814922),(243,14757656497436332810258),(244,1522263958689046551),(245,38690238436166247341867100),(246,94018043199622),(247,98416089710726),(248,14905419600110310195234),(249,92918531571846),(250,95117554827398),(251,99515601338502),(258,194620672491619),(259,9298167931629888307354),(261,1666395640982986834),(264,51990009038567735256424479),(265,138550948331614),(266,7969961814929762910361),(267,102816686669981),(268,12215189671),(269,98967925956720),(272,716156463526002742),(274,34714767393885933500583382057903757640672481845282),(277,837748699420827695),(284,2170465435547780508135207559380998),(289,26296202859679909463449614),(290,10994736874783114616842),(292,12483657899),(293,11544125578),(295,4722789854223926640666),(301,102816283836554),(306,66498447057536491931697290),(307,9298167906338033598497),(311,7896026205551489368087),(327,262474119626695491017844785186),(330,4237315833064222388369022851401518292576829506),(331,102816686415900),(334,100067639189650),(335,102266662445202),(336,102266796662930),(344,127243722429311588778786836),(346,851281496925184168),(353,139104060408020),(354,10551974491763392094230),(356,123709555024025),(357,13577366650333038387277),(362,3732416491815380238939521087168529),(364,130304007536784),(365,14020088509751603503133),(375,247605237042488134778759692312),(382,103366308298904),(384,111225640025575111036100625),(386,916185040805901156987932467227),(392,389318588379360271186745657411275487182879),(419,9335043388333347782801),(428,181424519471114),(430,309519165923766777377276010522),(431,14794739153262386675778),(435,15101264077),(438,1468220762355195910),(439,252561531298705554139634548742),(443,119311374540934),(446,30226318708690562383929350),(450,61147023406922231373257586619848196130),(451,3732416491815380238939521087168526),(459,4722929499350500098104),(464,139100838854828),(466,63145469517485573163278127267844948048),(467,7896048723000072126550),(468,1396148323836420134),(469,123709421101208),(470,14094540954),(477,100615985438855),(478,8620303888645783627377463232553007),(481,118211795402887),(482,1008893738108371040),(487,4612194984015461744688),(490,4722911475605470642232),(493,22972357881545279064326150),(494,125359426797777),(497,1026944424327389329),(503,117656402206806),(510,6936818046562217443479),(518,1139527816330961034),(519,101166680875153),(520,100067572031634),(527,1540282755446235158),(536,16980074679),(543,4192710258614144095408718211193115768867061794),(546,911200036553914424471782293520),(549,203426563489842),(553,1026940026482163865),(560,1008925627301560472),(583,125359158263965),(588,8412728726288996737169),(589,1139536065151606984),(594,1067478468093370536),(595,13060772240176380764199),(596,113648325166642183768244280),(599,968388282651123847),(608,12282224775),(615,16443400371),(616,837770146072379535),(617,2454431560583041301546289728946210),(619,6899906512674435612719),(620,14020660473502221779004),(621,16913375436),(622,15906513073),(623,6862846396840844648499),(631,82209907469565501607387150),(632,11544125595),(635,87420973473838),(644,118207567044679),(649,117661301424274),(651,16443449524),(652,15906472108),(661,7896116293487090090123),(672,13872496542762679066649),(673,16913440985),(674,16443408564),(675,139100838830224),(679,64684320575430893025083439),(691,9335151509361906786461),(693,28455207006),(700,14351864145614343323654),(701,10671595662),(702,14499438098204019736582),(703,14647012050793696149510),(704,14315123789751604543522),(705,14942159955973048975366),(706,15089733908562725388294),(707,15089887040847405711394),(708,125359426871496),(709,963870386017198219),(710,106389641527148872540094481),(711,3514655),(712,3547451),(713,10671538315),(717,3481873),(718,7895891089862395871265),(719,3318039),(720,3514649),(721,3318043),(722,1008906378531954727),(723,3383583),(726,232747236229651964539936358414),(727,297135834677144667480610062360),(728,990907380299702411),(729,138546787524713),(730,67705712652168439335567456),(731,1427417850506677007530128195947216313386287135),(732,28992077918),(733,229255959691314),(734,12617969311018801094687),(735,16980386008),(737,1026944424931369117),(739,38690090848697360352673840),(740,4722789847075960176654),(741,3547439),(742,15101247693),(743,3187043),(744,824256599552082054),(746,100617260548230),(749,3547447),(750,101167351980179),(752,113643749955257344492765209),(753,113643749973274491781316633),(754,1139528365952344150),(757,3350845),(758,80273610948675),(760,2028448957264014187361744988487686),(761,67133518578305132504567109716080394274),(762,14942313105852063088706),(763,80273610948709),(764,15052993570294320398402),(767,3187019),(768,711649014735487006),(771,3187027),(772,80273610948710),(773,9297704010283485954104),(774,188574029463602),(775,3449175),(776,3514711),(777,80273610948720),(779,299615645461932319828600889361),(780,8412728728487953268889),(781,9335115471769600229556),(782,702641815480746012),(784,80273610948728),(787,309517654766519280688571850778),(788,837768498281513018),(789,3449191),(790,16980386000),(791,10671562899),(792,13392912720395093475376),(793,56826413423925238221193362),(795,810742502202261534),(796,139104060145844),(797,87421241925767),(798,80273610948714),(802,3481969),(803,10551929453568162258970),(805,846779546699481258),(806,76472970796834135580672172),(807,4280113056093288677446),(808,9334894774494990540970),(812,1026919683100868776),(815,13872496542763753201752),(816,120960373448861),(819,14161469587),(820,14161502355),(822,38690238436166247341867068),(823,114362766442567),(825,1139514071898759339),(827,24764219486),(828,3383667),(829,563016480183779388),(830,28186771550),(832,28723642462),(833,8117414164280441471121),(838,10671497355),(839,12617973809),(855,684627416971264024),(856,66498926812511039862808716),(871,15200693644017212915800),(872,10671538321),(886,2535600817311215543840439949131810),(900,6715331001493094449206),(901,1026931779137937562),(903,7969898747490334834823),(905,139104596877450),(906,139104597278924),(908,963869287847886934),(910,15906472107),(911,990879339733221515),(912,6862904952982655254586),(913,11611119761),(915,123708816728209),(917,702645111263797276),(919,842273197286178962),(920,1135006073687965820),(921,1013428126947156118),(922,2535600816102142132265419658395682),(968,1008905284121591904),(978,38690090848697360352739384),(993,1008885488952279089),(994,125359158403281),(995,11142049619144025038865),(996,3383655),(997,118208171581587),(998,123152886472800),(999,123155503693913),(1001,123155503775833),(1002,3449209),(1003,2596448045819939095722619451408464),(1005,3481903),(1006,27717009502),(1007,1013422628717961364),(1008,4722911482202540408888),(1010,4722803383716452892704),(1011,842274846687830140),(1012,1418702610219368508),(1013,79171683098705),(1014,711647912471961630),(1015,3481959),(1016,4722848424660931493926),(1017,25301090398),(1018,118210050646163),(1019,8412728728488557330644),(1020,972895731307823254),(1021,1134992876125462556),(1022,125358554357905),(1023,3547423),(1024,11142297321521979711530),(1025,7932924197847889485967),(1026,10671562887),(1027,134702389682322),(1028,11142315338119512449038),(1029,91280762281327490861613070),(1031,316949224232551299505336025136),(1032,1134986279055695888),(1033,1139531662541144204),(1034,125359426863258),(1035,100063947694134),(1036,123709018415257),(1037,118208171557017),(1038,118208171548814),(1039,716157013415608374),(1040,963850593868234838),(1041,9298010295746184970396),(1042,851267201528725534),(1043,3514721),(1044,3449143),(1045,3416379),(1046,1134987379708313724),(1047,1008886590141939808),(1048,837749804301860922),(1050,1135009373028253852),(1051,2535581007851665260734022372622370),(1052,125359426871505),(1053,139103523578072),(1054,26296202859679909463449626),(1055,16980345005),(1056,16980222106),(1057,12550865077),(1058,100062739587126),(1059,1507377),(1060,1135024764445753439),(1061,125903880405126),(1062,139104597319868),(1063,4464634545523806421080),(1064,102815948423322),(1065,38689094427240767739314193),(1066,2810167),(1067,16980418780),(1068,5756032695184325312527),(1069,15101296841),(1070,819735405792378934),(1072,38689426680315922522431502),(1073,824246153252077704),(1074,139103523545288),(1075,1396148323769171990),(1076,3416445),(1077,123708749971502),(1078,10671571083),(1079,12550660235),(1081,14315123807345938333762),(1082,14765211787),(1083,16980418748),(1084,1914089222441812010),(1085,102815008759955),(1086,139104597016748),(1087,139100771729562),(1088,139100771664026),(1089,6789199049178161004692),(1090,118761685434515),(1091,824241204979908742),(1092,648571678628700176),(1093,1414163272303042586),(1094,14429708435),(1095,12282224787),(1096,100067639189653),(1097,16913268865),(1098,1835137),(1099,117658348150830),(1100,125908443971679),(1102,1013410532143865992),(1104,13208413754460270542886),(1105,117658348355679),(1106,15101198425),(1107,15100256345),(1108,13355929156955920621615),(1109,837753099548024890),(1110,86868331618334),(1111,123152215335008),(1112,5608467799828595417175),(1114,1008923974476701785),(1115,4722789838828884639758),(1116,123615100291544634567647238),(1117,123159598211216),(1118,3383659),(1119,37783396483988588098945098),(1120,2535600816102068336287974356025400),(1121,94905289007684416478355482),(1122,101717040799896),(1123,123155503587415),(1124,3449203),(1125,1711436585998450748),(1126,7932847631706153353351),(1127,102816283967647),(1128,316950433269051380226706604074),(1129,13577366650333239574576),(1132,103366442541234),(1133,5829855740962542395422),(1134,120960642089162),(1135,102816753819802),(1136,11437526291494759424041),(1137,12282364073),(1139,123159664853081),(1140,837748149664858128),(1142,138549069258782),(1143,3416435),(1144,837770698043064486),(1145,851272699154243614),(1147,11142315338119445266446),(1148,100615985512595),(1149,10335526995),(1150,977373487780929670),(1151,1507389),(1152,1666400589724663858),(1153,819754100107386934),(1154,16617053857906804222867422093791944710),(1155,1026944424864325847),(1156,1026944424528707788),(1158,1396148323836420118),(1159,113648324905416361943695388),(1160,120960373448863),(1161,14020088508102268911676),(1163,10671538311),(1165,101716369547318),(1167,87421443252359),(1168,113643491664804369251631160),(1169,1414234190802993194),(1170,711654512695975969),(1171,10551929453568162258958),(1172,563016480183746616),(1173,113652604392412726822567977),(1174,837756402579759239),(1175,4722789838828884672534),(1178,100615985537171),(1179,8264789916147932979215),(1180,139102986403957),(1181,139100838338653),(1182,120960373448851),(1183,14094123147),(1184,100615985512601),(1185,3481963),(1186,6863017558368784359593),(1187,499761),(1188,1139540463399436500),(1190,3416427),(1191,16980050101),(1192,139104597278907),(1193,139104597409979),(1194,12550856885),(1195,123314123386407213708361757),(1196,98967590600824),(1197,103366375121016),(1198,1026944424931295389),(1199,125359426871512),(1200,15302664408),(1201,1540153),(1202,1135024761962668118),(1203,8412728725739308417174),(1204,8412728725738905321619),(1205,123709488177302),(1207,1026944424931434696),(1208,123709555400914),(1209,1026942225639637192),(1210,114362766647431),(1211,1482928),(1212,1103507267595632840),(1213,1026944424662982860),(1214,118211594076295),(1215,13688060629973029552184),(1217,38690238458670499905339442),(1218,139104060408025),(1219,125359426863316),(1220,87421510361227),(1221,119311374639250),(1222,819734300642762767),(1223,5801145523941118382703999138914330),(1224,123709823754385),(1226,4722803383716721393696),(1227,1000293334364073782189368819741),(1228,13356005721448725102666),(1230,1026944424662892697),(1231,86441664356061815668711446),(1232,5756068777307792465944),(1233,12349415569),(1234,16980050077),(1235,16913309813),(1236,27918336094),(1237,38690238350587407785787421),(1238,12550865053),(1239,4722929496601989464156),(1240,6789090952341408063623),(1241,15200693646216236204092),(1242,4722789853673566847002),(1243,4722789852024635015190),(1244,118761685926023),(1245,1441849),(1246,1950088878576943126),(1247,118211594469465),(1248,1135006073687965813),(1250,13208413754460270772294),(1251,138546586230896),(1252,11437373169657520209951),(1253,819754099772031030),(1254,102816283861146),(1255,113643749955257346237980728),(1256,102815008792718),(1257,9335043392731394293913),(1258,12349407376),(1259,38689094607384752834158606),(1260,14765604891),(1261,833266548257161360),(1262,12617965721),(1264,1013410532143866000),(1265,1139536064882999453),(1267,114852675792886373922201692),(1269,499769),(1271,15101296785),(1272,13652112894997371207764),(1273,1026944424864219289),(1274,842274295992426526),(1276,4722803383716721328160),(1277,10671595670),(1280,139104060407965),(1281,846779546498138282),(1282,842273747042017427),(1283,15101263953),(1284,576524530555273298),(1285,842273746773524627),(1286,11812544665),(1288,102816686669997),(1289,10671571089),(1290,11342651537),(1291,12617949337),(1292,14765703373),(1294,139100771729578),(1295,1139526716819398811),(1296,1139513520330776700),(1297,12147990681),(1298,1026944424931434649),(1299,12349513885),(1300,851280396406726710),(1301,990895282651816076),(1303,55011991501157942717718582),(1304,139100838854833),(1305,711647909250457630),(1306,391226835810637131658427973662),(1308,1008910232930467870),(1309,121506236194840),(1310,1013431426220228632),(1311,1026944424931418320),(1312,810742502202212376),(1313,98967590600810),(1315,1139536065151566024),(1316,963853886832238615),(1317,837769589873303595),(1318,98967590600806),(1319,47153494062834282639663137),(1320,702645114417979425),(1321,4464548966684519170080),(1322,7896044219949998620695),(1323,963870386016215063),(1324,1008885483583037465),(1326,1630433370859986986),(1327,100063611576359),(1328,233104854622302),(1329,87421510344839),(1330,968367938397724810),(1331,58277807644711),(1332,11142653108091565236238),(1333,109412398870107956040917039),(1334,8302030247994227081244),(1335,12617883793),(1336,5801299032739074844463298571927578),(1337,7895918079570966880271),(1338,4722911482203211546680),(1339,122408351372412926619615298),(1341,64683398121143515860746326),(1342,123315045737123898500644930),(1343,7896156809390994923666),(1344,123617129618052973334986786),(1347,87421711687819),(1348,12550660253),(1349,117570471193471488694116358),(1350,7896044218846057586715),(1351,4612194984015730294826),(1352,15101264017),(1353,1026944424595398801),(1354,68916778546300497022845068),(1355,7896039728446342111318),(1356,554661819743394718282082918417),(1357,117570471175457090184601610),(1358,1026944424662933657),(1359,797232252337733780),(1360,1026944424864317652),(1362,16980353119),(1363,67707741789500301697253432),(1364,68917073743762316250554513),(1365,1026944424863801489),(1366,4722789854223926747162),(1367,960671695881713977011655163933),(1368,98967590600816),(1369,1139531664621772981),(1370,5866771765803084726378),(1371,1026919682966642856),(1372,6288294709540321106910483858055195),(1373,6862891410292029530143),(1374,13208350699117684908079),(1375,139100771745964),(1376,38690090862204860699959352),(1378,16980541621),(1379,94909974836517942407921711),(1380,102262097961003),(1381,9297807599673259991087),(1382,16980025497),(1383,12148154512),(1384,911200037070355696843114283038),(1386,8264843959342521901073),(1388,12550774929),(1389,4340792220601866263133282334138390),(1390,54408192786748712834834463),(1392,711654513232846881),(1394,810742502202146832),(1395,54408008319310178454085665),(1396,16979959953),(1397,6862837345655286128655),(1398,1134990677303369817),(1400,708130115437943616630119669777),(1403,711652313672720417),(1404,76168968238299674638483512),(1405,114857250986243616387285052),(1407,316941063245309056467870146585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521676,get4 s2521676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c00583d70025 0x20fc42b8ab10022 0x17164ca87e508ea 0x22a40ac85270619) (w 0x146c0e38591129a 0x2642dc89a90fca 0x290c56083d5047a 0x2ba4558862912b2)) (q (w 0x12b447385c50bca 0xd0c2a38352861b 0x14cc43e452794a2 0x25645738ac10686) (w 0xc3429385e515d2 0xb8417a82f305ee 0x135c025801f0a9e 0x135e14188e2861b))) (q (q (w 0x276a293c2f3129d 0xd441a982631006 0x149c19b86390fea 0x134417a85dc84c7) (w 0x69609281c9034a 0x98e09281c904c6 0x18c2ee802d110d 0x151e09281c50392)) (q (w 0x7c02582630619 0x22c1f6836e803f 0x6f420d841d011a 0x213c2a480fd09e6) (w 0x1e643ba88c70d76 0x1ffc3ee865b0e36 0x12e33e860f0b72 0x14d404489d70d91)))) (q (q (q (w 0x1c0a131c8ed1022 0xc3636286a315e2 0x13644c781910261 0x16cc48786ff0f5e) (w 0x2244eb436f861a 0x153e34386a907db 0x1524186884f06dd 0x196c33587ff04c6)) (q (w 0x2a2186c7dd0b72 0x3d417582ed00e6 0x24a42cc813901f2 0x22413f87dd15b6) (w 0x1b6437b86970f12 0x1e3438b87810ee6 0x1e2a039c30d0d72 0x1c1435286c707da))) (q (q (w 0x22aa039c0730153 0x5640af82870636 0x9cc4c7852f046a 0x1f6c3ff88c9082e) (w 0x15ac2dc867d116e 0x1a1429a808904fe 0x1aa435586c90d8a 0x241453841398882)) (q (w 0x4ec3ff80f907a2 0x22413f85b915b6 0x1a5c3c48447089e 0x1e043b986d90dee) (w 0x1cc09c86b90e2e 0x97455f40738152 0x4e619b86391102 0x57c52a88530d25))))) (q (q (q (q (w 0x163c188898f0a9e 0x3f44cf425d8d02 0x14842828700861b 0x1a82188c7071466) (w 0xdbe11e8ac904fe 0xf4628286770075 0x213c47382f7004d 0x1e643cd85350236)) (q (w 0x9e00f87930f2e 0x71c47c8091105d 0x9c1dd83c50776 0x1c7c0f94027803e) (w 0x131c42d845f0816 0x1e241e88786878b 0xf121f6c78d0f0a 0xa7c16b81210916))) (q (q (w 0x2b3c1148349126a 0xd441aa89d504be 0x48608d802713c2 0xa7e33d88a71251) (w 0xb5e13c8353063a 0xf521a4c7f30951 0xf1636485b30882 0x11043618a0711a5)) (q (w 0x29843f086450866 0xf161f683c50a6a 0x84c1e282d71595 0x46c01389e10692) (w 0xd5208dc12105c2 0xbdc44e81c90162 0x213c30441138226 0x184c41688b10a6a)))) (q (q (q (w 0x1a3444788210c42 0x9c08d81130776 0x1c6422087e0804f 0x44e52089c112b2) (w 0x46e1ea89290b65 0x1b1c38281d30151 0x74c34340a98d4a 0xb5e1e683848243)) (q (w 0xc8426586b70d5a 0x10cc4558441086e 0x44a1a4c929053e 0x1b6a089c2e105ea) (w 0x12c17081cd135a 0x1dfc3cc86bb154e 0x14143ca404b803e 0xd4418e83bb8ab2))) (q (q (w 0x1f74335804b05ee 0x1e6c37c87970a6a 0x12e013801f0f32 0x1ba21e2c9a10d55) (w 0x1b621f6c707039a 0x24a422086f7039a 0x5ec03983c507da 0xbd4142825910a2)) (q (w 0x2a41a8835305c2 0x7343724417804e 0x136427584378e06 0x19ac26384330a92) (w 0x19ec3ee84750cb6 0x1cc1e283ed0a6a 0x2a420b831d066a 0x1c62039c04b004e)))))) (q (q (q (q (q (w 0xa0457c8a410882 0xd441a982e105e6 0x110457f441789ae 0x1cc438c81cd0cf6) (w 0xcc40388a410c6e 0x105c18e8333066a 0xcc44ac454f89ae 0x153c4ad85c58666)) (q (w 0x1ce013807309ae 0x117422d896f0fed 0x1e8a22dc1fd0592 0x11d42ac8aab0a0a) (w 0x27043ee867b0cd6 0x27544ac8ab10e62 0xcc4199831d08b6 0x12c03982f706a2))) (q (q (w 0x14d442787928097 0x1e6c3cb88e700e7 0xb5a2a7c01f0f32 0x1d8426584470642) (w 0x10cc35c87170ee6 0xb5e14f89290692 0x1b240e982630bc1 0xb5c383878d0d4e)) (q (w 0xd4c17082790952 0x1f7432d863f06a2 0x2b3c4a242638152 0xb5e025835513aa) (w 0x1c1c36483ed04b9 0xbcc089829f067e 0x98c18e82d705c2 0x9c025854f0152)))) (q (q (q (w 0x19ec23a89ee8153 0xfb44cf425d863a 0x1cc407e833b0dd2 0x1c1c3c686c90ee2) (w 0x1a042c7825f04ba 0x1ba41f6830c84bb 0x1c1c3c686c90ee2 0xb84089829f0e46)) (q (w 0xc7412e897706aa 0x153c340858f082e 0x2a426b80270096 0x9760e6899e8227) (w 0x1b9c391833b12b1 0x1c144ad80fd04ba 0x44c3c586c70ede 0x1a042c780a909ae))) (q (q (w 0xeea013c0270096 0x7c3cd87970a6a 0xd4418e87dd0cd6 0x97c22d82848097) (w 0x2a617b835106aa 0x97c10d85051485 0x44c1018aaa8227 0x14d4465855908ea)) (q (w 0x132a089c31d0cd6 0x121c1f1825f933a 0x1eb4131caab090a 0x12c05484d70226) (w 0xbdc1aa83510fba 0x98c054404b804e 0x7c02587990f56 0x7340904027804e))))) (q (q (q (q (w 0x25143c8404b878a 0x2612054c355003e 0x122426484c709ba 0x149c1aa83410152) (w 0x2a60138351066e 0x44e2448985098d 0x48626385170ac5 0x28c41a942858912)) (q (w 0x44a14fc0270a4e 0xd043c883ab0a32 0x2a417a82f7053e 0x9e0138527003e) (w 0x2342054c41f0ee5 0x1e1c3c28505099a 0x44e4b2878d0f12 0x1e5a08dc11b0c15))) (q (q (w 0x79a039c79b00e6 0xc9c26c4005800a 0x8942a541e78f6a 0x1a6456a86f8844b) (w 0x9c067429f924a 0x1e6c1e8879485af 0xc363cb87930f32 0x14141c380890d41)) (q (w 0x1f7431f85210622 0x1a9416a87048623 0x1c0c16a86a28693 0x141426b8a42870f) (w 0x18fc275803b0622 0x86c1c3403b8fba 0xb54222431184f2 0xec398870709ae)))) (q (q (q (w 0x1f7431f82790622 0xf34452884e8077 0xb5627585250a6a 0x1b22188c4370d89) (w 0xec18882d507da 0xcc418e827909b2 0x19ac31f83510666 0x7341a4403b8fba)) (q (w 0x1714373870509ae 0x151c1a8803b0d8e 0x9e400f830d05ae 0x10bc23283fc8077) (w 0x132c26383c112e2 0xc3416b811b0866 0xd2c1708279003e 0xf3451f84c885ab))) (q (q (w 0x1f043de87b9079e 0xc3401d82d50f56 0xee16b8279003e 0x87c02e82ab03c9) (w 0x13ec27e85590a96 0x22f443487d509c6 0x18fc32086430f92 0x141426685350a42)) (q (w 0x1d243a0874309d6 0xb563a2873d0e8e 0x1f7a1a4c48b098d 0x9641b48a0501de) (w 0x115408d8af90f56 0xbd41a4843308a2 0xcd41a882e105e6 0xb5400f803b061a))))))) (q (q (q (q (q (q (w 0xee17f82d704f2 0x3be271802106f9 0x1cc452189c10cd9 0xc7419982f51562) (w 0xec4bb835306aa 0xc360e686da8077 0x29d2026c1850099 0x1e643cd85350f9a)) (q (w 0x13ac52643878f2e 0xeee55889c10a96 0x9e416a801f00e5 0x10cc22b85c505fe) (w 0xd541148351042a 0xbdc08c82dd135a 0x38201dc2d70076 0xad2039c8f10452))) (q (q (w 0xd541a8807303f6 0x1da40f386e081c3 0x8562fe836c83cf 0x23b2070c03b01c1) (w 0x10bc079812504ba 0x27141a4836b0ff6 0x1dc457684cd070e 0x152c1cb87bb0d92)) (q (w 0x1ffc17b82d709d6 0x18ac3ee865b0b72 0xec08d84330cfa 0x79a092c0e105c2) (w 0x1f7433587cf0692 0x120c4d741e78866 0xd2426986e50a16 0x1f4c2a58447051a)))) (q (q (q (w 0x1edc362844b0eda 0x1ca43bd87bf138e 0xeec12681e7024a 0x46c32d88ef0866) (w 0xb8401d87dd1352 0x38417a82f705e6 0x289a01dc03b0426 0x287c09f40e185e6)) (q (w 0x14542528a1d05a6 0x18e451881f91422 0x21dc4aa81390742 0x10c401d411b866e) (w 0x20241408936824b 0x1d8c3c887950df2 0x16e42e5828504f2 0x69403982f50696))) (q (q (w 0x9c00f803b0a4e 0xdf200fc125019e 0x113c07c84d50a0e 0x97445489c5088e) (w 0x18dc03884cd0f4a 0x290c52689591482 0x1a042c786291562 0x19f431589a9129a)) (q (w 0x10a41e084c481f3 0x145c2a28403092e 0xbdc17a80f88273 0xd541a1834105c2) (w 0x7c1a98527034a 0x33c01384130076 0x1cc1aa401f824a 0x1b2c0ec8688804f))))) (q (q (q (q (w 0x48201dc04b078a 0x792025c49f0686 0x13f402e82a7043a 0x22fc2ac852d09c6) (w 0xb543a18505099a 0x22f43e484eb0e7a 0x1974434865b0cf2 0x1d1c29a87410cbe)) (q (w 0x47c442405d8e8a 0x3e61e6866e80e7 0x4863928779106d 0x282a092c1790e15) (w 0xda209fc29b0ba2 0x5320d2c3711082 0x23f40a641e581ce 0x2a1c31041e782a2))) (q (q (w 0x8764b080368427 0x8a638084ab0f0d 0x1d843c4835d0db1 0x131212ec4ab151a) (w 0x18c2142c471077e 0xa6e2b48a6b0a0a 0x2122142c285006d 0x262c237429b8536)) (q (w 0x25a142caa5050a 0x1b2c1428849064e 0x1bcc1148009125a 0x12c519829a856b) (w 0xad424580e113de 0x1c0c37f84eb099a 0xdc11488a30de6 0xc9c089429b8982)))) (q (q (q (w 0x24b436c82851092 0x44e3b080090ad2 0xf3442482e11181 0x132402580270866) (w 0x44c24580e1043a 0x1e143b08789047a 0x228c44c829b0956 0x130401b8229112e)) (q (w 0x105420c864e804f 0xef433185490097 0x10c442488ed0a0a 0x225c1148569115a) (w 0x1c0c45186ff09d6 0xa1c46c40e18956 0x194c2a5807505c2 0x133418e83bd0cc6))) (q (q (w 0x1e2404b850509d6 0x38442489650f0a 0x228c2b488970862 0x9e26080270452) (w 0xf2a025c8ed0095 0xda404bc39909a2 0x25ac1ba83c307ba 0x215c01381270012)) (q (w 0x198a070c0370912 0x197c2668505077a 0x1e9c3d689a709d6 0x21ac3d5879f0f46) (w 0x44e219803712f6 0x2408983d9012d 0xdd4217803712d6 0x260708027024e)))))) (q (q (q (q (q (w 0x25e004811b004d 0x203c13984f90a61 0x19942e584eb0ad2 0x386490865b0cf2) (w 0x38413f881100e9 0x1d6490865b0cf2 0x19e403a89010f75 0x112a03ac9210cb6)) (q (w 0x3862b489c712fe 0x1762b4805d0e91 0x38403a89830f69 0x3d41ed40758ad2) (w 0x9cc0db8999047e 0x194c2e587ff1286 0x9fc26685310caa 0x1ef43dc86c70e0a))) (q (q (w 0x1df435287b30f82 0xa1c02e80750e5a 0xb416f803b05c2 0x25d40ac817b010a) (w 0xe6423884af0796 0x44c1ce848707b2 0x25c00482ff002a 0xfa401b873312d6)) (q (w 0xdd4217843312fa 0x262608027024e 0x184c41689e70c79 0x28d437f40278ad2) (w 0x1e1445f8788805b 0x1224424802d0956 0x36c239846f072a 0x267409588a301ae)))) (q (q (q (w 0xdc2e688990866 0x2084255860080bb 0x17444c821c80eb 0x1bfa04bc0090452) (w 0x1c0a06bc7850956 0x12a070c7890956 0x1bdc456802d09d6 0xe54424825d1146)) (q (w 0x11cc23a84890916 0x199c09f80dd08de 0xdc00488970baa 0xb611480e101ae) (w 0x1f5431f866b0449 0x26642238635117a 0x14142758569117e 0x25c016404b899a))) (q (q (w 0x14aa016c00900ea 0x87203ac00d0312 0x2264004805300ba 0xb41cd8075001a) (w 0x17624283f4805b 0x2102016c02d0451 0x158c28c83430316 0x7dc50e81390abe)) (q (w 0x12240f681f503de 0x25e0168009006e 0xfcc06f839912cd 0x122442b8097023e) (w 0x2a8204bc037005a 0xdc23583f10846 0xdac1f489be81af 0x1f544e2820b0a92))))) (q (q (q (q (w 0x19ac33887c90cf2 0x3d627584cd0ad2 0x35c35783950095 0x17dc0f0884b0232) (w 0x221c29a80090bda 0x14d407a802708ea 0x2431e8613105a 0xb400486090c42)) (q (w 0x22fc3d54027812e 0x1e7c3d387a30f5a 0x12e1ca839912d2 0x12c06f84870225) (w 0x47c039843308aa 0x25c0168037004e 0x11c40c48052804f 0x34004839b01ae))) (q (q (w 0x9c01b848910ae 0x189c39f404b805a 0x1d9c36f84cd0a0a 0x1e7c3d387a30f5a) (w 0x14c238815901ae 0x24238818902f2 0xe6c025800d005a 0xf744844009804e)) (q (w 0x4c2013c02d006e 0x1eb44d387ab01ea 0x14e3cf87a70f46 0x12c23a802d004e) (w 0xdc0048485090e 0x269c28287d68013 0x13ac2b487a30f5a 0xd941d788dc804f)))) (q (q (q (w 0x260358008805b 0x2612025c4c9006d 0x131c039c97b0766 0x35e1f883dc812f) (w 0x3d607982e11219 0x9e3cf80270f4d 0x2437884ab0e9d 0x25ec01387aa8013)) (q (w 0xf6426380370866 0x9e01b804b079a 0x12c0138857012d 0x14d44244027806e) (w 0xffc1df846a812f 0xdc025889907ba 0x9e01b84c7004e 0x25ea025c16d04dd))) (q (q (w 0x121c244847500a6 0xdc2658037004e 0x11d402988388227 0x44c01380370912) (w 0x155c28280e080a7 0x8a42a6865d10d2 0x10cc4ce8a3b05d2 0x212400484750ad2)) (q (w 0x9c24388990912 0x257a004c053006e 0xdc02980271132 0x9c24480970012) (w 0x14c4518053006e 0x9e23183ca8013 0x18ea01bc5050241 0x162426440538246)))))))) (q (q (q (q (q (q (q (w 0x3861308082812f 0xf2a089c0bb0182 0x1ac004411988ce 0x1b4c461874a8013) (w 0x115c263406b8eb2 0xd4c46288228237 0x2740e5411f86aa 0x243ee41218246)) (q (w 0x15cc2b687be824f 0x4c617486c28257 0xbe017802b085d 0x4e62b6856f0f79) (w 0x2bdc35d8a590df1 0x5b61088790827f 0x17220dbc12300f5 0x18f20e5c009041e))) (q (q (w 0x4ac3e041ef8122 0x82e1f284ca8257 0x4aa108c4550935 0x83c3ad412b8272) (w 0x1fa418441398f62 0x6e600481b8843b 0x12fa0dec0090379 0x2425d42258012)) (q (w 0x6ee00481ba8453 0x12f20dfc009037d 0x2425c423f8012 0x9be004841c84bb) (w 0x22da142c0090835 0x242d6429b8012 0xb4e0048994856b 0x24a216ac0090b19)))) (q (q (q (w 0x244db42d78012 0xb7e00487e085bb 0x19f2179c0090b71 0x244d442f58012) (w 0xd2e004868085ef 0x26d21aec0090ad5 0x24497437d8012 0x33e00480ce870f)) (q (w 0x1fc21cbc0090fc9 0x2450443af8012 0xeee00486168767 0x213a1dec00913f1) (w 0x244d743c18012 0xf16004867a8787 0x29821e8c00914a5 0x2454743db8012))) (q (q (w 0x6d600481b487fb 0x16da1e7c009079d 0x241d244038012 0x10560048860874b) (w 0x4ea127c009049d 0x24556413b8012 0x106600487a4882f 0xf520f5c00903d5)) (q (w 0x244d543d58012 0x2a600480a88837 0x171a00fc009003d 0x184413740098012) (w 0x295c02586f0883b 0x107e53986968097 0x6ea056c3d70159 0x3342f8443182be))))) (q (q (q (q (w 0x209c12e43fb87f6 0x10de2ba843b0696 0x6fa222c0b7034d 0x1ffc179444f82b2) (w 0x53a0dfc1bf08b7 0x2aa2235c4c70332 0xdf21a2c49f068a 0x9fc3e34483847a)) (q (w 0x125e12a8586890b 0x1296148815f1079 0x1d215dc2bb0ac5 0xc2a036c24b00da) (w 0x132203ac25704a6 0x127c263425387c6 0xf8e1058a4684af 0x6ea036c06d0491))) (q (q (w 0x10543a544a98112 0x18fa255ca690ed2 0x3f414244af824e 0x16ec17b44b98882) (w 0x1e0c1f285888977 0x76450b86b887cb 0x1e342b7801e897b 0x12fe3c481b10bca)) (q (w 0x130625f83310099 0xd1421982d70f19 0x1b643c587831526 0xb8426086f7039a) (w 0xd4417c86b912ee 0x237a1a2c4bf0662 0x75436c86f702de 0x1ae41a2877f03b6)))) (q (q (q (w 0x12fc198835105f2 0x130621982d6868b 0x20c06183e5098e 0x1e2c11982e11312) (w 0x1bdc1d583370f1a 0x1b640ed877f039a 0xbec35c8353066a 0xd1438c828306aa)) (q (w 0x2e21f2c4bf15b2 0x5f40418821012a 0x1bdc1d583e50302 0x1ae40ed81cd0efe) (w 0xcd417d82330db2 0x1c64141835306aa 0x25625f8ad9068a 0x75c37b81c314f5))) (q (q (w 0x167434b81dd0db2 0x18ca0bec0950efe 0x1944a081b1066a 0x288c0be882100c6) (w 0x1b640eb86f702d6 0x1dfc2ce869703ba 0x65c4ee417d812a 0x5bc01181b110c6)) (q (w 0x5f408881c50392 0x16740eb86d90dee 0x25434b877f03ba 0xcd435889ac82fb) (w 0x1e242b9801f0362 0x29b43c584c9076a 0x6340be8783133a 0x6c20cbc17d0692)))))) (q (q (q (q (q (w 0x714011889d030a 0x73c37b81110392 0x25434b81970db2 0x298c4e8417d82fa) (w 0xfbc00f416f82de 0x5bc0d881978f16 0x76436c81d30dee 0x25434b817d0d72)) (q (w 0x20840c0863282df 0x5f60d8816f10f6 0xc4c54f80d50c65 0x1bdc0e786d9074e) (w 0xbf438c8ab702fa 0x5bc04a86970f06 0xd4411681970362 0x20409740d586a6))) (q (q (w 0x74c1d386f7038a 0xbe425e86b90db2 0x25434b835101aa 0x2060cb81b102de) (w 0x1ae443d886f1041 0x1b640e781d90dee 0x65c0d88081066a 0x2060b780950d2e)) (q (w 0x2a5204aca230c65 0xcd418c40af815e 0xcc4199871881ab 0x5f64a1835c82df) (w 0x14142b781271365 0xa0c0b783508303 0xcdc3c6416f86aa 0xc000810a832f)))) (q (q (q (w 0x205451282c88003 0xe3c1877f13aa 0x15bc085c19706a1 0x154447f8afa832f) (w 0x132423a81270cd6 0x9fc1e787868387 0x70c1e683e10d2e 0x42c0d881970e72)) (q (w 0xcdc02641978362 0x2a2436c41c38362 0x1e340b786971532 0x2040d881970386) (w 0x2a642568002832f 0x6ec4d681590db2 0xbcc14d87ff0096 0x6c437b80810ade))) (q (q (w 0x1ce40cb841f0d2e 0x6c40b781b10216 0x12e1eb823e8007 0x192a085c45d0415) (w 0xbe43f3816f8ce6 0x192c462806c832f 0x1b60d883370006 0x1b20e1cab706a5)) (q (w 0xcdc2a88003032e 0xbe454b406d8362 0xbec0e1864a832f 0x6c4001878305f2) (w 0xa8c50383848387 0x111c1a982fd04f2 0x1c5c16b8433116a 0x1ae400182e10ee6))))) (q (q (q (q (w 0x15bc1ae86450386 0x70e3c5806d0f1a 0x11d421984c71169 0x65c3c583c505ae) (w 0x6c40e1831d0666 0x1b43c6800305c2 0x1b617d834e8007 0x65e43e82b90741)) (q (w 0x1e220d8c2e905bd 0x13c418a40038006 0xffc26341c3862e 0x8fe2c484c68467) (w 0x9d413b836f0455 0x9de1cf83588457 0xb2621a84390bf1 0xd4c1a8822d156d))) (q (q (w 0x15c423f83bc862b 0xd160bf885c8633 0xf121a7c41d0695 0xe7e3af836f864e) (w 0x16021d0c5350785 0x14021d3c3290656 0xc741e2417d82fa 0xf964de82f28787)) (q (w 0x24321bec29106f9 0x20a1f7c26f10aa 0x107606080c300be 0xc5220fc7e706a1) (w 0x25ca159c3510566 0x111e0a681510722 0xa1225ec0890569 0x22bc3c944bf8c1a)))) (q (q (q (w 0xb4c47d828489a3 0x10c2269c2f50c1e 0xa041aa445b88b6 0x1f0c09f84bc89ab) (w 0x147a25ec1a90d32 0xdda26bc37b06fe 0xad437c4425884a 0x18b215ac7970f86)) (q (w 0x1c5409544d987ba 0x13641b28409080e 0x7f409588951076 0x122441f4407803e) (w 0x4ac244889489b3 0x256226ec12b107e 0x4ac2b984dd0a4e 0x4ac2938ab089bb))) (q (q (w 0x225409584dd09b2 0x194200fc407003e 0x1c7428c840783fe 0x92e208824a89b3) (w 0x1fda208c43b0451 0x131c316840900e6 0x138e21d87b889bb 0x18f2036c28300d9)) (q (w 0x13c6317891f0d1a 0xb2025c5770095 0x15b42f1402d876e 0x107e19a841e89f3) (w 0x7aa26cc4d909b5 0x15c420d41eb8ade 0x262b980088837 0x5ba1adc35b07f5))))))) (q (q (q (q (q (q (w 0xcc212416f8672 0xfee2b984188673 0x1ca1d0c56d0741 0x7fc0b740738986) (w 0xbec17c800a82df 0x109651183148833 0x1d8a261c1851029 0xc3435d44db872e)) (q (w 0x3ec16e430d95c2 0x1be435d879905d2 0xba41dd44fd8ea2 0x1c1435587030d12) (w 0xeee37c86ff0de2 0xa7a0f2c10f03c9 0xaac4cb450b9446 0x4961cd81248a4f))) (q (q (w 0x14741e5836b09c9 0x72c400820f010a 0x7c00144e5879a 0x14ae1f482848a3b) (w 0x72608880230391 0x6022a3c6fd04c5 0xadc0cf454d8a6a 0x42c04b454f8626)) (q (w 0x95c42d89788aaf 0x25ec24c4257893e 0x158224cc7271212 0x11c20e455f8a8a) (w 0xd0c17e40478506 0xf04370441d803e 0x13822b0c6e50dce 0xafc15d40ef81de)))) (q (q (q (w 0x14454d85948577 0x9d400b81bb0da6 0x163c00f80ad0156 0xbcc2cd87db0276) (w 0xe5c044829b0696 0x1b5c366827f07b6 0x1b9401886cb0dd2 0x22422d40178142)) (q (w 0x1c0c1eb831880a3 0x5e00b80510e0e 0x5c36d80510df1 0x5e44980a1053e) (w 0x1463b584cd0ed1 0x2002055c8450eb1 0x1fac1de40ad847a 0x5c4531857a8277))) (q (q (w 0x1a8c044870287b7 0x1386308828488b7 0xdce1b980430725 0x17ca085c10b047d) (w 0x146c1d0423f8bea 0x15a6093861504ba 0x161c14b83250da9 0xc428d85590556)) (q (w 0x89c17086cd0dba 0x148c15584968063 0xa942f942978ab2 0xa5c282850f0e6a) (w 0x13cc53e8a770062 0x1b741e08549044e 0x11dc29a86d70d9a 0x49c335865b0c7e))))) (q (q (q (q (w 0xc62b982f51192 0xa9600f8a810da5 0x29f449582970a1e 0x19ac01884490962) (w 0x1b74093863f0cb6 0x14d42b986d70d9a 0x1b5419282a48063 0x1b9a14bc6cd0dba)) (q (w 0x7a416642a585ae 0x7c15386d31202 0x6041e782550b0e 0x176c46489f1040a) (w 0x273c27a82f305ea 0x181c093865b0a96 0x29f453b88730c46 0xa9421d84490962))) (q (q (w 0x1b7423b847b0062 0x14d42b986d70d9a 0x17ca018c6db0dce 0x273c27a8735054e) (w 0x143c29a85730a96 0xa5c17f832c8303 0x17d42f581810556 0x2324287850d0bf2)) (q (w 0x1b7417a83c50742 0x7ac2b986d70d9a 0x49c32d81818a6a 0x1b9c2b984430892) (w 0x1b3a0f4c0310db6 0xc40f481270ad2 0x1b9c29a85730db6 0x1b9c29a85608063)))) (q (q (q (w 0x1494170868e83d3 0x13cc1c0854b052f 0x273a152c31d0ae6 0x173c10284eb052e) (w 0x132c1e6892b0b02 0xa9c2b986cd0dba 0x6041fc84bb0766 0x196c18e850f054a)) (q (w 0x49c1e283a10c7e 0x15cc0f581e90866 0x60601886e70a6a 0x1a3a0f4c5050dc5) (w 0x7a42ac8523063a 0x10cc1e682d705c2 0x18fc23a84c70992 0x14d42b981270cd6))) (q (q (w 0x60637381810062 0x7a62648a9d098d 0xc4a0f5c4af0709 0x273214bc335084a) (w 0x12244f742a582f6 0xb3617482ce854f 0x232a17fc4330361 0x11bc2bc8475074e)) (q (w 0x5740ad801d07d2 0x6e40de84b902b2 0x19ac3ff861105da 0xd2c1a782d7039a) (w 0x1d4c369812705e6 0x10cc17f870d0e9a 0x140c4a4415b803e 0x3bc4e2849b09ae)))))) (q (q (q (q (q (w 0x14dc31f87ef0d92 0xf04093835d0a6a 0x104c35e857309d6 0x25ec1ce84550866) (w 0x1b1436384510d7e 0x3be36186c1099a 0x132c0778a3d098d 0x1f2c35740ef81de)) (q (w 0x204a0aeca8700a6 0x8f420141b9892a 0x2b7217fc29105db 0xd4c2b182bf0506) (w 0xc4e24a8343134a 0x12cc22187350749 0x14d416b854b096e 0x49c335865b0c2a))) (q (q (w 0x1adc35689630ae2 0x1aec18986c50d92 0xa8c0ae86ab0d8e 0x23ea196c01f05fa) (w 0x105c1e2852f02b2 0xbd446485350522 0xc7419a86b50d8e 0x15c400f86b3065a)) (q (w 0x57435583130d92 0x2404363415d8d76 0xa44464847307d2 0x1cbc2b886b505ea) (w 0x17c03381b90d92 0x15ec0b886af00ca 0x57409f83db111a 0x57600f86b30d76)))) (q (q (q (w 0x1a34029888d0d5d 0x1aec0ae8ae114a2 0x7fc43b831482bb 0xc4e19b801f080e) (w 0x1c1435281d70f31 0xd4c56782fc865b 0xb4c27e4381803e 0x65e0cb81c2870b)) (q (w 0x1a6408480890569 0x65a15ac7510b4a 0x2baa0cbc3370626 0x21641c3829b02be) (w 0x3ec07743138536 0xe9619b81c28743 0xe9e3db84850d41 0x22521fcc1cd0d69))) (q (q (w 0x131c264864d07b2 0x4ac42b885b107e 0x4ac44a8489112a 0xc7c14683088257) (w 0x6760ce815087b3 0xb1a1d0c3a11491 0x4ac1a542c78a86 0x1db44e287688697)) (q (w 0xa4413683e4880f 0xb4a1f2c12b06fa 0x4ac22681b11276 0x125e46d870488df) (w 0x8a2112c12b0449 0x4ac2a442298256 0x12c6095854a895f 0x147a25bc12b0a45))))) (q (q (q (q (w 0x4ac2ae44b98256 0x1436095852089af 0x97228fc12b0ab1 0x4ac2ad425d8256) (w 0xa6e095829a8a43 0xb72169c12b05a5 0x4ac09342dd8256 0xb7e09582de824f)) (q (w 0xbd2179c12b05e5 0x4ac17b42f58256 0xd76095835c85ef 0xe5a1c3c12b070d) (w 0x4ac1d743978256 0xece09583b2875f 0x6d21dec12b0779 0x4ac20141b58256))) (q (q (w 0x105609584148807 0x93a14ac12b0529 0x4ac20b424f8256 0xf5609583d4882f) (w 0x12aa0e5c12b0395 0x4ac1be44ab8256 0x5f6095817c86fb 0x134a208c12b0821)) (q (w 0x4ac0df44d38256 0xd3e095834e837f 0x12ea26dc12b09b5 0x4ac27244bb8256) (w 0x120e095848289cb 0x13f20d8c12b0361 0x4ac09d44fd8256 0x148e09585688277)))) (q (q (q (w 0x56a0f5c12b03d5 0x4ac176415b8256 0xbfe09582fe85db 0xc4a1c2c12b0709) (w 0x20a417a412b8256 0x14961de879a8627 0x105a189c31305a1 0xa4416e452f864e)) (q (w 0xd7426688788a6f 0x3a627580e88a87 0x1dac3b48abd0e95 0x152e23a82d28a93) (w 0x272c36985150acd 0x1b8c0e887008ab3 0x157614884828ab7 0x15861a186831235))) (q (q (w 0x18b43a881d105a5 0x1d422b3c6d30de2 0xce408c45698912 0xe2443241c18382) (w 0x2741a243398eaa 0x1f140e085930232 0x10cc2b383390eaa 0xdbc3af87550f8a)) (q (w 0x11d43ae86d30e96 0x1bc440f86b28383 0x1d4416981d103b6 0x7041b7875f0422) (w 0x10cc23a87550eba 0x7063a586d30826 0x8443a884330a95 0x288434843398eaa))))))))) (q (q (q (q (q (q (q (q (w 0xce40ed81dd0d66 0x1d542a882110ea2 0xce60ed841a8423 0x1d7c16b89eb0789) (w 0x10cc23a875d0422 0xf043ad42118da6 0xd163ae8433102e 0x145c15c81ff0385)) (q (w 0xd143af833712a2 0x7040e1c2110eae 0x120417587348383 0xdbc16b851f095e) (w 0x1d343868327102e 0x196c3ae86d30866 0x8463a581270cd6 0x1d6c10880730ebd))) (q (q (w 0x70c22b80ef0992 0x1182039c7550382 0x90413b421186c2 0x1d5c055854309f6) (w 0x21cc2ff835d1286 0xe5c120c74d0ea6 0x9de3ac83790866 0x9dc1b484090e29)) (q (w 0x11e44c285030422 0xb4c3af847508fa 0x1d2c21987550672 0x1d440ed81350386) (w 0xdba108c6d300e6 0x28bc3ad427788fe 0x9740e886f1103a 0x211c25b42eb8452)))) (q (q (q (w 0xf4c1204339896a 0x1d6448d8339072e 0x1d6c4c285030a2a 0x1d7c0e082eb08f2) (w 0x49c30a863f04ee 0x1acc229839d0eba 0x1d2c03987510422 0x1b4c21987550386)) (q (w 0x102428c82c280e7 0x1a4450c8ae90e2a 0x1cc219847505aa 0x49c30a41c18eb6) (w 0x1a3442e41c18382 0x1a440e1c91f0c5e 0x76c0ee86f10d66 0x1b4c0e0821183a2))) (q (q (w 0x10cc10882d28383 0x1c520e0c1c10da6 0x1d544c2802d09ba 0x1cc0e087510912) (w 0x56403580ce805b 0x11d43aa81c50986 0x19ac1a8831d1196 0x49c17082f30b22)) (q (w 0xb43af875d05ae 0x1d6a0e0c0f30866 0xb0e3ac82418a9a 0xb0c194832b05dd) (w 0x1d4c0e086f101fa 0x12bc11386d30e1a 0xc40b81270cb6 0x1d7c3ae82d700e6))))) (q (q (q (q (w 0x13207ec433005a 0xf143a586f1063a 0x106c23f827703a2 0xb43af86d30866) (w 0x1343a541c18eba 0xb0c026c31d064e 0xb43af875d0da6 0x205c0ad86b285d7)) (q (w 0x7043a880fd0eba 0x1cc001802d0ebe 0xb0a0adc2eb0de2 0x26741ce85f50a4e) (w 0xa141bf83eb02b6 0x7043a880fd069e 0x205c16b84af044e 0xd2c32d86110eba))) (q (q (w 0xc016875f024e 0x1c343a986d300e6 0x1ce21987550e9a 0x1cc22e895d03d1) (w 0x13bc0de40fd8eaa 0x1a444c6851b03a6 0x147c1aa89030eb6 0x1acc1a8831d0676)) (q (w 0x19ac2c784af01fa 0xd2c17085990cb6 0x10cc29a82d7024e 0x56e3ae86f100e6) (w 0x1d5426e83431099 0x1cc0ad875f093e 0xda41da80d082b7 0x162c057826481a3)))) (q (q (q (w 0x3441b284510816 0x216c26481c7038a 0x3f4057c1710916 0x3460ad80730eaa) (w 0x198207ec60f05e9 0x12bc1f4852308ea 0xa1c40b89010eb6 0x1d740cb82a50ebe)) (q (w 0x3443a880730866 0xbd446481270cb6 0xd0c465875e82b7 0xc8417741c1863a) (w 0xf142578227064a 0x1c343a9881705ae 0x1d7a161c75d0866 0x196c0ea82c3092a))) (q (q (w 0x10cc23a812705a6 0x1bc4068875100e6 0x1582175c15b0e96 0x1a443af83510292) (w 0x7540eb86b30586 0x1cc21982d30382 0x196c3ae80d10ea2 0xb7a0e0c1270cd6)) (q (w 0xd0c1a882e11272 0xa3411f42c38866 0xf042a684f30a1e 0xc7428f875b0e6a) (w 0x1d34386875306a2 0x11dc25782e1044e 0x1d7c40b82d708f6 0x1cc21981c10586)))))) (q (q (q (q (q (w 0x196c3ae80d10ea2 0xbd446481270cd6 0xbac0ad874b0de2 0x706391891a82b7) (w 0x1d42113c34306a2 0x278c24d86d303b6 0x2a1c42e423f8eaa 0x1d5a161c0530f96)) (q (w 0x1d6c3ae844d07f6 0x76c36989a505c2 0x1a44016820a85df 0x1d4424f86d303b2) (w 0x8fe359823f05de 0xd541a8833d1205 0x15a2177cae91236 0x8fc177869103ba))) (q (q (w 0xf5c00487568657 0xd4c3ae82790eb6 0x1b4c24f87510686 0x89c34840098656) (w 0x8fc19586d30012 0x1d4401683e28013 0x1acc3aa86d303b6 0x2acc481422785de)) (q (w 0x241a189a506a6 0x95c2b14227844e 0x52420e423f8686 0x131c2b187df057e) (w 0x15142ac41498686 0x8b40c686b31446 0x1d4212bc36506c2 0x2412b81df0292)))) (q (q (q (w 0xd4c4d282270d22 0x20fc48d41498686 0x8fc3a881df0d66 0x243aa89a50292) (w 0x131a0a4c2270d22 0x1b4c0ee8751005a 0x2411386910292 0xb606883668013)) (q (w 0xb40a4c2110ea1 0x244408f402d8da6 0x131c12983ff0012 0x1acc0ed87510eaa) (w 0x7aa08fc6d30386 0x47c13c89030546 0xfdc3ad83cd0eba 0x76c3a882530992))) (q (q (w 0x1d3438681c30d66 0x1b4c004875f0eaa 0x1acc4f98750823f 0x47c34881d903ba) (w 0xb601686d30eaa 0x1acc3a88aab0d21 0x1bc40e681d1039e 0xb63698755005a)) (q (w 0xf1208fc1490da5 0x243af875d009a 0x136369802d08ea 0x1a443aa87c50215) (w 0x155c0e686b3039e 0x73c3488755005a 0x1b4c08f81cd0d66 0x240a016c04d0de2))))) (q (q (q (q (w 0x240a026c02d1446 0x134060410b81d6 0xb40cd834c809b 0x2de05b8354823f) (w 0x1f14222833b1205 0x42c016875502ae 0xb402680b70172 0x1340598354809b)) (q (w 0x55c110815a8167 0xbac0d040b7829a 0x2dc048807700c6 0x136026802d02ae) (w 0x134059811f0185 0x244085802c8123 0x13601681c1009a 0x1340228a290059))) (q (q (w 0x1140a18350808b 0x7040a84091809a 0xb404881c305d6 0x51c481834c8123) (w 0xd32059c02d01d6 0x69c03e80b51236 0x13402280b30122 0x8840a64045805a)) (q (w 0x136506871f045e 0x1d44048c0d1098d 0x28a402686f103ae 0x114348802d06a2) (w 0x69c1308352809b 0xb4026891b067e 0x15ec04d8220809b 0x75c1c786f1029e)))) (q (q (q (w 0xec4016875107ce 0x170c34887550f8a 0x134022802d0eaa 0x2de24e825e8167) (w 0x2014384886d10b9 0x75c378816b0173 0x13405980b70ea2 0xb402286910eaa)) (q (w 0x3b43aa8986809b 0xf7405b802d009a 0xb402680ed0eaa 0x75c05c86f08167) (w 0x13407380b30ea2 0x11601680450d22 0x1d7423a83c305f9 0x114004875f098e))) (q (q (w 0xb5c3af404d81a2 0xb843ae82c311ce 0x77c348890306aa 0x1343a881d50de2) (w 0x2401680450d66 0x3441a4802c809b 0x1d4422682d68167 0xd44170875d0166)) (q (w 0xb4004875f0676 0xb602680450d66 0x242026c159070d 0x241c26340918916) (w 0xf3421b40b38916 0x2e60af8416816f 0x135a061c0890829 0xf40ab40d18a22))))))) (q (q (q (q (q (q (w 0xbec007410b8832 0x74430e411f85f2 0x75c0094143905e 0xaf40074147905e) (w 0x5261a98351045a 0xc320adc3e5037d 0x66e24a81a90912 0x1be201fc11d007d)) (q (w 0xb8416e41a195c2 0x70e19e83510383 0x11a0f5c01f0012 0xa440f58ae70ffa) (w 0x2040cb81010daa 0x76c36f801f0012 0x18720f5c36306c2 0x1a340f58053111a))) (q (q (w 0x125424481a115d2 0x1b7c43281db0336 0xd520f5c49503b6 0x1e420e0c2830382) (w 0x1d8c14881c10386 0x2404081970202 0x12240f58ae9003e 0x1a34446882e8383)) (q (w 0x7ac0e081c380a6 0x66c24a84890342 0xb7407986d08383 0x1b1a0f5c35105c2) (w 0xcf45738047016e 0xa44246849103d6 0x57404081970d6a 0x11d457481c10d76)))) (q (q (q (w 0x12240d0801f0012 0x1b6a023c19b092a 0x294434c86bb03b2 0x11e24a8489008e) (w 0x7140e380670b69 0x2de0ac862f0a26 0x66e39d855d0f29 0x11c05b81970ec6)) (q (w 0x1f9a05bc01f0012 0x1d8c19b835102de 0x5640cd801f0aa2 0x11c05b8115038a) (w 0x1c205bc01f0012 0x293a0cdcae503ba 0x6640a6810d0306 0x43404d8a4e8333))) (q (q (w 0x8bc0cc81c5038e 0xd0419e819b02aa 0x2dc023835106aa 0x83411c410d853e) (w 0xa4c3b2876b0412 0xb3c05482730516 0x45404282dd121a 0x172c0e281c701e6)) (q (w 0xd2c30882f30bb6 0x1b540ee86928153 0x1b8c0ee86a082ab 0x5640aa82910906) (w 0xd4c06782790152 0xbe40cd834102de 0x2dc08682e105f6 0x11c14f801f0012))))) (q (q (q (q (w 0x154451040a98912 0x82413e8274816f 0x4360d78a9b0b02 0xc8c18f823b02b6) (w 0xbcc20b837d0b96 0x1e5c3b1815f0e76 0x74438d878f0eea 0x55605b801f0012)) (q (w 0xaac197825504e5 0x3c4296416f8606 0x6d411b80f1840a 0x188c2f4816f060e) (w 0x594107820d0b06 0xb741688167035a 0x176c2e5829102b6 0xbd446482f30b22))) (q (q (w 0xea4253852c82df 0x43431182ab055e 0xdf411b823b0b06 0x40c0d58483082e) (w 0x176c464816f020e 0xa4417982f50b96 0x1b5437280cf02df 0x55436686dd0dae)) (q (w 0x2dc00f80090aa2 0x68c15b88908013 0x1040a64155862e 0x66600f872e8083) (w 0xbda0cdc17f0e41 0x7ae48981c190d2 0x30a102c5050a85 0x3a43d540c384fe)))) (q (q (q (w 0x2934315820f0f46 0x8040fe820305ea 0x33c3d3801f0eaa 0x80619a835283fb) (w 0x214079844f0179 0x7f412f803a817b 0x72c00f885c8407 0x13dc04d802b010a)) (q (w 0x18a431e823d149a 0x7d40fb81f30636 0x26c27b807b03da 0xa120f9c0db0056) (w 0x1c1421d80fd81fa 0x1ff41e541f58dee 0x22414d42118126 0x9e01384c48443))) (q (q (w 0xe1a108c1fd0421 0xe6430c422793b2 0x8b60fe83cb08c6 0x4b4116883903d1) (w 0x36c099802b0066 0x96a116c1fd003e 0x992117c72f0496 0x8e61fa83650802)) (q (w 0xfd211fc0db14fd 0x8e423483cb1176 0x1c096829f047e 0x4cc0158033045a) (w 0x169211cc01f01b6 0xa141678a5f0876 0xd2c17986110bb6 0xffc202815705c2)))))) (q (q (q (q (q (w 0x55e0fe83e90ffa 0x7f41ff84050215 0x42e0fe810a847f 0x42c07ec43301f9) (w 0x4b400183e901e6 0xdca125c0db0266 0x504118c00b0462 0x8fc1b4824b01d6)) (q (w 0x3041cc80e104c2 0x8e40ab83cb0176 0x4b400180f3008a 0xac0198025000e) (w 0x33c11680db0266 0x8c2022c1fd003e 0x384130836901d6 0xf2c05d80c10732))) (q (q (w 0x1c20281410ffa 0x7f401580250066 0x304130810a81c3 0x13437840bb8176) (w 0xefc1ef815701ca 0x2ea026c1fd019e 0x3cc070804d01fa 0x94096800307d2)) (q (w 0x8b406d81330056 0xa12026c045003e 0xa6c30880891112 0xc1f482b50696) (w 0x7d437c40bb819e 0x8b4022804d0176 0x11600f83e901e6 0x1363cb85a50979)))) (q (q (q (w 0x137a05dc1470c01 0x182426685310e5e 0x2f431e81ed10ba 0x2f606d83e90056) (w 0x184c30480c30025 0xef2009c60110ba 0x33c026822708ea 0x4c08b813f0776)) (q (w 0xf2c1e687fd019e 0xbd42c788c9017a 0x7c06d80f30696 0x7f4022842707e2) (w 0x1bfc1808704809b 0x1a2437c8703017b 0x1a8407486a48183 0x83c17a862b0186))) (q (q (w 0x116c0eb81bc81c3 0x88207ec6a30f2e 0x4b634f879303ae 0xb40a0c98d0535) (w 0x30407e812d01c2 0x49c1a5863f0b1e 0x3cc0268211019e 0x1141f88427003e)) (q (w 0x38409f8140809b 0x4c09680fd022e 0x163c06d80f3019e 0x32c00240138696) (w 0x14c418280550552 0x5414d83870766 0x217401687590156 0xbd4464870d0e9a))))) (q (q (q (q (w 0x4a002c2f7129a 0x11400f804d0736 0x1334182855c8027 0x5631e86091062) (w 0x83c36082e914bd 0x1524148890d05a2 0x9408b839309d2 0x253411780cf002a)) (q (w 0x142ed862b1192 0x1ff417982f505ee 0x36c1f480f30026 0x11a41ca84270846) (w 0xe6c1f8839906d2 0x7f4022801f009a 0x8d439786f2800b 0x253429885010522))) (q (q (w 0xbd417b88ad1192 0x1437887010dfe 0xfa4026839508d2 0x1a9a002c01f01b6) (w 0x1a6c34586a105fe 0x9a009c6930d2a 0x560fe83f107ba 0x540158a91013d)) (q (w 0x1402284270846 0x132c20083dc809b 0x1c09481fd03d2 0x1406d801f009a) (w 0x35a002c0450846 0x1004119404583fa 0x25a026c1fd07ba 0x7f406d812f1032)))) (q (q (q (w 0x13421184ca812f 0xcc4c58026813f 0x36c04f8097013a 0x9e00f804d000a) (w 0x1d8c3cb827f0159 0x1d443ca86990f26 0x13617983bd0b96 0x140f981c70009)) (q (w 0x27e2ae863c812f 0x36c42e80ad8336 0x6140c180cf02b2 0x25e00f8005012e) (w 0xd2c30888e70509 0x25c09181110006 0x7c01383e901e6 0x83c1d74005800a))) (q (q (w 0x2174304863d004f 0xcd42128094812f 0x5e4239409583fa 0x1262060c0050736) (w 0x7f41b440cb83fa 0x36e0fe845281af 0x25ea070c1fd10c9 0x7f400840fd83fa)) (q (w 0x3e0fe800e8023 0x1f12005c1fd0015 0x7f4247412983fa 0x4be0fe89e2825b) (w 0x1962072c1fd01c9 0x7f441c414183fa 0x55e0fe81a4828f 0xc520d2c1fd0b11)))))))) (q (q (q (q (q (q (w 0x7f422341bd83fa 0x7d60fe87fc83e7 0x1062110c1fd0849 0x7f4092422783fa) (w 0x8b60fe8296824b 0xaca0f4c1fd03d1 0x7f4131422f83fa 0x2be0fe80ae8463)) (q (w 0x47a059c1fd0165 0x7f40a4411f83fa 0x15e418f8aae8293 0xa440b18161036a) (w 0x586104820d0aba 0x1b6a0fec1010599 0xdda05cc7630172 0x9c3bc42338842))) (q (q (w 0x9e39b83570eee 0x9e013801f0e99 0x62e23880df0315 0x84a11cc3910225) (w 0xb4a109c7cb00a6 0x264407e423f889a 0x1e6c06586a681fb 0x1c1c1f681d503a6)) (q (w 0x94e2c7834a8497 0x1a8a12bc43d0449 0x7440e787970462 0x97e37287030622) (w 0x7a2130c3c50f79 0x83c0fe42638916 0x9f6013857e83fb 0x161213fc0270b05)))) (q (q (q (w 0x9c1af4285804e 0xaa601385f4852f 0x15f2157c0270af1 0x9c39a42b3804e) (w 0xade01386ec856b 0x10fa15ec0271171 0x9c0ca42bf804e 0xb0e0138a7c832b)) (q (w 0x2a6a166c0270805 0x9c54542eb804e 0xbf6013895685df 0xb2214ac0270529) (w 0x9c17f42c9804e 0xbb601382ec85ff 0x5ba086c0270219 0x9c0b0416f804e))) (q (q (w 0x6840d4830c804f 0x686181827282c3 0xc061cd800d0a25 0x8ae04280930455) (w 0x10a2181c96b0349 0x3841b88119071a 0x12c348411988ca 0x1a22025c75b0ea2)) (q (w 0x14420340138026 0x4945638013002e 0xf2c1b5837102ae 0x1004067804d079a) (w 0x3428980050b26 0xbd431582f30b22 0x11cc1a588270096 0x7c1cd847108ea))))) (q (q (q (q (w 0x23b424289c6802f 0x13341d388ac809b 0x14606784d10276 0x23b402684850f79) (w 0x13440886a4809b 0x172c0028593019e 0x21fc1cd847305e6 0x1441d98531050e)) (q (w 0x232400b872f046a 0x3417982f50b96 0x7c238847507d2 0xe6c23980050b26) (w 0xddc09483ca802f 0x1c0c05e8688809b 0x28cc3f68ad080a3 0x2f60eb87030e02))) (q (q (w 0x1e5c37c80c30f25 0x49c009863f017a 0x4fc14f8495012a 0x33c0068017005a) (w 0x142c9801f08e2 0x144a00bc39b08e6 0x11c400280170606 0x5e1cd800d08e6)) (q (w 0x1bc1248259017d 0x38407282070772 0x5c1cd8875025a 0xe6c0d2847080df) (w 0x47c0ce8350812b 0x1394292413b801a 0x1ee20abc75f0f6a 0x172c0ab81eb078a)))) (q (q (q (w 0x55e17a862b05e6 0x55e0ab82610f7d 0x2ac1de84e50f9d 0x14c427e844b070a) (w 0x55c18e8317050e 0x1cbc12382350276 0xbcc2e58475001a 0x55e17a88c90c56)) (q (w 0x8cc0ab813b02c1 0x39412380e10796 0x1bc3978471024a 0x24fc1f48005012a) (w 0xe6c006800710da 0x144a003c0cf003e 0x1c1b1821106e2 0x1e00b839b001a))) (q (q (w 0x4c11580bd0b49 0xbcc09385cb0c7e 0x3414f81b90332 0x17c0328093019e) (w 0x7c01680070136 0x51c2438202802f 0x114264406f8916 0xc0400b806f08da)) (q (w 0x1c04d80930736 0x3402e8874802f 0xc0a022c39b08e6 0x21d40228473000a) (w 0xb4c2d240458736 0x10bc39784330456 0x172c032800d0792 0x7c238847505e6)))))) (q (q (q (q (q (w 0x11400b8007019e 0xe6c23980050736 0x161cd800d0a26 0x5f4302850706b1) (w 0x292c3a582851152 0x1c3405587590eb6 0xbdc4a68109020a 0xc7408c8564800f)) (q (w 0x22a4185875f0a06 0x1d64525806b0e96 0x18c0bc81590156 0xbdc4a682f30b22) (w 0x33c00f80050312 0x13b410a83ae802f 0x1c442a4820f050a 0x1162ae876d0ed2))) (q (q (w 0x9ac0ca88e10f71 0xdf4148841707b2 0x1ebc3b586e3041e 0x40c02287250f42) (w 0x640038003002e 0x176c2c8862b0376 0xbd41c3858f0b96 0x564027834b05e6)) (q (w 0x140c480cf02f2 0x15743794007803e 0x1763788701002f 0x1a4c35a82310ec5) (w 0x1b5404481cd03a2 0xc084815b037e 0x56402e8007005a 0x5e40c1801f019e)))) (q (q (q (w 0xb42035c0050312 0x23410780450526 0x56c0df87690ed6 0xbd431582f30bb6) (w 0x9ec1ec810c811b 0x1c943d0876b0dc6 0x41c0d780450956 0x1ac209808d0206)) (q (w 0xbd42e585910c56 0x1c016825f05e6 0x33c00f804f00ba 0x60c0c4817902b2) (w 0x93a002c005000f 0x1b4c3a5875f064e 0x2282022c0cf1496 0x132a027c3fb0a12))) (q (q (w 0x138202ec4c7028e 0x6c416e834b0a52 0x105a035c2e90202 0x164184408d863a) (w 0x1d426b4059860e 0xabc2c04075864a 0x1a8c0eb87028127 0x26e0de8a02812b)) (q (w 0x1c12072cabb0de5 0x6c2080c6c703aa 0x92c41280471272 0xba457081d505ae) (w 0x40424b801f005a 0xaec20e410183aa 0x6c2082c047134a 0x4663528811089a))))) (q (q (q (w 0x20b422685350361 0x4640298a870426 0x7c01687cb020a 0x24a082c10103be) (w 0x105c1be82510476 0x88c0e28159019e 0xea407980ff01ee 0x11c4a886d5121a)) (q (w 0x1ba42ed85330a72 0xb5c17982df07aa 0x1b3436e86e705d2 0x76c08081050e56) (w 0x14da023c01f005a 0x4dc168409385d2 0x4062ed82910752 0x172c190823b0219))) (q (q (w 0x56c179841706fa 0x41600f802d02de 0x5bc0828325082d 0x572082c01f005a) (w 0x1aea023c4ad008e 0xba43cc40ef81de 0x7c01687630a6e 0x5c40e280f301de)) (w 0x153c319410d808e 0x19402f810d066a 0x5c40e281c7007e 0xfe023801f0f96)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,10256777031044749778955),(1,14362787926),(2,139),(3,1269899),(4,76472822934615981419667487),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,76169189536164967612801040),(10,8302007728900471832718),(11,56220880265122948694917146),(15,183),(19,264949393729525269076153483293),(22,12214255649),(23,118761685377159),(24,1008892086827491356),(26,1139511871398879262),(27,37783101318056363772248104),(28,1008923974476578905),(29,711654513233231905),(31,8265109706363475525665),(32,6789163011584847675527),(34,9297996782746332479514),(35,118207701327905),(36,7379494858986439647366),(37,106393737087166692446355488),(38,8154438279360062537862),(39,886430053425704782943010357286),(40,13577515286162701672478),(41,118208171483271),(44,1414163272303001611),(46,1843416),(48,134700644655253),(53,544983939262373913),(54,103365435662481),(55,1013431422797611041),(56,810742502202245148),(57,119309226704950),(58,114859537981668596111482906),(60,7896044216647773003834),(61,98416425255046),(64,14362001441),(70,103907808698394),(72,123707273224246),(73,544967994196041750),(74,711647913478725665),(75,6715272444251168358447),(77,103366643859636),(79,44130884320813098065059866),(84,1139532212229767201),(85,12214624310),(86,3772921898062966030688429917200410),(87,8302012214354667348120),(89,15101255837),(91,139100771524753),(92,67706708789828976191660063),(93,67705675727151245697269793),(94,911200037070495302931789914129),(96,10537328779),(97,4169428061659701960721),(101,123709487816849),(103,46),(104,14020088496555383291949),(106,102815746990234),(107,14228750536),(108,103366643605651),(109,119311441690777),(111,14765605011),(112,16980353224),(114,6862900449929494741025),(116,13208413754460539248678),(119,118207701319704),(120,8195009662498192237714924686901287),(122,1396217599444344887),(124,111060204527687),(126,1013430877001801873),(128,15975146110449606729753),(130,2292159891053885820360259597991962),(133,7969768143101006848135),(137,62871669594184056575180936),(141,123709823836313),(143,101716369547403),(144,118208171556999),(147,413),(148,14832836817),(149,56220806644775441016283158),(150,14832697501),(151,139103053611165),(152,684613670927802423),(156,100063074705447),(159,1008893188151312417),(160,98968060395688),(161,67705601940171652054917151),(162,65591900248762061748813964),(164,103365636956299),(165,12349415561),(170,8117414171978700660890),(173,2176963524517836308502),(176,1008893188419813409),(181,87421711753363),(182,554651545608169671683456901151),(183,20605326094557250211035822218342031388),(190,58830449360938),(192,85770296500252),(197,8117477221822117413002),(203,2072763),(204,102815746965650),(205,837756952268292154),(208,91276150149420264703877134),(210,15101305032),(216,544999332492271641),(217,11585037196439035723823),(218,481918149437308975),(219,968372336846889098),(221,1288047087694594062),(223,17044175241230),(224,381),(225,1008924524702474336),(228,87421443186823),(229,463901001343385614),(240,80273610948643),(242,7932928700348475007112),(243,55616786497414924738887814),(244,15101296793),(246,94018043199622),(247,5866722220709424185450),(248,14905419600110310195234),(249,8154379716068944035988),(250,14228791441),(251,99515601338502),(254,93696215596118192817561625),(256,12550799517),(258,563012083009773610),(261,123709555286161),(267,102816686669981),(268,12215189671),(269,98967925956720),(270,37783396389387154447810586),(272,103365569912985),(274,1585320401054597152),(275,101716369547399),(276,1585320401323098144),(278,842270997390508185),(279,12617932971),(280,15100747921),(284,537328848719651891393542078602),(287,544988887400054809),(288,6715177859311332720694),(289,26296202859679909463449614),(290,10994736874783114616842),(297,287),(299,12986944724889504055321),(301,102816283836554),(302,1585320401323098192),(303,86871888494625),(305,15100780697),(306,66498447057536491931697290),(307,9298167906338033598497),(311,1540279456911376406),(315,563016480384835613),(318,1787947744971800582),(319,1823976541990764550),(322,1841990940500246534),(327,262474119626695491017844785186),(330,63140865388219903370051416335550390344),(331,1805998431794724936),(333,17594266599438),(334,100067639189650),(335,1008893188419747873),(336,102266796662930),(338,12550815901),(339,16980385937),(340,1824012830304206920),(344,127243722429311588778786836),(345,1769933346462318598),(346,309521583996843522005055995938),(347,309521584144435491191459741730),(350,15089702383366206349318),(351,511805451490984386646572047264783700131874),(353,15053106169082507141192),(354,10551974491763392094230),(355,76170333369427525115461780),(356,15052993577442018517068),(357,13577366650333038387277),(358,2535548806298001085418097323819039),(361,53332488683552),(362,12987016787981636993041),(363,68727597629496),(364,130304007536784),(365,14020088509751603503133),(366,30790016974870),(373,14351814606019314769930),(374,2535566149850188328264132368547871),(375,14351832620417824284678),(377,432),(378,420),(379,416),(382,15052993577442286829597),(383,309517352276634317414853787679),(393,30239925518358),(396,563003285104230429),(406,1008893187614244897),(419,9335043388333347782801),(420,15101264029),(421,428),(428,181424519471114),(429,2028471242300489109506482273075206),(430,424),(438,1468220762355195910),(439,563016480049291293),(446,32439284351002),(448,12617711760),(451,17594266632214),(463,76169041795550604689850397),(464,1013393482733314071),(466,139100771729580),(468,1396148323836420134),(469,123709421101208),(470,14094540954),(471,58830784872486),(478,53332488618016),(480,544999334170386520),(482,68727597662268),(487,563012083009585200),(488,544988887132012576),(490,66527433523256),(492,1414162722144362522),(493,10671595655),(503,26599578080275080573018134),(508,6862873374451365568541),(509,544997684231733304),(510,563012083009732650),(518,1139527816330961034),(519,101166680875153),(520,12987052816778924843040),(522,463901001410535438),(523,32989308706842),(525,563003285641101341),(527,842267698855616636),(536,10551803340134145040398),(539,544988887400505424),(549,203426563489842),(565,68010047157495888950247560),(567,76471494611385895008600089),(578,11142342353119804121105),(594,26296313544650700127199261),(596,10551749296938616569873),(599,1693419988130267224),(600,1693419988130267192),(603,1657386792527724592),(604,1657386792527921232),(605,7785300018),(607,4280040989702083723286),(608,119305401212984),(615,16443400371),(617,5682034072250747191318),(618,12349448337),(619,1711436585126035516),(620,130305819631798),(621,8264979062936450842656),(625,58280626561111),(632,87421443252330),(636,13872514559909296537625),(638,8264961087025680482354),(645,8264956583426120613921),(646,1657386792527921200),(652,15906472108),(654,1753174),(656,1711436585662906428),(657,37783396483987488184696920),(661,1540347076943732758),(663,562982392705556506),(667,32439351566358),(672,13872496542762679066649),(673,59380809392170),(674,16443408564),(675,1013396787845799966),(676,13208706526369267793967),(685,711654510145839137),(686,481917599413035034),(687,1139540462325432500),(701,10671595662),(704,14315123789751604543522),(707,15089887040847405711394),(711,3514655),(712,3547451),(719,3318039),(720,3514649),(721,3318043),(722,1008906378531954727),(723,3383583),(727,297135834677144667480610062360),(728,990907380299702411),(729,138546787524713),(734,12617969311018801094687),(735,16980386008),(741,3547439),(749,3547447),(763,80273610948709),(772,80273610948710),(775,3449175),(776,3514711),(777,80273610948720),(781,9335115471769600229556),(782,702641815480746012),(784,80273610948728),(788,837768498281513018),(789,3449191),(791,10671562899),(795,810742502202261534),(798,80273610948714),(803,10551929453568162258970),(820,14161502355),(838,10671497355),(872,10671538321),(903,7969898747490334834823),(905,139104596877450),(919,842273197286178962),(920,1135006073687965820),(968,1008905284121591904),(993,1008885488952279089),(1015,3481959),(1018,118210050646163),(1020,972895731307823254),(1023,3547423),(1026,10671562887),(1027,134702389682322),(1029,91280762281327490861613070),(1037,118208171557017),(1038,118208171548814),(1043,3514721),(1044,3449143),(1045,3416379),(1046,1134987379708313724),(1047,1008886590141939808),(1048,837749804301860922),(1050,1135009373028253852),(1054,26296202859679909463449626),(1055,16980345005),(1056,16980222106),(1057,12550865077),(1064,102815948423322),(1069,15101296841),(1070,819735405792378934),(1075,1396148323769171990),(1076,3416445),(1087,139100771729562),(1088,139100771664026),(1089,6789199049178161004692),(1093,1414163272303042586),(1094,14429708435),(1124,3449203),(1125,1711436585998450748),(1126,7932847631706153353351),(1127,102816283967647),(1135,102816753819802),(1136,11437526291494759424041),(1140,837748149664858128),(1142,138549069258782),(1143,3416435),(1145,851272699154243614),(1147,11142315338119445266446),(1152,1666400589724663858),(1158,1396148323836420118),(1163,10671538311),(1169,1414234190802993194),(1171,10551929453568162258958),(1182,120960373448851),(1187,499761),(1190,3416427),(1192,139104597278907),(1193,139104597409979),(1196,98967590600824),(1211,1482928),(1228,13356005721448725102666),(1233,12349415569),(1234,16980050077),(1238,12550865053),(1240,6789090952341408063623),(1244,118761685926023),(1245,1441849),(1252,11437373169657520209951),(1257,9335043392731394293913),(1271,15101296785),(1274,842274295992426526),(1277,10671595670),(1280,139104060407965),(1281,846779546498138282),(1286,11812544665),(1289,10671571089),(1290,11342651537),(1291,12617949337),(1292,14765703373),(1294,139100771729578),(1297,12147990681),(1301,990895282651816076),(1308,1008910232930467870),(1313,98967590600810),(1317,837769589873303595),(1326,1630433370859986986),(1330,968367938397724810),(1331,58277807644711),(1335,12617883793),(1352,15101264017),(1359,797232252337733780),(1370,5866771765803084726378),(1372,6288294709540321106910483858055195),(1374,13208350699117684908079),(1378,16980541621),(1382,16980025497),(1388,12550774929),(1396,16979959953)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521676 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1b6c0ec81c30d31 0xfe02380ef007e 0x564016888d0159 0x188202fc053003e) (w 0x20c414882dd05d2 0x17c0e280f3023a 0x11c077801f005a 0x6dc0e2405f80a6)) (q (w 0x2b60f68185119e 0x1a3402f80530fea 0x1a4c0ec86d480bf 0xa440da86e2821b) (w 0x7c0168381063a 0x11c077805f021a 0xa440da86a08233 0x4640ec8381063a))) (q (q (w 0x17c086801f005a 0x2ba02fc04701de 0xfc02f8349003e 0x61409080ac807f) (w 0x17c032819880bf 0xfc3fa8185038e 0xa4427e403f819e 0xb4023803f003e)) (q (w 0x11c10b8763003e 0x176c2d282ce80bf 0x3ec02f82e105e6 0x3bc00f802d0df2) (w 0x32c067803f008e 0x1dc0a4819e80bf 0xa1c27e40658676 0x2b6065801f054a)))) (q (q (q (w 0xb3417782370b01 0xb40b78291020a 0x83408040af803e 0xb417280af05e6) (w 0x1e3c38d80ef003e 0x33c3cb803f0df2 0x14dc02387630546 0x1e4407d80ad0ec6)) (q (w 0xa0c14080cb0df2 0x7c016818d00be 0x11e01f804701de 0x131a02fc4550415) (w 0x58402f81a501fa 0x17ea023c03f008e 0x2cc09f405f8566 0xee01f80470076))) (q (q (w 0x1b9201fc4570691 0x26a023c6e90302 0x1a4c04dc31d142e 0x1a94353836f078a) (w 0x1bca056c01f039e 0x1c1c1b783c50136 0x11d402380ad0e0a 0xfc22b84c70912)) (q (w 0xec118801f0076 0x26e17581be807f 0x1cc2056ca150075 0x2562057c33b067e) (w 0x12cc1aa82e105ae 0xcec19f80af0f22 0x2b401f83530686 0x176c4dd890c8197))))) (q (q (q (q (w 0x232c10e86750356 0x2bc314829112b2 0xd0c19d833f11e6 0x2b400f802d063a) (w 0x2be10083530196 0x192065c1171361 0x3ac06581f702ee 0x504152406585f2)) (q (w 0x2bc14080ad00ca 0xa6411640658076 0xec03281730022 0x1960578281015a) (w 0x67c25180dd058d 0x54405a80db1456 0x2d6075810f03ca 0x116409782a1058d))) (q (q (w 0x30403b8151034e 0x3ac06580b503ee 0x18f203bc01f05f2 0x7c016816f05fe) (w 0x7842fb8629031a 0x3e0058011001e 0x19403b821b0c6e 0x33c14080ad0076)) (q (w 0x3c10d4065815e 0x19419a833b11e6 0x2b40578281019e 0x18dc0088142801f) (w 0xd44140811f044e 0x1e42032c06d06a6 0x1c6038863703a2 0xfc01d800f00c9)))) (q (q (q (w 0x1de19483c480cb 0x83c02780f3059d 0x99c13b80e4809f 0x1c43828ae915b2) (w 0xfc37c803b05f6 0x1354057c00f0d96 0x2d44d18636816b 0x2b403840af815e)) (q (w 0x11a038c03f001e 0xd04057800f03a2 0xccc05c806500e2 0xfc00f802d00e2) (w 0x2bc032831d001e 0x1c613b870480cb 0x1e5c38181d10dc9 0xcf40188266815b))) (q (q (w 0x74401f80ad00ca 0x19417c8351001e 0x2401d40318076 0x2429782668013) (w 0xc436d876302be 0xfc007801f005a 0xfc03886f88013 0xc401a82668063)) (q (w 0xbe400486cb0de6 0xfc007803b00ca 0xec03282f91086 0x1604177809a8013) (w 0x8ec11b8209041a 0xbcc2e5827304ea 0xfc004850a801f 0x10400540318076)))))) (q (q (q (q (q (w 0x2ea005c117044e 0xa7c01d810f0182 0x23ca01ac03f0012 0xa7c19f82fb02da) (w 0x5e40ba80ba8083 0x52c0a64065853e 0x2c01a804103ce 0x2414f803b067e)) (q (w 0x35a038c031007e 0x53c02180290ff2 0x45c005807f01b6 0x1c40d181a700ca) (w 0xfc004829f0076 0x45c387400b8062 0x2a7c08f404388b2 0x10ac1f983530176))) (q (q (w 0x7cc0a780410716 0x1164021803500ca 0xa7c01d812d0926 0x2c018803f0012) (w 0x1a9c0eb87068017 0xc8415840358f36 0xbd417182890a7e 0x1e3c37c8763001e)) (q (w 0x4a007c0890e36 0x3c34c4013817a 0x49c31f80130df2 0xd542a8832d04f2) (w 0x7c01689ad019e 0xfc004829f01c6 0x75c028400f8016 0x176c315804f0d3e)))) (q (q (q (w 0x49c17982f50c7e 0x7c0168095065a 0x2400780cf05c2 0xf3c3ca400f807e) (w 0x2400787970f86 0x10540674013807e 0xb405180a70f26 0x240078699003e)) (q (w 0x186a007c013007e 0xd4c17d82d9092a 0x2c076803106a2 0x3c01a829f0686) (w 0x2601d803f0012 0x20c420a8947082d 0x7b414e8a1d0c12 0x220a005c0cf003e))) (q (q (w 0x34c0088a0d05f6 0x214402800a801f 0x206c0ac881d00c6 0x2e40d8115001e) (w 0xb642af4011907e 0x7e41a084a106a6 0xb4008800b0152 0xec0048acd003e)) (q (w 0x3c04f88308017 0x14c05b8ae9019e 0x7c0168acd0016 0x56440e8063022a) (w 0x2e01d80091036 0x53422c81c90091 0x25dc1a882c102a2 0x7ec0048115103a))))) (q (q (q (q (w 0x22007c03b05f2 0x46c4174011911a 0xc9c10e847508fe 0x18740c2819b0522) (w 0x188441689fb02b2 0x4400f802d0016 0x45440d881d00c6 0xba008c03b0012)) (q (w 0x1b9a009c2e10982 0x564009876f0a5e 0x115c2354013906a 0x7744fd86e8805f) (w 0x14c00586a70f36 0x20740088023005e 0x2440d8115001e 0x5c400940238076))) (q (q (w 0x8c40e881b030a 0x24005800f0022 0x2600f802d0076 0x16ba005c1590119) (w 0xa1c16e400f843e 0x12d412a84d68023 0xaa425c850d03e2 0x4e29e82cb056e)) (q (w 0xf4c21b85530971 0xb9c17184af0026 0xf54434863f0cb6 0x4e21d82f7024e) (w 0x8e01581ef0265 0xcfc19d8a151485 0x1f45118a42805f 0x512018c02f00da)))) (q (q (q (w 0x2c402640238046 0x7c011814d007a 0x2ad4099402388ce 0x103c00f810b02a2) (w 0xd40948022806b 0x290c075819f034e 0x1b4004840f069a 0x290a011c031005e)) (q (w 0x1b401182f914de 0x5d40cf4023805e 0xbc018802301ce 0x1d6403587b88047) (w 0x8c3618039003e 0x8e0048081095a 0x3cc033852b0b61 0x15ec1ed89fb0c7a))) (q (q (w 0x1edc1eb825d08ea 0xd2c41386110102 0x77c361816b0012 0x8c35081d70e02) (w 0x8e004808109c6 0x1a840ed84f10d85 0x8c371855b03ba 0x18bc002863c8047)) (q (w 0x138c3c3402f900a 0x43c060863c8063 0x1eea01ac42d1372 0xd41f48901134a) (w 0x1dac14882f711de 0x91201cc01f0eb2 0x9fc2c085c111c2 0xf6402b832305d6))))))) (q (q (q (q (q (q (w 0x41c081837d082e 0xa44162843102be 0x2384027828e8077 0x14e412687b7019e) (w 0xbe425d85311486 0xe41f482e105f6 0xa4401d86e3006a 0x8c3d087250ed6)) (q (w 0xbc380801f0eb2 0xbcc2c885db0ffe 0x18ac17b88ef0f72 0x1194428403985ea) (w 0x14cc4a88221083e 0x23bc48084bb0f76 0xfe1f4833505ee 0xd401f82870549))) (q (q (w 0x12c201ac0390f72 0xa5401b82b505ce 0xb6c23f84490886 0x1c9429a841b0632) (w 0x19ac32d80230f42 0xbe40a94037824e 0x1842a2842f0052 0x1c4c2068a650c7a)) (q (w 0x287443f8069030e 0xa2c01b87bb066e 0x1ee400f8759050e 0xa601a86e30072) (w 0x14cc21683e90975 0x21fc034871314ca 0x364216403f943a 0x1362020c4cf100e)))) (q (q (q (w 0x1044a98951076e 0xfe00f8337007e 0x1eec23f8077006d 0xd43718029007e) (w 0x1ee400f87590072 0x269401d86e28053 0x11d43dd89510ed6 0xb843ff85db0b22)) (q (w 0xbcc16985330a6a 0x1ebc3db83c107f6 0x1d6401187a10e4a 0x1ee40178701003e) (w 0xe1a014c0290866 0xa43c381090046 0x7c3ac802f0e02 0x158c0768544806b))) (q (q (w 0x1b8c1a189d30346 0x1c0401a815902be 0x3a01bc76b005e 0xf6416884110646) (w 0x20ac41486151116 0x12942d485ab0b4e 0x1254371815f058a 0x1e84392803708ea)) (q (w 0x1e1c08481350046 0xa4401787010052 0xde00f87590ed6 0xb442088321001d) (w 0x20a430a888b00ea 0x16ac2d3882b10d2 0x424323883d0b52 0x34414b400f8522))))) (q (q (q (q (w 0xbc42d785df064a 0xaac15685208073 0x10d421c80398072 0xb442088229043e) (w 0x21a44148615121a 0xa442d485ab0b4e 0x14ec21a84be8077 0x10e4169403f87d6)) (q (w 0x10601487870046 0x10401c821f0625 0x1eec01f81350382 0x4243b58291006e) (w 0xbc38080290f0e 0x1c943d0801f0eb2 0xb4400d827e8073 0x187c19285db03e2))) (q (q (w 0x104417382e31196 0xec49381c10072 0x4d4007816502ce 0x1dac14880370f76) (w 0x1c0401487870212 0x8c00f8759005e 0xa4416e87250f42 0x7c3ac81090ed6)) (q (w 0xa43c3802f0e02 0xdec00e835a801f 0xfbc2de801b844a 0x20f412180550212) (w 0x27242ec88270c22 0x1e8439284e30522 0x7c3ac876b0046 0xa43c3802f0e02)))) (q (q (q (w 0xdc3dd800f08f6 0xc60148030803b 0x209c2de801b04dd 0x191c0b3834b0c22) (w 0x424011803104a6 0xbc38080290f0e 0x1d643b587a10e4a 0x1eec007847b003e)) (q (w 0xdec112401b806e 0x11ec16182c904de 0x84271826e8063 0x1d6401487870212) (w 0x860178701003e 0x222c19283210b0d 0x87c0188021057a 0x20a4307861505a2))) (q (q (w 0x16a42d585a71056 0x3c00e801b124e 0x1dac14880370f76 0x42401187a10e4a) (w 0x7c3ac80290f0e 0xb4a007c02f0e02 0xa43c380230876 0xcd40aa401b8f72)) (q (w 0x6c23a847f0dc6 0x65c3dd803502b2 0x1d62007c01f001e 0x1b0c3dc801f0126) (w 0x44152401b801e 0x1ee4174801b0ed6 0x7c3ac800f0d86 0x27ec38040118dc6)))))) (q (q (q (q (q (w 0x1b8c00880f301f6 0x3c361801f0eb2 0x58c11d830a8023 0x2544237876b063a) (w 0xbf43dd882b050a 0xbdc1c1853308ea 0x6c41ea82d30836 0x8c3d0872507a2)) (q (w 0x1ee422682e9019e 0x1d6407b80ff0022 0x6e00786c3003e 0x3c361823f0f71) (w 0x64c445401d8046 0x1684415813d031e 0x8648685d90ba6 0x843b5833708dd))) (q (q (w 0x6c00e847f0f76 0x1ee4174844d0022 0x7c3ac800f0d86 0x424433400f8046) (w 0x6e22e81a48023 0x1b5200ec1310f71 0x74c0e786b504c6 0x248c1a640218d26)) (q (w 0x3c2014c27904d2 0xaf411b827f0c4a 0x6cc02c830702ca 0xbd44648291082e) (w 0x8340f182f30b22 0x56c0d681a0805f 0x16442e58029005e 0x42416e82e105e6)))) (q (q (q (w 0xbd441480110522 0x7c01680090102 0x8e0118794805f 0x1d6c52583fd0ebd) (w 0x1e52018c0ab0eb2 0xbb43da400f801e 0x2ae40f1820f0f3a 0x8f401882910aba)) (q (w 0xbcc2e582f51052 0xd624a8a008063 0x7d4089838b0795 0x12340708491010a) (w 0xd4369818b0862 0x121428183950d22 0x2ac3ad85430a02 0xd2c2c7823d0eae))) (q (q (w 0xbdc4a682f30b96 0x140d4801f0062 0x1a7c1a38518806f 0x1b842428495006a) (w 0x57c09c820f1082 0xa442ae8ab902b2 0xbd4414823d006e 0x7c01882f30b96)) (q (w 0x83c0084031801e 0x24040802d005e 0x20a40188011803e 0x2974238402f85ea) (w 0x33a018c495006a 0xe8c1ac402f805e 0xde23a804a806b 0xd62a1803502f9))))) (q (q (q (q (w 0xe614683210369 0xdb201dc0e90edd 0x424083810300be 0x18ac01d876a807f) (w 0x7c3a5820f05ea 0xbc3b680cf0ed2 0x147422b805c805f 0xee01781090742)) (q (w 0x992020c01f0e96 0x117c205838702b2 0xec42d89ef0756 0x122c13183490166) (w 0x1400f802f0122 0x176c00880208087 0x692024c02f05e6 0x2a444f784870472))) (q (q (w 0xa6c095808507c2 0x12e0218005005e 0x57c34882a70089 0x1d6c52586d3090a) (w 0x10c02580410076 0x7c01782f30b96 0x27bc024403b819e 0xec067802f0916)) (q (w 0x1b5411883f88083 0xec02080110042 0xbc17985db019e 0x23c15985968023) (w 0x23a40e340218032 0x82017c0110de6 0x72c4338055018a 0xbc067823d041e)))) (q (q (q (w 0x1bfc38086eb0142 0x176c0ac8a130022 0xb84014402185e6 0xa6179859105ba) (w 0x3c0108011002d 0x28640894017819e 0x136c16983cd08ea 0x444029802500f2)) (q (w 0x26400287630336 0x1b44067800f0aba 0x5c50980990af6 0x2941de40178042) (w 0x9c0c888f704e2 0x8f40d980310d96 0xbcc2c885cb019e 0x1bac37d82f7129a))) (q (q (w 0x1bcc14881590d12 0x104400040218022 0x23dc27f80290aaa 0x5a4043805b1016) (w 0x7c4066859f0b46 0x23b447089010a82 0x172c1a588270e0a 0x2324093865b0bb6)) (q (w 0x1bec17b894d05ea 0xc9c01c823d0dd6 0x164414881b3064a 0x4438386f305e6) (w 0x1a2437c8021019e 0x600b800f0022 0x3c000855d019d 0x1db2000c0110de6)))))))) (q (q (q (q (q (q (w 0x245c091807905aa 0x86349819b100a 0x223403c84d30a39 0x3cc04e88310c5e) (w 0x209c01081c5038e 0xd42010c0050696 0x56418e81c501ea 0x96148855d0366)) (q (w 0x176c01280210ec5 0x33c00782f30b22 0x712000c0170002 0xb8407983510016) (w 0x2e14883a905a2 0x5fc06f8a13006d 0xf3412b4017803e 0x48c35983cb0a3a))) (q (q (w 0x201448b809d0066 0x1bc43a8801710ba 0x5e002801f0022 0x5c1ca80ab02f9) (w 0x292c007834b104e 0x6000801f019e 0x2a00bc44100d5 0x16442ed802514ce)) (q (w 0x13ac2a4400b85e6 0x2c3b687690ede 0x2e17a862b003e 0x860fe84eb0d89) (w 0x20200dc01b03d1 0x2af406740098012 0x1c0437f870309d6 0x4438282f50c56)))) (q (q (q (w 0x2005c0cf0016 0x600f800b005a 0x6c00e82d70f71 0x463dd805d0866) (w 0x7c04880730b7d 0x11d4369874b073e 0x2c0488073098e 0x7c3ae8001003e)) (q (w 0x2e19880018016 0x200ec1870001 0x614000402582f6 0xa618d8000804f) (w 0x2017c3370001 0x19a40004031861e 0xde49e80008067 0x201cc8810001))) (q (q (w 0x237c000403b90a2 0x10e51c80008083 0x2022c9f50001 0x280c000404984b6) (w 0x13606a80008097 0x2027c72f0001 0xe940004051832e 0x60aa800080a7)) (q (w 0x31c06480ab0a61 0x8143af40558206 0x15e3ac875b0eae 0x115c1ba80150855) (w 0x3cc32383a10006 0x561a5858f070e 0x1d743ac82410ebd 0x6ec00c838680b3))))) (q (q (q (q (w 0x182200cc34b0b1e 0x8ba02dc01d000e 0x1402440318062 0xf1c05f40318062) (w 0xeb42398083077e 0x5040268283001a 0xa402780330076 0x30c352400d8062)) (q (w 0x2af201dc7050f66 0x1363da87bb0b66 0x1341e28475006d 0x164225800d0076) (w 0xa418e8033050e 0xc401c804b009e 0xbd4464835d0fde 0xb8427c400d819e))) (q (q (w 0x10400583508053 0xae4562400b801a 0x1b1a006c1ff00a6 0x864466403181d2) (w 0x16c019c03d142a 0x3cc254869f0d82 0x6ec042838701f6 0xd2c2c786470006)) (q (w 0x1b1201bc159019e 0xe630986a30066 0x2af41d784ed007d 0xee10786a10d16) (w 0x2af41bf81e1007d 0xd743f7863d012e 0xcc018800e807b 0xe401d803d002a)))) (q (q (q (w 0xd743f7801d000e 0xe1c07d80f30952 0xc0dd808b010a 0x5641a5858f0c8e) (w 0x33c0058037041e 0x83c07487048007 0xd743f787010e06 0xe06780030dfe)) (q (w 0x3402582350069 0x1d643ab80ab005e 0xe1c02a827d0c06 0x6ec04582f51192) (w 0x6438682f30ffe 0x56406780030de2 0x3e427340078016 0x9b413584b7072a))) (q (q (w 0x1d6c02b85051332 0xbd431581270c7e 0x1d5c05582f7129a 0x1c3af80850eb2) (w 0x1ffc00186f10376 0x33c005815905e6 0x11401486aa8007 0x9400040078a8e)) (q (w 0x1be402182db0d96 0xe00f80028003 0x16943cc80e90f25 0x7c011804703a2) (w 0x3617a862b00a2 0x1b0436380211579 0x44023801b039a 0x176c315800d00ba)))))) (q (q (q (w 0x9412f82f305ea 0x7c028802d0016 0x2e0018009019e 0x11d423b82bf0001) (w 0xb5c29184f505c6 0x49c32d866b0026 0x7c01686fb0dd6 0x10ec02888ed0e0e)) (q (w 0x1c0c37c80090e0a 0x1c03781e88003 0x49c00b865b0d56 0x1c1c00f802d0012) (w 0x1c14001800100a2 0x1ec02440018016 0x7140e3802b000a 0x80270002))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h55 h57 h59 h61 h80 h95 h96 h97 h103 h109 h111 h119 h124 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u103 Z2840 103) 119) 127)
  have u117 := (R u127 (R u119 (R u103 Z2846 103) 119) 127)
  have u115 := (R u127 (R u119 (R u103 Z2849 103) 119) 127)
  have u87 := (R u127 (R u119 (R u103 Z2852 103) 119) 127)
  have good : Claims4 f s2521676 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z912 82),(R u98 Z2148 98),Z3663⟩,⟨(R Z296 u66 66),(R u96 Z1222 96),Z2348,Z3885⟩,⟨Z522,Z1453,(R (R Z2726 u55 55) u61 61),(R Z3976 u117 117)⟩,⟨Z658,(R u34 Z1810 34),Z3323,Z4116⟩⟩,⟨⟨(R u1 Z104 1),(R u18 Z973 18),Z2198,Z3765⟩,⟨Z353,(R Z1287 u121 121),Z2374,(R Z3913 u117 117)⟩,⟨Z555,Z1507,(R Z2881 u55 55),Z4004⟩,⟨(R Z719 u80 80),(R u34 Z1910 34),Z3437,(R Z4143 u117 117)⟩⟩,⟨⟨Z175,Z1043,Z2233,Z3827⟩,⟨(R Z404 u80 80),(R u82 Z1331 82),Z2461,(R Z3934 u115 115)⟩,⟨Z595,(R u96 Z1541 96),Z2991,(R (R Z4028 u87 87) u115 115)⟩,⟨Z761,(R u119 (R u103 Z1990 103) 119),Z3524,(R Z4167 u124 124)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1114 82),(R Z2275 u124 124),Z3861⟩,⟨(R u65 Z452 65),Z1394,(R (R Z2615 u55 55) u59 59),(R Z3955 u115 115)⟩,⟨Z624,(R u98 Z1735 98),(R (R Z3225 u125 125) u128 128),Z4054⟩,⟨Z830,(R u103 Z2046 103),Z3589,Z830⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z922,(R u98 Z2157 98),Z3704⟩,⟨Z308,Z1236,(R u109 Z2358 109),Z3897⟩,⟨Z531,(R (R Z1470 u31 31) u61 61),Z2757,(R Z3981 u87 87)⟩,⟨(R u109 Z664 109),(R u98 Z1827 98),Z3331,(R Z4120 u120 120)⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z997 82),(R (R Z2217 u111 111) u123 123),Z3786⟩,⟨Z374,(R u18 Z1297 18),(R u63 Z2392 63),Z3918⟩,⟨Z559,Z1519,(R u57 Z2922 57),(R Z4009 u120 120)⟩,⟨Z724,(R u34 Z1922 34),Z3462,(R Z4149 u124 124)⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1071 u87 87) u117 117),Z2240,Z3831⟩,⟨(R u1 Z421 1),Z1341,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3939⟩,⟨Z607,Z1551,(R Z3092 u59 59),(R Z4033 u87 87)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u119 (R u103 Z2003 103) 119),Z3540,(R (R (R Z775 u80 80) u95 95) u111 111)⟩⟩,⟨⟨(R u65 Z237 65),Z1130,(R u109 Z2320 109),Z3868⟩,⟨Z491,Z1404,Z2647,Z3960⟩,⟨(R Z640 u45 45),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 Z3235 63),(R Z4059 u115 115)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2064,Z3603,(R u18 (R u1 Z840 1) 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z936,(R u98 Z2163 98),Z3722⟩,⟨Z328,(R u57 Z1248 57),(R u109 Z2363 109),Z3901⟩,⟨Z543,Z1479,Z2773,Z3985⟩,⟨Z681,(R u98 Z1840 98),Z3339,Z4134⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1009 82),(R (R Z2222 u111 111) u123 123),Z3801⟩,⟨Z385,Z1311,Z2446,(R Z3922 u87 87)⟩,⟨Z563,(R u96 Z1527 96),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4016⟩,⟨Z735,(R u98 Z1942 98),Z3467,(R (R Z4154 u115 115) u120 120)⟩⟩,⟨⟨(R u1 Z199 1),(R u18 Z1081 18),Z2250,Z3837⟩,⟨(R u65 Z434 65),(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),(R Z3943 u87 87)⟩,⟨(R Z614 u80 80),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z3177,Z4041⟩,⟨Z781,Z2027,Z3572,Z781⟩⟩,⟨⟨Z247,(R (R Z1151 u31 31) u55 55),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3876⟩,⟨(R Z510 u66 66),(R Z1420 u32 32),Z2656,Z3964⟩,⟨(R u109 Z648 109),(R u103 Z1777 103),(R u63 Z3267 63),Z4064⟩,⟨(R u18 (R Z900 u2 2) 18),(R u109 Z2091 109),Z3632,(R u18 (R Z900 u2 2) 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z965 u87 87) u115 115),Z2175,Z3761⟩,⟨(R u103 Z335 103),Z1267,Z2368,Z3909⟩,⟨Z548,(R (R Z1497 u95 95) u125 125),(R (R Z2802 u117 117) u120 120),Z3996⟩,⟨Z704,(R u109 (R u103 Z1880 103) 109),Z3392,(R Z4139 u124 124)⟩⟩,⟨⟨Z141,Z1027,Z2228,Z3809⟩,⟨(R Z400 u80 80),(R u82 Z1323 82),Z2456,Z3929⟩,⟨Z573,Z1535,(R u57 Z2969 57),(R Z4023 u87 87)⟩,⟨(R Z747 u31 31),(R u98 Z1949 98),Z3495,(R (R Z4160 u117 117) u124 124)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1103 82),Z2258,Z3854⟩,⟨(R u65 Z446 65),(R (R Z1389 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),Z3950⟩,⟨Z618,(R u34 (R u1 Z1666 1) 34),(R Z3199 u61 61),(R Z4045 u117 117)⟩,⟨Z788,(R u103 Z2039 103),Z3578,Z788⟩⟩,⟨⟨Z276,Z1182,Z2342,Z3881⟩,⟨Z517,(R u96 Z1432 96),Z2707,Z3972⟩,⟨(R u109 Z653 109),Z1799,Z3317,(R Z4093 u117 117)⟩,⟨(R u82 Z906 82),(R u34 Z2119 34),Z3641,(R u82 Z906 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u82 Z914 82),(R u98 Z2151 98),Z3665⟩,⟨(R Z298 u66 66),(R u96 Z1225 96),Z2349,Z3886⟩,⟨Z524,Z1455,Z2753,(R Z3977 u120 120)⟩,⟨(R u109 Z659 109),(R u34 Z1811 34),Z3325,Z4117⟩⟩,⟨⟨(R u65 Z115 65),(R u18 Z974 18),Z2200,Z3773⟩,⟨Z362,Z1288,Z2375,(R Z3914 u120 120)⟩,⟨Z556,Z1508,(R Z2883 u55 55),(R Z4006 u115 115)⟩,⟨(R Z720 u80 80),(R u34 Z1911 34),Z3447,(R Z4144 u117 117)⟩⟩,⟨⟨Z176,Z1044,Z2235,Z3828⟩,⟨(R Z405 u80 80),(R u82 Z1332 82),Z2472,(R Z3935 u117 117)⟩,⟨Z599,(R u96 Z1542 96),(R (R Z3012 u121 121) u124 124),(R (R Z4029 u87 87) u117 117)⟩,⟨(R (R Z772 u80 80) u111 111),(R u119 (R u103 Z1994 103) 119),Z3536,(R (R Z772 u80 80) u111 111)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1115 82),(R u109 Z2307 109),Z3862⟩,⟨Z459,Z1398,(R (R Z2616 u55 55) u59 59),(R Z3956 u117 117)⟩,⟨Z626,(R u98 Z1736 98),(R (R Z3226 u125 125) u128 128),Z4056⟩,⟨(R u18 (R u1 Z833 1) 18),Z2052,Z3591,(R u18 (R u1 Z833 1) 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z924,(R u98 Z2158 98),Z3706⟩,⟨Z314,(R u57 Z1239 57),(R u109 Z2359 109),Z3898⟩,⟨Z534,(R (R Z1471 u31 31) u61 61),Z2761,(R Z3982 u87 87)⟩,⟨Z665,(R u98 Z1829 98),Z3333,(R Z4122 u124 124)⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z998 82),(R Z2218 u111 111),Z3787⟩,⟨Z377,(R u18 Z1299 18),(R u63 Z2401 63),Z3919⟩,⟨Z560,Z1520,(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z4010 u120 120)⟩,⟨Z725,(R u98 Z1932 98),Z3463,(R Z4150 u124 124)⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1072 u87 87) u117 117),Z2241,Z3832⟩,⟨(R u1 Z423 1),(R (R Z1363 u31 31) u59 59),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3940⟩,⟨Z611,(R u96 Z1643 96),(R Z3093 u59 59),Z4034⟩,⟨(R (R Z776 u95 95) u111 111),(R (R u103 Z2006 103) u111 111),Z3543,(R (R Z776 u95 95) u111 111)⟩⟩,⟨⟨(R u65 Z238 65),Z1132,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3873⟩,⟨Z497,Z1410,Z2652,Z3961⟩,⟨Z645,Z1746,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4060 u117 117)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u57 Z2067 57),Z3604,(R u82 (R u65 Z859 65) 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z937,Z2170,Z3756⟩,⟨(R u103 Z330 103),(R u57 Z1251 57),(R u109 Z2364 109),Z3902⟩,⟨Z544,(R Z1494 u95 95),Z2776,Z3986⟩,⟨Z690,Z1850,Z3341,(R Z4135 u115 115)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1010 82),Z2223,Z3803⟩,⟨Z389,(R u82 Z1316 82),Z2448,Z3923⟩,⟨Z564,(R u96 Z1528 96),Z2965,(R Z4017 u87 87)⟩,⟨Z739,(R u98 Z1943 98),Z3488,(R (R Z4156 u115 115) u124 124)⟩⟩,⟨⟨(R u1 Z201 1),(R u18 Z1083 18),Z2253,Z3839⟩,⟨(R u65 Z437 65),Z1370,(R u34 (R u18 Z2557 18) 34),Z3944⟩,⟨Z615,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z3194,Z4042⟩,⟨Z782,Z2028,Z3574,Z782⟩⟩,⟨⟨Z249,(R (R Z1153 u31 31) u55 55),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3877⟩,⟨Z512,(R u96 Z1421 96),Z2664,Z3965⟩,⟨Z650,(R u103 Z1779 103),(R u63 Z3269 63),Z4081⟩,⟨(R u82 Z901 82),(R u109 Z2103 109),Z3633,(R u82 Z901 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z966 u87 87) u115 115),(R Z2193 u59 59),Z3762⟩,⟨(R u103 Z341 103),Z1273,Z2369,Z3910⟩,⟨Z550,(R (R Z1499 u95 95) u125 125),Z2871,Z3999⟩,⟨Z714,(R u109 (R u103 Z1893 103) 109),Z3395,Z4140⟩⟩,⟨⟨(R Z165 u2 2),Z1037,Z2229,Z3816⟩,⟨(R Z401 u80 80),(R u82 Z1325 82),Z2458,Z3931⟩,⟨Z574,(R u96 Z1538 96),(R u57 Z2971 57),(R Z4025 u87 87)⟩,⟨(R Z748 u31 31),Z1955,Z3496,(R Z4161 u117 117)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1107 82),Z2262,Z3858⟩,⟨(R u65 Z447 65),(R (R Z1390 u95 95) u123 123),(R u98 (R u82 Z2586 82) 98),Z3952⟩,⟨Z619,(R u34 (R u1 Z1668 1) 34),(R Z3200 u61 61),(R Z4046 u120 120)⟩,⟨Z790,(R u103 Z2041 103),Z3579,Z790⟩⟩,⟨⟨Z277,Z1186,Z2343,Z3882⟩,⟨Z518,(R u96 Z1437 96),(R (R Z2721 u55 55) u61 61),Z3973⟩,⟨(R u109 Z654 109),(R u34 Z1800 34),Z3318,(R Z4095 u120 120)⟩,⟨(R u82 Z907 82),(R u34 Z2122 34),Z3644,(R u82 Z907 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 (R Z916 u66 66) 82),(R u98 Z2152 98),Z3670⟩,⟨Z300,(R (R Z1231 u87 87) u120 120),(R u109 Z2356 109),Z3895⟩,⟨Z525,Z1464,Z2755,(R Z3979 u124 124)⟩,⟨(R u109 Z660 109),(R u34 Z1814 34),Z3327,(R Z4118 u115 115)⟩⟩,⟨⟨(R u65 Z116 65),(R u18 Z981 18),Z2205,Z3774⟩,⟨Z363,(R u18 Z1290 18),Z2381,(R Z3916 u124 124)⟩,⟨Z557,Z1509,(R Z2884 u55 55),(R Z4007 u117 117)⟩,⟨(R Z721 u80 80),(R u34 Z1916 34),Z3452,(R Z4145 u120 120)⟩⟩,⟨⟨Z184,Z1046,Z2236,Z3829⟩,⟨(R u1 Z417 1),(R u82 Z1334 82),(R (R Z2482 u111 111) u128 128),(R Z3936 u120 120)⟩,⟨Z600,Z1545,(R (R Z3015 u121 121) u124 124),(R (R Z4030 u87 87) u120 120)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u119 (R u103 Z1996 103) 119),Z3538,(R (R (R Z773 u80 80) u95 95) u111 111)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1119 82),(R u109 Z2309 109),Z3864⟩,⟨Z478,Z1402,(R (R Z2619 u55 55) u59 59),(R Z3957 u120 120)⟩,⟨Z630,(R u98 Z1739 98),(R (R Z3227 u125 125) u128 128),Z4057⟩,⟨(R u18 (R u1 Z836 1) 18),Z2055,Z3594,(R u18 (R u1 Z836 1) 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z934,(R u98 Z2160 98),Z3718⟩,⟨Z317,(R u57 Z1242 57),(R u109 Z2361 109),Z3899⟩,⟨Z539,(R (R Z1473 u31 31) u61 61),Z2767,Z3983⟩,⟨Z671,(R u98 Z1836 98),Z3335,Z4123⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1007 82),(R (R Z2219 u111 111) u123 123),Z3789⟩,⟨Z378,(R u18 Z1303 18),Z2435,Z3920⟩,⟨Z561,(R Z1521 u32 32),(R (R (R u57 Z2934 57) u59 59) u61 61),(R Z4013 u124 124)⟩,⟨Z726,(R u98 Z1936 98),Z3464,Z4152⟩⟩,⟨⟨(R Z193 u66 66),Z1076,Z2242,Z3833⟩,⟨(R u1 Z424 1),(R (R Z1364 u31 31) u59 59),(R u57 Z2499 57),Z3941⟩,⟨(R Z612 u80 80),(R u96 (R (R Z1653 u80 80) u95 95) 96),(R Z3094 u59 59),Z4036⟩,⟨Z778,Z2011,Z3559,Z778⟩⟩,⟨⟨(R u65 Z239 65),Z1141,(R (R u109 Z2324 109) u111 111),Z3874⟩,⟨Z498,Z1414,Z2653,Z3962⟩,⟨Z646,(R Z1768 u39 39),(R u63 Z3265 63),(R Z4061 u120 120)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u57 Z2080 57),Z3613,(R u82 (R u65 Z862 65) 82)⟩⟩⟩,⟨⟨⟨Z88,Z941,Z2171,Z3758⟩,⟨Z331,Z1256,(R u109 Z2365 109),Z3904⟩,⟨Z545,(R (R Z1495 u95 95) u125 125),Z2799,Z3991⟩,⟨Z693,Z1852,Z3351,(R Z4136 u117 117)⟩⟩,⟨⟨(R u65 Z130 65),Z1023,Z2224,Z3805⟩,⟨Z391,(R u82 Z1319 82),Z2450,Z3924⟩,⟨Z565,(R u96 Z1529 96),(R u57 Z2966 57),(R Z4018 u87 87)⟩,⟨Z742,(R u98 Z1944 98),Z3489,(R Z4157 u115 115)⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1087 18),Z2254,Z3841⟩,⟨(R u65 Z440 65),Z1381,(R u34 (R u18 Z2560 18) 34),Z3945⟩,⟨(R Z616 u80 80),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z3197,Z4043⟩,⟨Z784,Z2029,Z3575,Z784⟩⟩,⟨⟨Z261,(R (R Z1154 u31 31) u55 55),Z2329,Z3879⟩,⟨Z513,(R u96 Z1425 96),Z2665,Z3967⟩,⟨(R u109 Z651 109),(R u103 Z1790 103),(R u63 Z3270 63),Z4085⟩,⟨(R u82 Z902 82),(R (R Z2114 u97 97) u121 121),Z3637,(R u82 Z902 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z971 18),(R Z2195 u59 59),Z3763⟩,⟨(R u103 Z344 103),(R Z1285 u121 121),Z2370,Z3911⟩,⟨Z551,Z1500,Z2878,Z4000⟩,⟨Z716,Z1905,Z3399,(R Z4141 u115 115)⟩⟩,⟨⟨Z172,Z1038,Z2230,Z3823⟩,⟨Z402,(R u82 Z1328 82),Z2459,Z3932⟩,⟨Z588,(R u96 Z1539 96),Z2977,(R Z4026 u87 87)⟩,⟨(R Z749 u31 31),(R u103 Z1985 103),Z3500,(R (R Z4163 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1109 82),Z2267,Z3859⟩,⟨(R u65 Z449 65),(R (R Z1392 u95 95) u123 123),(R u98 (R u82 Z2587 82) 98),Z3953⟩,⟨Z620,(R u34 (R u1 Z1669 1) 34),(R Z3201 u61 61),(R Z4048 u124 124)⟩,⟨Z792,(R u103 Z2042 103),Z3582,Z792⟩⟩,⟨⟨Z287,Z1189,Z2344,Z3883⟩,⟨Z519,(R Z1444 u124 124),(R (R Z2722 u55 55) u61 61),Z3974⟩,⟨Z656,(R u34 Z1801 34),Z3319,(R Z4099 u124 124)⟩,⟨(R u82 Z909 82),(R u34 Z2134 34),Z3651,(R u82 Z909 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z917,(R u98 Z2154 98),Z3697⟩,⟨Z303,Z1235,(R u109 Z2357 109),Z3896⟩,⟨Z529,(R (R Z1469 u31 31) u61 61),Z2756,Z3980⟩,⟨(R u109 Z663 109),(R u98 Z1826 98),Z3328,(R Z4119 u117 117)⟩⟩,⟨⟨(R u65 Z117 65),(R u18 Z985 18),Z2211,Z3784⟩,⟨Z373,(R u18 Z1293 18),(R u63 Z2388 63),Z3917⟩,⟨Z558,Z1510,(R u57 Z2921 57),(R Z4008 u117 117)⟩,⟨(R Z723 u80 80),(R u34 Z1917 34),Z3460,(R Z4146 u120 120)⟩⟩,⟨⟨Z186,Z1057,Z2239,Z3830⟩,⟨(R u1 Z420 1),Z1337,(R (R (R Z2484 u80 80) u111 111) u128 128),(R Z3938 u124 124)⟩,⟨Z605,Z1546,Z3085,(R (R Z4032 u87 87) u124 124)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u119 (R u103 Z2000 103) 119),Z3539,(R (R (R Z774 u80 80) u95 95) u111 111)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1120 82),(R u109 Z2311 109),Z3866⟩,⟨Z486,Z1403,(R (R Z2620 u55 55) u59 59),(R Z3959 u124 124)⟩,⟨Z632,(R u98 Z1740 98),(R Z3229 u128 128),Z4058⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2063 u120 120),Z3596,(R u18 (R u1 Z838 1) 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z935,(R u98 Z2161 98),Z3719⟩,⟨(R Z322 u39 39),Z1247,(R u109 Z2362 109),(R Z3900 u87 87)⟩,⟨Z542,Z1478,Z2768,Z3984⟩,⟨Z678,(R u98 Z1838 98),Z3337,Z4133⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1008 82),(R (R Z2221 u111 111) u123 123),Z3792⟩,⟨Z383,(R u18 Z1306 18),Z2440,Z3921⟩,⟨Z562,(R Z1526 u32 32),(R (R (R u57 Z2935 57) u59 59) u61 61),(R Z4014 u124 124)⟩,⟨Z729,(R u98 Z1937 98),Z3465,(R (R Z4153 u115 115) u117 117)⟩⟩,⟨⟨Z194,(R u18 Z1077 18),Z2243,Z3835⟩,⟨(R u1 Z426 1),(R (R Z1366 u31 31) u59 59),Z2511,Z3942⟩,⟨(R Z613 u80 80),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z3096 u59 59),Z4039⟩,⟨Z779,Z2025,Z3566,Z779⟩⟩,⟨⟨Z244,(R Z1150 u31 31),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3875⟩,⟨(R Z509 u66 66),(R Z1415 u32 32),Z2655,(R Z3963 u87 87)⟩,⟨Z647,(R Z1769 u39 39),(R u63 Z3266 63),(R Z4063 u124 124)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2086 u45 45),Z3620,(R u82 (R u65 Z864 65) 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z951,Z2174,Z3760⟩,⟨(R u103 Z333 103),Z1262,Z2367,Z3907⟩,⟨Z547,(R (R Z1496 u95 95) u125 125),(R (R Z2800 u117 117) u120 120),Z3995⟩,⟨Z703,(R (R Z1874 u39 39) u45 45),Z3384,(R Z4137 u120 120)⟩⟩,⟨⟨Z139,Z1025,Z2226,Z3806⟩,⟨Z395,(R u82 Z1322 82),Z2453,Z3926⟩,⟨Z571,(R u96 Z1530 96),(R u57 Z2968 57),(R Z4020 u87 87)⟩,⟨(R Z745 u31 31),(R u98 Z1948 98),Z3491,(R (R Z4158 u117 117) u120 120)⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1094 18),Z2256,Z3848⟩,⟨(R u65 Z443 65),(R Z1388 u95 95),(R u34 (R u18 Z2561 18) 34),Z3947⟩,⟨(R Z617 u80 80),(R u34 (R u1 Z1663 1) 34),(R Z3198 u61 61),(R Z4044 u115 115)⟩,⟨Z786,Z2031,Z3577,Z786⟩⟩,⟨⟨Z275,(R (R Z1155 u31 31) u55 55),Z2341,Z3880⟩,⟨Z515,(R u96 Z1426 96),(R (R (R Z2695 u115 115) u120 120) u124 124),Z3970⟩,⟨Z652,(R (R Z1796 u97 97) u115 115),(R u63 Z3272 63),(R Z4091 u115 115)⟩,⟨(R u82 Z903 82),Z2117,Z3639,(R u82 Z903 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z972 18),(R Z2196 u59 59),Z3764⟩,⟨(R Z347 u87 87),(R Z1286 u121 121),Z2371,(R Z3912 u115 115)⟩,⟨Z554,Z1506,(R Z2880 u55 55),Z4003⟩,⟨(R Z718 u80 80),(R u34 Z1906 34),Z3428,(R Z4142 u115 115)⟩⟩,⟨⟨Z174,Z1039,Z2231,Z3826⟩,⟨(R Z403 u80 80),(R u82 Z1329 82),Z2460,Z3933⟩,⟨Z590,(R u96 Z1540 96),Z2978,(R Z4027 u87 87)⟩,⟨(R Z750 u31 31),(R u119 (R u103 Z1987 103) 119),Z3517,(R Z4164 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1113 82),(R Z2273 u124 124),Z3860⟩,⟨(R u65 Z450 65),(R (R Z1393 u95 95) u123 123),Z2598,Z3954⟩,⟨Z621,(R u34 (R Z1729 u2 2) 34),(R (R Z3224 u125 125) u128 128),Z4049⟩,⟨Z795,(R u103 Z2044 103),Z3585,Z795⟩⟩,⟨⟨Z293,Z1192,Z2345,Z3884⟩,⟨Z520,Z1447,(R (R Z2724 u55 55) u61 61),(R Z3975 u115 115)⟩,⟨(R u109 Z657 109),(R u34 Z1802 34),Z3321,Z4115⟩,⟨(R u82 Z910 82),(R u98 Z2145 98),Z3661,(R u82 Z910 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
