import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2261234 : Store4 := (node (node (node (node (node (lf 155659) (lf 7315234859) (lf 66526963769417) (lf 3359079)) (node (lf 25840603750407) (lf 16443187381) (lf 1876195) (lf 10201096216)) (node (lf 10671546515) (lf 1026937276964864194) (lf 1666395090623021106) (lf 126455514972206)) (node (lf 1843357) (lf 53331750412361) (lf 3490079) (lf 16643981413))) (node (node (lf 2617434119) (lf 26941189316623) (lf 136904298930377) (lf 3424627)) (node (lf 7600770206283894702214) (lf 1515577) (lf 1908841) (lf 13087506460)) (node (lf 12416393367) (lf 14027399367) (lf 136905641238713) (lf 1597498)) (node (lf 1482915) (lf 132505178595529) (lf 3424567) (lf 1482915))) (node (node (lf 2885787659) (lf 26941189365777) (lf 6510321741) (lf 3473789)) (node (lf 5570256915) (lf 1414163272303001626) (lf 1941675) (lf 10603937822)) (node (lf 87421711769739) (lf 927853687049044106) (lf 1056881) (lf 15436636262)) (node (lf 100617059377319) (lf 63228026200147) (lf 3293509) (lf 100617059377319))) (node (node (lf 24740957921293) (lf 8855234388183685070992) (lf 106390194929471084095537232) (lf 9664225296)) (node (lf 810733705035423890) (lf 614467) (lf 13577380161132188991568) (lf 737315)) (node (lf 1288081172555022350) (lf 8707854109071898132620) (lf 3424519) (lf 1876058)) (node (lf 15637749927) (lf 14832836821) (lf 3391835) (lf 15637749927)))) (node (node (node (lf 1335431) (lf 11879686315) (lf 12691900407449987481672) (lf 3539303)) (node (lf 96216999387275) (lf 1499191) (lf 1892455) (lf 123155503644696)) (node (lf 12282224791) (lf 12027628456416746422278) (lf 8121131093) (lf 12214288438)) (node (lf 1008893188419813520) (lf 62127843434513) (lf 3309861) (lf 136354877866086))) (node (node (lf 11208351879) (lf 1360113478899384334) (lf 12765570287955625001034) (lf 3252619)) (node (lf 10035244958226898321416) (lf 66524279021593) (lf 66528037642313) (lf 10469810204)) (node (lf 1269787) (lf 15638077641) (lf 136905573990584) (lf 827450)) (node (lf 1482925) (lf 132505178595473) (lf 3359035) (lf 1482925))) (node (node (lf 5033385995) (lf 132503030849709) (lf 123709890863261) (lf 3408255)) (node (lf 10403111059) (lf 4094124061) (lf 1663147) (lf 126454441230366)) (node (lf 86871821664394) (lf 6241787981) (lf 8657969249) (lf 1597554)) (node (lf 127005875364007) (lf 14295916691) (lf 3162443) (lf 127005875364007))) (node (node (lf 112709673787531) (lf 100617462112403) (lf 12987084341976316444752) (lf 9664503824)) (node (lf 17044108140563) (lf 1663171) (lf 132507057856689) (lf 15436374118)) (node (lf 10671546511) (lf 12322848423588720623630) (lf 3490065) (lf 16643981402)) (node (lf 1400875) (lf 14564352199) (lf 3539291) (lf 1400875)))) (node (node (node (lf 1597579) (lf 11879686285) (lf 15101272265) (lf 3408241)) (node (lf 113811198713999) (lf 1396146674501730326) (lf 128108608643271) (lf 131951596797976)) (node (lf 31337759301653) (lf 13893165191) (lf 136355885383860) (lf 12214550582)) (node (lf 811043) (lf 53331750363153) (lf 3359023) (lf 811043))) (node (node (lf 13356032135) (lf 97318524477583) (lf 1810525) (lf 3473785)) (node (lf 11879456911) (lf 12416639129) (lf 136904835915977) (lf 10469916700)) (node (lf 50031738724379) (lf 1663051) (lf 1711438234930479196) (lf 933946)) (node (lf 1368103) (lf 132505178546321) (lf 3506491) (lf 1368103))) (node (node (lf 11476787339) (lf 16174686383) (lf 6510338139) (lf 3539327)) (node (lf 14161240211) (lf 12684992669) (lf 7584194605) (lf 11677319203)) (node (lf 10478164998020038606860) (lf 7315496973) (lf 3227907) (lf 13825253454)) (node (lf 8486285992611741450374) (lf 6241820755) (lf 3457359) (lf 8486285992611741450374))) (node (node (lf 1171471) (lf 4094107701) (lf 123709823844560) (lf 136349106503696)) (node (lf 30238247673863) (lf 1646787) (lf 132506990739632) (lf 16644333688)) (node (lf 15100797085) (lf 114912858267791) (lf 3522841) (lf 131956428636256)) (node (lf 10994520700901422022666) (lf 14497235142) (lf 3408225) (lf 10994520700901422022666)))) (node (node (node (lf 1105927) (lf 15906218125) (lf 14564270233) (lf 3506545)) (node (lf 96217938911367) (lf 101167352135846) (lf 127558852821190) (lf 10940022812)) (node (lf 48932092846101) (lf 5973286983) (lf 13872528070710125199416) (lf 131953610063926)) (node (lf 1859747) (lf 123709085573325) (lf 3506479) (lf 1859747))) (node (node (lf 900812294115631238) (lf 96768768688270) (lf 53332555816989) (lf 3375485)) (node (lf 7674638247921714299016) (lf 16711622825) (lf 8855486620552901755048) (lf 100066161770526)) (node (lf 50029859659787) (lf 12175256454401242972170) (lf 1711431637323710524) (lf 1597530)) (node (lf 56628003266567) (lf 8855446076609906966672) (lf 3178821) (lf 56628003266567))) (node (node (lf 13624500363) (lf 132503030833297) (lf 6376087583) (lf 9663963152)) (node (lf 15944596496403) (lf 1548465) (lf 15906480301) (lf 1335354)) (node (lf 1288046537603203086) (lf 14832771277) (lf 3482023) (lf 13825359950)) (node (lf 3825606697) (lf 7852433429) (lf 3162451) (lf 3825606697))) (node (node (lf 43432789811215) (lf 12685058227) (lf 827491) (lf 10939990040)) (node (lf 10671562903) (lf 1876169) (lf 64329148424243) (lf 11677679662)) (node (lf 1843359) (lf 114363102445710) (lf 3359007) (lf 16107044965)) (node (lf 11745452171) (lf 1777753) (lf 3539297) (lf 11745452171))))) (node (node (node (node (lf 9518817198302440800262) (lf 4094042157) (lf 53332287234073) (lf 3408231)) (node (lf 43432789794823) (lf 16443220149) (lf 1908965) (lf 13087473688)) (node (lf 12282159251) (lf 1630279) (lf 2007157) (lf 131953073193006)) (node (lf 1253521) (lf 44535523123217) (lf 3522847) (lf 16644874360))) (node (node (lf 79187223900077411688054791) (lf 25841409253391) (lf 136903761928345) (lf 3473779)) (node (lf 7600842271574581174410) (lf 66524279136297) (lf 66528037642343) (lf 113260167282716)) (node (lf 14563877015) (lf 14564270279) (lf 136904835801273) (lf 13825065018)) (node (lf 1417385) (lf 114912858284177) (lf 3473719) (lf 1417385))) (node (node (lf 1812062219) (lf 26941189333009) (lf 6510321693) (lf 3539325)) (node (lf 10403094675) (lf 1414163272302936090) (lf 15906463915) (lf 123155906297886)) (node (lf 86871888846994) (lf 1679437) (lf 1056865) (lf 16107044931)) (node (lf 100616656707719) (lf 63228026183699) (lf 3342661) (lf 100616656707719))) (node (node (lf 42333143965709) (lf 1466419) (lf 12987084341976450695256) (lf 113259361976336)) (node (lf 954862087250813074) (lf 680003) (lf 13577380161132188991536) (lf 1335386)) (node (lf 10551960965571011592206) (lf 1695823) (lf 3244301) (lf 15435874394)) (node (lf 12416589993) (lf 16443449557) (lf 3440987) (lf 12416589993)))) (node (node (node (lf 1597575) (lf 12684992683) (lf 15101272277) (lf 3309933)) (node (lf 113809185431691) (lf 31339772698647) (lf 1612345848116297798) (lf 10201374744)) (node (lf 12282159239) (lf 13893181639) (lf 8121131061) (lf 12214362166)) (node (lf 319523) (lf 62128917192781) (lf 3211559) (lf 16107061360))) (node (node (lf 13355835527) (lf 1360112928808026126) (lf 12765570287955625000986) (lf 3375481)) (node (lf 10035389090457605750796) (lf 12416639157) (lf 66528037642281) (lf 15369207836)) (node (lf 32437673631771) (lf 14027399305) (lf 136904768684216) (lf 1876026)) (node (lf 1876141) (lf 132506252353741) (lf 3391803) (lf 1876141))) (node (node (lf 5033517067) (lf 11879702697) (lf 123160135106716) (lf 3441023)) (node (lf 12013723795) (lf 4094074909) (lf 129757540335786) (lf 131951999451166)) (node (lf 1286173) (lf 7315529805) (lf 3162371) (lf 16644595832)) (node (lf 127005338427527) (lf 116562394103954) (lf 3244363) (lf 127005338427527))) (node (node (lf 774704907479523466) (lf 98968060313746) (lf 15101305049) (lf 126453501706256)) (node (lf 30238247673875) (lf 1728707) (lf 132507057660081) (lf 16107044899)) (node (lf 87421510402190) (lf 12322848423588720590862) (lf 3522833) (lf 15033213024)) (node (lf 32438747504683) (lf 14564352151) (lf 3211615) (lf 32438747504683)))) (node (node (node (lf 1335443) (lf 15906250925) (lf 16711950553) (lf 3441009)) (node (lf 96217938911371) (lf 1396146124410372118) (lf 128108608643239) (lf 10201481240)) (node (lf 31337759301641) (lf 15503777927) (lf 134705476960436) (lf 123157516910646)) (node (lf 1368227) (lf 62127843385361) (lf 3408175) (lf 1368227))) (node (node (lf 13745036271623) (lf 96218744414351) (lf 53332555817045) (lf 3539321)) (node (lf 14026940559) (lf 16711622839) (lf 136904835915945) (lf 136349911810076)) (node (lf 32437673615379) (lf 50033081294923) (lf 1711438234930479164) (lf 16643981370)) (node (lf 30239724216359) (lf 132506252353681) (lf 3522875) (lf 30239724216359))) (node (node (lf 13624270987) (lf 132503030849681) (lf 6510338127) (lf 83572547584016)) (node (lf 14161436819) (lf 103915929829532) (lf 13429734148748914294828) (lf 11678277678)) (node (lf 8117414155484147122316) (lf 14027432139) (lf 3293443) (lf 15369617486)) (node (lf 8486322021408760414342) (lf 7852433491) (lf 3490127) (lf 8486322021408760414342))) (node (node (lf 17043571204107) (lf 7852204085) (lf 1859683) (lf 85772107743256)) (node (lf 30238650327059) (lf 1679555) (lf 132506990543024) (lf 11677417518)) (node (lf 10671562897) (lf 113813078204559) (lf 3391773) (lf 15033319520)) (node (lf 96218878664843) (lf 14497235094) (lf 3440993) (lf 96218878664843)))) (node (node (node (lf 1543626759) (lf 8707709976289488486540) (lf 16711884953) (lf 3539313)) (node (lf 113810124955783) (lf 101167352135830) (lf 127558852821158) (lf 95667980976156)) (node (lf 10330573011789929414664) (lf 5973352521) (lf 13872528070710125068344) (lf 12214747190)) (node (lf 434221) (lf 132505178595533) (lf 3522863) (lf 434221))) (node (node (lf 900812294652502150) (lf 96768768655502) (lf 6241869909) (lf 3391869)) (node (lf 1543675923) (lf 16711622809) (lf 9150634525732254580904) (lf 10603675678)) (node (lf 50031738740763) (lf 13893214411) (lf 1056863) (lf 15033172035)) (node (lf 56628540137479) (lf 8855446076609906933904) (lf 3195205) (lf 56628540137479))) (node (node (lf 7453250302387237781643) (lf 11879653521) (lf 6375989279) (lf 95667175669776)) (node (lf 29139004497941) (lf 1515697) (lf 1080994217999302828) (lf 1597603)) (node (lf 10551960965571011592206) (lf 15906513101) (lf 3514795) (lf 136353267253326)) (node (lf 7046897705) (lf 14564368595) (lf 3342675) (lf 7046897705))) (node (node (lf 43433863553039) (lf 12148170901) (lf 860261) (lf 95667712540696)) (node (lf 10268893319) (lf 1745101) (lf 1666395641519816786) (lf 123156980039726)) (node (lf 10537345169) (lf 113813011087502) (lf 3408159) (lf 16108003440)) (node (lf 783720904639398026) (lf 66526963769429) (lf 3162467) (lf 783720904639398026))))) (node (node (node (node (lf 1138823) (lf 7315365933) (lf 66526963769369) (lf 3424615)) (node (lf 43433863667727) (lf 16443154581) (lf 1941733) (lf 113259898847256)) (node (lf 100615985488007) (lf 56630151028807) (lf 8121131123) (lf 11677876270)) (node (lf 1843353) (lf 62128917192783) (lf 3178789) (lf 131956831289446))) (node (node (lf 9597689991) (lf 1360113478899417126) (lf 9150593986187708924056) (lf 3539315)) (node (lf 7600842271574581174406) (lf 66524279136281) (lf 62129454243913) (lf 10469720092)) (node (lf 14564139161) (lf 15638012103) (lf 136905574121688) (lf 737338)) (node (lf 1482921) (lf 132506252353743) (lf 3506487) (lf 1482921))) (node (node (lf 2885804043) (lf 62125695688721) (lf 6241820701) (lf 3359103)) (node (lf 12013707411) (lf 1414162721943142426) (lf 1859787) (lf 10604027934)) (node (lf 86871888846986) (lf 5436448843) (lf 8658034801) (lf 16107724912)) (node (lf 127005875314855) (lf 12470404363979179180050) (lf 3211591) (lf 127005875314855))) (node (node (lf 9887797121270329483274) (lf 63225878470707) (lf 12987084341976450695248) (lf 9664413712)) (node (lf 954862087519248530) (lf 811075) (lf 13577380161132188794928) (lf 15033172003)) (node (lf 10671579287) (lf 44535523139655) (lf 3244303) (lf 16107044954)) (node (lf 15637815465) (lf 16443482325) (lf 3473755) (lf 15637815465)))) (node (node (node (lf 1204363) (lf 15906218155) (lf 16711885013) (lf 3285391)) (node (lf 113809185431687) (lf 1396146674501828646) (lf 1612345848116297766) (lf 15369175064)) (node (lf 6715326495144419672198) (lf 15503794375) (lf 112434528969722038816768052) (lf 13087719478)) (node (lf 352291) (lf 53331750395921) (lf 3244331) (lf 136355548954736))) (node (node (lf 11208417415) (lf 97318524510375) (lf 12765570287955624935450) (lf 3424633)) (node (lf 10035389090457605750792) (lf 136901614297269) (lf 136905372803303) (lf 126454307012636)) (node (lf 50029859676187) (lf 15638143177) (lf 8658002013) (lf 15435874362)) (node (lf 1876149) (lf 132505178579089) (lf 3440955) (lf 1876149))) (node (node (lf 9597722763) (lf 132503030849705) (lf 123160135041180) (lf 3473791)) (node (lf 14161207443) (lf 4094009373) (lf 1941613) (lf 10604134430)) (node (lf 10478164980977407000588) (lf 5436448781) (lf 3187075) (lf 13825163342)) (node (lf 127005875298439) (lf 1744981) (lf 3342667) (lf 127005875298439))) (node (node (lf 918820095555379338) (lf 1482805) (lf 15101305041) (lf 131951059927056)) (node (lf 17044108140551) (lf 1859779) (lf 132506789224625) (lf 16107462768)) (node (lf 10671595665) (lf 114912858300615) (lf 3211543) (lf 15369764960)) (node (lf 32438747488267) (lf 14564253847) (lf 3318163) (lf 32438747488267)))) (node (node (node (lf 1597587) (lf 12684992653) (lf 15101272217) (lf 3457393)) (node (lf 113810124955787) (lf 101717107859607) (lf 128108608413863) (lf 136349643374616)) (node (lf 48929945346057) (lf 8486430125394151096454) (lf 2039929) (lf 12214640694)) (node (lf 1400995) (lf 62128917192721) (lf 3440943) (lf 1400995))) (node (node (lf 22541666230281) (lf 792729753094504590) (lf 53332555817037) (lf 3187075)) (node (lf 14026940557) (lf 136901614297241) (lf 136905372803273) (lf 10940039198)) (node (lf 50029859659795) (lf 50033081278475) (lf 1711438234930348092) (lf 13826023502)) (node (lf 56628003282983) (lf 8265082710607389065360) (lf 3350935) (lf 56628003282983))) (node (node (lf 11476885643) (lf 11879686289) (lf 6510338079) (lf 85771570872336)) (node (lf 7748434236364146507923) (lf 12685090993) (lf 16175177933) (lf 12214255651)) (node (lf 1302559) (lf 14832738507) (lf 3326211) (lf 126457662455886)) (node (lf 8486322024707295297670) (lf 6241853525) (lf 3178833) (lf 8486322024707295297670))) (node (node (lf 43431850270727) (lf 7852171285) (lf 13060754226330580041762) (lf 86871619387416)) (node (lf 30238650327047) (lf 1679561) (lf 132506722107568) (lf 13087653934)) (node (lf 1302681) (lf 114363102478534) (lf 3490077) (lf 136354475212896)) (node (lf 11745468587) (lf 14497136790) (lf 3490145) (lf 11745468587)))) (node (node (node (lf 2617368583) (lf 1433647) (lf 136904298930389) (lf 3359091)) (node (lf 113811198828687) (lf 101167352037526) (lf 127558852591782) (lf 100066027552796)) (node (lf 10330573028832560988180) (lf 7047094345) (lf 13872528070709319761976) (lf 136351656640566)) (node (lf 10773348927599370633250) (lf 114912858316945) (lf 3359031) (lf 10773348927599370633250))) (node (node (lf 1138699) (lf 96218677297294) (lf 6241869853) (lf 3416479)) (node (lf 1812127763) (lf 32439015923739) (lf 9150666052578913616040) (lf 13087522846)) (node (lf 50031738707979) (lf 113813212455051) (lf 25636634718) (lf 15033983072)) (node (lf 88859811084653856798556166) (lf 8855446076609772716176) (lf 3227973) (lf 88859811084653856798556166))) (node (node (lf 1155085) (lf 16174686377) (lf 12913153249393756454942) (lf 100065222246416)) (node (lf 46731190542357) (lf 12617973936) (lf 1974385) (lf 13825064995)) (node (lf 1288081172555055126) (lf 14027432077) (lf 3547567) (lf 15033172058)) (node (lf 11879653543) (lf 14832804051) (lf 3277145) (lf 11879653543))) (node (node (lf 25840603750411) (lf 16443154611) (lf 893029) (lf 100065759117336)) (node (lf 12282175639) (lf 1876173) (lf 1666395641519816754) (lf 11677769774)) (node (lf 1286297) (lf 1712209) (lf 3440927) (lf 933989)) (node (lf 3288703019) (lf 53332287332377) (lf 3309923) (lf 3288703019))))) (node (node (node (node (lf 1204359) (lf 7315234829) (lf 66526426767385) (lf 3457383)) (node (lf 81605370723237347941498886) (lf 9002857885867424759956) (lf 2007269) (lf 10201284632)) (node (lf 10671546503) (lf 56630151012359) (lf 66528306159669) (lf 136351119769646)) (node (lf 1843345) (lf 53331750412305) (lf 3195173) (lf 15435972710))) (node (node (lf 10134610055) (lf 1360113478899417102) (lf 51133398212635) (lf 3309941)) (node (lf 1187857) (lf 66524279119897) (lf 62129454243881) (lf 123155772080156)) (node (lf 7969822186296669536392) (lf 14564335817) (lf 136905574121656) (lf 15033172026)) (node (lf 1876137) (lf 123709085573265) (lf 3522871) (lf 1876137))) (node (node (lf 2885902347) (lf 11879702701) (lf 123709890928797) (lf 3383707)) (node (lf 14161191059) (lf 1548349) (lf 1859755) (lf 15369224222)) (node (lf 85772310036618) (lf 6241755211) (lf 8658034785) (lf 933955)) (node (lf 100617059360903) (lf 12470512450370236071954) (lf 3539273) (lf 100617059360903))) (node (node (lf 95117487743115) (lf 63225878437907) (lf 12987084341976450662480) (lf 123154966773776)) (node (lf 1237015) (lf 1630403) (lf 13577380161131920359472) (lf 15033720928)) (node (lf 10671579279) (lf 12322848423588720623686) (lf 3457297) (lf 933978)) (node (lf 15637881001) (lf 9003002018649834406036) (lf 3490139) (lf 15637881001)))) (node (node (node (lf 1335435) (lf 12685025453) (lf 14564368537) (lf 3375473)) (node (lf 113810124972175) (lf 1396146674501828630) (lf 1612345848116068390) (lf 126454038577176)) (node (lf 1253401) (lf 15503843527) (lf 136905641074869) (lf 113261912113206)) (node (lf 417827) (lf 62128917192777) (lf 3309867) (lf 16643981426))) (node (node (lf 13355901063) (lf 97318524510351) (lf 12765570287405265141786) (lf 3449251)) (node (lf 114908697059465) (lf 12416639145) (lf 132506789404873) (lf 131951865233436)) (node (lf 50029725442067) (lf 14564270217) (lf 8657805373) (lf 16107044922)) (node (lf 1026919682631073954) (lf 132506252353737) (lf 3473723) (lf 1026919682631073954))) (node (node (lf 10403045515) (lf 11879702673) (lf 121510263619740) (lf 3506559)) (node (lf 12013756563) (lf 12685058205) (lf 7584194637) (lf 136350046027806)) (node (lf 10478164998020038606868) (lf 7315628109) (lf 3195139) (lf 123159127523406)) (node (lf 6715398561535624495238) (lf 5973385299) (lf 3359055) (lf 6715398561535624495238))) (node (node (lf 918828892453732493) (lf 3825639475) (lf 15101272273) (lf 9664610320)) (node (lf 30238650343447) (lf 11953940565911115726914) (lf 132506990739664) (lf 1335410)) (node (lf 1302685) (lf 114912858300559) (lf 3424537) (lf 126458870415456)) (node (lf 10994466657705893576714) (lf 14161600663) (lf 3375457) (lf 10994466657705893576714)))) (node (node (node (lf 873787397950750854) (lf 15906349229) (lf 16711885001) (lf 3482023)) (node (lf 113811198697611) (lf 100617327796375) (lf 127008828350631) (lf 86871887822876)) (node (lf 48932092846103) (lf 1646665) (lf 13872528070710125199448) (lf 15369420854)) (node (lf 1466531) (lf 101553901350691461298487368) (lf 3457327) (lf 1466531))) (node (node (lf 40133852274697) (lf 96768768688294) (lf 6510321755) (lf 3219847)) (node (lf 14027202705) (lf 16711622837) (lf 136905372803241) (lf 95668115193886)) (node (lf 32437673615371) (lf 12175202411205714526218) (lf 1711438234393477180) (lf 737347)) (node (lf 56628540203047) (lf 8855378520966094717072) (lf 3547567) (lf 56628540203047))) (node (node (lf 13624369291) (lf 16174686381) (lf 6376087631) (lf 86871082516496)) (node (lf 1220629) (lf 1548473) (lf 16175177901) (lf 475171)) (node (lf 17044242358287) (lf 15906480331) (lf 3449251) (lf 131955220676686)) (node (lf 3825541159) (lf 7852466261) (lf 3211601) (lf 3825541159))) (node (node (lf 25840603766799) (lf 12416622771) (lf 1035953273856082082) (lf 10200834072)) (node (lf 10256632912558071889926) (lf 1745097) (lf 1085497268139327664) (lf 113261375242286)) (node (lf 1302673) (lf 114363102478478) (lf 3522845) (lf 15436914790)) (node (lf 11611234443) (lf 14094483606) (lf 3514795) (lf 11611234443)))) (node (node (node (lf 4764852231) (lf 26941189349391) (lf 136903762026649) (lf 3391859)) (node (lf 6420178585566483398790) (lf 100617260679318) (lf 127008761233574) (lf 10469457948)) (node (lf 10330573028832560988168) (lf 99135754527527676485877768) (lf 136905641238745) (lf 548922)) (node (lf 1417379) (lf 123709085573321) (lf 3408183) (lf 1417379))) (node (node (lf 1006739467) (lf 1450033) (lf 6510321749) (lf 3441021)) (node (lf 3422740499) (lf 1414163272303001642) (lf 1941731) (lf 113260301500446)) (node (lf 87421711769747) (lf 13893197963) (lf 1056889) (lf 1876163)) (node (lf 88859811120682653817520134) (lf 1728595) (lf 3260741) (lf 88859811120682653817520134))) (node (node (lf 15944059559947) (lf 16174686353) (lf 1843297) (lf 9664151568)) (node (lf 117110136316053) (lf 581699) (lf 62129722695761) (lf 13825761358)) (node (lf 1288081172555055118) (lf 15906611405) (lf 3383707) (lf 827482)) (node (lf 12416524455) (lf 16443416787) (lf 3359067) (lf 12416524455))) (node (node (lf 43432789794827) (lf 12685090997) (lf 958565) (lf 10201022488)) (node (lf 100615985488019) (lf 1876181) (lf 1666395641519685682) (lf 15369355310)) (node (lf 1286289) (lf 53331750412365) (lf 3473695) (lf 1876082)) (node (lf 4094009387) (lf 66526426865689) (lf 3342691) (lf 4094009387))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e4633382450df5 0x122e16f82e50915 0x12360c581910919 0x18023c9c3270601) (w 0x191c2bc47958c8e 0x1e5e31785948af3 0x1e663b784a30ee9 0x1a423cdc4050d1d)) (q (w 0x1e763c68771080a 0xdda3cfc051013d 0x1e8e04887a1873a 0x1e263c4879b0edd) (w 0x184a3cdc62f0c59 0x1c9a3d2c62d0c5e 0xc9c21247a78276 0x106620c83008f53))) (q (q (w 0x17ca2c8c6470b21 0x145a2f9c62d0c5e 0x4ec396462d8946 0x15e42f747ab8ec6) (w 0x14f23d7c1610f5b 0x18aa2afc55f0c8a 0x191c32247b18c8e 0x1ed629e85ef0f67)) (q (w 0x191c2d447b788ce 0x19aa3dcc5ef0b53 0x16223ddc785072a 0xbbc0ce85c10bda) (w 0x1efe2ac86068f7b 0x18aa3e0c1df0535 0x1f0e29e87b38f66 0x12f23d8c7b10b39)))) (q (q (q (w 0x9c1bc47c583c2 0x1e4e1a987928f8f 0x191c30747c986f2 0xc023e6c6450f97) (w 0x160a1d1c39d0746 0x17dc2b445838aba 0x1d9421c86ae8ad3 0x1f46327853c8f9f)) (q (w 0x15fa3e9c5810ab6 0xa6a3eac5970c2e 0xe5423347d781ce 0x1f6e07d83f48fb3) (w 0xdea3eec13b02bd 0x115436047c98f92 0x116436147df88a2 0x1d8a3efc7df0eba))) (q (q (w 0x4240b547e1861e 0xc9424a84ba8fc7 0x1f9e19e83748fcb 0xd6c27847e98736) (w 0xc9c1fa47eb89ea 0x1f2c30047ed8642 0x1f2e1cd83008c03 0x5823f7c321062a)) (q (w 0x12b427847f181de 0x1fd62fb85f48fe7 0x174a2e8c6170ba1 0x155c2d045d38bee) (w 0x1fde3d684648aaf 0x177a3fcc45502b6 0x1fee2f785df8c8e 0x16aa3fec55b0b61))))) (q (q (q (q (w 0x20062bd87ff8c7a 0x5a3fec7fd0bcd 0x18e2371c7390dc6 0x1cf400b48038bbe) (w 0x1b6400b46e78dce 0xc3c1ba46d98e42 0x192e325853c900b 0x1d32207c40f0831)) (q (w 0x165a20cc6e3012a 0x2543a748078ab2 0x340a148098dce 0xe641804143828a) (w 0x1db42288760828b 0x1676323859c9017 0x186a406c5570af9 0x1932407c4e70aba))) (q (q (w 0x165e29e85970c2e 0x15742cd48118452 0x20560f982389027 0x160240bc63d0c75) (w 0x106c29448198ab6 0x207612381ae9037 0x166240fc09d0471 0x156e2c082290ab6)) (q (w 0x2072410c5b905dd 0x1144371481d8496 0x16442f748238dce 0xbac1fb45918452) (w 0x2740b5482585ce 0x20a612882dc904f 0xa4c16087ff0b3d 0x173e32385ce9057)))) (q (q (q (w 0xde2416c63d0bc1 0xc2c1bc482f861e 0xdac2e8857e9063 0x150c29f87749067) (w 0x16863cb85a0906b 0xa623cbc4130a55 0x27a41bc193032e 0x20e61bc837500a6)) (q (w 0x72440e82790531 0x72424e4837906e 0x20f60e4823c9077 0x20fe17382ed093d) (w 0x924279820d046d 0x11643b44841874a 0x128c24748438d9e 0x1b4c37a8016908b))) (q (q (w 0x1cd436f80168da7 0x39613d80e48dbf 0x211e11487d502c1 0xcec0fa84d90995) (w 0x21261e483f289b3 0x12ea0e8c19303a1 0x212e27984f10652 0x8ea426c27d04d5)) (q (w 0x1ab2427c1c10496 0x214639686c90256 0x16062c085f70c9d 0x149a327c7d302c1) (w 0x13d2429c483090e 0xef242ac327065a 0xde41bd832706a6 0x18562ac861490af)))))) (q (q (q (q (q (w 0x2166353843d0eb9 0x216e242835b09b5 0x217617b82fb0779 0x1872310c62f0c41) (w 0x6dc3b1461d8c8e 0x1874307485f8e22 0x218e315851c90c3 0x8aa3dcc7b908d1)) (q (w 0x115c3ae48658b42 0x18d42a548678e9e 0x674001858510d3 0x21b6202851a90d7) (w 0x1a22437c63d0c3d 0x180a438c175054a 0x1dd2301c61f0c7a 0x152c001461f90e2))) (q (q (w 0x205c308454b8a9a 0x21c601783788a9b 0x164a439c50509fd 0xb722d5c5ab0c7a) (w 0x21de12e887585a6 0x1d3243cc1a3034a 0x219e433845108a6 0xb1243dc3a10601)) (q (w 0x6dc115487d84ca 0x15762ae85b290ff 0x14ec22182c90a69 0x21b6152886c8b67) (w 0x11de0cc848108ed 0xb04440c5a90c71 0x15662ac85a29107 0x1a9c16488830a69)))) (q (q (q (w 0x994373813f10b2 0x4a43ef853b0e4e 0x221608386e69107 0x13c427983290769) (w 0x17ce2f9851c910f 0x914273488988d2 0x128c28e488b872a 0x223e1328500911b)) (q (w 0x8e2430c8610a01 0x8e2448c20b041e 0x1564303489383ba 0x181e13282c08ab3) (w 0x26c40484510831 0x1c9a20cc86706c6 0x13ba404c72508a2 0x11443b14895899a))) (q (q (w 0x18d42ec48978ede 0x128c44445d98b72 0x18d42e44889872a 0x22661d284708b93) (w 0xa6a446c53b1119 0x102c180489b84c6 0x22761fb83f30616 0x227e208830b07e9)) (q (w 0xf74238836d07e9 0x227c44e830107b6 0x181631786049143 0xdea3e0c7c103a1) (w 0xc41fb48a3861e 0xf8418048a5805a 0x22a604e8376914f 0xfd2455c30b06e9))))) (q (q (q (q (w 0x12ea456c02d0062 0x22be27784f303ca 0x22c620584110601 0x892459c31107ed) (w 0xc022d0c2910b42 0xf7418048b58842 0x14ac1408512916f 0xdb41f848b98a4a)) (q (w 0x123c2ac82909177 0x128428185248ab3 0x183c31c84e30a62 0x79c25c48bd8a76) (w 0x123a0f3c5250a52 0x180629d84e70c02 0x51245fc1f90479 0x2741bd4145873e))) (q (q (w 0x230e1d283749183 0xa7a2cdc80f0b35 0x19e400b47c18f82 0x21a42dc46798d06) (w 0xcc2dcc2ef0006 0x47c06e80d9006e 0xebc180480f823a 0x112c17d844c90d3)) (q (w 0x11362fb86188897 0x118a30cc40f0fb5 0xb2416147db8f5a 0x125e24b8476918b) (w 0xa6a463c2ab1039 0x207446388c984d2 0x231e31e857a903b 0x1ece29e87b30a35)))) (q (q (q (w 0x1ed423148cb8a0a 0x233e4168648919b 0x150c21b853d0852 0xcd42dc48d188a2) (w 0x20340b043338666 0x974278480d851e 0x235625684f491a7 0x178246bc13b02b9)) (q (w 0x10b446b85e1918e 0x107445a48c78276 0x21a61d58868916b 0x132a46cc2db0a55) (w 0xc9c3c9830106b6 0x23763d6846691b7 0xfda46fc12b02b9 0x10dc21648e1861e))) (q (q (w 0x224e449823c91c7 0x23961bc80291071 0x239e02b804f06ed 0x23a621587fb08c5) (w 0x160629e858102bd 0xcdc2aa85b50b99 0x11342fa48eb8006 0x17d63e9815c889b)) (q (w 0x119a46ec8dd02b9 0x7740e848ed8702 0x23c6324853c91df 0x2332479c4431199) (w 0x18f432448f5886e 0x14c431dc53d0c76 0x37e06f81268c93 0x5aa2e1c5c305dd))))))) (q (q (q (q (q (q (w 0x2541bd48f7812a 0x23ee2ae865091f3 0x14da47ec53d058a 0xb2416088819102) (w 0x169e2db85a691ff 0x24061f8802f07e5 0xdd2481c37d06e9 0x1462482c3770056)) (q (w 0xb2416049078542 0x242e2d382929213 0x2436480831507e1 0x11c2487c41303cd) (w 0x1f0c31649118826 0xa6c01681d09227 0xd6c23849158532 0x5e435b491786be))) (q (q (w 0x1f363e6853c9233 0x14aa48dc0cd0535 0x2476259849b03be 0x127a2dec5bd05dd) (w 0x14923e2c4990f8a 0x17bc232491f895a 0x191629e86450c8e 0x78425c4647886e)) (q (w 0x248e09d842c9243 0xbba06ac28501a9 0x104c48642858b82 0x17662ec82ee8b83) (w 0x14f22f3c5f70bcd 0x23e247dc2c111f6 0xb1c16e48f9867e 0x14f4467842a924b)))) (q (q (q (w 0x249e0f488c4919f 0x13ba494c30f07e1 0x1e40af492b895a 0x1e4419815e925b) (w 0x24be15985289067 0x39223bc2ed08ed 0xb9c24b40e5818a 0x9ae0cb826a892f)) (q (w 0x7520e7c193039d 0x121c28941d58326 0xf2e17583ca8a27 0xd020fdc19503f5) (w 0x64c0e9434185d2 0x1f9624187e483a7 0x144218ac2e70629 0xba43c94511890e))) (q (q (w 0x12e624184b88f27 0x136a25ec4830979 0x120c25d44db890a 0x21360cb884c8977) (w 0x7ba20cc4190fbd 0x151431641ef831a 0xce617083388c5b 0x7c219bc2e1066d)) (q (w 0x11fc28641f1831a 0x134e23e84d28a1b 0xf1a1e2c2e30789 0x62c0df43c785c6) (w 0x6f60c581bc837f 0x11d216fc2df0611 0x11543f843098322 0x1fc62a3886c88eb))))) (q (q (q (q (w 0x22fa436c45911ad 0x114447140938126 0x1f662a487d891af 0x20da3f7c2e70fdd) (w 0x4c40e42d585aa 0x20de17088ea903b 0xcca44ec8251139 0x114447a433385c2)) (q (w 0x237622a88dc91c7 0x20ca474c45111d1 0x2094450483388b6 0x22262a488889143) (w 0xa2a9c5530005 0x153c00145558aaa 0xe2a880028a9f 0x672011c5610045))) (q (q (w 0x161c0ce45518b0a 0x6762c4819c8ac3 0xbba2c2c5bb05dd 0x171c18f42ef8b7e) (w 0x11762f5845c863f 0x14f22c3c6510a79 0x18f42b9453d8c9a 0x15be317856e8ae7)) (q (w 0x159a011c62f0045 0x17dc2ba45678c2e 0x15ae2db856a8aeb 0x15da2b8c5b70ae1) (w 0x18d42fd45778b6e 0x153e31b854e8b13 0x16122b0c6370ac1 0x18a400145858c6e)))) (q (q (q (w 0x16de31485bc8007 0x154a177c60d05dd 0x17b414245538bda 0x15562da8554850b) (w 0x5a0c9c193002d 0x66400b41a18342 0x6560ca80168333 0x5a0cbc197002d)) (q (w 0x1ad400b419f833e 0x16ee37480168b6b 0x5a2dec6ef002d 0x1a6400b45bf8dda) (w 0x5e37880168b8f 0x6ba004c009035d 0x4c0d7400f801e 0x6be36d81ae8027))) (q (q (w 0xc2623c82e50611 0x6622f5c1e10fc9 0x1cfc0d7419985da 0x16d635e85b4835f) (w 0x16f22ddc7410b75 0x1d142df45bd8e92 0x171e35085c68b7f 0x231a00bc74b002d)) (q (w 0x150c47145ed88b2 0x17ee14380128bef 0x21b2306c1311211 0x65a30bc61b0b06) (w 0x2462314c00f0012 0x20b4478462f88b2 0x18de1af84f28c6b 0x1f0231ec31b0f79)))))) (q (q (q (q (q (w 0x1b4a326c007019a 0x194600780130012 0x1a6625081b10939 0x10b2350c007028d) (w 0xa8449246358c6a 0x1b6e0ee82988d6b 0x1ba629f84130e0d 0x1d603a830706d5)) (q (w 0x10b4376c3c30665 0x10aa377c4570856 0xae432846f19006 0x14d239fc6ff056e) (w 0x1bc616481310de2 0x14623a0c63b0a69 0x13e421547e5854a 0x20b4401c5350c1a))) (q (q (w 0x157c47886390ffe 0x13ca463c1310592 0x1cfc16d88e389ae 0x23d627c853491d7) (w 0x1f5a484c0e707e9 0x4b42c047d784c6 0x246635b869b00f2 0x249626982850c15)) (q (w 0x5e448c4931840a 0x18bc37c49198302 0x1bc621e86f08c5f 0x133e26884cf0f79) (w 0x13c2499c3bf07e5 0x140c294493589ae 0x10f446349378542 0x200a49cc1810d36)))) (q (q (q (w 0x1bca401c43d0262 0x24e637c87051272 0x24e249dc2b30a55 0x10f4215462f8c5e) (w 0x34c3264939825a 0x178e31085e28c9b 0x15c63198571101d 0xfda49ec30307ed)) (q (w 0x1bfc328493f8056 0xf1e2ec83c68ca3 0x19422ecc3850c89 0x5f433d425984b2) (w 0x119c21c84050d36 0xe143e887f508ca 0x3341e549418e0e 0xc344a1c3f507e2))) (q (q (w 0x14d410284d2928b 0x6c37744d38a62 0x1adc09685f502be 0x196c0bd81730d36) (w 0x1b4437e8465070e 0x10041fd84050cf6 0x1f443fa85e71032 0x128444a417b8e0e)) (q (w 0x1e6c28285170a62 0xdf447888170c96 0x5ec3e887f508c2 0x10dc4a087030e0e) (w 0xca4278417b8e0a 0x5ec37c467b89e6 0xa1430584d282f7 0x396072812689a7))))) (q (q (q (q (w 0x182e24f83250935 0x2256073858302b9 0x572189c31307e9 0x33c14d47f78fee) (w 0xbdc19089429283 0x251617b89448643 0x13fa4a3c0e71265 0x246437c4949877e)) (q (w 0x1bec48cc1870cb6 0x98c4a4417b82f6 0x252e18484fa9293 0xb724a6c10707e9) (w 0x404369494f8566 0x126401881ce8da7 0x9dc13549518936 0x7344a9c29f053a))) (q (q (w 0x105c1fa4955820a 0x1b4c1f9430d861a 0xf6c3c946d39202 0x78c12c83b492af) (w 0xc0212cc4f109de 0xc4a4acc417081a 0x107c180495b8216 0xf9445c441f8846)) (q (w 0x2576256891f0847 0x257e17b84b51171 0x13ba4b0c3f908c5 0xe143db496389aa) (w 0x259e15d852a92cb 0x456056811502c1 0x25a617b83291171 0x123a4b5c38508c9)))) (q (q (q (w 0xa0c289496d8942 0x135c48e865092df 0x143c17d8259097e 0x12b448f88b90a56) (w 0x191c37c42598dfe 0x251412c8703070a 0x96637d817b06c6 0x191c1c3816d0cb5)) (q (w 0x1c14463869b0d6e 0x24320b6c6f9086e 0xe141df870312be 0x5b409d86470856) (w 0x1bcc12c87d10bce 0xd8c37f86f5086e 0x5b637d86f902f6 0x244212cc2b90a55))) (q (q (w 0x5b2323c35306aa 0x694289416d9232 0xf0437649198972 0x24761fc85f68ddb) (w 0x25c637d86f902da 0x157c2f784630df5 0x21a44b1497387f2 0x5b4209897092c7)) (q (w 0x3bc0ae416d82f6 0x1f363e684e682f7 0x1ada4b8c1570855 0xb24401497582de) (w 0x25de26a83009007 0x1ada4bcc30f0931 0x1b4e09d83bf0da6 0xddc03887dd12e9)))))))) (q (q (q (q (q (q (q (w 0x235a4bac16d0dee 0xcc419f88d10da6 0x1bcc463869b12ea 0x179c40c816d0dee) (w 0x14a20b6c7050fa2 0x1cfc32886d38a1e 0x1f1c1fa465184ae 0x22c1bd47c78622)) (q (w 0x25d61ef8300918f 0x25cc0b6837d0c89 0x172419b416d8df6 0x5b437c49739042) (w 0x134c1a5846482db 0xc2c4a144d38a62 0x141429a497b85ee 0xa14313850c92fb))) (q (q (w 0x189e19283748a1b 0xfca4bfc33f06ed 0xcec3d049818206 0x20141ab84ee8f43) (w 0xdd24c1c39b095a 0xe6c43d49858676 0xe861d088aa930f 0x22da455c33106f5)) (q (w 0x12b44bc48b786aa 0x5b421b86f89313 0xf6c1e5416d8df6 0x263620683ca9317) (w 0xc3c1fa80cd1251 0x34406488e0931f 0x126419687c48193 0xd5e1ab83749323)))) (q (q (q (w 0x5b2226c44d09cd 0x1ff4161416d8c5e 0x1ff620884708c5f 0x23924c9c2630531) (w 0x150c37d499582f2 0x1ba6374816c932f 0x132c3ff89270de5 0xd54096892d0af6)) (q (w 0x60418086b70d36 0x1ba4238865102f2 0x1bd4279825f0cb6 0x12dc37b86f90dfe) (w 0x12b425a899708ee 0x1504381853f0e0e 0xf742e046f382da 0x1ba423889170602))) (q (q (w 0x1bd425684b50de6 0x150438189970dfe 0x1bce0b6853f0e0e 0x13d412b873f0f2d) (w 0x150438189970de6 0x1bce0b6853f0e0e 0xc1c182882d0ddd 0x4b449688330af6)) (q (w 0x60435b869b087a 0x1c0436886fd02f2 0xdf437b86f9095a 0x1bfc37a8869079a) (w 0xecc32d853f0e0e 0x1c0c4cb86f30e0a 0x24d232dc16d0a82 0x14ac15c873f0ca2))))) (q (q (q (q (w 0x1c1c20e85410e06 0x21a432d816d0a7e 0x1bd42a087030de6 0x196e0b689970dfe) (w 0xb0a34dc0ef1019 0x150c0b646d18aba 0x1bbc37486fa8ddf 0xddc3cf84ca8dd3)) (q (w 0x19442278355120a 0x23ac294465189e6 0x194448b844f07ca 0x1c1c25684b708ee) (w 0x5e40c388990a7e 0x1c0c1d286e90302 0x1bec0b6865b0a82 0x236427a46518dde))) (q (q (w 0x1ba429f87070ca2 0x196c2a08703074a 0x5b637786fb02da 0x22d2328c2651055) (w 0x8fc16e465b8732 0x1bbe1f185128dd3 0xa0c29346f38a4e 0x1bde098842a8deb)) (q (w 0x1bf601680cd0325 0x1f2237fc2c90a6d 0x22cc18883f507b6 0x12a425584ce8e03) (w 0x4cc09b85548e07 0x4d409c85528e7f 0x11242238300901b 0x1e8a46cc4711067)))) (q (q (q (w 0x94c11c47a38676 0x23ae275823884a7 0xdea493c2490471 0x74c11e4997812e) (w 0x258c45a49999126 0x1304279499b883a 0x267e26a88b0933b 0x74a4d0c09d06f1)) (q (w 0x12b424e49a383c2 0x4b422c815e934b 0x26a604f8376934f 0x236188808d06f1) (w 0x14924d5c1b10451 0x24640f344238846 0x204c4d549199172 0x26b626684e49357))) (q (q (w 0x26be1f886fd07e9 0x20764cc881d0471 0x224d8c4ed0471 0x166c11449b38572) (w 0xdd41d087ca8b37 0x1f2e1a983b48743 0x26d63ef809d10cd 0xfd24dbc16f0d4d)) (q (w 0xc4445989b99316 0x26f606581969377 0x1f7a4dfc25110b9 0xacc21249c1820e) (w 0x4a092c12505f6 0x149a4e1c4f1041a 0x1e6416d829b109a 0x8fc3b884b90c02)))))) (q (q (q (q (q (w 0x125c27584ca938b 0xc0c0d8837d138a 0x224c18781d3112e 0x24c3f688c10472) (w 0x34473805700aa 0x1f7c0b58867000a 0xb6c14d44eb936a 0x64c06480cf1332)) (q (w 0x13ac0b588670e7a 0x27164da87df0472 0xde44abc95707e9 0xc4445988c1138f) (w 0x217426088d29393 0x27360bb87de9397 0x21744e584c11095 0x1db420685eb139a))) (q (q (w 0x9d406e84ce9397 0x14d429b84a7094a 0x15d431c848f029e 0x16bc2d885a90f7e) (w 0x1a2442c82c90586 0x1cec3ef853b02ea 0x1dc435386e50ed6 0x4a439389cb0fde)) (q (w 0x8b40f4813f0362 0xfcc0648897138a 0x64c06883f70606 0x1cf4275876d1392) (w 0x219c4da87df02d6 0x272e2648376894f 0x219c4e489c5094e 0x129e3ef876d136a)))) (q (q (q (w 0x92c16c82db0bf5 0x1c4c3b988830a06 0x33c0618209053e 0x129c373823b047a) (w 0x1f7c0b584eb1392 0x30e43389b50eda 0x139c30d855d1189 0x12e43b8852b0f32)) (q (w 0x4c4125825105b6 0x8fc3ae853b0d4e 0xfb4185830f03d2 0x164454837d1182) (w 0x404373823d0476 0x219c39380c31382 0x1f7c0b789b50fbe 0x129e0b787de8413))) (q (q (w 0x20ac275c2650ee5 0x129c353875d0262 0x42438982090362 0x1f7c39380c301ce) (w 0x1c9c25386a70592 0xfcc19183148187 0x2564294420987ee 0x17ee2028888894f)) (q (w 0x8f2444c1c90539 0x2302462c1950326 0x27224dac2e705d2 0x20724e0c09d020e) (w 0x15c37180c90992 0x1d844e0809d02d6 0x1f7c43380c308a2 0xaac4e183bc938b))))) (q (q (q (q (w 0x4944ac84bb02ee 0xa7c14d81c1045a 0xfcc40e830b136a 0x1b8c0b580cf01a2) (w 0x271445488c1061e 0x30c22887611382 0x4963ef8867013a 0x1d9c43e84430f71)) (q (w 0x20740f481250e22 0xc3c39281290a76 0x2714454837d1182 0xfcc1fc813f0d4a) (w 0x1d844e086e301a2 0x1f7c433809d02d6 0x1092092c0c308a2 0x94442e84b90a4e))) (q (q (w 0x1802116c0b705b6 0xe6c3b487650946 0x2134116840f0836 0xc0c4da82db0536) (w 0x341be830b0fc2 0x230418789991126 0x30c22887611382 0x8e411f823d0362)) (q (w 0x22a40b5812500aa 0x1f7c433809d138a 0x344df83ca845b 0x27144548239016e) (w 0x2740b5812500aa 0x8b41f987df10ce 0x74c18788c0824b 0x8ec11c81df00b2)))) (q (q (q (w 0x1644cc422d813a 0x1ee61bc8377061e 0xa9420285711119 0x12e41a1852b0ed2) (w 0x94435283bd0eca 0xfb416d816f0496 0x266402c88c10616 0x1cdc370875f112e)) (q (w 0x1c4407c868701ce 0x1ee405b8665007a 0x49408481010dc6 0x219c04e87611382) (w 0x15c606184510fbe 0x9441de88570641 0x27408487b9016e 0x15c418788c1067a))) (q (q (w 0x270409281010dc6 0x1f7c06184510ec2 0x5bc43a432190ce 0x230418781d3034a) (w 0x8e411681f300b2 0x42404e83210476 0x270409281010dc6 0x219c06184510ec2)) (q (w 0x40437140c38fbe 0x7840e74125820e 0xb020e7c499093e 0xf6c1fa422d89d6) (w 0x127a190c3111166 0x110c47f44eb861e 0x14ec13284cb099a 0x77c135829a8ae3))))))) (q (q (q (q (q (q (w 0x1ee64a981d1034a 0xc3c23b85710e22 0x15c02a812906f6 0x114439281410d4a) (w 0x1f7c06181651046 0x9140bb86648ae3 0x11442b88766903b 0x1f7c0bb87908ae3)) (q (w 0x2204116487d8186 0x1ee42658713099a 0x14ec42c82c908ee 0x1540b281290186) (w 0x1c9c0a086a700ae 0x21aa0a0c8230fbe 0x502116c1b9036a 0x208c02b85711146))) (q (q (w 0x53c088828c80af 0x106c2ba85570d12 0x20ac3ba85b10b5a 0x220c13285050c1a) (w 0x4a421e82c90ee6 0x1d743ef816507e6 0x1c4c06186fb036e 0x30c3e088970d4e)) (q (w 0x1ef2088c7df02ca 0xd34103831d03b6 0x14d429b827507b2 0x53c0a88469051a) (w 0x1fd42ab8639091e 0x16b42d487bf0aea 0x99416085af0b62 0x14ec22182c90ece)))) (q (q (q (w 0x1cdc370875f0252 0x30c22886f9036e 0x44422886a50e22 0xfdc1f9830307f2) (w 0x33c06888970f82 0x340648809027e 0x1f7c0b280c300ae 0x3260b786a480af)) (q (w 0x15c412880b0e01 0x197a02bc7df02ca 0x86403740cf848a 0x16c26580b506ba) (w 0x7a423b833f06ee 0x12242d18807044a 0x30c37d81b710fa 0x15c3ef81090e26))) (q (q (w 0x1c4c132872680df 0x1f2205ac7df0212 0x4461f680d1881a 0x1bc14980b50ee5) (w 0x41c4118713036e 0x1f7c07381010212 0x1f7c0b580c30df6 0x5ac3ef406f80ae)) (q (w 0x5bc03740b580ae 0x214c3c1406f8fbe 0x16cc2a684e6827f 0x14a429585030942) (w 0x1ce408841418a76 0x4440a087248223 0x5dc3528665072a 0x132a0a0c45102de))))) (q (q (q (q (w 0x133419f816588ee 0x4440f4859d117a 0x50415085a10522 0x5bc3528443024a) (w 0x44622880e7103a 0x1da20a0c2a50bf5 0x199422181410222 0x6dc0b781770d4a)) (q (w 0x30c40586f90d0e 0x3e403784510912 0x4463ef805702d6 0x1bc0a0c4510e21) (w 0x1f7c02b87e30222 0x4460a0871280df 0x19920a0c86f09fd 0x1a1a10cc66708a2))) (q (q (w 0x1be2112c68908a2 0xa3213ac6fb08a2 0x25e43bb431d84ca 0x208a234c4810906) (w 0x1f7c0838101067e 0x153603788971146 0x238213ac0c304e9 0x228c1bc854d12ae)) (q (w 0x1bc2348897061e 0x228c4e388e080df 0xfa43e4454d861e 0x11443b2457187b6) (w 0x11443b345ad8ee2 0x11443b445fb8ee6 0x1fa443d461f8c3e 0xdda37dc01106f2)))) (q (q (q (w 0xc2c3f78301067a 0xcf600886fb061e 0x1bee172847910d5 0x169c14982650bf5) (w 0x225c0db848f0c12 0x1f8c0888303061e 0x2d4073827500ae 0xdea380c4a10fbe)) (q (w 0x208c38087e9867e 0x1f7c05a81070202 0x187e30f87de8e03 0x187a380c7011011) (w 0x187e15082a50a56 0x1fbe3b484510ee9 0x2024132860d136d 0x20763ef875d0bf6))) (q (q (w 0x114440485b30191 0x167c3ff8817103a 0x24a444b81b70522 0x39c13a850307be) (w 0x16b40808823067a 0x1c0430f880b00de 0x2d408380f9044a 0x15c3ef87e30222)) (q (w 0x32628285fa80df 0xa442ce862b0fe2 0x1f8c088861f01ce 0x1bc29287ef00ae) (w 0x2d407c82250e02 0x1f8424e406f8fbe 0x1bc0d881b7112e 0x15c3f181110eba)))))) (q (q (q (q (q (w 0x1be38082750fbe 0x6dc44b830f0939 0x207219ec2750362 0xcf4148859f0ffe) (w 0x1c0430f806f08a2 0x39c02b87e30222 0x1f7c05a80f9044a 0x15c1f687e880af)) (q (w 0x2d408381011046 0xc941fa40578fbe 0x158c032406f865a 0xb5c29440658006) (w 0x15e02b8866816b 0x3e63dc802912a5 0x1e2a19ec41900ad 0x10941f94419872a))) (q (q (w 0xa7406982b30ac7 0x26c0b480c30f82 0x5d419e805710ce 0xd5c279459d8fbe) (w 0x8fc12285ad0736 0x2154180435784ea 0x8fc12283570b5a 0x86413a880b104a)) (q (w 0xfdc1ed8867011e 0x1f7c02b816907ea 0x44c1be80ac86af 0x5d44ac8225130a) (w 0xa3414980c90fde 0x21bc2ab856909fe 0x8a42c985950b32 0x4440db826506ae)))) (q (q (q (w 0xfd41df80d30f82 0x209403880c307ee 0x202c19e809b02d2 0x219c047821904ea) (w 0x17ec44b87df00ae 0x9f406a41139012 0xa3415085270a26 0x1674212811104ca)) (q (w 0xcf402b816902ce 0x219c18588090bf6 0x44c1f487df02ea 0xa9414e811081ab) (w 0x1fbc064851b0542 0x14ec1fc80d5081a 0x155c3cd805702d2 0xc0c302848f0942))) (q (q (w 0x5d411288970226 0xa9414640d58fbe 0x22e408887ef04ca 0x3541f983c90b3a) (w 0x15c0b48175044a 0x17ec405833d0fbe 0x155c433830b1012 0xc0c302848f0942)) (q (w 0x16b206ac8970226 0x13d41fc851d0946 0x14441f387ef0976 0xa8415982af05b6) (w 0x9a42ce80c501a6 0x444062c7c1053a 0x5bc06a844b036e 0x30c29d85950f36))))) (q (q (q (q (w 0x9d419e809b02d2 0xdc418588970fbe 0x35643380570226 0x5a4061853b0189) (w 0xc2c44b833d0136 0x219c02b811306e2 0x3163ef816f0896 0x256414682a50fdd)) (q (w 0xf2430483f30b4e 0x13542508301091e 0x91426585ad09ea 0x21fc11481e9047e) (w 0x209403881b704ca 0x86413a880b02d2 0x89402b8867011e 0x132a0b3c7df02ea))) (q (q (w 0x138c11384cd03d2 0x13d42d682450946 0x18c43f784bb0c2a 0x31415982af05b6) (w 0x14ec0b38111053a 0x9d419e816900e2 0x225c3ef808f0432 0xc0c40485fb08ee)) (q (w 0x44c1b983710616 0x31606a805710ce 0x16b4132886109cd 0xdf41cd88090222) (w 0x261414f83570bf6 0x1284037830101a6 0xefc1ed84730332 0x127c24e846907ea)))) (q (q (q (w 0x314244830f11c2 0x2540b488250a76 0x1f7c02b88670136 0x219c1878356818b) (w 0x1404132880881ab 0x30c14481cf08e6 0x23842fd83bf061e 0x1f7c0b488670136)) (q (w 0x354114859310de 0x1c413a80c50362 0x32428d411380ae 0xa6c15082b30fde) (w 0x16543cd81130222 0x34c1fc80d50452 0x1c429d88e1131e 0x25406281930362))) (q (q (w 0x9d40b488250136 0x3263ef805710ce 0xbec3f785130a4d 0x13d42d684db0946) (w 0x225c0d8848f0996 0x7740f081df04d2 0x11dc0e881a303f6 0xfdc1b983710606)) (q (w 0x3240ea87c101a6 0x25406281930186 0x1f7c0b488250136 0x16b206ac05710ce) (w 0x204c114824509ea 0xfdc1b880d50c12 0x1f040f081dd01a6 0x86406481d503a2))))))))) (q (q (q (q (q (q (q (q (w 0x23c03880c304ea 0x25406281930362 0x5a441288670136 0x264a02bc7df00ae) (w 0x4144de408f8362 0x21d2061c29d0532 0x7440d281a303ba 0x31614d8299020a)) (q (w 0x3262c285d7072d 0x3a06ac85512ed 0x162c0df41118436 0x18443541138a9e) (w 0x3640a7416780be 0x21432b412f825e 0x1dc33141bf80f6 0x139a0dfc1bf0d7e))) (q (q (w 0x165c11541cf8712 0x866042864e83ab 0x1a8a112c1b71021 0x9d639186bf0256) (w 0x1cbc365812b0d5d 0xd5e2218462867b 0x19ba1b9c38506d1 0x242de451b849e)) (q (w 0x222b4c77f001e 0x18a22c2c24b048e 0x1b622cec24b048e 0x167e395800f0012) (w 0x240ca8193046d 0x167a2d6c1af001e 0x4c2d6459f8026 0x2400785b48b5b)))) (q (q (q (w 0x16ce36380130d8e 0x1d5a2ebc5050de1 0x212a2fdc387072a 0x256230fc1ab09ae) (w 0x1014339439d873a 0x101434346f18d66 0x1bc25d47018ed2 0x1f8643484f48fbf)) (q (w 0x1a7a3f4c03502cd 0x74a3f7c7270872 0x8e411b809903be 0x20260e3829e8133) (w 0xc02405c2b71365 0x112c1b048118792 0xbec1e58562903b 0x110c352456385ea))) (q (q (w 0x14143374823886e 0xbd417b844e9057 0x2166411885890c3 0x219e1f989010219) (w 0x21ae013802d0475 0x149c294832d1241 0xbdc490852a90eb 0x21ee43a851307c6)) (q (w 0x76413883490c79 0x14cc29884e10406 0xeea101c54109c6 0xed21dcc3b905ea) (w 0x128c27143bb85f6 0x21f625b82588c7b 0x1eda43fc86908e1 0xf7c0a2488186fa))))) (q (q (q (q (w 0x250c00383149107 0x10dc360488d8796 0xdc01a87bc9127 0x225e1598298806f) (w 0x12f231ac1310c69 0x101433a48b38652 0x9f4069826a9173 0xca44d884b8917b)) (q (w 0xbdc17d83b69183 0xa6c45e83f2876f 0xa6247fc2b3125e 0x22f414d495784fa) (w 0x264e08185b492ef 0x26c61f883251219 0x9aa4d9c051046d 0x26de14e82990196))) (q (q (w 0x26fe16882cf0b65 0x6fa4d9c9b30475 0x3524e0c3a50766 0x356295852707c6) (w 0x7960f281e10475 0x270e1f883250a55 0x35c1318503050d 0x205c0a782c10a6a)) (q (w 0x35e16485730ffe 0xa1e2e1807d0aa9 0x1bf24e2c17900ad 0x120c49046fd85d6) (w 0x22de17588b69243 0x18a2491c4591245 0x14fc4be46298026 0x271e0fa892692fb)))) (q (q (q (w 0x24e2404c10b1011 0x116c496493988b2 0x1f7622c87dc925b 0x5b24afc2f912bd) (w 0x64437d49c980ae 0x25ae2a4896a8df7 0x18624e1c4171385 0xb8c1e346198016)) (q (w 0x25560038954878f 0x25ca286c47f0a19 0xbac2b842e185c2 0x21d642988748ae3) (w 0x244a30fc1a30c3d 0x14fc46549138a8a 0x133e23e84ce9197 0x8b2381c47b0e05))) (q (q (w 0x14052422d8316 0x6bc31440a38146 0x18a620b897a814b 0x25aa1b9c45306e5) (w 0x1594043496b88a6 0x1cac2cf49738006 0x24fe013893e8b3f 0x1a824e6c52309e1)) (q (w 0x12544d146a1800a 0x1a8a4e8c031139f 0xb724e9c655070e 0x22d449749d58556) (w 0x2766430887e93af 0xdf44edc99d046d 0x232607f88c893bb 0x8e24efc1b10475)))))) (q (q (q (q (q (w 0x1c0e849e18992 0x9e44f1c9b704d6 0x120c24284f093cb 0x27a618a83f493cf) (w 0x212a4f5c7ed0769 0xa724f6c1c90382 0x130411b49ef804e 0x27ce0e4887493e3)) (q (w 0x182c25e49f5853a 0xc0c41d44bd8936 0x34c1fb460b8942 0x1b0c0c386569077) (w 0x27e6048837893ef 0x64a4fdc4ad0a4d 0x23124fec0c3038e 0x1d3a082c0ff020a))) (q (q (w 0xa6a4ffc6670712 0x25f2500c52704fa 0x104c49d4a038592 0x281e209892e940b) (w 0x28263c384a30f1d 0x3c462c0131189 0x91c12581af0b0a 0x3c00980168b0b)) (q (w 0x2502505c7830012 0x27f4082882701fe 0x26b2082c9b5013a 0x42444449418c2a) (w 0x26d60848824935b 0x24ba4d8c3df1361 0xe940c449fd881a 0x17ac1bc4a0d8752)))) (q (q (q (w 0x3f414d4a0f8476 0x195c0bf86969423 0x133a509c3870886 0x14143bf43938726) (w 0x14142b44a158f06 0x240078013002e 0x4c0cc4a17942a 0x28662408009001e)) (q (w 0x64a50dc1c90979 0x6bc0078a1d8026 0x28861ef8512943f 0x288e359843d0ed1) (w 0x189a512c3e51231 0x1462313c4b90652 0xc41bc4a278946 0x36406d81669453))) (q (q (w 0x155206cc151029e 0x5f433a416781da 0x28b6081829a9457 0x229a517c43d0d2d) (w 0xfcc1fb88250646 0x20264048992914f 0x8f24c9c02913dd 0x91432b49ef838e)) (q (w 0x28ce0e482989463 0x166028805906ed 0x18ee29f863b12f9 0x12dc51ac6f31275) (w 0x28e6285819c946f 0x28ee29386ef0a55 0xa3a51ec2b90966 0x271433a4a3f84ca))))) (q (q (q (q (w 0x283a520c68708b2 0x4c33c4a0f813a 0x1a34004868d001e 0x1e43e987dc9487) (w 0x4c0048194948b 0x3c00486de948f 0x1c3a36fc7530026 0x1a923aac755036e)) (q (w 0x57c3ee8a498256 0x293625689509497 0xfc2524c13b1491 0x1562527c2eb05ce) (w 0x151c3224559836e 0x151c20288cc94a3 0x294e02b87730d26 0x3c00980090dcd))) (q (q (w 0x4c409d869694ab 0x115c22c86be94af 0x296e096869e94b3 0x16ea52ac76d14a9) (w 0x1ddc00780130012 0x15a600985688b77 0xa6a3bbc1850d25 0x297e1318a5d8212)) (q (w 0x13d2530c0770fb9 0x2143d74a638752 0x150429e4a6592d6 0x5ee095817a94cf) (w 0x211a259c4b304b1 0x178449c4a69810a 0xcac057803894d7 0x121c2418524815f)))) (q (q (q (w 0x14402681108657 0x446317842c80a3 0x4ec317c07702bd 0x29be3e1851894db) (w 0x10fe220843f0b85 0x1192476c40111d9 0x182c1b54a71886e 0x1b4636885868c17)) (q (w 0x58a539c3a511a9 0x29c20b1c2c31002 0x152a538c541072a 0xc6c2dc4a7581ea) (w 0xfc1ec80bb0036 0x118c2328535069a 0x5440a7815f02ba 0x15d440c87f50c72))) (q (q (w 0x110c16085b10b52 0x150c22a82c90256 0x4ec21b87f6807f 0x20a205dc54308aa) (w 0x268a1a6c27904ee 0x10e437b43d98052 0x29de25a87e08b73 0x24b253cc545144d)) (q (w 0x10e43224a7b8fa6 0x29fe3ff860694fb 0xa32531c25f14c5 0x29d20d9c2a30366) (w 0x10dc29a4a7581e6 0xc2428384fc9503 0x13d2283c5fd033a 0x1f5411345fd874a))))))) (q (q (q (q (q (q (w 0xc141c083669507 0x17362e685c30672 0xa644d9886b1379 0x21ea542c1c91112) (w 0x13d2543c87504fa 0xa621d8c4af0762 0x1f72257c27904fe 0x14c1a04a89810a)) (q (w 0x2a360e089b69517 0x5840d880e70539 0x1f6c5364a8f8456 0x13c2548c543086e) (w 0x81c03240d581aa 0x3a407683510082 0x237c0a882c30a6e 0x160c2bb855d102e))) (q (q (w 0x4ac16485f90be2 0x12b412889148083 0x141435840658566 0x5843ea822a840f) (w 0x88411d816c86a3 0x88611f80710362 0x83e10b820f0fe5 0x19b23eac0770ca9)) (q (w 0x17ee2fd8663070a 0x1dc2549c3950c89 0xe1c3a64a958a82 0x2a5e2318467086e) (w 0x77e0ef81e30475 0x291a0f1c4370e81 0xa1a3a0c1af001e 0xf0c1e783450102)))) (q (q (q (w 0x160c215842d134e 0x161c466882d0636 0x4b421c88f10c8a 0xa1e3bf85688103) (w 0x25aa2b4c1930531 0x1992523c385089a 0x4b43b24a99886e 0x294254ec6af1537)) (q (w 0x26ac14e4a51870e 0x2a7e09d85f49357 0x193c2c380e71355 0x1d3409886a29357) (w 0x177c40b88029543 0x2a960e289b69547 0x11ee23f847b0a2d 0x14c429a834b1261))) (q (q (w 0xbb417384988697 0x20b41a2842c8933 0x24c621a88f10c8a 0x522553c4430d61) (w 0x1c220a4c005000e 0x7844db4aa98276 0x15a60cb85689557 0xa4a07bc56d01ed)) (q (w 0x23c114456d90ca 0x219613288fa811f 0x1bb621686ed0855 0x3c00480130b8d) (w 0x2400985be955b 0x1d0c3de4aaf801e 0x8aa3dec6eb0ef2 0x85c27845ab8b56))))) (q (q (q (q (w 0x1afc53686629563 0x1b040428a4a9567 0x1cca55ac7250e9a 0x289e396872f144e) (w 0x2ad2518ca310d95 0x3945084ab7934e 0x6a413040e581fa 0x21435d4ab9834a)) (q (w 0x33c3974abb8e46 0x1d5c1228662819f 0x2afe095892c957b 0x15ea560c7d31495) (w 0x2adc34f4a7f94fe 0x19d2561ca4b156f 0x1a14343867f1512 0x3c00486e2958b))) (q (q (w 0x1dec5574ac78026 0x1a14202875a955f 0x197c54486649593 0x12ac0c581129597) (w 0x44e12284e70452 0x2b363978a890ec9 0x2b3e3b4813b0e65 0x1cca563c761158d)) (q (w 0x2b145448ad1880a 0x194a569c7011592 0x2b241c38671080a 0x45256ac46308ca) (w 0x127208ac5830ad6 0x1dc32f456b8606 0x2b663da8ad495af 0x2ade35d8abb156d)))) (q (q (q (w 0x117c56dc8591199 0x2b46568867e95bb 0x118a56fc4430d65 0x1b740204ae1886e) (w 0x17e42c18a890d46 0x1b7621b8ad48083 0x28e2571ca0d09e5 0x1b5c38f8733101a)) (q (w 0x5840af87dd01da 0xe143ce480d88fe 0x117c23184651592 0x2b9646582869473) (w 0x21b2573c4af136d 0x2923edc4370fb6 0x137c28b4ae9827e 0x137e325879b0c92))) (q (q (w 0x2bae16882cf158d 0x1f6e39187db0e99 0x2bb610c82750be9 0xa741fb80310411) (w 0x574042827495df 0x96c0c44af182c2 0x68c0d282d305ba 0x149c20b84b884b7)) (q (w 0x2bd6159892f15e7 0x2bc62fc858315e1 0xb4416e821102a5 0x21645788a388423) (w 0x9145664af188be 0x25c455a4acd9596 0x17bc2c185df1586 0x21645788a390bf2)))))) (q (q (q (q (q (w 0x10455a497188be 0xb8c2fc8583156e 0x10642c89711472 0x17bc5708a970cc9) (w 0x1c0454b49718af2 0x1b7656a86dd1532 0x1f6a3d7c1bf0f5e 0xb443744a399592)) (q (w 0x1ba60df8189108e 0xb7254bc49507ed 0x127a558c2571562 0x96a55ac29507de) (w 0x2b3455e425b82fe 0x17e440985830452 0x167a564c1bf0dba 0x22cc41c4acd8176))) (q (q (w 0x2b1a459c30f093a 0x5fc56d4acd959a 0x199409d865e95b7 0x2b860b0815d00ee) (w 0x2bc6081810b0331 0x253c11f8a690fb5 0x28d449d828307f2 0x1f6e15984ad13f6)) (q (w 0x624534c2cf13a9 0x2b34130c1a904c2 0x2bb40bf85fb0dd2 0x43c22f821d0fb6) (w 0x2562374c1b10566 0x26244c1893b05da 0xdf440247db895a 0x64c37182e90176)))) (q (q (q (w 0xd6410849838db2 0x21740c4800f01c6 0x22c0278261077a 0x260c19f88051146) (w 0x28b437486290fb6 0x225c429810f08be 0xb4159821d122a 0x2072071c0e7112e)) (q (w 0x98403480b702fe 0x6844ac84c5097e 0x214c41f849f13f6 0x582034c92f0566) (w 0x13b441c81bf12e2 0xfb40348af504be 0x39c22f821d0216 0x24bc1fc82b30a4e))) (q (q (w 0x9ac13c827d129e 0x43c07180cb052e 0x1bc4401878e80d3 0x118c56884050e02) (w 0x1ffc41688170bde 0x21640b0857b0af2 0x1ebc51c817f010a 0x282a05bc10f08be)) (q (w 0x1f4c57040e395ca 0x84622f8ada8343 0x8445688a9f0e01 0x1a4073810f0342) (w 0x27942568a3480d3 0x2bba0d0c2b304f2 0x13b401888e5131a 0x280449789fb0f72))))) (q (q (q (q (w 0x97c052827d04d2 0x8740d0894f04ae 0xacc14d829d10a6 0x9ac24a883a8343) (w 0x2a1c1308211946a 0xacc14e829b10a6 0x10341e583f684c3 0x9a4500892f092a)) (q (w 0xacc14d829d04fa 0x214c0d08a870422 0x686159829b053a 0x8461598a011469) (w 0xef63ac83870cdd 0x1ba63918ab30e99 0xb1c575880d1501 0x8fc121824105ba))) (q (q (w 0x2b0c3748acb0452 0x17c44098583102e 0x43c0df86dd0bf2 0x238418789b88483) (w 0x1ebe14d82690487 0x1ebc13580d311c1 0xc844c347af8536 0xc413588e5035a)) (q (w 0x1ebc0e880070016 0xa6c0d0821d0482 0x906034829d0362 0x2ac406985eb07ed) (w 0x279c13c80a504d6 0x684120825f05ba 0x906034829b053a 0x2b0c55b81570589)))) (q (q (q (w 0x17e40f485830aba 0xd04233817f0996 0xdf41da8491016e 0x212c27984f111c2) (w 0xbec052825709ae 0xc8c1fc842505fe 0x34c13183f707e6 0x117c4a9829f001a)) (q (w 0x1a40d082410556 0xd741da40b7821e 0x7a433d84f30436 0x8ac12b84d705a2) (w 0x160c5698ac301c6 0x1b740df85f91026 0xf6c4c340e388be 0xc3c23488e507ea))) (q (q (w 0xc8e412848911c2 0x1c45283210795 0x874071832303a2 0xb5c10d40e38362) (w 0x3c03381f709ae 0xfda033c25f13ce 0xeb42f583010792 0x4c26b84f309e2)) (q (w 0x7341d880670326 0x97c4f388250556 0x212c26b800880cf 0x97c4f3806703a2) (w 0x68410e80b701c6 0xaac150810f00d2 0x5fc02040678482 0x1f743b24041814e)))))))) (q (q (q (q (q (q (q (w 0x2a641ca80770e5e 0x1f4c3da846308ce 0xfe456e817f016f 0x254c14f80d307e6) (w 0x2b22071c06700d2 0x19c0d8845f0082 0x10608780690342 0xf6c26287a91009)) (q (w 0xc3c23483f51322 0x117c244804111c2 0x19c08780690342 0x26e4452404181c6) (w 0x1040e880070062 0x106034821d01c6 0x19e103862d0d59 0x1f12034c33f118d))) (q (q (w 0xc3c2348991128a 0x28a43dc40e38912 0x2a9207cc95301f2 0x220427a4241834a) (w 0x9740d289b703c2 0x2da1d8c041055e 0xec4087845f04b6 0xfca05bc041055e)) (q (w 0x193c07387b90c9a 0x78449d867100ee 0x69410e89b70386 0x96c1fc82af0482) (w 0x10405b8405055e 0x18b2020c10f08be 0x19c43dd866d1056 0xabc0d28a36816f)))) (q (q (q (w 0x24a41ef89428387 0xc3c1fa43b1861e 0x29400487c0884b 0x6bc0048a1c814b) (w 0x157c43141af801e 0x2aec09d874c8923 0x1ea60b0815d010a 0xa6448a81dd05b9)) (q (w 0x1ed617487c88f5f 0xf2a3e2c30f1146 0x1f2606988bd13fa 0x1b023f7c7ef0e49) (w 0x284c466480d8bee 0x207602086bf0f6e 0x12b448a88bd1219 0x1b2a41dc4b7096a))) (q (q (w 0x24ec294883b0bb2 0xfe420286cf0566 0x1afc10e86bd103a 0x28c43e645d98082) (w 0x1764221869702fe 0x20ec36583850942 0x1b3c159893b0a52 0x1af440e83f9080a)) (q (w 0x176602086bf043a 0x1b0240ec0411019 0x2604426483b9006 0x1f6c25b8915117a) (w 0x1f6e15985291276 0x218e15983b10a51 0x28c432b83950f99 0x1f6c365893b0942))))) (q (q (q (q (w 0x1b1c2ec881d07f2 0x270a440c041043a 0x96c48a84b9117a 0x14a43ed88631102) (w 0xacc40e83f91276 0x1b1c087845f043a 0x2032087c5d90082 0x10408786cf080a)) (q (w 0x1fd426f84608083 0x2a44343410f8fa2 0x1f64122859084b7 0xfc357446180ee) (w 0x1cbc3a186eb0ef2 0x194c12d867e89bf 0xa0c4a7825f0246 0x27ec49d8a350422))) (q (q (w 0x22542fc425b895a 0x10dc09d84630342 0x686020867f0d0e 0x19a432c803f0ca9) (w 0x137c230865f0cc2 0xa6c14e82630362 0x17e42c18ae101ce 0x117c0be885908c6)) (q (w 0x137e3da837a88c3 0x684230c18308c1 0x686120804104b6 0x17c4339855d1545) (w 0x118c0bf85f90bde 0x1a1c21b8a910ca6 0x2b0a12dc67f0d26 0x4b43924591837e)))) (q (q (q (w 0x57c52585d98d3e 0xa7419185908cb3 0x160c57080e70647 0x5f442c84630bf2) (w 0x10412d845f043a 0x96e020825b0306 0x1a1c2828437021d 0x118434a86910d26)) (q (w 0x43e0d0825b0082 0x24ea0d0c0770b01 0x17bc269425b895a 0x29b42bd8579102e) (w 0x2043784461886e 0x1004230865302fe 0x1a54343850507f6 0x19dc340867f0d26))) (q (q (w 0xc8a040c4dd0d16 0x8743e8881901fa 0x104040818302fa 0x20608783f904b6) (w 0x1fe2191c077151d 0x194c0738077072a 0x1a4422f821d04c2 0x1a1c21b813b02fe)) (q (w 0x44a130c2410cfe 0x8a40f680bd0042 0x914191815f0c9e 0x12241448077072a) (w 0x1f4440c855f0c1e 0x19e2010c5871026 0x2f64c78805067e 0x1a54010817f0ca5)))))) (q (q (q (q (q (w 0x1a4433f868104c2 0x2f2010c0410102 0x29943fb868506fa 0xa6414d81cd01ce) (w 0x110c095803f04c6 0x19fc34880210ce6 0x10434586770d02 0x86040810f07f2)) (q (w 0x20655c8283129d 0xf2c01c80df04d5 0x256c1f9894501a6 0x9041fc80fd1422) (w 0x2b7c5498670817b 0x2f401040df8f1a 0x860108183021e 0x194c34387d314d9))) (q (q (w 0x253a05ec0410cfe 0x21ec4db410f85a6 0x128c445411390a6 0xc406987b884c3) (w 0x28441fa83f3053a 0x216446683f901fa 0x2f422f821d02fa 0xc40e840218042)) (q (w 0xfc3eb88de8513 0x1a0433b868b0ce6 0x19fc3e8881902fe 0x1f3201fc0210082) (w 0x278c48a43238946 0x840c1803e88c3 0x840208a2a8043 0x140c4b0892e807f)))) (q (q (q (w 0xb2431d85350d9e 0x18e401f86970886 0x1aec366855f0bde 0x5fc05e40218042) (w 0x8402082b10cea 0xb2431d8692807f 0x1a5401f86730886 0x8415882b30cfe)) (q (w 0x21b435240218082 0xf7c494403f91be 0x2f603b89aa8083 0x1f3a269c6ab1559) (w 0x23343db80b7072a 0x1f8a2c0c55f0c56 0x16460028993028e 0x842330c1a310ed))) (q (q (w 0x15a233cc4ad0212 0xf2a3dac2e9067e 0x23841fa83db01a6 0xa6c56c87cd861e) (w 0x19e40b788590212 0x164233cc45f0042 0xa7423081d11192 0x8740b788790212)) (q (w 0x274a2c8c6790042 0x23343db86798886 0x2b5422186f08f9f 0x1f3e2af85ef0f9e) (w 0x1aba3e9c16f0041 0x23cc3ebc655072a 0x1f2454b47db8f6e 0x42414d829d0422))))) (q (q (q (q (w 0x1f343e747c98042 0x1f4c01081090536 0x9e416e47c98f92 0x31608980c51572) (w 0x185420282610ca5 0x14f406f87890f3a 0x1f2406280df8b02 0x1644010845f043a)) (q (w 0x141448940c58fa6 0x3140bb802084c3 0x1532062c02102ea 0x200c3b4453d812a) (w 0x160639986b30f1e 0x177c2f888170be6 0x11942fc855d0bde 0x1a4a2c8c45f10b2))) (q (q (w 0x2b4438084051006 0x205c2c085910de2 0x17bc2f8855d0bbe 0xdf425084650bf2) (w 0x4c26b84f309e2 0x164622f885913ce 0x3c29e84d7110d 0x16444a981930ac6)) (q (w 0x117c4f38109104a 0xacc15882ab0542 0x5bc06282db055e 0x1b7229ec02112aa) (w 0x1bdc18785df0bde 0x1c041f983f5077e 0x1f6c1fc86f115a2 0x117c29e810910b2)))) (q (q (q (w 0xac4159802102de 0x135c052453d818a 0x87408489e71096 0x8416d82af0556) (w 0x37c06282b30a7a 0x8422f816f0a7a 0x5dc06282b30562 0x9405740218042)) (q (w 0x29622885b8804b 0x2802057c2fd12c5 0x69451e40df855a 0x158e22988ec8a7b) (w 0x1922c8c1091011 0x151431e4065896e 0x17c62288a708b73 0x25a22f9c9e71095))) (q (q (w 0x11f449245f985f2 0x18f617b8a7688fb 0x78a22ac4550fed 0x116c10c41e38a86) (w 0x1f26429887a8433 0x29ea3e6c853150d 0x279c06a47cf88b6 0x2be17980ae81ab)) (q (w 0x2a02179c5470ac5 0xc9c2fc45638a86 0xbc6178863c864f 0x78a2fcc549148d) (w 0x115c37641e388a2 0x115e22b8a4488a3 0xeea229c4530b99 0xe5405b43bb85ee))))))) (q (q (q (q (q (q (w 0x173604a8196816f 0x18f649f802b1371 0x2aaa376c20d0e81 0x1f4e3ef81a5055e) (w 0x142c28482a90725 0x145c28e84e309ce 0x138e4cd825a8727 0x200c3ae4509895a)) (q (w 0x147621e863a8a17 0x18542dc47db8592 0x1c9421e869e8fbf 0x1dcc42c863a8fef) (w 0x1dc4d347f98eea 0x19bc3b386b11013 0x200c34b481d8d9a 0x209636086bb137e))) (q (q (w 0x16e62dc87a50c59 0x1dcc3b882610edd 0x12444658a0884c3 0x19cc50186928923) (w 0x212e20384ce8f4b 0x218e0e4883f1509 0x23cc3dd817f0d59 0x29ba3ddc76f0f6e)) (q (w 0x1dc43ba85050f32 0x1f7c32047998ee6 0x146425185ba8c83 0x24223efcaaf142e) (w 0x77423048778606 0x1e243dd487b936e 0x34c49e848e8f13 0x26dc13581b1052e)))) (q (q (q (w 0x226c160426b84f2 0x1b2442888df01ce 0x1eee356872d02f2 0x1e743b885f70ec9) (w 0x194a440c17d0302 0x1e22443c405072a 0x17c43b447898302 0x6040bf87750ce2)) (q (w 0x1dc0bc86ce9117 0xe5422685f0912b 0x113611f824f0cbe 0x113416e82c70c75) (w 0x314221816d0e4a 0x2f2226c4a30e62 0x197c35d816d019e 0x5941178376817b))) (q (q (w 0x1f1c08187b4845f 0x8bc19d88b11142 0x139c0e7837d0e46 0x8be11f87210e56) (w 0x18b41e082a91095 0x177c3cd8939144e 0x1334117860f0c26 0x128c28286d70e3e)) (q (w 0x8be392872f0e5a 0x9b411786410a61 0x8fc123824b0b3e 0x8be282872d0e5e) (w 0x53c51381190c59 0x190c31f85770f36 0x8bc16e82c712fa 0x2f439287f7025a))))) (q (q (q (q (w 0x61c33f86bb0cbe 0x1134393818502f2 0x1cbc39885050d3e 0x86436141198e5a) (w 0x20ac0f186648433 0x78e3eb83950592 0x8be3b9850b0d4d 0x78c20281830f49)) (q (w 0x2164117846508c6 0x18e42f785870aba 0x464478882d0abe 0x8be55c887a83c7) (w 0x24540d281a305a5 0x8be11782dd04d6 0x113633788030cc9 0x10f409880d7050d))) (q (q (w 0x1462285c82d1006 0x141446f8393022e 0x142c3b386c10d0e 0x20b45338615089a) (w 0x146408b886c8727 0x81c33986a50d2e 0x92c1c9406780ce 0x45e11f82d9048e)) (q (w 0x39c01f88250d99 0x2b9c13581c10536 0x8bc033811705ba 0x1efc251848b091a) (w 0x161c2ae858314ce 0x20b42af86390c56 0xb243dd411791e2 0x5e40c381170d5a)))) (q (q (q (w 0x160c2ae81e3030a 0x1d9208bc1190b0e 0xb24357863b087a 0x45c3c581e38d5e) (w 0x1f0c51341178232 0x45c15087310a0a 0x81e282881c8233 0x1b24428862f0cd5)) (q (w 0x61c10385190946 0x160c010879902f2 0x81e2af862b0b0e 0x1e1c35685d70ec5) (w 0xfd41df8303108a 0x8dc0d8829507e6 0x1f7c103816d03ea 0x157c3df83f90c56))) (q (q (w 0xa8408c8a670922 0x45c16d82af0556 0x1e2c0f1872e822f 0x7d411c4117822e) (w 0x78e0d28a8c8233 0x285c52184051225 0xb4412382dc840f 0x139c44380b684d7)) (q (w 0x81c16782dd047e 0x3140b681e304d6 0x2de2af862b0946 0x101c1ff84cf0405) (w 0x98428282a9054e 0x1e643b9876b0d12 0x18e4245848d016e 0x157c30a87bf0946)))))) (q (q (q (q (q (w 0x5fc0be8a670f12 0x141434940b78302 0x12443cc8519080a 0x2dc251862b0542) (w 0x6040be87890abe 0x2de08b8881022e 0x16e02e833100b5 0x18e42c3855d0b01)) (q (w 0x23c402ec82d0abe 0x157c2f7888b016e 0x24b205bc0b70f1a 0xb243fc40c5953a) (w 0x8a208bc6a70e4e 0x161c32788131462 0x22cc1fa81b101ce 0xdd4038899308de))) (q (q (w 0xc3c07184c51146 0x81e41d86968407 0x157431c882d0d9a 0x161c2af88f11582) (w 0x80c0b681bf017a 0x90408b8179030e 0x2f60b68021016e 0xdd4028835d00d9)) (q (w 0x12fc50c821b1146 0x11a407184c7098a 0x1aea028c489061e 0xe2408a406d840e) (w 0x1b45608acb019e 0x20743748ac51196 0x160c2ae8639105a 0x6fc2c3855f11e2)))) (q (q (q (w 0x45c0bc818700a2 0xac415782db05ae 0x8405e82a10556 0x902028c0b702da) (w 0x1b436640bd855e 0x193c2ae8639105a 0x1b62c3855f11e2 0x1b2067c8010581)) (q (w 0xb6c4d6888901ce 0x131c41e823700e2 0x2f402881c91436 0x6843364051816e) (w 0x5e40c3833d0d96 0x1b60b680210ee2 0x35c365857b0fb9 0x10f409889ad136e))) (q (q (w 0x1d9403882d505b6 0x286c263883d046e 0x1cbc357806d0392 0x2dc05e80510ef6) (w 0xb2409582c080a3 0x1a5c28e86c080db 0x1a5c16480bd8d9a 0x1f6c56341158d76)) (q (w 0x68626982870b3e 0xaf425585530a0d 0x57c28c81ed03d6 0xa8407680e9044e) (w 0x204c2c1862b10de 0x157c47889ab0c9e 0x1dc3b985050b0e 0x1dc434486670f22))))) (q (q (q (w 0x1b0c3b5873b0dca 0x5fc0b7817d0e4e 0x14405b84890302 0x2a12101c16d0042) (w 0x1afa103c2af0496 0x86e361865714a2 0x17bc2fc85cf0c15 0x90636e85fb1472)) (q (w 0x199c3ae84570e9d 0x2372120c2410e4e 0x1d94130c5fb0276 0x90439787710f3a) (w 0x1340a984310436 0x2bc413d8097009e 0x222414c89b701ce 0x93c0c0816f02fa))) (w 0x1c411f82db05b2 0x144263883d046e 0x72441f82071436 0x27c203016e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,1116972981198831736),(16,824229107063308335),(17,127242025229758921382625287),(18,114910240563337),(27,16617053857904990317674203731435069449),(31,10552240223384739504150),(32,1103508916796039375),(39,9150666025084411387998),(43,1835103),(44,114363102224523),(45,6272586617478516924429),(46,15385701535951851815006),(50,9187564044322940010673),(51,4192929418570024590027861606815712785830731804),(52,113812742217867),(54,1414162721943052317),(55,15638012054),(58,100949106390483070995275783),(64,75264672256571311836741776),(70,114363102011527),(71,91280688606910400382230542),(73,96218408804491),(76,69520060742900351029821599),(81,927837191354318991),(82,12765583798204147130397),(87,1085495068646342861),(90,136905573990589),(91,9150666050926625685598),(93,3579078221850168516630),(94,5829873755360850313246),(97,7158165463547197513866),(98,86447051242224486399074321),(100,2271877492634163252127011237855298),(103,1292566082363998234),(104,75264044963703209563013262),(106,9187564043773922443440),(107,8458230325794783869908324549107738),(108,3166841946425577600608726120151796729356886022),(111,1121523862846480534),(113,1117024664487215311),(114,65289816507440175504367752),(123,14462490561363849658374),(124,69520909405721580576882834),(130,7637780809464249835658),(135,9187302806407024574620),(136,232760536037143348928926007322),(137,9187559539074112348340),(138,711654511152447518),(139,1117015863359963230),(140,96768768712846),(146,87421308977242),(151,85837127803408787347546131),(159,15369437304),(160,1878064824006098994),(161,10604478619),(162,8412728724089973891266),(164,10604470407),(177,232750863449850680044907839502),(178,129757808771242),(179,1012654900665982928595003260938),(182,11677712430),(189,86441664356074460052430873),(201,873790146729820294),(202,873792345753075846),(203,873796743799586950),(204,124804368777350),(206,14905419600110310195234),(207,873793445264703622),(208,6641602578040793014366),(215,1026919682631073959),(217,11437526291494759424041),(222,10847144907794660253702),(223,927828394320977935),(225,136905372393641),(231,111225898279992691517685777),(232,1035923583082487942),(233,1035927981128999046),(234,4722789847075960176654),(239,101716571005070),(241,101167352111273),(242,128104850071694),(243,75264635363109006095352008),(247,1342097980676988938),(248,1342104577746755594),(253,95669055742090),(259,1040438178832834729),(260,1035943376841785478),(263,1121528813870096557),(264,136904768413846),(268,67705675646060060165398550),(272,51680335159311),(274,38689426680315922522431502),(278,2089335797133173826439968242941962),(279,59487821159187897124616355767917543527),(289,127007485771922),(297,1085463728873414798),(300,136904768684201),(301,1121528813870317751),(304,39881018406491248950716958494928658454),(309,101166815223965),(314,927828395126538267),(322,14942313105852063088706),(323,98967590600818),(324,1035937327380496551),(367,1468216364308684806),(368,30226244894692669982834698),(375,14794739153262386675778),(376,9187564041576979701936),(377,1585333595798102089),(388,23757373539),(390,136904701452438),(393,127008089751687),(394,1035941177416278150),(398,11437499272096421175334),(399,130567825837508035028238344),(400,117111881121927),(401,38690090848697360352673840),(403,16711819465),(405,16711983320),(409,2028466290842674116885172300431366),(411,1486230763086635018),(412,1486237360156401674),(414,1080950782457413659),(416,113263389532298),(421,63140926235448714103665726097522753602),(422,132503299317935),(424,28411490944058791454490638),(427,12987084341976450662429),(441,12322934001327489499150),(462,75264044963704309678620817),(464,72846193301955953345216706),(465,8412670175645416308881),(472,134705678319823),(475,1080981022584717456),(476,1080987069898670224),(477,1008923428546789520),(478,927820695726727249),(482,1522266157712302098),(483,34458075586179676921987090),(485,14228807826),(492,1049465169229701263),(519,1026940025743884441),(524,1080926589241925649),(527,9187505488733100589209),(529,1121523865866707160),(530,127008090218646),(543,15052993577442286829634),(549,15034196124),(552,57491443542417847953778846112267059206),(553,555396320173131399113672140928788847935498),(554,38689205310393581507395606),(558,14462679751585358790686),(560,8486331036855224877224),(564,15369625702),(570,10551974489564368805902),(571,1884387),(573,1693423836756484184),(574,33853944717761840547381292),(582,196819561537571),(587,15235342503),(588,15571148995),(595,9187577552374452469944),(599,103916131229862),(601,136904701575337),(604,1080992019110232232),(605,1117020816129196200),(606,9150666051479267508390),(620,1017927328997957805),(621,131957301805228),(623,8412692695292820635790),(625,616566985905080865382121095351),(629,127008761307302),(643,67133518578307852587661242631723483170),(644,75264524642111067478573239),(646,297140974714950986839901093940),(648,16645005492),(649,16443408564),(653,97318524043280),(670,16711999657),(677,14351864145614343323654),(678,1040456872140914830),(679,14499438098204019736582),(680,14315123789751604543522),(681,14942159955973048975366),(682,15089733908562725388294),(683,3449143),(684,31435871654542306642878486),(685,1292559484488826894),(686,3547451),(687,27717009502),(688,14499591230488700059682),(689,1711431636585504828),(691,3481873),(692,7158165463545855164550),(693,127558852329543),(694,16624574905800796888285198),(695,3449113),(696,1026940026213752974),(697,3416349),(698,3514653),(700,3383583),(704,940939013525957931114630676574),(705,3547423),(706,1026919682966675598),(707,28992077918),(708,3187043),(712,6752310067928769839134),(715,20335034462),(717,316946806048744545341571121166),(718,68915929865480813361356946),(720,16926990832651539952484374),(723,3547447),(724,3383611),(725,1418659723963842574),(726,8412526042313250930856),(729,810742502202261534),(730,711649014735487006),(731,14647165200672710262850),(732,36574286196933771584536624),(733,1035926881885814886),(734,80273610948722),(735,1080944184179867760),(736,75264118786709951224545474),(737,15052993570294320398402),(739,702641815480746012),(740,3187019),(742,62569069307989413369864326),(744,3481935),(745,3514703),(748,85765799534619),(752,2842911),(753,3039579),(755,3514715),(757,136355079839911),(758,3394610777814538117142),(760,1585329197751689233),(761,9150670557827942449320),(762,576512431430516758),(763,6510305368),(764,4169432588352093806640),(765,1080977169931051089),(766,1085495068646301872),(768,279805884750263087619675389990),(769,3039591),(770,3449191),(771,11585073225236054728730),(774,1414180314733232157),(778,3481969),(779,1661878294238453782),(780,1026932878515314823),(782,3383667),(783,1117025214175510701),(784,3449203),(787,8855486620551492485288),(788,16711803081),(790,13872496542763753201752),(794,38689094629935189449990173),(795,1085489020191482032),(797,544998783139414076),(798,82473171148935),(802,576514084926357584),(803,136904298832075),(804,576524531226361948),(805,28186771550),(806,1035943925054292115),(807,576512431430483982),(808,34758831188952051053969430),(812,1288115261643415566),(813,75264044999737504878420162),(816,1085468677347025052),(828,7600761199081552584785),(829,132506990485680),(844,127006881423399),(845,28411823044005510452027406),(848,10470252679),(858,11811659833),(872,4722789854223926640666),(873,1121515068766748853),(876,80273610948666),(877,828762948696940713),(879,927840490828922958),(881,80273610948698),(883,1008886590141939808),(886,1067478468093370536),(887,16443449524),(888,9150287705671201398812),(889,1121523865128206516),(890,1121523863249158325),(891,104575551798932480008347677),(893,29922832695026112912244742),(894,116009685147786),(895,14020102016151365050397),(896,1116976276981891161),(897,299615645683329272013247643682),(927,123615100291544634567647238),(928,1026919682631098536),(938,8486430115490425069607),(955,15100428312),(968,8264925050529462878257),(969,1026940026280878283),(970,3383655),(971,136904768757944),(973,3449209),(975,6420237140058287759494),(976,113813211979918),(977,113813212225681),(979,1008859099196284955),(980,86445796872624775652171798),(981,126450682552347),(982,2892063),(983,8486349051803691532462),(984,3088695),(985,4722911482202540408888),(987,576514084926324816),(988,8486326528305781686406),(990,594245071879327059109264850984),(991,3481959),(992,8486326530506415587462),(994,8523422702080093708430),(995,118761216139399),(996,9187559539074112323751),(997,8265082710607321956496),(998,9187559539074112315559),(999,576504185093308433),(1000,28723642462),(1001,1117020816129056918),(1002,5756032695184325312527),(1003,8855139796093801996316),(1004,12987016787982040104977),(1006,1288079525166702606),(1008,72846340947976033335263408),(1009,100615985512590),(1010,113643749955257345633607705),(1011,936862535705477259),(1012,136123913954110099019494177768791812939782),(1013,132506722082992),(1014,14027399318),(1015,123155772055610),(1016,13872496542762679066649),(1017,1121528814205984944),(1018,3514721),(1021,2892123),(1022,123709823779017),(1023,3416379),(1024,2580767),(1025,7708172398800219968447085843800093),(1026,127007553347786),(1027,3481903),(1028,10551947463568558104593),(1029,1121521663957368967),(1030,86867928875038),(1031,3122240455364105195389349438561857214248787978),(1032,8412665669296540106899),(1033,3547439),(1034,792729753295634571),(1035,3416445),(1036,3514655),(1037,136905573728409),(1038,10552249264674559639599),(1039,932341891634380959),(1040,14315123807345938333762),(1041,10469777501),(1043,932341340804694166),(1044,132503769120943),(1046,3416411),(1047,127007553347726),(1048,114363102470286),(1049,8412728729037172129949),(1050,16644833409),(1051,23576857725373137717116934),(1052,62871780463815627174445190),(1054,1040432130981970062),(1055,15503745190),(1056,8892344067255361183910),(1057,136350046027871),(1058,13208413754460270542886),(1059,28411527860064937010446350),(1060,118761551216787),(1062,16443138194),(1063,100617059377294),(1065,16711983288),(1066,132505715417264),(1067,72543814295617704243101838),(1068,15033663581),(1069,131957301846188),(1070,1080987070167130256),(1071,1035927975893524519),(1072,14832705692),(1073,1040432681274704047),(1074,38689869402176441069002778),(1075,7969939295830436675730),(1076,8892357587952331268290),(1077,96768768532615),(1078,1288079525166702614),(1079,3416435),(1080,936862532081139847),(1081,1666398390298755122),(1082,9187577558973266985127),(1083,14496096279),(1084,132503500562588),(1086,136905372663977),(1087,72846193360509896266252482),(1089,74055119180119577168830658),(1090,8264857500385557954656),(1092,1040432681274695830),(1093,1585403418813333617),(1094,8486475167988299972808),(1095,13651108582383788974135),(1096,103915594293390),(1097,86867928915998),(1098,9150598436449947885583),(1099,136901480038566),(1100,1085491220020134095),(1102,8412728722990328021142),(1103,123708951306390),(1104,8412728721340859244694),(1105,127007486197902),(1107,1026942225169875094),(1108,936862535503962271),(1109,113812742193227),(1110,14496882823),(1111,74962293209726508034818248),(1112,1026944424662892738),(1114,9187505493132019597506),(1115,1026942225236975816),(1116,5829855740962542395422),(1117,972892982260392139),(1118,16443400371),(1119,96218408665227),(1120,70428415436174596618125454),(1121,1085491219147604166),(1122,4624869764775942602002249773301894),(1125,544998783139381304),(1126,576514084926357592),(1127,4722789871818260496410),(1128,53332421525578),(1129,132506990739625),(1130,1121528813870252208),(1131,1558298803491651610),(1132,68917073725758914401157277),(1133,68917110623752861074866346),(1135,10551960980964509982742),(1136,127007687565462),(1137,132505111232685),(1138,62871780463815627778539664),(1139,114363102093451),(1140,38689205310399632647012378),(1141,8892398111550401233038),(1143,1035925232752582790),(1144,27918336094),(1145,576514084926324765),(1146,114852675747837181495312435),(1147,932332544376094859),(1148,113812742332555),(1149,4722789854223926706202),(1150,4722789853673566847002),(1151,136903694672022),(1152,14497235079),(1153,113813011087441),(1154,114363102478471),(1155,13872784779737511657576),(1157,1950088878576943126),(1158,8486475166888452751554),(1159,75264635363109006095425736),(1160,136904298954960),(1161,4464634545523806421080),(1162,8486331036855090659496),(1163,130307229155533),(1164,75264487744119319828267208),(1165,950360688727310483),(1166,14563418203),(1167,1121530463808970968),(1168,1080992019110232231),(1169,12765561280205473407007),(1171,1085463729074946190),(1172,127008090243279),(1173,1121528814205984976),(1175,136905573990583),(1176,4722803383716654194714),(1177,14496743507),(1178,132506721845421),(1179,136903694131257),(1180,1558295504352436253),(1181,136904768684215),(1184,15680799886141133815856),(1185,14497251526),(1187,14496194583),(1188,1666447872617250931),(1189,13652184952592550117458),(1190,118760544657543),(1191,136901815623856),(1192,8560329705972183711912),(1193,100616455241874),(1195,1103483076057931942),(1196,1121521666105114818),(1197,127008090022023),(1198,9187564043226448634072),(1199,136905372664009),(1202,4722875442960160981071),(1203,136904768684185),(1205,1585329197751697487),(1206,1612416766616059942),(1207,16443408573),(1209,1582191371073917348503010435743750),(1210,9039931532844889342146),(1211,1103497919532032150),(1212,127558852821199),(1213,14497210569),(1214,1711434386572542012),(1215,114363101986955),(1218,114363102503110),(1219,8892357580805304344770),(1221,14564352146),(1223,127008090218643),(1225,101167351849095),(1226,68009752131211540445847696),(1227,932356186829086859),(1228,8486322025257252274310),(1230,132505111232683),(1231,8892398121999117525186),(1232,936862535235526815),(1233,1049465169229701254),(1234,1121528813870170278),(1235,1288079523287638030),(1236,515045625707151570402731442310),(1238,1040432681274695839),(1239,972886384183664778),(1240,74055303670081061448696002),(1241,96768768655499),(1242,13087727775),(1243,101167352152230),(1245,113809521000583),(1246,873796744135131270),(1248,8892344068353730928655),(1250,1302623),(1251,132502896615566),(1252,15033810990),(1253,114363102224526),(1254,9187564045974489211056),(1255,1049448126799470726),(1256,128106460790951),(1258,103366375415984),(1259,75264635309063060177043639),(1260,596756016009279053614869397660),(1261,1085481871218172070),(1262,1085464278964944977),(1263,96768768458791),(1264,111612242813070),(1266,69520208325863988520140968),(1267,16175112368),(1268,8486475164689026433158),(1269,8265082710607388655760),(1270,614091105974070521880817033383),(1271,824254950485901447),(1272,130303940485286),(1273,75264635363083714307678375),(1274,75264635363083714307678358),(1275,86867861291024),(1276,936862535235526801),(1277,1121530463808970936),(1279,8265069165717538734161),(1282,136904768757943),(1283,136905574064311),(1285,1116991675178483832),(1286,8892272009660182266008),(1287,74961997935707891241967775),(1288,101167352135833),(1290,16644874357),(1292,124806650757288),(1295,8412526040113757872262),(1296,16443400372),(1297,136349911810141),(1298,616568195126043881590753001672),(1299,931005871798895127404382470200),(1302,101167352135827),(1303,711654509273374750),(1304,8855148803289835233310),(1305,1040432681274720431),(1309,136904768422068),(1311,11437499272096421175318),(1312,10201325592),(1316,85765866643483),(1317,10552240223384739504142),(1318,75264524642109965081100456),(1319,1769667),(1321,1008889887535808604),(1322,1008905284121591904),(1323,711654509138894875),(1324,113260301639771),(1325,702611573541429275),(1326,101167352135839),(1327,101167351980083),(1328,10551947470166701629457),(1329,132506722099345),(1332,100617462087837),(1333,1292583126337576989),(1337,9187564043226247192752),(1338,117570471175457090184601610),(1340,13872496542763753201720),(1342,4722803383716654219293),(1343,10588949045255738941466),(1345,1292559484488859662),(1346,8523269561548874842287),(1348,10551947481162623344671),(1349,113263389532303),(1354,131956428775520),(1357,1080925485300686875),(1358,1080949679992332315),(1359,4722789871266356781078),(1360,927827290380263451),(1363,85769558171741),(1364,819705163584626715),(1365,1049439880529477801),(1367,1080962878159519856),(1370,8523413691580491948183),(1372,1080963428250927248),(1373,927828388549615631),(1374,8855364976073895190575),(1375,10551893426970099425297),(1383,136347495161883),(1384,1116976276981882938),(1387,648550235332927503),(1392,10552186180188405751830),(1393,72846488427326089177825432),(1395,103916198355110),(1396,6789212565475876470904),(1397,103915124400218),(1399,8486448143090188738710),(1401,75264635363109005356892328)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2261234,get4 s2261234 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2261234 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1460af805d0af5 0x1b3c338812b112a 0x6040bc81870d66 0x1c1c01087750e66) (w 0x16020a9c04f00bb 0x20b440b85ef1116 0x1f742bd85790ffe 0x1c416d89ad0d9e)) (q (w 0x20f411b87330ed2 0x72425e878d098e 0x54c027874b040e 0x2524577404f816e) (w 0x6fc32780e70536 0x13d205bc8f110de 0x54e0d2825d1556 0x45a05bc505016d))) (q (q (w 0x5b4010817902de 0x5fc53086668407 0x1d742c381170b06 0x3e210dc7270d86) (w 0x2dc2308a0d04d2 0x39c40e8879122a 0x5b43e8881915c2 0x187c0d040b7822a)) (q (w 0x2dc15582af05b6 0x86c0c381850302 0x5b4010804f0406 0x20bc0df405d80ba) (w 0x45a05bc0711382 0x6860b6802102f2 0x45e0b68021022d 0x1f4440c86590229)))) (q (q (q (w 0x68408b8187016e 0x4560b6804f00ba 0x1f4440c8a610eb9 0x5bc39386c30cce) (w 0x8408a818102fe 0x4ac028411582da 0x1acc36780b70e66 0x1dd40c08179030e)) (q (w 0x17408a87070042 0xabc3304051809e 0x202432f405d834a 0x8e205bc7250d3e) (w 0x1fb41da809d0982 0x5dc3e984f50fd6 0x456128810902f2 0x39c32780bd0d9d))) (q (q (w 0x2754038829b058e 0x16b411c834d0556 0x17cc08a861f0982 0x14412889e700ba) (w 0xabc0f140bd809e 0x135c53485ac822b 0x4542f989e7017a 0x2f6027805104a2)) (q (w 0x2a1415581f50b59 0x72411b883f040e 0x14412889e7017a 0x1b6c48a404f809e) (w 0x295c52486c080a3 0x1b2446f86ac817b 0x2de05b86ba822f 0x5941bb821310b5))))) (q (q (q (q (w 0x7e419f80970472 0xa7c06989528343 0x1c8c54f874c8407 0x84e045897e840f) (w 0x10b421583d305c1 0x3fe07f88268437 0xf2c17b83db13d1 0x63c0c885008483)) (q (w 0x6460448252831f 0x132a120c2410411 0xcfc04b837711d6 0xcc4481425383f2) (w 0x34e069891a84f7 0x522109c3a90425 0x1402b814702e2 0x116c3a64147800e))) (q (q (w 0x24120a4ca590d82 0x5c60058057028a 0xa563b184590d91 0xa9e36384590ec1) (w 0x26ea0a3c1470fc5 0x1c31e42a9800e 0xaf64e281488563 0xaa415881470291)) (q (w 0x136c0b241478216 0x16d422c86e285ab 0x1d9422c86ca86bb 0x1be422c86b68727) (w 0x1a1c22c8674876b 0x161440a800e87b7 0x54408889c87ff 0x11643324407913e)))) (q (q (q (w 0xa840c3822e889b 0x18fc3ca879b0a32 0x15c29d85310c72 0x10444bd44578946) (w 0x1d9c22c86cc88b7 0xb9c17483748917 0x12ae0c086aa8923 0x12f628782b30225)) (q (w 0x1f9c1fb810306b9 0xd72267c149028e 0x261200ac011002a 0x4a1f4c14907d2) (w 0x51c04f84d9055e 0x254c1bb8187001a 0xa7414f833b04ee 0xc0c1f688450362))) (q (q (w 0x18ac3ca83e9099e 0x22c40a285050a2e 0x15c29d83f90816 0x122c153814908ee) (w 0xa542518147002a 0x11843cd890684ef 0x13840d481a30c26 0x1e7c0b284cd09b6)) (q (w 0x14ec19f81a106f6 0xdf414a84a3028e 0x9dc2388399074e 0x141402b81490726) (w 0xfbc3dc429f8916 0xf241ae81a1053e 0xe4c13b8471028a 0x51c00a80570292)))))) (q (q (q (q (q (w 0x1134518429f854e 0x8ba1f4c393048a 0x1e543cd8181120e 0xfa4273860f0c26) (w 0x128c29d81a1076a 0x11c41d3837d052a 0x122c28280570292 0xfcc0a3810306ba)) (q (w 0x8be1c98277053e 0x59213bc46b00ad 0x193448b82030466 0xf2c1bb83010206) (w 0x80e02b88b707ba 0x6840b284cd08ad 0x40c1ae8059067e 0x141446c820307e6))) (q (q (w 0x54117843104ee 0x122c02b845b028e 0xa540a48393054e 0x25f416480668467) (w 0x160c40b879b016e 0x139c30d86110c26 0xd740d083b507d2 0x111c1f9810301fa)) (q (w 0xdf41d3814507ba 0x8bc21882770466 0xe4c14a853b0946 0x15c0a4848b054e) (w 0x592033c147002a 0x12f448c40fd9282 0xa9c0a4845b121e 0x15c03388430826)))) (q (q (q (w 0x2c43cf4067938a 0xabc0a940b189e6 0x8be26a88ae82a7 0x22c420983a50822) (w 0x54153806700ae 0x213444b4233828e 0xad40724277925e 0xf0c0ac845c81cb)) (q (w 0x11e437d85610182 0x6340f581b9036a 0x8a405b84ff09fa 0x204c2c1861d044e) (w 0x141429886430c72 0xb744218263047e 0xaac25789d70532 0x113c00783e504da))) (q (q (w 0x135426b807103a2 0xddc1da8153099a 0x16419f82530996 0x40c1ae803d0426) (w 0x236410183f301ce 0x10c423b845b0916 0xa9c00a82331132 0x51c22f853b052a)) (q (w 0x19c02b83a506c6 0x120c24284ee807b 0x104c11788b08183 0x42444f83a50182) (w 0x19c01e89b500ae 0x1f0432685cc82a7 0xfcc45b88a906ee 0x227c06081531132))))) (q (q (q (q (w 0xe9401e8109136a 0xf602b8067028e 0x522033c80102b1 0x25fa01ec9c5007a) (w 0x6642754095812a 0x54e187898f135e 0x14c0a989851161 0x2014187837905d2)) (q (w 0x12240a3805708d2 0x1c8a0acc2bd007a 0x66635f86a300da 0x56402b83a50291) (w 0x38c55a8528836b 0x1a6427341b99252 0x188c40986150452 0xdf401e853b0c4a))) (q (q (w 0x275c421420382b2 0xfa410184fb0a0a 0x228c4cb8071076a 0xefc0dc8473098a) (w 0x24a41d8815307ea 0xe4c00a848b1162 0x12240a38469061e 0xe641d3803d036a)) (q (w 0x271402b81590292 0x51e0c2810c807b 0xf435c84590e21 0xba419d88b082b3) (w 0x22bc173899e836b 0x10440da88051186 0x1f1c0a941b99132 0x2014176833f036a)))) (q (q (q (w 0x8da101c05701c6 0x133426085b9047e 0x15c0c0806b06c2 0xdd418188450362) (w 0x1e8c316862b0f2a 0xed41bb809709b2 0x1e544588845036e 0xdd431580150606)) (q (w 0x102c0da862d02e2 0x564153805707f2 0x116435d42138292 0x84c238422f8e4a) (w 0xe4c101829508ee 0xa9c0a480570372 0x6e624588430a0a 0x6d445881710029))) (q (q (w 0xa9c0a480570816 0x15c013814682e3 0xc3c1fa898f007a 0x12843f241b58292) (w 0x26bc30c849d07b6 0x564153853b06ba 0x293c0a4898f061e 0x6d4451421382e2)) (q (w 0x18743158213067e 0x24a423983bf09f6 0x524421848b01c6 0x6141ed40e382e2) (w 0x6d60ac8057054a 0xfc4148837113bd 0xe6420383c901ce 0x84e02b8a4f028a))))))) (q (q (q (q (q (q (w 0x84c0ca886b0641 0x5940d08a4f028a 0x2782109c057074a 0xfa41da821306de) (w 0x138427384cd047e 0x18cc31885a70c2a 0xa9c29d81b50a32 0xa54251817102b2)) (q (w 0xdf41d3839901c6 0xe4c421848b0a0a 0x52402b81b9074a 0xb4090810c81c7) (w 0x263c27583f50a52 0x52401e830f0762 0x228a0b8c0570826 0x4840868027098a))) (q (q (w 0x263c0b883f50a52 0x104c01e830f0762 0x1802090c14900ae 0x7941da81b707d2) (w 0x5640a484a10c4e 0x3f20b8c2950726 0xa442d085a303d2 0x56429d81b707d2)) (q (w 0x1d0207ec2950726 0xed44cc81f503be 0x5c429582a101fa 0x15c20982a7007a) (w 0x39c181837106da 0x143c44e83f11202 0x51409081e707be 0xdf41d38399149e)))) (q (q (q (w 0x104c48883271132 0xa9c0a4805701c6 0x2e005801481c7 0x1f1c402833f02a5) (w 0xd7c40288ae802b 0x28fc11740fd86aa 0x14c432181218b4e 0x6d445780e7099a)) (q (w 0x22c41ee8015114e 0x14ec1d280fd0602 0x2c28281590862 0x210c02b80e3054e) (w 0x295c36040fd8292 0x157414782c501de 0x290431982a50b4e 0x15c1fc84150c5a))) (q (q (w 0x251c439417182b2 0x18ac2d3861d051e 0x5c40da85190c66 0x59411781e904ca) (w 0x14ec1aa835f0892 0x15c071850502b2 0x5c61c982950946 0x6d428c81210c65)) (q (w 0x229c07381590a76 0x128c0b8830107ba 0x2c2828203052a 0xe4c42180e3054e) (w 0x15c0a4845b01fa 0x1ec451f40fd8916 0x15c23680fc8243 0x28940f340fd81c6))))) (q (q (q (q (w 0x132c02c81fa82e3 0xc040d4835506be 0x132a0dac3e50a26 0xd541af83770162) (w 0x39c18185588163 0xc041ee83f307e2 0x6d429482a10162 0xa543e38159076a)) (q (w 0x12840a4801508ee 0x2c07e84130846 0x2c602b80e3054e 0x268c058825113b5) (w 0xa9c071803d0846 0x5243e3800b002a 0x5c402b80fd0826 0xa9c0a480e3002a))) (q (q (w 0x15c07e84130016 0x3f4209814912f6 0x24a40f3401580ae 0xe7c0a283dd07ca) (w 0x3f42098015074a 0x38c0a482a70016 0x2e02b817900ae 0x47408f80db006d)) (q (w 0xde188894c802b 0x243a01ec96f0169 0xcac1ee83e51252 0x2c2af40578826) (w 0xac01383f48163 0x14fc2a0878c8057 0x193c03c8664816b 0x2c103800b153e)))) (q (q (q (w 0x2c09d842a81c7 0x47643685e101fb 0x233208fc00b0fa1 0x13a0a4c00b0a86) (w 0x6dc0ea404f8016 0x135c2d941598016 0x6e627a84f3096e 0x22ba0eac3590c6d)) (q (w 0x79a0efc35906be 0x2c32241e58656 0x80e00588cc83cf 0x81e3ae8a890d85) (w 0x2c3ae87011199 0x1afc1c286ca8427 0x8ce40082c4845f 0x1da43ae85470425))) (q (q (w 0x94e00584628427 0x1a7c35d8a6b016d 0x2c2cb40b78e4a 0xa562a1874e851f) (w 0xa7e1ee83e11219 0x19fa153c5431529 0x2c32542b582fa 0xbb600588ce857b)) (q (w 0xa7e486829f1119 0x5820aec00b02b9 0x2c23341618016 0x57e005815e8623) (w 0x1f620adc00b02b5 0x2c21643218016 0xd66005842a864f 0x11921aec00b0851)))))) (q (q (q (q (q (w 0x2c217435f8016 0xda6005836886db 0xd9a1b5c00b06d5 0x2c32743678016) (w 0xe4e005884686e3 0x237a1dac00b1195 0x2c3d943db8016 0xfa6005858687c3)) (q (w 0x23f2203c00b11e1 0x2c2fa44118016 0x10a60058802882b 0x5b203ac00b00e9) (w 0x2c3db416d8016 0x10b600586348857 0x244a217c00b0ded 0x2c32444478016))) (q (q (w 0x11360058a4a8893 0x23ea22bc00b0c75 0x2c08844598016 0x5ee005817a8223) (w 0x29f20b1c00b02c5 0x2c112445b8016 0x8860058220844b 0x1b4222ec00b1261)) (q (w 0x2c34d44638016 0x119e005886488cb 0xd42010c00b0041 0x2c01f43518016) (w 0x11a60058ae0807f 0x1ea21abc00b06ad 0x2c479446b8016 0x127600589648917)))) (q (q (q (w 0x86a191c00b0645 0x2c54f421b8016 0x2e00581168947 0x57208bc02713dd) (w 0xc9c07385e90b06 0x12f619886471142 0x6dc143884102d9 0x275c294871b056e)) (q (w 0x6c425b830107ca 0x269c2be8605091e 0x108c250837700e2 0x4b425e83750606) (w 0x5e436688330d62 0x1e1c1d284310ece 0x13063bf874912ba 0x6dc00682770e35))) (q (q (w 0x7541288705013e 0x181424781b10982 0xc0c03889a70afa 0x1f1c25e837506ee) (w 0x5e425086cd025a 0x25742118787030e 0x20cc3588431074a 0x104c3bf87490ece)) (q (w 0x108e0bc86cc84ef 0x9de1d282771221 0x9de13b842112bd 0x24444af895d053d) (w 0x9dc3a4877f0826 0x130615b86d2897b 0x10743a489b10a51 0x85c13b84f105ae))))) (q (q (q (q (w 0x21f42608287041e 0x1dfc25e8869083a 0x130414382570e92 0x12f4434841d10fa) (w 0x43216bc7490efe 0x17041fa83c910d6 0x1d243c381b702da 0x2694181871b083a)) (q (w 0xa441b581b10606 0x15f42bf85570ba2 0x1c6c36680ef02c2 0xb744a782a102f2) (w 0x21f4260828704ae 0x10740c28693075e 0xdf43a4877f10d2 0x12f416b82770eb2))) (q (q (w 0xa1c03c8422850f 0x1d6425e83b30cde 0x1bcc43e427784ee 0xa1e0d284b70572) (w 0x15b216bc90b0c11 0x4c408843af836e 0xf264f289148223 0x74a211c4130a51)) (q (w 0x9f423044bd8052 0xacc12d892f122a 0x2840068866899f 0x8dc11c81790396) (w 0x247c4b386ed07be 0x1f841d988b50982 0x29cc24c84f506b6 0x279c256853d0fe6)))) (q (q (q (w 0x267423785288397 0x20a40c082d30506 0xae415b85ac8767 0xa414381d289a7) (w 0x134c1d982370472 0x8e2014c1cb13ce 0x13c41d9c23707b2 0x72c01484d703ea)) (q (w 0x5e408682408053 0xd04002800d030a 0x1fcc0b283a50756 0xd620e5c4d709e6) (w 0x21b452d43d9945e 0x25dc49744d982ba 0x20a44d444db8566 0x1c006829f116e))) (q (q (w 0xf2c434887f007a 0x14ac29484ad07be 0xcac527818702f2 0x113a01ec41312be) (w 0x756527887f03aa 0x1744115836b0ea9 0x1f741ec444f900e 0x15fc2f280b714ae)) (q (w 0x72c0df81e9089e 0xc54014880b02da 0xf74488889906fa 0xb6c510891f03aa) (w 0xefc26d803d056e 0xfcc195895f0606 0x6040bc841307ea 0x6dc328403d830e)))))))) (q (q (q (q (q (q (q (w 0x2c34b86b90592 0x14bc1ac400b82ba 0x15ec3ff882d0586 0x2dc0f48a570016) (w 0xa4405816d0396 0x149429484ed021a 0xf7c488892f123e 0x3341e582ff07ba)) (q (w 0x6040bc83bf07d6 0x39c13b8187030a 0x131c0e5400b807a 0x14ac1408a1905b6) (w 0x12b412d891f149a 0xfc4143895f062a 0xa0610e84131202 0x72418a841307e1))) (q (q (w 0xa4159894f15ce 0x94443589e705e2 0x2c01e828102da 0x7541f2892e8503) (w 0xe9406082510052 0x26740e540299132 0x1304294801305b6 0xddc3238301036a)) (q (w 0x133c086800d013e 0x5e448082870052 0x2c01e8187030a 0x11dc0c088610922) (w 0xe94060889912ba 0x1702005c4130502 0x20a414180291442 0xacc12d892f099e)))) (q (q (q (w 0x4e209895f050e 0x4c3888a7f02f5 0x1b04392812b0592 0x2c39c86a50d0e) (w 0x9dc0c2818102f2 0x4e2a08aae8017 0x582014c2b9056e 0x9c158403d80f2)) (q (w 0xae0158152836b 0xd7a0a9c87706d5 0x10dc3b341cb8f5a 0xff420185c283ab) (w 0x15aa158c73f0503 0xbfe114836b0362 0x8fc1228a8502d9 0xf66073803c86d7))) (q (q (w 0xf7615689570a51 0x6c42c183d90539 0x2140e7859b0c36 0xf642508a0487b3) (w 0xf961348a2c87b3 0x1392227c1031091 0x17bc307835f069e 0x12d44ba434f8716)) (q (w 0xd7a1c5c52b0a52 0x64a267c37f086a 0x28b408481890322 0xb3c1a6829b1422) (w 0x1bc25c4191838e 0x64e095815e80df 0x136e03b8a8302c1 0xfa2270c4d70fe5))))) (q (q (q (q (w 0x142e0ad84e58b06 0x118a28cc93b009d 0xcbc01d451d83d2 0x65e04b81968077) (w 0x5b2197c5e106d9 0x24462436d8452 0x1262004c9c7001e 0x994149400f895a)) (q (w 0x4ec19787dc8933 0x14c603b815e8a5f 0x1c9229dc8010585 0x101a01fc03f09b2) (w 0x26cc05041418282 0x94a26cc84f0382 0x9fc37a4547886e 0x8e425e823684ff))) (q (q (w 0x15661ca835e897b 0x1b3a2afc439064d 0x2afc34e45618a7e 0x61c0c086b90cba) (w 0x110c0f3456b82f2 0x4c42af456d8a86 0x112628284488abf 0xc2c18080570169)) (q (w 0x15e3bd874506aa 0x15c23884130169 0x1e43ab837706f2 0x5e436581870cda) (w 0xc9a02bc07106fa 0x24442188765153a 0x764054430b86fa 0x3743de8015006a)))) (q (q (q (w 0x5440a682cb059a 0x563bc86eb0e86 0xc2a054cab905b9 0x15ec41680b50302) (w 0x5e4365805702be 0x5e43658a9d0ee2 0xcf2165c7710302 0xb363b8818102f2)) (q (w 0xdf4238818110c1 0xc2e3b880b50842 0xa7e4888413053d 0x2d41be874506c6) (w 0xd1419b830b0ee2 0x20143ab430b8596 0xe0e1be838306ab 0xb2c198837d06a9))) (q (q (w 0x36c3de44218616 0x203c08d806103ae 0xbbc2ee8409002a 0xf0407680330046) (w 0x1d941ac878b08a2 0x10841b289110862 0x1bac3a1830b0706 0x61c336837d0ef2)) (q (w 0x61434881810d5e 0xd1419880b50a2a 0x15ec41685730596 0x15fc2b3857d0ade) (w 0x1b2c02b82cd02be 0x1cba00ac77102f2 0x374222814f0592 0x1de43a183830b6e)))))) (q (q (q (q (q (w 0x60435781870cda 0xd1419881850d22 0x57c2bd85730596 0x5e43658057059a) (w 0xa7a011c5cb0ee2 0xd8c019c91110c2 0x5c2030c37d0e8a 0xe5c18b89110826)) (q (w 0x17242ea802300c2 0x2d40c0837d0ef6 0x8e3b882cb068a 0x374064831702e1) (w 0x24442098431029a 0x1a443bd87790e86 0x15cc1a280b5030a 0x15c166815f0af6))) (q (q (w 0x1abc02f81790d96 0x8c00a866d0302 0xb2c3b8818706fa 0x18619a876480af) (w 0x8c00a82cb00ae 0x15c030835480af 0xb2c1988023002a 0x24cc1ac401586fa)) (q (w 0x40c08585be8047 0x1d9409d872e80af 0x326132841080c3 0x5ec06dc80100d9) (w 0x4ac03340dd84ca 0x154460406780da 0x4143f1809d11ce 0x1560d2809d055a)))) (q (q (q (w 0xdea076c09d1395 0x13b411d89d10992 0x2682076c09d01da 0x3b411e88c113a2) (w 0x69404e84ad00aa 0x69419684b881db 0x1152082c1130a4e 0x46e09d85ed04f6)) (q (w 0x14fc3c582770f1d 0x1ddc3b9414d8a82 0x5c607784a2829f 0x11620ebc0770725) (w 0x8213dc29b04c6 0x11bc42b42ad8a86 0xf7c1e542cb86f2 0xbbe4c58529059b))) (q (q (w 0x1b0a185c8930d85 0x39c1b84317882a 0xd163cd82bc866b 0x1c42fd81cb02c1) (w 0x64a04bc8bf012e 0x1f720e5c07109ca 0x1e440eb435589ca 0x39c13d41d78cce)) (q (w 0xd960df839284f7 0x1d121c1c4910e69 0x5bc3504397801e 0x10261f682ca8797) (w 0x93c20486291231 0x8c602781c90462 0xa7414d88890f99 0x44a204c04f0566))))) (q (q (q (q (w 0x6a4208c24710c6 0x1c8a210c04f0566 0x42435f444581c6 0xa0c4ea824f088a) (w 0xacc0e089f30dbe 0x108420480e7009e 0x1afc130874e888b 0x20f43a681690826)) (q (w 0xcb425c849f098e 0x9f41fc83ed0a4e 0x93c125859d07ba 0x1cd407382b310a6) (w 0x98602788970196 0x1d3c2fd80bb0e99 0x5fc0b781810d7e 0xb74257872305a6))) (q (q (w 0x1c8c210844504c2 0x1024073804f0566 0x27cc141811284c3 0xacc43182dd15ce) (w 0x143c118432d809e 0x214c0e489f30226 0xb2a118c04f0566 0x9c0cb4421861e)) (q (w 0x9f4082883f0842 0x225c4db80cb07ba 0x93c02782b30462 0x4162048261065a) (w 0x65e17382e906f5 0x8c61bd835306f1 0x24bc29384950595 0x1f12130c04f0566)))) (q (q (q (w 0x10418042cb87c6 0x10625884950462 0x95413082cb0a32 0x214c02881dd143e) (w 0xa5c016804f0566 0x5e43654231832e 0x1abc3b8872f07b6 0x5dc0bc879084ab)) (q (w 0x1464020892e85cf 0x13c159819710a6 0x107428982608083 0x13c02082e9830e) (w 0x75c1ce80b8865b 0x6c4010832d0d86 0xec16e8215032e 0x214c50f80410246))) (q (q (w 0x13c159823101ce 0xee0b6802d038a 0xec0bb82cb04c1 0x13c15988530082) (w 0xec17487708077 0x13c0b680210082 0x24540f08a3a8077 0xa5c02782b30076)) (q (w 0x13c04082608077 0x149c24a80d08083 0x65c1598853125e 0x143c1d1882e8173) (w 0x13c15988530172 0x6940e88041032e 0xc5a01dc02d0076 0x27dc39386a70256))))))) (q (q (q (q (q (q (w 0x29c0bf8177030e 0x2e608486c28083 0x39c0b6877103ae 0x24540d182d30302) (w 0x5b401082b30f5e 0x1b0a068c2970362 0x65e3b887910726 0x108c40288831251)) (q (w 0x4402981970826 0xacc4298169013e 0x1c401681b101ce 0x21d414180d0832f) (w 0x8415981970f5e 0x1b9a068c29702da 0x5b401081870206 0xec068808b005a))) (q (q (w 0x84020403b809e 0x36c1ed404181ce 0x34603b83708117 0x26da06dc84d0845) (w 0xacc4a781039572 0x5b401d8041009e 0x13c15980da8083 0x2b9c02040db8196)) (q (w 0xee01d804f0566 0x106027841311fd 0x4c422c41c58076 0x84353875d0592) (w 0xa6c131816f03af 0x1c9c02782b30076 0x7860b68021038a 0xa6c131817f03ad)))) (q (q (q (w 0x1c9c02782b30076 0x75e0b68021038a 0x1e4403b828f0451 0x78436181d70cce) (w 0xa740d881c50ee2 0x8402782b30076 0x6c44db403b82da 0x64c2bf88070452)) (q (w 0x5e435186bf037e 0x1c8c02782b30302 0xec55e80210e9e 0x64a0e2c10502da) (w 0x1afc13a81bf019e 0x6040bc82c70d46 0x33e39182b305ba 0x98c0678ab90389))) (q (q (w 0xec010874f009e 0x1afa067c10502da 0x39c0d8817906ca 0x2af4067829b112e) (w 0xec3a7804f0566 0x33e082816d0042 0x33a0e2c283140d 0x8401d874f030e)) (q (w 0xa9a01dc10502da 0xb4a067c03b030e 0x6940ee82dd0302 0x26da082c2af0346) (w 0xec1538105034a 0x2d401d41d7855e 0x248c24a88aa83bb 0x65c3b28a3b087a))))) (q (q (q (q (w 0x98c44b89150536 0x15ec3ff882d00da 0xacc0b6807702be 0x1b2c19e84110cda) (w 0x6a40c081790d5e 0xa9c2a1872f0566 0xa6c0d08056832f 0xacc4f981c904fa)) (q (w 0x98c073808a80af 0x6861598897053a 0x21d432d849511c9 0x15c040892f0a4e) (w 0xacc42986cb0342 0x5e40c086af0e8a 0x1cbc1538197155e 0x75c067803b0eae))) (q (q (w 0x104c1ee405783ba 0xec2a08056819f 0x5a41f683788077 0x59419d895880af) (w 0x199c36184db03d2 0x2c1c180570a86 0x8fc12f84e909da 0x39c42984af129e)) (q (w 0x2134293892f13f6 0xacc44b829d0196 0x42457141978076 0x48c0ebc2d1042e) (w 0x65c574825705ba 0xa74065884d125e 0xec28a82b3112e 0xb6c4718a0a832f)))) (q (q (q (w 0x1b413182990556 0x1dc0c9857b0ffe 0x14fc39986710d66 0x5e42b08181030e) (w 0x77641a83a5106a 0x7720f0c53f1415 0x253a0cbc03b032e 0x1454574825703ae)) (q (w 0x213449781230566 0x1b0a0ebc04f0196 0x15c06d866701a2 0x12bc4a7825f09da) (w 0x2134497852703ae 0x225c14e80cb01ce 0x65c02780210566 0x13b407c40578076))) (q (q (w 0x9a413e80df13f6 0x20e2068c2b3052e 0x214c4c3810907da 0x96c4fd850f0566) (w 0xa6c028802d072e 0xacc26e825f01a2 0xa0c4fd891481a3 0xacc068894f04f2)) (q (w 0xb41078a1e81a3 0xf22016c29b122a 0x253c0168ae9041e 0xb615988530a2a) (w 0x214c0168257035d 0xa22016c0d10566 0x239424b85eb12f2 0x20d41d2825f02f2)))))) (q (q (q (q (q (w 0x2652068c02d009e 0x3442fe85eb030e 0xb40278835074a 0xb601d816d00ae) (w 0xa1c02bc835009d 0xec016805d0302 0x34629f875a805b 0x142448a40db809e)) (q (w 0x15ec3ff819904c6 0x17435f81bf0326 0x61c0c081790d46 0x5b401d80db0566) (w 0xb439187530e6a 0x1d3c14a802081f3 0xb60b6802d01f2 0xb0407e84f90ac5))) (q (q (w 0x15ec3ff882d102e 0x3e621b87dd0276 0x98c11c81690535 0x3f616182c103d2) (w 0x17c03184030435 0x18e40a883570ac6 0x16a42ba85e70fea 0x1a8c55080fd0b62)) (q (w 0x5d40b786630d0a 0x1d3421b875102ee 0xa6c073845480bf 0x244ce834d06fa) (w 0x4ec07c80710472 0x1d3421b805f0d7e 0x1d3c39a89e70eb2 0x13c4a782c70566)))) (q (q (q (w 0x105202fc251052a 0x17c391406384f6 0x35202fc03b005a 0x13c159805f096e) (w 0xec0168251052a 0x7144a7405f8e6a 0xec027802d04a2 0x14c0b240f980be)) (q (w 0x85c10588910142 0x6840e380f90b5a 0x5e4351805d0d7e 0x253c43181870302) (w 0x9444f3804f0566 0x17c391803b005a 0xec00580da81f3 0x238a02fc0f900be))) (q (q (w 0xaac15785ad074a 0x13c41a825113ce 0x27e40c440db8566 0x24bc09183ed141a) (w 0xa0c167829b00aa 0x218c414834d04fe 0x15602b825101b6 0x85c279836f02c9)) (q (w 0x1542d6820b1122 0x36c431882913ce 0x15606d81e304a2 0x12ec17b885513b1) (w 0x17f44f384d513ae 0x16b414183a509e6 0xe0c279821700ba 0x218c02a83a50302))))) (q (q (q (q (w 0x279c02f80db1052 0xb601d802d04a2 0xaac167817f0151 0x15624a89208077) (w 0x1bb202fc4b709e9 0xbec05740a9890a 0x36e17c82f0815f 0x156207cc54306ad)) (q (w 0x150c2a340fd8a92 0x6662a4834e832f 0x2432060c0c1115d 0x55423541bf949e) (w 0x39620d80e4838b 0xe2a0ebc2f503bd 0x150c24541dd85d6 0x78e2a2832283bf))) (q (q (w 0xf2210ac32b1231 0x64441441c38386 0x86e24984ca8323 0x249c029816509e2) (w 0x9240fa823709ae 0xa601480b480a7 0x11220ebc2fd03ad 0x152424e42318a7e)) (q (w 0x96e12584d88493 0x3520e1c2b30385 0x4c43534261895a 0x5e42b0804e84d3) (w 0x14fc3b4427580ae 0x21408c816c84f7 0x14b427d411980e2 0x21bc265835908e6)))) (q (q (q (w 0x14bc2bd8331105a 0x5b405b8a571512 0xf9c02981f7077e 0x21a422780e1033e) (w 0x11b408c895b149e 0x53428884f308de 0x6ac12b84d70c3e 0x5e40c2802d0352)) (q (w 0x9d402b81870302 0x2de027827b016a 0x4b40a8805b064d 0x14fc3598a23002e) (w 0x8741a880a303d2 0x15cc0a1827b06c6 0x5e0b0857b105a 0x1b449c84f90a71))) (q (q (w 0x14fc3598a230e66 0x5c0b689ed099a 0x15ec3ff882d102e 0x6c4073810b02c2) (w 0xb1c13c84af0536 0x61c0bc802d13aa 0xf940d6827b04ea 0x60402e81e10556)) (q (w 0x13c05a80b700ae 0x201c047806c802f 0x269c2bd857f0ffe 0x5b429f86b30e66) (w 0x9ec13a823f04a2 0x2d402e81e10556 0x2dc02780570302 0x13c02b814d002e))))))))) (q (q (q (q (q (q (q (q (w 0x16e29f8670802f 0x13c02d8079002d 0x9d402b8187005a 0x13e29f8732802f) (w 0x4fc57481af0531 0x15e00b82b30a2a 0x19b202ac32500a9 0x1b2c0168187018a)) (q (w 0x2a6c365405d82f2 0x23e2a082a702f2 0x1fa2051c413002d 0x1e1405680ab00ea) (w 0xb740e48267047e 0x9b41418081029a 0x1bac3bc874300ae 0x4142b381850d22))) (q (q (w 0x1b40d080a3125e 0xacc2bd87ff0e5e 0x52c02e857f0ba2 0x1b2c0c3866d00f2) (w 0x150c00a802d02f2 0x2ae00b8541054e 0x2b611f824706d9 0x5c15981c90f91)) (q (w 0x2dc10d8914816f 0x6a4056894f042e 0x7a4051852b0156 0xb0c0d8810504c6) (w 0x1cbc16481a100da 0x17441b48331011e 0x15ec2bf87ff100e 0x1b2c336807900ba)))) (q (q (q (w 0x150c0bc8187002a 0x5c159802d054e 0x1aba00ac5410296 0x604153405d8a82) (w 0x5600a85410d5e 0xd8c1db83290429 0x5c159852b005a 0x23e19a804080db)) (q (w 0x18a055c02d00f2 0x2b609580638592 0x60415980ab0caa 0x2ae00b8015030e) (w 0xd8c05586bd0065 0x61c0c080a300da 0xce016801702f2 0x1aec03c8015011d))) (q (q (w 0x5e401680330cbe 0xcf40314033830e 0xacc357872f0d96 0x6040bc8017002a) (w 0x14d421e86c080c7 0x205c01e86970592 0x73c30d86110b06 0xdac07385030942)) (q (w 0x293c020892f0a56 0x5c159802d0826 0xcc0c08179002a 0xf640b6406d80c6) (w 0x1c841b58389002a 0xcc00b82b300c6 0x18e01681790d76 0x218c06580cf0b39))))) (q (q (q (q (w 0x18c0e48a331112 0x145409f806d0e42 0xce01980170566 0x18e08b84c7093d) (w 0x195432f80ad13ed 0x117c00a82b30066 0x6040c38179002e 0xacc3e689148067)) (q (w 0x6943e4406d802e 0x1b600b82b300da 0xa7406180e70431 0x5c159802d00da) (w 0x544e480210e7a 0xec4db406d8066 0x1b0c04280670d4e 0x30c131872701ce))) (q (q (w 0xacc0168897053a 0x2724010873d002e 0xfda01dc033002a 0x34c14b821100aa) (w 0x1b9c51680170566 0x84036803b039a 0x5400b82b31392 0xbc031403b8066)) (q (w 0x28cc444883f137a 0x15600b82b30392 0x45413e8af307b9 0xec02a82b30226) (w 0x28b2031c017112e 0xacc02a80630f9a 0x16d2033c03b002e 0x5403386d901c6)))) (q (q (q (w 0x39c0e3802d06c6 0xb7412787cd0536 0x18c43a81130506 0xec00b82b300aa) (w 0x18c3e6829b0212 0x5c159803b00aa 0x82445e88748077 0xd8c084829b053a)) (q (w 0x1400b82b3005a 0x1bc06f40558076 0x44c0d2837101ce 0x1e400a80170566) (w 0xcc33386c300c7 0x27d2033c055005a 0xd8c14d8209117a 0x1400b82b3005a))) (q (q (w 0x18c016406d8076 0x2ec073806c80df 0xd8c2fd806f0cca 0x19c01089c9005a) (w 0x79a036c033002a 0x15403680151126 0xb41b180670bf6 0xb4031865e80cf)) (q (w 0x15602a80670d76 0x21d40e0828307fd 0xec0448515027e 0x5c159824f129e) (w 0x7cc169406380aa 0x5fc03184af046a 0x5c1278089129e 0x1a9a031c0550076)))))) (q (q (q (q (q (w 0x39c0bf89f70116 0x225c14e817704c6 0x1c9c05380170566 0x68c0bf810e80cf) (w 0x19c0e888ef034a 0x15403189c90042 0x140198015002e 0xacc08140558076)) (q (w 0x27240108067002e 0x253a031c033002a 0x5c159806315ce 0x1d7430b81ce80c7) (w 0x1dc439386670d86 0x17e404b86ca80db 0x1341b0843100da 0x131404988bf12b2))) (q (q (w 0xfb4250849f097e 0x21341dc83dd0a4e 0x218c11f824f0b3a 0x225c14e80e700c6) (w 0x145409f802d06c6 0xcc00a80170566 0x15401d800d0022 0x24ec04086ee8077)) (q (w 0x1ec2cd84a10a4e 0xd8c3c8866713fe 0xb40d880170566 0x7244e480210ee2) (w 0xcc00a80550076 0x2142ad8192809b 0x6c401681770d86 0x1340bf86a70e4e)))) (q (q (q (w 0xec0e489c90042 0x18e00a803300aa 0x205c3b984290eb9 0x64c2bd87ff105a) (w 0x18c17386c3010a 0x1a9c3938771005a 0x2724010804d02fe 0xcc02a803b0392)) (q (w 0x9840e14015802a 0x5c4a780150566 0x874156873d0043 0x1a9c52f860c8067) (w 0xb43ae820702de 0xee39380170566 0x164c2cc87ff1032 0xb4333807b0452))) (q (q (w 0x5412f823f0362 0xea019c2ad0066 0xee156857f0b5e 0xcc41e1852f0171) (w 0x7ac0f684cb045a 0x201c114822703d2 0x1dbc23b84e90076 0x1d744fd852704da)) (q (w 0x21344db8773047e 0x19c333807b0042 0x1dac39d873d0e4e 0x225c14e80cb055a) (w 0xacc016821d0066 0x15a2010c015002e 0x1cf41f2819103f2 0x544148ae7038e))))) (q (q (q (q (w 0x840b680170566 0xd041d687ca8067 0x7d402984f30996 0x28ec02b84b509ae) (w 0x11dc143802d06c6 0x5b400a825110c6 0xee00b82b30042 0x3940c440338066)) (q (w 0x13cc05980250776 0x68c1358891042e 0x944414802d06c6 0x5c159802102da) (w 0x3e42e34025802a 0x5842bc85ef145a 0xcc010816d0b22 0xa6c073899300e2))) (q (q (w 0x62404480170566 0xa6c49783f90246 0x20a4169834d0506 0x5c159802102da) (w 0x15a026c025002a 0x1340bf82cf04b6 0x20a401683631326 0xacc00a802102da)) (q (w 0x80a026c025002e 0xa0c49783f910b2 0x213c3a08543059e 0x4fc012804d0472) (w 0x5b412888290a2a 0x5c15980150042 0xd3452e40258066 0x4fc11c88910e82)))) (q (q (q (w 0x5bc43c88290a2a 0x840b68251004a 0xce00a80170566 0x5a414d834d0075) (w 0x840b680250066 0x8600b80150566 0xa7c2e083ab03b9 0x5e405080110826)) (q (w 0x9440c380db10c6 0x145409f802d06c6 0xacc4c98021002a 0x3c2714011802e) (w 0x145409f805100ca 0x94401080170566 0xa5c0674025802a 0x97412b8057002e))) (q (q (w 0x10401280150042 0x5401080170016 0x540088926804b 0x5c012894f0416) (w 0xacc43c84608023 0x9e40c082d30022 0x840128017129e 0x9e4169820f002a)) (q (w 0x253c0108181002a 0x982016c017004a 0x2814010400f801e 0xa0c2114033802e) (w 0x5401984b700ae 0xacc012894f0042 0x4448a4021802e 0xb400780210346))))))) (q (q (q (q (q (q (w 0x5c1598015004a 0x10ac33c82028023 0x1a1c0778710802b 0x49c0c18038802f) (w 0x9615283e08043 0x1afc3a6813b0e45 0xce0fa84bc805b 0xe622685d902bd)) (q (w 0x1e003800d0141 0x79a01dc4e502bd 0x150c36140418616 0x1a240778414809b) (w 0x10436140518e26 0x14e181848e8083 0x259a02ac7fd0181 0x93402f4057883e))) (q (q (w 0x1c166886680bf 0x295c34f4007847a 0x18e5248725025a 0x1ffc51f86b50c0d) (w 0x1962be85570af6 0x172033caa90e21 0xfe40cb406d8016 0xd6c46a406f8046)) (q (w 0xcec1d040818fe6 0x23e47388f68113 0xcca049c58f03e1 0xcfc4cb4097860a) (w 0x28e01388708143 0x1aca055c26f0a0d 0x150c29f86a704ee 0x2ce3fd835c815b)))) (q (q (q (w 0x2de08383cb02d5 0x2e62a1843703cd 0x1d9a060c1830d25 0x30e0be86b1025a) (w 0x3162a1814d0ee5 0x5e434981710d99 0x1d9c008871b030a 0x302065c0c50e62)) (q (w 0x314008871b02e2 0x3063b387310d9a 0x304337807706a9 0x1d9c39887050d9a) (w 0x417040c1818a 0xe4410183cf078e 0x10b422d80a5071a 0x5dc358866f0872))) (q (q (w 0x47c2f3877d02de 0x26c05b40018ece 0x1cc400080c08137 0x60658773018a) (w 0x1ac422d81770779 0x1cc2060c36302de 0x47c40c87671512 0x33e06287050002)) (q (w 0x406780c10d99 0x1d9c06280cb0ee6 0x10cc1c085c28003 0x133c14082030856) (w 0x235a060c11f0fea 0x7540f340cf8662 0x428e823881a7 0x1ac4366812b0592))))) (q (q (q (q (w 0x53a06dc731018a 0x1c6c06b817b0886 0x442c282db05b2 0x1dfc1f484070b06) (w 0x31406d812b0002 0x72c39886b10d9a 0x1cc435880c50d9a 0xe942b6877281af)) (q (w 0x3fc4e740db86fa 0x118c2de84f70252 0x7a402c84c30062 0x31439882390476) (w 0x404e837706f2 0x43c580db04a2 0x35c39886b10592 0x1dcc22180fc8063))) (q (q (w 0x2c42f7851b02f2 0x4c43b340598002 0x1ac4062805881b7 0x7a406d846280b3) (w 0x27401880590472 0x1ac416480c50002 0x1432018c0d70e62 0xf5c202847d0336)) (q (w 0x14d429b838106fe 0x17bc31c835f01f2 0x1d643a380b10886 0x16634986b10ee6) (w 0x15b206dc3850ad9 0x36c02c8173077a 0x1d6435882c90ee6 0x1640bc80d680b3)))) (q (q (q (w 0x31439880d70062 0x2740af86cc8063 0x106202cc00100e2 0x276000851b04a2) (w 0x35a062c54301a5 0x34e337817f02ee 0x134c41482cf0061 0x13cc1d9820d0152)) (q (w 0x1e2c27a805f11aa 0x43bf80d3072a 0x44062809d06fa 0x5fc5538a528063) (w 0xc43c7845f0306 0x2a606283bd00bf 0xde2069c4750d25 0x16206bc23b13a2))) (q (q (w 0x4427a80d70186 0x35c03880d30002 0x1e2c27a8a0f0d9a 0x2a402f866f072a) (w 0x274008871b0062 0x47c40c80c506fa 0x13d2000c5430002 0x2a2c265403181ae)) (q (w 0x13cc24983ab074a 0x32c3b9405989e2 0x1e40a940018002 0x4ec0ad405f807a) (w 0x1a542828446813b 0x60433940a98002 0x31629f86948187 0x104c34783f90151)))))) (q (q (q (q (q (w 0x75c26a80548153 0x104c054869110d2 0x102c34686831162 0x14fc1a2851680ab) (w 0x1a541fc80010a0a 0x22c405784a10826 0x252a054c68d0d06 0x1c0c2a883c10b12)) (q (w 0x30a057c505040a 0x9c40578231087a 0x188434586810cee 0x2be0ed8545057a) (w 0x134438182850155 0x2bc29a85330876 0x141434586810cee 0xaf431080b10c72))) (q (q (w 0x1a1c25481db0a8a 0xed4058862b0a2e 0xd0c1fc80010a0a 0x122434686831162) (w 0x104c34a854500aa 0x30a02ac0a90d22 0xb2422b40a98592 0x10c405485348157)) (q (w 0x194c55f86748153 0x61c0bc86850ce6 0x18e405488990302 0x1541f480b10b06) (w 0x15633f86950a7e 0x1a5402a85050001 0x19fc21480c280ab 0x101c2ae8639105a)))) (q (q (q (w 0x434383e90162 0x116202ac0550016 0x994054c5410592 0x19f402a86910002) (w 0x5e433a812b0022 0x15633f81810ce6 0x2be21984351041 0x30e32e80790e1d)) (q (w 0x2b5a065c5430d11 0x1f5420a83710256 0x150c39340d386e2 0x442a0871881b7) (w 0x3862a18a5481bf 0x1dba072c5410d95 0x150c39d40f98a86 0x150c3b540ff8016))) (q (q (w 0x20d40c280c48207 0x41e2a18666820b 0x1c4a084c53f0e39 0x152085c0110a86) (w 0x1194084410f81de 0x158402d810500ee 0x4160c381790022 0x1582084c0110211)) (q (w 0x150c353411382f2 0x4ac29d817a822b 0x42c16780db022a 0x1940ae4117858e) (w 0x4662a0872e80cb 0x8ca091c1790d71 0x37408c41278256 0x604072805d0002))))) (q (q (q (q (w 0x37c02a800b02f2 0x99400040558016 0x155c149804f00bb 0x1dc07781610afa) (w 0x61c0bc805b0ac2 0x37602a8109018a 0x40848265009d 0x42406282a5020a)) (q (w 0xa2c04540c580aa 0x5e408286b30ac2 0x13c13281090302 0x37402a81090002) (w 0xc0202ac185018a 0x1d72045c4c112be 0x150c39e40c58a86 0x59445d81be81bb))) (q (q (w 0x14841ef82dd0416 0x1fcc27984f10602 0x38412b84d70cf6 0x3744ac887d0116) (w 0x24d2045c48700aa 0xadc070410584ae 0x174417f41298572 0x13f431286231026)) (q (w 0xdf446d816508e6 0x293407c412d8f26 0x4b40f484c7075e 0xa5403d80db04ca) (w 0x44277852b0736 0x140c06e810b043a 0x22c26a82fb090e 0x97c083823f0002)))) (q (q (q (w 0x384094828305ba 0xb5c247414380aa 0x250c06d830304ca 0x147c25680f9036e) (w 0xbec08581430942 0x50e02a80010116 0xefc247860309fd 0x44a183f30606)) (q (w 0x52c13280da8297 0x147c25680f9036e 0x140c02a810b0942 0x52e000808b05f6) (w 0x2934002800d0481 0x99409684c703f6 0xe6c14a807b01b6 0x39c0a584ef0a56))) (q (q (w 0x8fc12f81070286 0x384141800105ba 0x42c10e80110252 0x121c281805501ba) (w 0x4b604584d505f6 0x50e17d81a90a25 0x50c09684b711a5 0x149a045c08b09aa)) (q (w 0x4b602a808b0252 0x114204ec0850139 0x5bc08a88590262 0xc1c182809d009a) (w 0x179c40c80c50206 0x6dc13282930b4a 0xa520a1c0550216 0x123418181430112)))))))) (q (q (q (q (q (w 0xa4c2d187bf091e 0x6dc06e80db04ca 0x128408589fb01f2 0x154094812d0906) (w 0x256420680010116 0x4b4241805501ba 0x1ec0bb81068113 0x16ac160407b80aa)) (q (w 0xb7446d82c703d2 0xf0404b414389e6 0x10bc193848f091a 0x164c2ca882d0c0a) (w 0x1ec0a1823f0452 0x9940db80dd0206 0x1ee09880550216 0xe6c047806b06c1))) (q (q (w 0x5dc03d82950676 0x454225885901b6 0x3c4075804d02de 0x31440d80cb01de) (w 0xbec26a800108ee 0x4a44fd80f90216 0x15424184a10116 0x256404480e7025a)) (q (w 0x4b4241805501ba 0x22c02a81290a52 0x22c06e84a680d7 0x5941a980550356) (w 0x13cc3f982dd0416 0x1ee035825709ae 0x13404d88f9033d 0xfc406280cd10da)))) (q (q (q (w 0x15406d80dd07ea 0x250c0bb83ba8113 0x15414a809d009a 0x3141fa80e70112) (w 0x1efc40c848f0606 0x418e85a30b4a 0x1ec150852301b6 0x13cc25080f9036e)) (q (w 0x95c26b81050fe6 0xa9c02a810b00d6 0x15602a883500aa 0x1ae1508a3f0001) (w 0x43c027818110f2 0x2d441a81850212 0x20d4089857d0aae 0x1c4087816080f7))) (q (q (w 0x17f40bc80d70ac2 0x6140848011074a 0x5b405a8251106a 0xf2044c07b00aa) (w 0x5e402d8561021e 0x20d40c28109030e 0x1ee04480d100f6 0x1e406883a50061)) (q (w 0x94441a801100e2 0x22602a816d016a 0x8dc0d8805d0525 0x4ac13280ac8117) (w 0x60405a8163057e 0x2240b0857b0ffe 0x20d4087818700b6 0x7a4045408f8212))))) (q (q (q (q (w 0x944163804f011e 0x155c02a816d016a 0x16c04481610afa 0x42441a810f030e) (w 0xa440d889f08117 0x155c04588290542 0x16c04481610afa 0x42441a810f030e)) (q (w 0x1540b680b504a2 0xb1c03588288117 0x155c0f4804f011e 0x2d404481610afa) (w 0x61c02d805502da 0x13e0848835021e 0x13c11b80590471 0x94441a808b0be6))) (q (q (w 0x1ec02a816d016a 0x20d40898835030a 0xa9c0bc80e4809f 0x1540b6825100b3) (w 0x2044f588d480b7 0x26443c406b809e 0x5a440f806b097a 0x2c026816f02ee)) (q (w 0x4402d80590472 0x166027805502da 0xecc25e82b901a9 0x5b4128804f0022) (w 0xa84007405b80aa 0x5842be85570522 0x20402b80cb01de 0x164027805b095a)))) (q (q (q (w 0x1c411b81b113ce 0x1540b682510472 0x13c00580dd0216 0xa4c02e811880af) (w 0x1c40b0857d0aae 0x43c11b82390362 0x16402a816d030a 0x16e02b80df054e)) (q (w 0xa41538797009d 0x5b402d8057048e 0x104c153405d80aa 0x1ee027805700d7) (w 0x274403d84c11285 0x91c009801100ba 0x5b402d824b00ae 0x1a009c04f00aa))) (q (w 0x61420985290762 0xa9c02c81550022 0x15c1238029049e 0x13c02a816d00b6) (w 0x1ec4a140078026 0x92c25c832505ee 0x1c02a816d00b6 0x3c05d00ae)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,114),(1,14647012050793696149510),(3,1392769),(4,72846193220876314833387662),(5,136905372737665),(7,1121528813870055600),(8,183),(10,7600761199083632992344),(11,819738701105192983),(16,534850550051423518200377278598),(17,12766119758996068589594),(18,4722911482202137485337),(21,8523368653385798639754),(22,113260301500443),(24,72845455409661261185933454),(25,8486322025807343886504),(27,118761148637319),(28,157240632008718),(29,70370824765454),(30,1288072926217814033),(31,157240632008726),(32,1008893186540175390),(38,123155906568222),(39,2031745),(40,67706561197879582607532058),(41,1612398074985766950),(42,1056815),(47,100955858448253203230482449),(48,131948911779867),(49,86871887831067),(50,53196979079923253549154326),(51,100059182260251),(52,113812742217867),(53,136905305563265),(54,1121520012743417884),(55,106398237948579650978144282),(58,12322888955985366491143),(70,114363102011527),(73,1819486138248028170),(74,114363102126219),(80,113812742463627),(81,114363102060679),(82,12765583798204147130397),(84,508939196841566234),(85,544998783004925981),(87,117269494288334069109948482),(88,3383424),(89,1589821252104241226),(91,10671472775),(92,6510305360),(93,3579078221850168516630),(94,86871888060443),(96,1010197761372883686390122430489),(97,7600878292668978028559),(98,15033442394),(100,4722884429266077171738),(101,123155503915032),(103,1558357078010716186),(105,5756032739715620003862),(106,9187564043773922443440),(108,3166841946425577600608726120151796729356886022),(109,15033442362),(110,15033983105),(111,16107184182),(112,1008905284121591937),(113,7600707147087380471830),(114,131951999590430),(118,75264524651106718908276895),(123,14462490561363849658374),(124,126458870636646),(126,1585329197751697425),(127,136905371951171),(129,15033442405),(131,123154967044112),(133,15033442358),(135,1013393482733314071),(136,27808651491857247890653213),(138,123155772350492),(139,67706819582901549866934297),(140,16107184186),(141,4198949050900658098745571769835542),(142,3394610782212584628246),(143,3506304),(144,13909362977973501091862),(145,123707272380446),(146,87421308977242),(147,10588696838177907007517),(148,1121519464934113409),(151,85837127803408787347546131),(159,15369437304),(160,576524531696025650),(162,8412728724089973891266),(163,8301854575173032886406),(164,6510313560),(172,4722830383870988599310),(174,157232243359766),(175,157232243359758),(176,157232243326990),(179,1012654900665982928595003260938),(182,1425454),(199,203417369329699),(201,1288061931101593614),(202,873792345753075846),(203,193520556793944),(204,1855545175393804336),(206,14905419600110310195234),(207,873793445264703622),(217,11437526291494759424041),(218,1171591),(220,75264524538501884481355806),(222,10847144907794660253702),(223,1035946675645563080),(226,1288142746279993366),(233,1035927981128999046),(239,6510280733),(241,544997684231667760),(242,9187577558973267247304),(243,70375254491216),(247,1342097980676988938),(265,1117015863091495002),(266,9187559539076260069576),(272,3288653839),(274,4722830383871055749134),(279,8855364983771751915550),(289,127007485771922),(292,62128917250127),(297,1585337444088905816),(298,10552618559841856389142),(300,136904768684201),(308,8264843959346414444571),(320,123314123386405014953541657),(323,16712081577),(330,123159127793742),(339,16107962497),(340,13892763783),(344,136129065463146919050731739747913897811974),(346,10536566808),(350,3440768),(362,8855473095458623422634),(367,1468216364308684806),(368,30226244894692669982834698),(374,576511335945879578),(375,136903359135890),(377,1585333595798102089),(388,23757373539),(389,123155906273310),(390,136904701452438),(392,1585337444088873040),(393,127008089751687),(394,1035941177416278150),(398,11437499272096421175334),(399,130567825837508035028238344),(400,1585329197751664657),(405,16711983320),(407,1292583126337929242),(409,2028466290842674116885172300431366),(411,1486230763086635018),(412,1486237360156401674),(421,63140926235448714103665726097522753602),(426,576510784042164238),(428,1558296054712647706),(431,1585337444088905808),(435,1504246261309063238),(436,1504246261309063182),(440,70370824732686),(441,12322934001327489499150),(465,8412670175645416308881),(482,1522266157712302098),(493,1288061931101593622),(500,3539072),(515,3408000),(519,1026940025743884441),(522,70370824765462),(530,127008090218646),(532,940939013525417476616874319901),(533,70375254458448),(535,12765561280206010277917),(543,15052993577442286829634),(553,555396320173131399113672140928788847935498),(556,576493741612089370),(557,576514084724932637),(558,576514084724908058),(563,4722884429816101527578),(564,1288108661419532310),(573,1693423836756484184),(574,33853944717761840547381292),(582,196819561537571),(588,11437499272096353927190),(593,576510784042164246),(597,15369773084),(601,136904701575337),(608,136903694917813),(615,12987084341976249262157),(617,9187505471139035340972),(623,8412692695292820635790),(624,1121528813869990061),(629,127008761307302),(645,576477796478664718),(663,3357676757270472679438),(664,1288055334031802385),(670,16711999657),(677,14351864145614343323654),(678,1040456872140914830),(679,14499438098204019736582),(680,14315123789751604543522),(681,14942159955973048975366),(682,15089733908562725388294),(683,3449143),(686,3547451),(687,12765583798203610259485),(693,10552551020138882097206),(694,6510215197),(696,1026940026213752974),(698,3514653),(700,3383583),(705,3547423),(723,3547447),(730,711649014735487006),(733,1035926881885814886),(739,702641815480746012),(744,3481935),(745,3514703),(753,3039579),(755,3514715),(758,3394610777814538117142),(760,1585329197751689233),(763,6510305368),(770,3449191),(771,11585073225236054728730),(774,1414180314733232157),(784,3449203),(876,80273610948666),(881,80273610948698),(883,1008886590141939808),(888,9150287705671201398812),(893,29922832695026112912244742),(894,116009685147786),(895,14020102016151365050397),(896,1116976276981891161),(927,123615100291544634567647238),(976,113813211979918),(977,113813212225681),(979,1008859099196284955),(981,126450682552347),(991,3481959),(995,118761216139399),(999,576504185093308433),(1003,8855139796093801996316),(1006,1288079525166702606),(1015,123155772055610),(1016,13872496542762679066649),(1018,3514721),(1023,3416379),(1030,86867928875038),(1033,3547439),(1035,3416445),(1036,3514655),(1040,14315123807345938333762),(1041,10469777501),(1044,132503769120943),(1046,3416411),(1048,114363102470286),(1051,23576857725373137717116934),(1058,13208413754460270542886),(1068,15033663581),(1070,1080987070167130256),(1071,1035927975893524519),(1078,1288079525166702614),(1081,1666398390298755122),(1086,136905372663977),(1090,8264857500385557954656),(1094,8486475167988299972808),(1095,13651108582383788974135),(1097,86867928915998),(1110,14496882823),(1112,1026944424662892738),(1116,5829855740962542395422),(1128,53332421525578),(1131,1558298803491651610),(1136,127007687565462),(1140,38689205310399632647012378),(1146,114852675747837181495312435),(1159,75264635363109006095425736),(1166,14563418203),(1172,127008090243279),(1173,1121528814205984976),(1179,136903694131257),(1185,14497251526),(1187,14496194583),(1192,8560329705972183711912),(1196,1121521666105114818),(1199,136905372664009),(1205,1585329197751697487),(1206,1612416766616059942),(1207,16443408573),(1209,1582191371073917348503010435743750),(1213,14497210569),(1233,1049465169229701254),(1254,9187564045974489211056),(1262,1085464278964944977),(1264,111612242813070),(1267,16175112368),(1290,16644874357),(1296,16443400372),(1299,931005871798895127404382470200),(1304,8855148803289835233310),(1311,11437499272096421175318),(1319,1769667),(1323,711654509138894875),(1329,132506722099345),(1338,117570471175457090184601610),(1340,13872496542763753201720),(1348,10551947481162623344671),(1373,927828388549615631),(1383,136347495161883),(1384,1116976276981882938),(1397,103915124400218)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2261234 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x7a4132812707b5 0x1b40008119000e 0x5e4072810f0302 0x37c02782a7030a) (w 0x21f414180e08027 0x2c09482dd0a52 0x5b40098251009e 0xa6003820b00aa)) (q (w 0xa441481f50251 0x2c003805502da 0x20a2009c04f0026 0x5b4105820d139a) (w 0x4c003804f00aa 0xd4182831e8053 0x41c03a80d90666 0xdf409883c1052a))) (q (q (w 0x44421780ed02ee 0x13427980c5025e 0x123426a811510b2 0x128407c82cf022e) (w 0x35400780cb01c2 0xfe420d8959050e 0x40c07f89e70026 0x1efc2e8855d01ba)) (q (w 0x16c42f385750b5e 0x42c0008265057e 0x36c163800703d2 0x5b4014812905ba) (w 0x1ac027800b00aa 0x1aa003c013009e 0x13c009800704a2 0x23d2003c05502da)))) (q (q (q (w 0x2c422c82ed0c72 0x21401d400b800e 0x25b42954013800e 0xd645c86ce8053) (w 0x94a01dc0070621 0x1c1af404d800e 0x15600384e6809f 0x23a202bc00706e1)) (q (w 0x1c0584059800e 0x17600383e880b7 0x101a035c0070579 0x1c08f406d800e) (w 0x1ee003841480eb 0x10aa040c0070851 0x1c0f34085800e 0x22e00384588113))) (q (q (w 0x1f3a047c00708b5 0x1c23d4097800e 0x26e00382248133 0x117204ec0070695) (w 0x1c51340ad800e 0x2d600384668163 0x128a062c0070dfd 0x1c0ac40cb800e)) (q (w 0x35600382ec81a3 0x133a06bc00701c5 0x1c06440d9800e 0x36e003811a8193) (w 0x5206ec0070a15 0x1c0a04015800e 0x96003802481bf 0x102070c00706a9))))) (q (q (q (q (w 0x1c0284041800e 0x30600380c080a3 0x3a003c00701a5 0x22340df400f84a2) (w 0x38e0c2810e81a7 0x1cbc39382490e45 0x3ae1fc81de81cb 0x64c038833b06ed)) (q (w 0x5e42b586b90e1e 0x22c403a881908de 0x1c2434e870d0e2e 0x3b4075871281db) (w 0x110c05540eb8d3a 0x3ae0c080ea8157 0x222076c58300b9 0x1dc04d40f18fde))) (q (q (w 0x3fe134875c81f3 0x2212081c37d0111 0xff404e41058202 0x18e4027804d12d6) (w 0xdf404241078bde 0x3ac2fb87128213 0x1aa075c3f90e22 0x5f4355410b8c42)) (q (w 0x4fc15280ab0d1a 0x439587170542 0x247419540ab8022 0x285453c410f8ec2) (w 0x126c2dd810f0f06 0x1204055831d0362 0x16c31587170906 0x1742d380010e56)))) (q (q (q (w 0x69c0d680110356 0xdf405c87608157 0x120c055877b09de 0xdf405c40ab890a) (w 0x3e612280f8821f 0x1cac00080810955 0x2ac3b6805b0c72 0x174036855d105a)) (q (w 0xa84177406d8ec2 0x2ce059804e8157 0x1c9c436813b065d 0x1c41bd41118eba) (w 0xcc4059411380ae 0xbc051837b06fa 0x28e21b802f804e 0x434013825113c1))) (q (q (w 0x224c01740b3819a 0x28fa017c6c30d82 0x1c4439287010156 0x155c2f7803b0146) (w 0x11a4088857d0af2 0xfac3e3837d01ce 0xfbc013837b0662 0x334008810d005e)) (q (w 0x2174059816d077e 0x43401387c706f6 0x44a180cd0022 0xd6201dc3eb07de) (w 0x20b40be885900c6 0x2ae1df84690af6 0x1b9c36c843701b5 0x286055816d0142)))))) (q (q (q (q (q (w 0x284371833f0225 0xcfc08783748143 0x28436186c10b6a 0x334073803b01f6) (w 0x47436c403b87de 0x16d437386e3086e 0x3341df80e701f6 0x1a1c15887248143)) (q (w 0x110439b86e10ebe 0x1ec04480850146 0x39c088801901ce 0xcc401d808d06fa) (w 0xbc1f7802706f6 0x33400880a1021a 0xfbc01d8069077e 0xbe07684688033))) (q (q (w 0xee51881e30d9d 0x1b8c198852f0db1 0x1c41f783bf06ea 0x1a606680270b6a) (w 0xe941cc836f05a9 0xac0ca819f00d2 0xfac06682eb004e 0x132411e40278032)) (q (w 0x1314275402b86f6 0x95401d86c880d3 0x1d440c8181000e 0xac0b68069121e) (w 0xe9c0a283a507be 0xde41bd837d073e 0xbac07386fd004e 0x1b400c845f07de)))) (q (q (q (w 0x1c0028146800f 0x1600c80cd0022 0x2344092400782f2 0x141df833f020a) (w 0xdea003c331000e 0x1400383ef02d2 0x1aec0db8498800b 0x155c01786c90d72)) (q (w 0x1b4180400780d6 0x9e036840e8033 0x2562015c06d09bd 0x1b42a6402f80da) (w 0x1a603685708077 0x134a004c06d0011 0x1b41d1408d80da 0x1a9c095805080db))) (q (q (w 0x146008817f0306 0x28649480050849 0x94400784e10119 0xb8c172888e801f) (w 0x28e38f80010216 0x28e05180110e15 0xc3c050840b0055 0x1fc09c815e8057)) (q (w 0x28c07481668157 0x1b0c077807a8167 0x68c01940cd8d12 0x2ac53a80ae8067) (w 0x2140a488190702 0xa06dc0a300ea 0x28c2a940038146 0x3b6051855481d3))))) (q (q (q (q (w 0x152a07dc0a31041 0x28c2a741058146 0x436051873e8217 0x10fa088c0a308f9) (w 0x28c22941138146 0x45e0518a74822b 0xa0204ec0a30139 0x28c4b941198146)) (q (w 0x30605180c08237 0x41a057c0a3015d 0x55403140a38146 0x41e008856a80c7) (w 0xa3208fc10501f5 0xb7411b82a10362 0x181c16282c703d2 0x49613285a50b62))) (q (q (w 0x1ec041813501d9 0x1c5406080b300ae 0x1d440c80ab0daa 0xda41a380888167) (w 0x49e03a85d306fe 0x7c18c8105015d 0x4d4213836706d2 0x42c07b401f8156)) (q (w 0x3ec1fd814881ef 0x36c1fd80fa8253 0x1d440c80ab022e 0x9628280248257) (w 0x13f4082847f0aa1 0x63413281eb03da 0x4be0128732825b 0x1712096c6fb0259)))) (q (q (q (w 0x178c439413f8216 0x2f405a414186b2 0xfd403483f6817b 0x1ec4a380d480d3) (w 0x268c12c81d281ab 0xa20a1c011115a 0xa441f882a10606 0x1ea002c0e7000a)) (q (w 0x91c0194029826a 0x1e9c3ae40338022 0x1fc09b80dc826b 0xa8c0de858b0216) (w 0x169c1328a3f0526 0xe3c04240dd80ba 0x6340c5822a8217 0x26604c8780828b))) (q (q (w 0x1ccc38482f30255 0x1d43fa80d90e52 0x17e1fc805e8257 0x282095c12b0e4d) (w 0x3a42c7414781d6 0x174c02f414b83de 0x17403a80850b06 0x3d40b0405f870e)) (q (w 0x13418d809c829b 0x7c4b5414f809e 0x20c400c401f870a 0xfe406a401980da) (w 0x1ba036c4370bee 0x15ec2bc882d0bde 0x2e4392406f886e 0x20e041814c8173))))))) (q (q (q (q (q (q (w 0xfa06ac41712bd 0x1d440c818101c6 0x5460c0803e829b 0x53438781070e11) (w 0x41e00880751032 0x21b401f817f0cc9 0x206406b80a7029b 0x17dc34440a780ea)) (q (w 0x35e1fc841b002e 0x38433e81830185 0x1c4438787090166 0x4ec03640b38e26) (w 0x14a415d80170d12 0xfcc1df84ff0a06 0x1ac310801101ae 0x30e13280ef01ce))) (q (q (w 0x29e0008107014e 0x197c06081830cfd 0x1ca4014803d01da 0x1d440c80ab0dae) (w 0x8406382ee8183 0xaec25983f30626 0x36c33f83f9061a 0x20c06080e701de)) (q (w 0x1b5c39387250e46 0x206408380a70e52 0x7406e402180ea 0x2b3c01681330dc2) (w 0x1ec06581c50526 0x1d440c815500ae 0xb6132806b0aae 0x1d440c8a8903dd)))) (q (q (q (w 0xc2c680b503fe 0x3cc07a80e1008a 0x29e09d80c9031a 0x4ec053806d0e9d) (w 0x17c0c18664814f 0x29c3ae874d002e 0x41c2448011005a 0x4a2016c0210002)) (q (w 0x4ac0148105015e 0xbcc06c80830156 0x1ccc39387250e46 0x8401687290dae) (w 0x16c03a85ef1032 0x2ca010c1070022 0x41c010802d8022 0x17e0c1865e8043))) (q (q (w 0x44070817d002d 0x20e073803b00e2 0x4e42198391023d 0x24404187250cbe) (w 0x18840c780f501e6 0xd2447083bf00d6 0x60409a80850292 0x1d440c815f0072)) (q (w 0xfe4073803b00e2 0x27a041c0210142 0x26401c808302fe 0x1d4006862b1032) (w 0x55412182a900b6 0xec03880a107f2 0x4d2006c02101ce 0xac1fc83790212))))) (q (q (q (q (w 0x1ec03880a1061e 0x34010802b80ae 0x5c3ee867e801b 0x28401d841b00e2) (w 0x4401580e701de 0x3403a88190042 0x40108011028e 0xa9409087f0801b)) (q (w 0x863b486870a0a 0x5f4031402b802e 0x13f41e983c48077 0x3f404340838a02) (w 0x3b42b2811312d6 0x343d540858006 0x2142528054810f 0x53400e8221072a))) (q (q (w 0x87406180570526 0x206402d860f0bde 0x994035855700ea 0x740be802a803b) (w 0x4dc3af86e10022 0x18c03080870266 0x400880670276 0x7fc0a5401d826a)) (q (w 0x324079818d008a 0x1c42015c01b016a 0xac022c71300da 0x1ec03a881902be) (w 0x400e8011043a 0x19940c18016803b 0x18442f80f90526 0x5b4008813b0f56)))) (q (q (q (w 0x994006806b0aae 0x1860d9855080ab 0x1da40cc833711ad 0x6cc096406d8f1a) (w 0x172c13880c300da 0x88c10f8003063a 0x3d403e818d03d6 0x57c05a80c901e6)) (q (w 0x99402a801300f6 0x179c40c805b02da 0x1ac310855700ea 0x199a02ac001003a) (w 0x1dbc3b880f900a2 0x7402a800d02da 0xfcc51081e4803b 0x42a028c2f70982))) (q (q (w 0x4402240558802 0x76008801d00ce 0x5a022c01100cd 0xc200bc0110076) (w 0x1a201dc3a90122 0x2bac41440698606 0x841288287011a 0x5c019806302fa)) (q (w 0x400e813b001a 0x2064015815e802f 0x94410e8065024a 0x5e0008017003a) (w 0xf7c4b74021808a 0x23429483f31052 0xae00880eb04a2 0x1cc05f840501ed)))))) (q (q (q (q (q (w 0x57c0a080590036 0x39c1f9806f077e 0x1c7407586d5086e 0x6e00880e70056) (w 0x12c04e84f90589 0xf0417087ff102e 0x17b41c8838d0af6 0x10dc05d815d023a)) (q (w 0xd8c01d865d0036 0x94426e8711005a 0x5c38a8033003a 0x400680110042) (w 0xf3c1e88148802f 0x67413980df078a 0x26c18e81eb03b2 0x11e418481b701a2))) (q (q (w 0x3a42ff85db0106 0x3d40ab8145021a 0x4cc09b813b04ca 0x204c03586210aae) (w 0x217c149401b80ba 0x1ac2ab801b02da 0x6e132816d0276 0x97c338866900c1)) (q (w 0xc74150827105ba 0x14c40af81170446 0x6340f681eb058e 0x32405a88190aae) (w 0x30c132807500d6 0x5c00d801d02da 0x6c03d8011001a 0x400680170022)))) (q (q (q (w 0x1c4406783768037 0x1c3c32e80710752 0x19c009853102be 0x5b403a88190bce) (w 0x4400e80170036 0x1a9a00bc1350027 0x22c06682c902fa 0x1c4c0aa8265002e)) (q (w 0x4e00080130022 0x17a00bc01f0e49 0xb7a00dc723012e 0x7607a80f3027e) (w 0x11c0fe80e90125 0x3d40ab80d10136 0x15407d402181e6 0xf3402880ad0e66))) (q (q (w 0x45c01380190e4a 0x1c403e8abb0f42 0x3e432f802102be 0x1b5c394872102aa) (w 0x206439787270e5a 0x19fc073800d00ea 0x4c008870901de 0x15400e8844804f)) (q (w 0x85200ec06b0c0a 0xae20d805112f6 0x1ccc00e81390e49 0x1cb436b83630056) (w 0x39c397800d0e4e 0x4438480ef0cfe 0x3b408a401d8026 0x49c00f83d50092))))) (q (q (q (q (w 0x1c8c072896b06e6 0x1b5c3948157003a 0x17bc39787270e5a 0x1d42e9881900b6) (w 0x1c2407980f5001a 0x211200ec0110026 0x1cb4015873300d2 0x39c03586050e5e)) (q (w 0x1c438480ef0cfe 0x1d440c801d02be 0x6c00680110026 0x1c24077867f003a) (w 0x197a00dc0130022 0x2c200ec23b049e 0x401587330a0a 0x39c006805b0c56))) (q (q (w 0x6c14580ef0cfe 0xae00880130e12 0x1fc0af804906e5 0xdcc0938338805b) (w 0x16c2f78157003e 0x1d440c85d3005a 0x25c038801c803f 0xc2e5801f02be)) (q (w 0xac39180e5005a 0x9c0b6801b0362 0x1b5c39480f501e6 0x206439787270e12) (w 0x4400980750ba6 0xc8408c82b48007 0x88408d80ed0332 0x1cb436b87290376)))) (q (q (q (w 0x1c9c0088709001a 0x6e10e85ef0026 0x1d440c817d007d 0x14028401d8006) (w 0xfe43d18019000b 0x1ccc2f885f70cbe 0xa4400e867f054a 0x1c9c384872d0036)) (q (w 0x155c02d85ef0e5e 0xd8c021806b0c0a 0xa403a8819007e 0x1c403d87210e4a) (w 0x34008801300ae 0xbc002401b8006 0x19fc15287330032 0x1c14887a10306))) (q (q (w 0x55400d816d036e 0x4384872d0e42 0x1c403586050aae 0x44009800300ae) (w 0x5c0724005801a 0xc03d80050e46 0x1cbc39386d70e52 0x174c40c805b0bde)) (q (w 0x3c2001c01300ea 0xe4038803106fa 0xc393825102fa 0x3bc33f80751032) (w 0x1600980110e12 0x2b446b807d106d 0x5b4010872502be 0x1cb436b8363000a)))))))) (q (q (q (q (q (w 0x1d42f388190e4e 0x1c2407980f5001a 0x17a002c0110026 0x20640be803900f2) (w 0x1c24077867f00ea 0x4c00287230022 0xc40878724800b 0x15c03882510e4e)) (q (w 0xc00280110026 0x197c0bf803e800f 0x20640038723007a 0x1e009800500ea) (w 0xea4250805306f1 0x2aec03b865f14c6 0x1c4003816d036e 0x1ac302800500ae))) (q (q (w 0x1c24006872d02aa 0xe00180110026 0x2b44027814313b9 0x9440cb843707f2) (w 0x1e0718002800b 0xc0a880110e12 0x202006c0751032 0x17431c85e70aba)) (q (w 0x1c4434e805b00ea 0x3400180070302 0x60403140078022 0x4003807b0006) (w 0x197c2f8872e8007 0x17c436540078e4a 0x2da006c6c10cae 0x24dc1484013836a)))) (q (q (q (w 0x17dc0db80a307f2 0x1cb433f8381086e 0x16c39487230172 0x22200bc05d0b4e) (w 0xb8200cc22f0616 0x2b41c7804b0782 0x23c2af80a50192 0x179c362869714ae)) (q (w 0x5fc006401b80ea 0xd8c03a87f50036 0x1b0436586c30d76 0x2b44097400d8006) (w 0x1834109401b8cfe 0x7e3068664803b 0x7c1ca860d0ec9 0x15743eb800704ca))) (q (q (w 0x1d402e80890fea 0x1e0b781771046 0x3fc0544021801a 0x1c9c3b886a704ca) (w 0x340b78021004f 0x8622180c4801b 0x3400180190d85 0x5bc0138007001b)) (q (w 0x92003c001001a 0x3633a86cf006a 0x14a416d82b70371 0x1040a7837d0a06) (w 0x13741fc83fd1126 0x18e403a87f50d8a 0x203200cc00300b6 0x19d400680190006))))) (q (q (q (q (w 0x2f2006c003000e 0x340be86970592 0x3600080030d76 0x99437884430039) (w 0x13200cc05d0aba 0x7603a87f510b2 0x5d4000801b0032 0x14a00cc00d02de)) (q (w 0x5b425083f5036e 0x1b6400285250202 0xdc39280950a06 0xff4221837d013a) (w 0x1a7c396856d0806 0x1fd426e87290cfe 0x181402d863900ea 0x1a1a002c3f900d6))) (q (q (w 0x234200dc6730102 0x8c1df813d05c2 0x171c1c6810107e6 0x8e35486550d4a) (w 0xe3415f82010221 0x8c00f82c90042 0xc6c04a801b07fa 0xdc411808906fa)) (q (w 0x1d42f3836309ba 0x16c31c805d0aba 0x74002826507f2 0x5bc0bb8175000e) (w 0x217a002c019001a 0x5b41488a3f002e 0x5a429480090542 0xfd41ef84c101ce)))) (q (q (q (w 0xfe452781bf01a6 0x4402e80150b4e 0xa1c0b7817702ea 0x3540068013062a) (w 0x400280070032 0x12fc081892a800b 0x3c29e89511046 0x5bc0028019095a)) (q (w 0x160038011001a 0x439380ff0169 0x5bc35387270592 0x1600280030d86) (w 0x1a5c16480bd0001 0x5e400186bb0302 0x2c0004007800a 0x1c4416484390262))) (q (w 0x5bc34e87090e26 0x1400880030d72 0x400381228003 0x110006) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h55 h59 h61 h62 h80 h95 h96 h107 h109 h111 h117 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have good : Claims4 f s2261234 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u18 Z1083 18),Z2240,Z3784⟩,⟨Z317,(R u82 Z1329 82),(R u98 (R u82 Z2577 82) 98),Z3926⟩,⟨(R u107 Z551 107),(R u98 (R Z1745 u66 66) 98),(R (R Z2938 u59 59) u61 61),Z4028⟩,⟨(R u96 (R u80 Z819 80) 96),Z2016,Z3465,Z4149⟩⟩,⟨⟨(R u1 Z102 1),Z1135,Z2266,Z3837⟩,⟨Z348,Z1394,Z2647,Z3948⟩,⟨(R u80 Z597 80),(R u98 Z1826 98),Z3112,(R Z4052 u93 93)⟩,⟨(R u82 Z903 82),Z2043,Z3575,(R u82 Z903 82)⟩⟩,⟨⟨(R u1 Z200 1),Z1185,(R u62 Z2343 62),Z3877⟩,⟨(R u1 Z424 1),(R (R Z1470 u31 31) u61 61),(R u125 (R u117 Z2735 117) 125),(R Z3971 u109 109)⟩,⟨Z646,(R Z1900 u109 109),(R u63 (R u62 Z3266 62) 63),Z4092⟩,⟨Z948,Z2070,Z3639,Z948⟩⟩,⟨⟨Z261,Z1231,Z2456,Z3904⟩,⟨(R Z506 u66 66),(R u34 (R u1 Z1666 1) 34),(R Z2880 u55 55),(R Z3997 u109 109)⟩,⟨(R (R Z749 u16 16) u31 31),Z1955,Z3343,(R Z4126 u109 109)⟩,⟨(R u82 Z1000 82),(R u98 Z2154 98),Z3735,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1103 82),(R Z2244 u43 43),Z3792⟩,⟨Z329,Z1341,Z2594,Z3931⟩,⟨(R u107 Z557 107),(R Z1768 u43 43),(R u62 Z2977 62),(R Z4034 u93 93)⟩,⟨(R u80 Z825 80),Z2021,Z3495,Z4156⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1154 u31 31) u55 55),(R Z2297 u61 61),Z3854⟩,⟨(R Z374 u16 16),Z1414,Z2664,Z3953⟩,⟨Z618,(R u98 Z1837 98),(R (R Z3120 u123 123) u128 128),(R Z4057 u93 93)⟩,⟨(R u82 Z910 82),Z2047,Z3589,(R u82 Z910 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1212,Z2370,Z3882⟩,⟨(R u65 Z443 65),(R u62 Z1510 62),(R u125 (R u117 Z2746 117) 125),Z3975⟩,⟨(R (R Z670 u93 93) u109 109),(R u34 Z1916 34),(R u63 Z3272 63),(R Z4098 u121 121)⟩,⟨Z961,(R u107 Z2094 107),Z3661,Z961⟩⟩,⟨⟨Z277,Z1264,(R Z2461 u16 16),Z3910⟩,⟨Z513,(R u98 (R u65 Z1692 65) 98),Z2898,Z4006⟩,⟨(R u80 Z755 80),(R Z1982 u55 55),Z3397,(R Z4131 u109 109)⟩,⟨Z1023,(R u107 Z2198 107),Z3741,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z1114 82),(R u107 Z2254 107),Z3827⟩,⟨Z336,(R (R Z1366 u31 31) u59 59),Z2623,Z3936⟩,⟨Z568,(R u107 Z1790 107),(R (R Z3013 u121 121) u126 126),(R Z4040 u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2029,Z3536,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1161,Z2329,Z3862⟩,⟨(R u80 Z387 80),(R u96 Z1426 96),Z2681,(R Z3958 u121 121)⟩,⟨Z628,Z1852,(R u62 (R Z3198 u61 61) 62),(R (R Z4062 u93 93) u121 121)⟩,⟨Z917,Z2056,Z3595,Z917⟩⟩,⟨⟨(R u65 Z232 65),(R u96 Z1217 96),(R u63 Z2385 63),Z3886⟩,⟨(R u65 Z450 65),(R u96 Z1540 96),(R u62 Z2768 62),Z3981⟩,⟨(R Z695 u16 16),(R u34 Z1924 34),Z3321,Z4106⟩,⟨Z966,(R u34 Z2122 34),Z3684,Z966⟩⟩,⟨⟨Z300,(R u18 Z1299 18),(R (R Z2482 u111 111) u128 128),Z3916⟩,⟨Z520,(R u98 Z1730 98),(R (R Z2907 u119 119) u128 128),Z4014⟩,⟨(R u80 Z807 80),Z1991,Z3439,Z4137⟩,⟨(R Z1048 u53 53),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3759,(R Z1048 u53 53)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1121 82),(R u107 Z2258 107),Z3831⟩,⟨Z343,(R (R Z1389 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),Z3942⟩,⟨Z581,(R u34 Z1801 34),(R Z3093 u59 59),Z4046⟩,⟨(R u82 (R u65 Z866 65) 82),Z2039,Z3542,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1179 u95 95) u119 119),Z2333,Z3873⟩,⟨Z402,(R u96 Z1438 96),Z2696,Z3964⟩,⟨Z633,(R Z1877 u53 53),(R u62 (R Z3202 u61 61) 62),(R Z4084 u109 109)⟩,⟨Z936,Z2061,Z3632,Z936⟩⟩,⟨⟨(R u65 Z239 65),Z1224,(R u63 Z2398 63),Z3898⟩,⟨Z460,(R u96 (R u80 Z1646 80) 96),(R u117 Z2789 117),(R Z3986 u93 93)⟩,⟨(R (R Z745 u16 16) u31 31),(R u98 Z1942 98),Z3335,(R Z4111 u121 121)⟩,⟨(R u18 Z981 18),(R u34 Z2137 34),Z3697,(R u18 Z981 18)⟩⟩,⟨⟨Z309,(R u82 Z1319 82),(R u34 (R u18 Z2551 18) 34),Z3921⟩,⟨(R u107 Z545 107),(R u98 Z1737 98),Z2922,(R Z4024 u109 109)⟩,⟨(R u96 (R u80 Z813 80) 96),(R (R Z2009 u111 111) u119 119),Z3460,Z4145⟩,⟨(R u117 Z1065 117),Z2223,Z3764,(R u117 Z1065 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1087 18),Z2241,Z3786⟩,⟨Z318,(R u82 Z1332 82),(R u98 (R u82 Z2583 82) 98),Z3927⟩,⟨(R u107 Z554 107),Z1746,Z2965,Z4030⟩,⟨(R u96 (R u80 Z820 80) 96),Z2018,Z3467,Z4150⟩⟩,⟨⟨Z113,Z1141,Z2269,Z3839⟩,⟨Z350,Z1403,Z2652,Z3949⟩,⟨(R u80 Z598 80),(R u98 Z1827 98),Z3117,(R Z4053 u93 93)⟩,⟨(R u82 Z906 82),Z2044,Z3577,(R u82 Z906 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1188,(R u62 Z2345 62),Z3879⟩,⟨(R u65 Z437 65),(R (R Z1471 u31 31) u61 61),(R u117 Z2736 117),Z3972⟩,⟨(R (R Z667 u93 93) u109 109),Z1905,(R u63 (R u62 Z3267 62) 63),Z4095⟩,⟨Z951,Z2083,Z3641,Z951⟩⟩,⟨⟨Z262,Z1235,(R Z2458 u16 16),Z3906⟩,⟨(R Z509 u66 66),(R u34 (R u1 Z1668 1) 34),(R Z2881 u55 55),(R Z3998 u109 109)⟩,⟨(R Z750 u31 31),Z1958,Z3375,(R Z4127 u109 109)⟩,⟨(R u82 Z1007 82),(R u98 Z2157 98),Z3737,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z1107 82),(R u107 Z2250 107),Z3816⟩,⟨Z330,Z1349,(R (R Z2615 u55 55) u59 59),Z3932⟩,⟨(R u107 Z558 107),(R u107 Z1777 107),(R u62 Z2978 62),Z4036⟩,⟨(R u18 (R u1 Z833 1) 18),Z2025,Z3500,(R Z4162 u121 121)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1155 u31 31) u55 55),(R Z2299 u61 61),Z3858⟩,⟨(R Z377 u16 16),(R u96 Z1421 96),Z2665,Z3954⟩,⟨Z621,(R u98 Z1838 98),(R (R Z3122 u123 123) u128 128),(R Z4058 u93 93)⟩,⟨(R u82 Z912 82),Z2051,Z3591,(R u82 Z912 82)⟩⟩,⟨⟨(R u1 Z213 1),(R u96 Z1213 96),(R (R Z2378 u109 109) u126 126),Z3883⟩,⟨(R u65 Z446 65),(R u62 Z1519 62),(R (R u117 Z2749 117) u119 119),Z3977⟩,⟨Z671,(R u34 Z1917 34),Z3317,Z4100⟩,⟨Z962,(R (R Z2115 u109 109) u121 121),Z3665,Z962⟩⟩,⟨⟨(R Z294 u66 66),(R (R Z1286 u93 93) u121 121),(R u80 Z2474 80),Z3912⟩,⟨Z515,(R u98 (R u65 Z1694 65) 98),Z2901,Z4009⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1983 u55 55),Z3399,Z4133⟩,⟨Z1025,(R u107 Z2200 107),Z3752,Z1025⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1115 82),(R u107 Z2255 107),Z3828⟩,⟨Z340,(R (R Z1367 u31 31) u59 59),Z2624,(R Z3937 u121 121)⟩,⟨Z573,(R u107 Z1792 107),(R (R Z3016 u121 121) u126 126),Z4041⟩,⟨(R u82 (R u65 Z859 65) 82),Z2030,Z3538,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨Z146,Z1167,Z2330,Z3864⟩,⟨(R u80 Z388 80),(R u96 Z1427 96),Z2682,Z3959⟩,⟨Z630,Z1854,(R u62 (R Z3199 u61 61) 62),(R Z4063 u93 93)⟩,⟨Z922,Z2057,Z3596,Z922⟩⟩,⟨⟨(R u65 Z233 65),Z1218,(R u63 Z2390 63),Z3895⟩,⟨(R u65 Z452 65),(R (R Z1551 u93 93) u126 126),(R Z2776 u53 53),Z3982⟩,⟨Z722,(R u98 Z1932 98),Z3325,Z4107⟩,⟨Z967,(R u34 Z2125 34),Z3686,Z967⟩⟩,⟨⟨Z302,(R u18 Z1303 18),Z2488,Z3918⟩,⟨Z524,(R u98 Z1731 98),(R (R Z2909 u119 119) u128 128),(R Z4018 u93 93)⟩,⟨(R u80 Z808 80),Z1997,Z3452,(R Z4138 u121 121)⟩,⟨Z1052,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3760,Z1052⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1126,(R u107 Z2259 107),Z3832⟩,⟨Z344,(R (R Z1390 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),Z3943⟩,⟨(R Z587 u16 16),(R u34 Z1810 34),(R Z3094 u59 59),(R Z4047 u121 121)⟩,⟨(R u18 Z894 18),Z2040,Z3543,(R u18 Z894 18)⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1180 u95 95) u119 119),(R u62 Z2335 62),Z3874⟩,⟨(R u1 Z408 1),(R u96 Z1439 96),Z2697,(R Z3965 u93 93)⟩,⟨Z634,(R u117 Z1881 117),(R u63 Z3235 63),Z4085⟩,⟨Z937,Z2062,Z3633,Z937⟩⟩,⟨⟨Z244,(R u96 Z1225 96),(R u63 Z2402 63),Z3900⟩,⟨Z471,(R u96 (R u80 Z1649 80) 96),(R Z2805 u126 126),Z3992⟩,⟨(R Z746 u16 16),(R u98 Z1943 98),Z3337,Z4112⟩,⟨(R u18 Z985 18),(R u98 Z2145 98),Z3706,(R u18 Z985 18)⟩⟩,⟨⟨Z310,(R u82 Z1322 82),(R u34 (R u18 Z2557 18) 34),Z3922⟩,⟨(R u107 Z547 107),(R u98 Z1739 98),(R (R Z2933 u59 59) u61 61),Z4025⟩,⟨(R u80 Z814 80),(R (R Z2010 u111 111) u119 119),Z3462,Z4146⟩,⟨(R Z1070 u93 93),Z2235,Z3765,(R Z1070 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1094 18),Z2242,Z3787⟩,⟨Z320,(R u82 Z1334 82),(R u98 (R u82 Z2586 82) 98),Z3928⟩,⟨Z555,Z1752,(R u62 Z2966 62),(R Z4031 u121 121)⟩,⟨(R u96 (R u80 Z822 80) 96),Z2019,Z3488,Z4154⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1151 u31 31) u55 55),Z2275,Z3841⟩,⟨Z351,Z1404,Z2653,(R Z3951 u109 109)⟩,⟨(R u80 Z610 80),(R u98 Z1828 98),(R (R Z3118 u123 123) u128 128),(R (R Z4055 u93 93) u109 109)⟩,⟨(R u82 Z907 82),Z2045,Z3578,(R u82 Z907 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1192,(R u62 Z2348 62),Z3880⟩,⟨(R u65 Z440 65),(R (R Z1473 u31 31) u61 61),(R u125 (R u117 Z2743 117) 125),Z3973⟩,⟨(R (R Z668 u93 93) u109 109),(R u34 Z1906 34),(R u63 Z3269 63),Z4096⟩,⟨Z952,(R Z2086 u43 43),Z3644,Z952⟩⟩,⟨⟨(R Z270 u2 2),Z1248,(R Z2459 u16 16),(R Z3908 u109 109)⟩,⟨(R Z510 u66 66),(R u34 (R u1 Z1669 1) 34),(R Z2883 u55 55),Z3999⟩,⟨(R u80 Z751 80),Z1959,Z3385,(R Z4129 u109 109)⟩,⟨(R u82 Z1009 82),(R u98 Z2160 98),Z3738,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1109 82),(R u107 Z2252 107),Z3823⟩,⟨Z333,(R (R Z1363 u31 31) u59 59),(R (R Z2616 u55 55) u59 59),Z3933⟩,⟨Z559,(R u107 Z1780 107),Z2989,Z4037⟩,⟨(R u18 (R u1 Z836 1) 18),Z2026,Z3521,Z4163⟩⟩,⟨⟨(R u65 Z128 65),Z1156,(R Z2300 u61 61),Z3860⟩,⟨(R Z378 u16 16),Z1424,Z2678,Z3955⟩,⟨Z622,(R u98 Z1839 98),(R u62 Z3189 62),(R Z4059 u93 93)⟩,⟨(R u82 Z914 82),Z2053,Z3593,(R u82 Z914 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1215,(R (R Z2379 u109 109) u126 126),Z3884⟩,⟨(R u65 Z447 65),(R u62 Z1520 62),Z2753,(R Z3978 u121 121)⟩,⟨(R Z693 u16 16),(R u34 Z1918 34),Z3318,(R Z4104 u109 109)⟩,⟨Z963,Z2117,Z3670,Z963⟩⟩,⟨⟨(R Z295 u66 66),Z1288,(R u80 Z2476 80),Z3914⟩,⟨Z517,(R u98 (R u65 Z1695 65) 98),Z2904,Z4010⟩,⟨(R u80 Z805 80),Z1985,Z3424,Z4134⟩,⟨Z1037,(R u107 Z2205 107),Z3756,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u82 Z1119 82),(R u107 Z2256 107),Z3829⟩,⟨Z341,Z1375,Z2630,Z3938⟩,⟨Z574,Z1795,Z3071,Z4042⟩,⟨(R u82 (R u65 Z862 65) 82),Z2031,Z3539,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z158,(R Z1176 u95 95),Z2331,Z3866⟩,⟨(R u80 Z394 80),Z1430,Z2690,Z3962⟩,⟨Z631,Z1867,(R u62 (R Z3200 u61 61) 62),Z4080⟩,⟨Z924,Z2059,Z3613,Z924⟩⟩,⟨⟨(R u65 Z237 65),(R u96 Z1222 96),(R u63 Z2392 63),Z3896⟩,⟨Z455,(R u96 Z1643 96),(R u117 Z2782 117),Z3983⟩,⟨Z724,(R u98 Z1936 98),Z3327,Z4108⟩,⟨Z969,(R u34 Z2128 34),Z3689,Z969⟩⟩,⟨⟨Z307,(R u18 Z1308 18),(R Z2511 u53 53),Z3919⟩,⟨Z529,(R u98 Z1735 98),(R (R Z2910 u119 119) u128 128),Z4021⟩,⟨(R u96 (R u80 Z809 80) 96),(R (R Z2005 u111 111) u119 119),Z3456,Z4139⟩,⟨(R u117 Z1053 117),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3762,(R u117 Z1053 117)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1129,Z2261,Z3833⟩,⟨Z346,(R (R Z1392 u95 95) u123 123),(R (R Z2645 u119 119) u123 123),Z3944⟩,⟨(R Z588 u16 16),(R u34 Z1811 34),(R Z3096 u59 59),Z4048⟩,⟨(R u18 (R Z900 u2 2) 18),Z2041,Z3572,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z194,(R (R Z1181 u95 95) u119 119),(R u62 Z2339 62),Z3875⟩,⟨(R u1 Z417 1),Z1464,Z2699,Z3968⟩,⟨Z638,Z1882,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4086⟩,⟨Z940,Z2063,Z3635,Z940⟩⟩,⟨⟨Z247,(R u96 Z1226 96),(R Z2404 u43 43),Z3901⟩,⟨Z472,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2859,Z3993⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1944 98),Z3339,(R Z4124 u109 109)⟩,⟨(R u82 Z997 82),(R u98 Z2148 98),Z3729,(R u82 Z997 82)⟩⟩,⟨⟨Z314,(R u82 Z1323 82),(R u34 (R u18 Z2560 18) 34),Z3923⟩,⟨(R u107 Z548 107),(R u98 Z1740 98),(R (R Z2934 u59 59) u61 61),Z4026⟩,⟨(R u96 (R u80 Z815 80) 96),Z2011,Z3463,(R Z4147 u121 121)⟩,⟨(R u18 Z1077 18),Z2236,Z3773,(R u18 Z1077 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1095 18),Z2243,Z3789⟩,⟨Z323,Z1337,(R u98 (R u82 Z2587 82) 98),(R Z3930 u109 109)⟩,⟨(R u107 Z556 107),Z1765,Z2969,Z4032⟩,⟨(R u96 (R u80 Z823 80) 96),Z2020,Z3489,(R Z4155 u121 121)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1153 u31 31) u55 55),Z2285,Z3848⟩,⟨Z353,Z1410,Z2654,Z3952⟩,⟨Z615,(R u98 Z1836 98),(R (R Z3119 u123 123) u128 128),(R Z4056 u93 93)⟩,⟨(R u82 Z909 82),Z2046,Z3579,(R u82 Z909 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u96 Z1210 96),Z2368,Z3881⟩,⟨(R u65 Z441 65),Z1500,(R u125 (R u117 Z2744 117) 125),Z3974⟩,⟨(R (R Z669 u93 93) u109 109),(R u34 Z1910 34),(R u63 Z3270 63),(R Z4097 u121 121)⟩,⟨Z960,(R Z2088 u43 43),Z3660,Z960⟩⟩,⟨⟨Z276,Z1254,(R Z2460 u16 16),Z3909⟩,⟨Z512,(R u98 (R u65 Z1689 65) 98),(R Z2884 u55 55),Z4000⟩,⟨(R u80 Z752 80),(R Z1979 u55 55),Z3395,(R (R Z4130 u109 109) u121 121)⟩,⟨(R u82 Z1011 82),Z2166,Z3739,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1113 82),(R u107 Z2253 107),Z3826⟩,⟨Z335,(R (R Z1364 u31 31) u59 59),(R (R Z2619 u55 55) u59 59),Z3934⟩,⟨Z565,(R u107 Z1789 107),Z3007,Z4038⟩,⟨(R u18 (R u1 Z838 1) 18),Z2028,Z3524,(R Z4165 u121 121)⟩⟩,⟨⟨(R u65 Z129 65),Z1158,(R Z2302 u61 61),Z3861⟩,⟨Z386,(R u96 Z1425 96),Z2679,Z3957⟩,⟨Z625,(R u98 Z1840 98),(R u62 Z3193 62),(R Z4061 u93 93)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2054,Z3594,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u96 Z1216 96),(R (R Z2380 u109 109) u126 126),Z3885⟩,⟨(R u65 Z449 65),(R u96 Z1538 96),(R u62 Z2767 62),Z3979⟩,⟨(R Z694 u16 16),(R u34 Z1922 34),Z3319,Z4105⟩,⟨Z964,(R u34 Z2119 34),Z3680,Z964⟩⟩,⟨⟨(R Z299 u66 66),(R u18 Z1290 18),(R u80 Z2479 80),(R Z3915 u121 121)⟩,⟨Z518,(R u34 (R Z1729 u2 2) 34),(R (R Z2906 u119 119) u128 128),(R Z4012 u121 121)⟩,⟨(R u96 (R u80 Z806 80) 96),Z1988,Z3434,Z4135⟩,⟨(R Z1046 u53 53),(R u107 Z2211 107),Z3758,(R Z1046 u53 53)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 Z1120 82),(R u107 Z2257 107),Z3830⟩,⟨Z342,Z1381,Z2636,Z3940⟩,⟨Z575,Z1799,(R Z3092 u59 59),Z4043⟩,⟨(R u82 (R u65 Z864 65) 82),Z2032,Z3540,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z159,(R (R Z1177 u95 95) u119 119),(R u62 Z2332 62),Z3868⟩,⟨(R u80 Z399 80),(R u96 Z1433 96),Z2691,Z3963⟩,⟨Z632,(R Z1875 u53 53),(R u62 (R Z3201 u61 61) 62),(R Z4083 u109 109)⟩,⟨Z935,Z2060,Z3620,Z935⟩⟩,⟨⟨(R u65 Z238 65),(R u96 Z1223 96),(R u63 Z2396 63),Z3897⟩,⟨Z459,(R u96 (R u80 Z1644 80) 96),(R u117 Z2783 117),(R Z3985 u93 93)⟩,⟨Z735,(R u98 Z1937 98),Z3333,Z4110⟩,⟨(R u18 Z972 18),(R u34 Z2131 34),Z3690,(R u18 Z972 18)⟩⟩,⟨⟨Z308,(R u82 Z1316 82),(R Z2538 u121 121),Z3920⟩,⟨(R Z536 u43 43),(R u98 Z1736 98),(R Z2911 u128 128),Z4022⟩,⟨(R u96 (R u80 Z811 80) 96),(R (R Z2008 u111 111) u119 119),Z3458,Z4142⟩,⟨(R u117 Z1059 117),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3763,(R u117 Z1059 117)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1132,Z2265,Z3835⟩,⟨Z347,(R (R Z1393 u95 95) u123 123),(R (R Z2646 u119 119) u123 123),(R Z3945 u93 93)⟩,⟨(R Z590 u16 16),Z1824,Z3111,(R Z4051 u93 93)⟩,⟨(R u82 Z902 82),Z2042,Z3574,(R u82 Z902 82)⟩⟩,⟨⟨(R u1 Z195 1),Z1182,(R u62 Z2341 62),Z3876⟩,⟨(R u1 Z420 1),(R (R Z1469 u31 31) u61 61),(R u125 (R u117 Z2731 117) 125),Z3969⟩,⟨Z645,(R u117 Z1894 117),(R u63 (R u62 Z3265 62) 63),Z4090⟩,⟨Z941,Z2064,Z3637,Z941⟩⟩,⟨⟨Z249,(R u96 Z1228 96),Z2435,(R Z3902 u93 93)⟩,⟨Z501,(R u34 (R u1 Z1663 1) 34),Z2871,Z3994⟩,⟨(R (R Z748 u16 16) u31 31),(R u98 Z1948 98),Z3341,(R Z4125 u109 109)⟩,⟨(R u82 Z998 82),(R u98 Z2151 98),Z3733,(R u82 Z998 82)⟩⟩,⟨⟨Z315,(R u82 Z1325 82),(R u34 (R u18 Z2561 18) 34),(R Z3924 u93 93)⟩,⟨Z550,(R u98 Z1742 98),(R (R Z2935 u59 59) u61 61),Z4027⟩,⟨(R u96 (R u80 Z817 80) 96),Z2013,Z3464,(R Z4148 u121 121)⟩,⟨(R u18 Z1081 18),Z2239,Z3774,(R u18 Z1081 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
