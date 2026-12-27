import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2577036 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1450129) (lf 136903761928345) (lf 3162451)) (node (lf 9731956875) (lf 1531963) (lf 53332287299617) (lf 3473791)) (node (lf 119309428007063) (lf 14564270279) (lf 64329148424243) (lf 14630469667)) (node (lf 1417385) (lf 102158438002440724053245970) (lf 8658067553) (lf 16644595832))) (node (node (lf 4765048839) (lf 133603213598867) (lf 990912328639266970) (lf 3318163)) (node (lf 5570224147) (lf 2072757) (lf 125359560868002) (lf 133050571571216)) (node (lf 12550643867) (lf 112163810721930) (lf 68727329415221) (lf 14362001454)) (node (lf 92370185240710) (lf 6241853525) (lf 3424537) (lf 133055537627226))) (node (node (lf 84122371432583) (lf 1499191) (lf 105181121517887267174711324) (lf 3309929)) (node (lf 117108525703317) (lf 1663171) (lf 66527500755017) (lf 10201415704)) (node (lf 10478164982626875817996) (lf 15906611405) (lf 70926621122665) (lf 12214640694)) (node (lf 15637749897) (lf 118761685926086) (lf 3506479) (lf 16643981413))) (node (node (lf 10403045515) (lf 31339772715033) (lf 9298167940976811344076) (lf 3252619)) (node (lf 100615582834823) (lf 6912811079) (lf 68726792478797) (lf 10469818396)) (node (lf 53328528777241) (lf 123709085556881) (lf 70926889492573) (lf 133053390143546)) (node (lf 1941677) (lf 66526963769369) (lf 3350935) (lf 1941677)))) (node (node (node (lf 1597575) (lf 63225878454323) (lf 9150562459341049888920) (lf 3408215)) (node (lf 114908697059469) (lf 1414164371814563866) (lf 106390194929471084095471648) (lf 85771570872336)) (node (lf 972878684850667668) (lf 15638077641) (lf 1666395090623021106) (lf 1876131)) (node (lf 1876141) (lf 133605361361107) (lf 3293443) (lf 14362124374))) (node (node (lf 11208302727) (lf 8929061900174174208146) (lf 1810525) (lf 3490145)) (node (lf 10134659219) (lf 1135009372759752860) (lf 893029) (lf 10200834072)) (node (lf 120409073885339) (lf 6241755211) (lf 112434676543674628493180980) (lf 1876014)) (node (lf 7046766631) (lf 14295916693) (lf 3490077) (lf 15369764960))) (node (node (lf 110512261177481) (lf 11437260579666835947542) (lf 123709890977949) (lf 3244397)) (node (lf 30238247673875) (lf 1646787) (lf 16712016073) (lf 10469269532)) (node (lf 14832345243) (lf 5436432399) (lf 13872528070709319761976) (lf 133053121708086)) (node (lf 58827831877675) (lf 118761685827734) (lf 3408183) (lf 16241279078))) (node (node (lf 15944059559947) (lf 66524279021593) (lf 9298154428528259072156) (lf 3449251)) (node (lf 14429642899) (lf 56630687883271) (lf 13429788191944442740780) (lf 138548935098396)) (node (lf 319523) (lf 14027399313) (lf 1711438235534524508) (lf 14362894422)) (node (lf 11142112670088899674126) (lf 123709622509769) (lf 3227973) (lf 11142112670088899674126)))) (node (node (node (lf 1335443) (lf 63225878437907) (lf 51133398278171) (lf 3539287)) (node (lf 114910844559497) (lf 102816283967642) (lf 15101296856) (lf 102264245534736)) (node (lf 32437539397651) (lf 15638012041) (lf 134156727763122) (lf 16241279011)) (node (lf 30239724216359) (lf 133605361344659) (lf 3449251) (lf 133055269191766))) (node (node (lf 13355835527) (lf 12416622771) (lf 53332555816989) (lf 3309923)) (node (lf 12013723795) (lf 1515697) (lf 1941733) (lf 102264782405656)) (node (lf 14698111115) (lf 7315628109) (lf 139104664576213) (lf 16643981358)) (node (lf 12416524455) (lf 16443482325) (lf 3195173) (lf 136354475212896))) (node (node (lf 1138699) (lf 828762948696850582) (lf 139103053766813) (lf 3482023)) (node (lf 47832447000599) (lf 1745097) (lf 59930565173323) (lf 102265050841116)) (node (lf 10403111055) (lf 1504253957957566478) (lf 136904835801273) (lf 13087752250)) (node (lf 58827831861259) (lf 66526426882133) (lf 3522871) (lf 16643981418))) (node (node (lf 112711552868493) (lf 12416639129) (lf 794719) (lf 3375485)) (node (lf 7896026202252887867526) (lf 5436416071) (lf 1941713) (lf 12215148598)) (node (lf 1368227) (lf 50033618231379) (lf 16980549853) (lf 1876035)) (node (lf 26941189365777) (lf 119311441666201) (lf 3424585) (lf 26941189365777)))) (node (node (node (lf 1006706695) (lf 133602945179827) (lf 12765570287405265141786) (lf 3473755)) (node (lf 936845489248256140) (lf 2072763) (lf 1859683) (lf 123154966773776)) (node (lf 50031738707987) (lf 7181393995) (lf 2007157) (lf 12214255662)) (node (lf 56628540203047) (lf 1744981) (lf 3383707) (lf 14630559834))) (node (node (lf 7305658333200028598407) (lf 1515701) (lf 68725987057741) (lf 3506535)) (node (lf 14161436819) (lf 614467) (lf 1612345848116297766) (lf 123155503644696)) (node (lf 8043618171440365453450) (lf 15906480331) (lf 9150688575524852891828) (lf 13087719478)) (node (lf 11879653513) (lf 12617996333166656897046) (lf 3260711) (lf 868453))) (node (node (lf 5033385995) (lf 100617260679318) (lf 123709890863261) (lf 3506547)) (node (lf 118207768879251) (lf 1876181) (lf 1630362445917470762) (lf 119857237147676)) (node (lf 1261710) (lf 6510223437) (lf 136904768684216) (lf 12483076154)) (node (lf 7315267629) (lf 66526426882073) (lf 3440955) (lf 138555109113976))) (node (node (lf 25839664226311) (lf 12416524441) (lf 1843297) (lf 3359103)) (node (lf 48932092846103) (lf 7047094345) (lf 15906709713) (lf 1335363)) (node (lf 10773348927599370633250) (lf 50033618214931) (lf 1056831) (lf 1597542)) (node (lf 11879686289) (lf 136903762026649) (lf 3440975) (lf 11879686289))))) (node (node (node (node (lf 1138823) (lf 1466419) (lf 9150593986187843240136) (lf 3277139)) (node (lf 9731956871) (lf 32439015923739) (lf 106390194929471084095537232) (lf 3506559)) (node (lf 119309428007049) (lf 15638012103) (lf 1666395641519816786) (lf 14631067738)) (node (lf 1482921) (lf 102158438020455122562727954) (lf 8658034785) (lf 16913031292))) (node (node (lf 79187223900077411688054791) (lf 6863008549520194945170) (lf 120960977617050) (lf 3375457)) (node (lf 3422773267) (lf 1417373) (lf 1876069) (lf 136349106503696)) (node (lf 14698127515) (lf 119860392116362) (lf 68727597867093) (lf 14630469678)) (node (lf 1384489) (lf 14564368595) (lf 3490073) (lf 136354072559706))) (node (node (lf 110510650499207) (lf 31339772796951) (lf 123709890978005) (lf 3342697)) (node (lf 954862087250813074) (lf 1728707) (lf 66527500754985) (lf 133051108442136)) (node (lf 10537361557) (lf 14832738445) (lf 66528306077785) (lf 15369420854)) (node (lf 1400875) (lf 972895731106496662) (lf 3522863) (lf 16644874360))) (node (node (lf 11476787339) (lf 66524279136297) (lf 8265136760400524181660) (lf 3375481)) (node (lf 118207768879239) (lf 6912925767) (lf 68726792478765) (lf 10469851164)) (node (lf 53328528777233) (lf 14027432081) (lf 68727329366109) (lf 136351925076026)) (node (lf 26941189349415) (lf 123709622509781) (lf 3547567) (lf 26941189349415)))) (node (node (node (lf 1204363) (lf 32439284424723) (lf 9150593986187843141784) (lf 3424599)) (node (lf 97316511015049) (lf 11584834533905444192282) (lf 106390194929471083827036192) (lf 10939924496)) (node (lf 972878684850667656) (lf 14027399305) (lf 134706483585203) (lf 1335398)) (node (lf 1876149) (lf 133605361377491) (lf 3326211) (lf 15369683030))) (node (node (lf 13355786375) (lf 1482805) (lf 53332555817045) (lf 3514795)) (node (lf 10403094675) (lf 4228341815) (lf 958565) (lf 10939990040)) (node (lf 12550627475) (lf 7315497035) (lf 139104933028083) (lf 835630)) (node (lf 7046832169) (lf 14832836821) (lf 3522845) (lf 15033221216))) (node (node (lf 110512261243017) (lf 11437260579666835849238) (lf 139103053766869) (lf 3309933)) (node (lf 47830433718291) (lf 1679555) (lf 16712016041) (lf 10940022812)) (node (lf 14832345237) (lf 5436399631) (lf 136905641238745) (lf 136351656640566)) (node (lf 32438747488267) (lf 118211594469526) (lf 3424567) (lf 16643981414))) (node (node (lf 24740957921293) (lf 11511025036863824265240) (lf 9298167940976408625308) (lf 3506553)) (node (lf 12282159239) (lf 118210990497927) (lf 16980484301) (lf 376867)) (node (lf 352291) (lf 15101206673) (lf 1711438235534458972) (lf 14630469699)) (node (lf 11142112670088899641358) (lf 136904298930391) (lf 3260741) (lf 11142112670088899641358)))) (node (node (node (lf 1597587) (lf 92487031301390908245950482) (lf 12765570287955625001034) (lf 3359067)) (node (lf 792713258540826760) (lf 1532085) (lf 15101296848) (lf 13087408144)) (node (lf 50029725442067) (lf 1663051) (lf 1099011914909499570) (lf 16241680498)) (node (lf 56628003282983) (lf 8043744303020015894674) (lf 3482023) (lf 136353804124246))) (node (node (lf 11208417415) (lf 1482931) (lf 68725718605853) (lf 3342691)) (node (lf 14161207443) (lf 1507504) (lf 2007269) (lf 13087473688)) (node (lf 14698373275) (lf 7315496973) (lf 139104664576181) (lf 16912449582)) (node (lf 11342766217) (lf 14832803989) (lf 3227941) (lf 138553498501216))) (node (node (lf 1812062219) (lf 101167352135846) (lf 139103322218709) (lf 3359091)) (node (lf 47832446984211) (lf 1876169) (lf 59930564976683) (lf 10469531676)) (node (lf 10335993998) (lf 1504253957957533710) (lf 136905574121688) (lf 117660227125306)) (node (lf 94569476931722) (lf 53332287348809) (lf 3211577) (lf 16912449642))) (node (node (lf 918828891648401546) (lf 16711622839) (lf 6376087639) (lf 3391869)) (node (lf 1253401) (lf 7047028807) (lf 1908945) (lf 12482723875)) (node (lf 1400995) (lf 63227757764691) (lf 16980484317) (lf 1597541)) (node (lf 26941189333009) (lf 136903762043033) (lf 3244363) (lf 26941189333009)))) (node (node (node (lf 1543626759) (lf 133603213615283) (lf 121510733439131) (lf 3490139)) (node (lf 936845489248256136) (lf 16980074677) (lf 63229100089443) (lf 15369109520)) (node (lf 50031738707979) (lf 6107521035) (lf 68727597867123) (lf 12482723886)) (node (lf 56628003266567) (lf 5973385299) (lf 3522823) (lf 15369715802))) (node (node (lf 13745036271623) (lf 16443187381) (lf 53332555702301) (lf 3539303)) (node (lf 15944596496403) (lf 680003) (lf 1612345848116068390) (lf 10201374744)) (node (lf 1286173) (lf 14832771277) (lf 9298262528114529304756) (lf 117659958689846)) (node (lf 15637815465) (lf 12617996333166656798742) (lf 3408175) (lf 1876074))) (node (node (lf 9597722763) (lf 1515577) (lf 139103322218653) (lf 3539315)) (node (lf 10268893319) (lf 1026937276964864194) (lf 1630362445917274154) (lf 123155772080156)) (node (lf 1228942) (lf 6510223433) (lf 1121530463204868280) (lf 15369453626)) (node (lf 1417387) (lf 66526963769429) (lf 3473723) (lf 1417387))) (node (node (lf 3154255887) (lf 16711622825) (lf 53332555800657) (lf 3383707)) (node (lf 84628054252200188107210772) (lf 7047028745) (lf 129757943038128) (lf 1597603)) (node (lf 1384611) (lf 63227757748243) (lf 778303) (lf 1597546)) (node (lf 11879653521) (lf 136904298930377) (lf 3457359) (lf 11879653521))))) (node (node (node (node (lf 1204359) (lf 32439284441139) (lf 8265118743802991411352) (lf 3342675)) (node (lf 79174434898054) (lf 1414164371814629418) (lf 106389051217826615441096736) (lf 3539327)) (node (lf 828746454143238280) (lf 13490512009) (lf 1666395641519816754) (lf 15033720928)) (node (lf 1876137) (lf 120410953392339) (lf 3162371) (lf 119861129461846))) (node (node (lf 9597689991) (lf 8929061901273753084066) (lf 120960977551514) (lf 3408225)) (node (lf 5570256915) (lf 2072749) (lf 827491) (lf 138548129792016)) (node (lf 120407060603027) (lf 1679437) (lf 68727597867061) (lf 15033172014)) (node (lf 3825541159) (lf 14832804051) (lf 3522841) (lf 138553095848026))) (node (node (lf 92919001325703) (lf 31339772698647) (lf 123709890977997) (lf 3391851)) (node (lf 954862087519248530) (lf 1859779) (lf 13282128667113555558440) (lf 136349643374616)) (node (lf 121506572230805) (lf 8707854109071898132620) (lf 13872528070710125199448) (lf 12214648886)) (node (lf 32438747504683) (lf 118761685926038) (lf 3162419) (lf 16913309820))) (node (node (lf 13624270987) (lf 66524279136281) (lf 9298167940976811344028) (lf 3408249)) (node (lf 118209782161559) (lf 5839052807) (lf 59930564993069) (lf 133051376877596)) (node (lf 53328528744465) (lf 15101206729) (lf 14020102025498824900700) (lf 138550948364346)) (node (lf 25841409253391) (lf 136903762043093) (lf 3178821) (lf 25841409253391)))) (node (node (node (lf 1335435) (lf 63225878470707) (lf 9150593986187708924056) (lf 3473751)) (node (lf 114908697059465) (lf 12550824091) (lf 123709890961617) (lf 9664053264)) (node (lf 972878684850651272) (lf 15638143177) (lf 134156727894226) (lf 868387)) (node (lf 1026919682631073954) (lf 120410953375891) (lf 3350935) (lf 14362132566))) (node (node (lf 10134610055) (lf 7852171315) (lf 53332555817037) (lf 3539297)) (node (lf 12013707411) (lf 4228341807) (lf 1876195) (lf 10200924184)) (node (lf 14698111123) (lf 6241787981) (lf 136905641320661) (lf 868398)) (node (lf 7046897705) (lf 16443449557) (lf 3178785) (lf 15033253984))) (node (node (lf 900812294115631238) (lf 11437260579116744491030) (lf 121510733455517) (lf 3342701)) (node (lf 30238247673863) (lf 1745091) (lf 15638012073) (lf 10469359644)) (node (lf 14832345229) (lf 5033746447) (lf 136905641238713) (lf 138550679928886)) (node (lf 58827831894059) (lf 1777753) (lf 3473719) (lf 16912449638))) (node (node (lf 9887797121270329483274) (lf 12416639157) (lf 6510338139) (lf 3187075)) (node (lf 14429642887) (lf 109964519030918) (lf 16980484269) (lf 1335342)) (node (lf 417827) (lf 1008921229187940496) (lf 139104664527069) (lf 14631329882)) (node (lf 11142112669538808283150) (lf 123709622509721) (lf 3293509) (lf 11142112669538808283150)))) (node (node (node (lf 873787397950750854) (lf 102816619602099) (lf 12765570287955625000986) (lf 3391835)) (node (lf 936828446616682632) (lf 1532077) (lf 15101264080) (lf 117657408552976)) (node (lf 32437539397643) (lf 6107537483) (lf 1099011914909499570) (lf 16644333688)) (node (lf 56628540153895) (lf 8929188018558074372242) (lf 3514795) (lf 138552827412566))) (node (node (lf 13355901063) (lf 12148170901) (lf 68725987057749) (lf 3424615)) (node (lf 12013756563) (lf 1597507) (lf 57731273482311) (lf 117657945423896)) (node (lf 120409073868947) (lf 14027432139) (lf 139104933028053) (lf 102266795671606)) (node (lf 15637749927) (lf 1761367) (lf 3309861) (lf 835685))) (node (node (lf 5033287691) (lf 101167352135830) (lf 123709890928797) (lf 3391859)) (node (lf 47832446984199) (lf 1745101) (lf 58830516477995) (lf 13087506460)) (node (lf 10335993998) (lf 1504253957554880526) (lf 136905574121656) (lf 119859250413626)) (node (lf 1417261) (lf 66526963769431) (lf 3359035) (lf 136355683172466))) (node (node (lf 918828892453707914) (lf 12416622745) (lf 778331) (lf 3416479)) (node (lf 31338296188951) (lf 4899528713) (lf 1908913) (lf 12483584058)) (node (lf 1466531) (lf 63228026200147) (lf 139104597410012) (lf 1876163)) (node (lf 11879686289) (lf 136904298930389) (lf 3359055) (lf 11879686289)))) (node (node (node (lf 2617368583) (lf 133603213631667) (lf 121510733373595) (lf 3539291)) (node (lf 936845489248239752) (lf 16980074653) (lf 106994141352965631956762658) (lf 9664512016)) (node (lf 10537361555) (lf 7181262859) (lf 66528306159701) (lf 548910)) (node (lf 56628540137479) (lf 6241820755) (lf 3178765) (lf 14630568026))) (node (node (lf 22541666230281) (lf 1482901) (lf 68725987057693) (lf 3211625)) (node (lf 29139004497941) (lf 811075) (lf 1612345298024710182) (lf 15369175064)) (node (lf 51129237069845) (lf 15906513101) (lf 9298276040562678857908) (lf 119858981978166)) (node (lf 12416524425) (lf 12617996332616565440534) (lf 3440943) (lf 16241279077))) (node (node (lf 10403029131) (lf 31339772813337) (lf 139103053717661) (lf 3277173)) (node (lf 12282175639) (lf 1630279) (lf 1630361895557480490) (lf 10469810204)) (node (lf 10335993998) (lf 6510223377) (lf 2072701) (lf 12483084346)) (node (lf 1450157) (lf 53332287332377) (lf 3506491) (lf 1450157))) (node (node (lf 3154239499) (lf 16711622809) (lf 53332555800609) (lf 3408255)) (node (lf 84628054252200188107210760) (lf 99135754527527676485877768) (lf 1990771) (lf 14362001443)) (node (lf 1417379) (lf 63228026183699) (lf 210015311609918) (lf 16241279043)) (node (lf 1450153) (lf 123709622395033) (lf 3490127) (lf 1450153))))) (node (node (node (node (lf 1335431) (lf 63225610018867) (lf 9150593986187843240088) (lf 3359063)) (node (lf 1187857) (lf 1414164371814629402) (lf 106390194929471084095537184) (lf 83572547584016)) (node (lf 972861642219094152) (lf 14564335817) (lf 1666395641519685682) (lf 1335397)) (node (lf 1482925) (lf 133605092925651) (lf 3187075) (lf 123159664394326))) (node (node (lf 10134560903) (lf 8929043885775664726162) (lf 120410617757850) (lf 3440993)) (node (lf 5570453523) (lf 2072733) (lf 860261) (lf 85772107743256)) (node (lf 120407060603019) (lf 5436448843) (lf 112434528969722038816768052) (lf 827438)) (node (lf 2751782921) (lf 16443416787) (lf 3375389) (lf 15033213024))) (node (node (lf 110511187435657) (lf 11437260579666835947558) (lf 139103322218715) (lf 3457387)) (node (lf 1237015) (lf 11953940565911115726914) (lf 13282196222757233557544) (lf 138548666662936)) (node (lf 10537361549) (lf 5436432455) (lf 13872528070710125068344) (lf 12214681654)) (node (lf 58827026571307) (lf 972895731106496662) (lf 3359031) (lf 868454))) (node (node (lf 13624369291) (lf 66524279119897) (lf 9298167940976811278492) (lf 3424633)) (node (lf 12282159251) (lf 6912794631) (lf 13429720636300764741676) (lf 136349911810076)) (node (lf 1297089471455625232) (lf 123709085524113) (lf 1711438235534524524) (lf 14362001475)) (node (lf 11142112670088899674150) (lf 119311441764505) (lf 3195205) (lf 11142112670088899674150)))) (node (node (node (lf 1597579) (lf 63225610002451) (lf 1794139) (lf 3490135)) (node (lf 114910844559503) (lf 12550758555) (lf 123709823844560) (lf 100065222246416)) (node (lf 1269787) (lf 14564270217) (lf 134156727894194) (lf 1335402)) (node (lf 1368103) (lf 133605092909203) (lf 3416479) (lf 14362165334))) (node (node (lf 11208351879) (lf 7852204085) (lf 68725987057755) (lf 3260771)) (node (lf 10403111059) (lf 4228309039) (lf 1908965) (lf 100065759117336)) (node (lf 12550627467) (lf 7315529805) (lf 136905641320629) (lf 16241279022)) (node (lf 11879653543) (lf 14564368533) (lf 3178789) (lf 133055940280416))) (node (node (lf 900812294652502150) (lf 101717107957911) (lf 139103053766861) (lf 3285391)) (node (lf 47830433718279) (lf 1679561) (lf 1117020815994978472) (lf 100066027552796)) (node (lf 990878240020267148) (lf 1504253957957566534) (lf 136905641107641) (lf 12482797626)) (node (lf 58827026554891) (lf 53332287348821) (lf 3506487) (lf 16241279082))) (node (node (lf 95117487743115) (lf 12416639145) (lf 6510338135) (lf 3219847)) (node (lf 14429905047) (lf 1646665) (lf 1135037413527748780) (lf 12214255651)) (node (lf 811043) (lf 1728595) (lf 16980549869) (lf 15033983072)) (node (lf 1450033) (lf 136903762043081) (lf 3342661) (lf 1450033)))) (node (node (node (lf 1105927) (lf 100617462112403) (lf 12765570287955624935450) (lf 3440987)) (node (lf 7674638247921714299016) (lf 1532061) (lf 123709823844560) (lf 119856431841296)) (node (lf 50031738724379) (lf 7181279307) (lf 133605831098546) (lf 16912769148)) (node (lf 30239724199943) (lf 8929206032956583854226) (lf 3547567) (lf 123159932829786))) (node (node (lf 13356032135) (lf 16443154611) (lf 53332555767837) (lf 3457383)) (node (lf 14161240211) (lf 581699) (lf 1612345848116297798) (lf 119856968712216)) (node (lf 120409073868939) (lf 14832738507) (lf 139104933028021) (lf 12214362166)) (node (lf 12416589993) (lf 12617996333166656897094) (lf 3326245) (lf 1876070))) (node (node (lf 2885902347) (lf 101167352037526) (lf 139103322218701) (lf 3424627)) (node (lf 10268893331) (lf 1876173) (lf 1630362445917470794) (lf 117658213859356)) (node (lf 1261718) (lf 1712209) (lf 136905573990584) (lf 123157785346106)) (node (lf 7315234859) (lf 53332287348761) (lf 3391803) (lf 138554706460786))) (node (node (lf 1171471) (lf 16711622837) (lf 778327) (lf 3441021)) (node (lf 48930482233367) (lf 5973352521) (lf 1712305) (lf 1597475)) (node (lf 1859747) (lf 63228026216531) (lf 1056863) (lf 835651)) (node (lf 1450157) (lf 123709622493337) (lf 3408207) (lf 1450157)))) (node (node (node (lf 4764917767) (lf 133602945163411) (lf 120960977617098) (lf 3244381)) (node (lf 1204243) (lf 1482909) (lf 106994141370980030466244642) (lf 9664544784)) (node (lf 10537361547) (lf 99740291233316286277107722) (lf 66528306159669) (lf 1597486)) (node (lf 88858040197222780681601030) (lf 7852433491) (lf 3375385) (lf 14630600794))) (node (node (lf 40133852274697) (lf 2007221) (lf 68725718491165) (lf 3228009)) (node (lf 46731190542357) (lf 1630403) (lf 1908841) (lf 10201382936)) (node (lf 10478164982626875818004) (lf 14027432077) (lf 2039929) (lf 123157516910646)) (node (lf 15637881001) (lf 119311441748119) (lf 3457327) (lf 16242221170))) (node (node (lf 13624254603) (lf 66524279136309) (lf 139103053652125) (lf 3309941)) (node (lf 14429659287) (lf 5839069255) (lf 1941613) (lf 15369207836)) (node (lf 18143888220177) (lf 15101206733) (lf 70926889558125) (lf 12483117114)) (node (lf 1417357) (lf 66526963769417) (lf 3522875) (lf 1417357))) (node (node (lf 3154239495) (lf 9150418326558640242840) (lf 53332555735073) (lf 3441023)) (node (lf 101715094462601) (lf 14027399367) (lf 64329148555347) (lf 14362632278)) (node (lf 1482915) (lf 102157552558725185994768402) (lf 8658067577) (lf 16241942642)) (node (lf 11879653521) (lf 136904298930329) (lf 3539279) (lf 11879653521))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb6a3edc38b0781 0x19a42de47dd860e 0x199a3f0c6350fbf 0xfc416d47e38cd2) (w 0x199c33486268fcb 0x15f23f3c5470916 0x19e23f4c5990cf2 0x15f431186798cf6)) (q (w 0x17523f6c48b0fd7 0x164c31b47ef8cf6 0x198a3f8c4bd0c6f 0xcd43ee46798cf2) (w 0x1fd6311848a8fe7 0x15f23fbc19903cd 0x165c34247f98d06 0x7340f447fb8afa))) (q (q (w 0x5d411080148ffb 0x171633685c48fff 0x20060bc82130b5e 0x14f2401c0ef02b9) (w 0xc1c1e448058476 0x8c4111480785fe 0x124c1d187f29013 0x202e21284230922)) (q (w 0x632406c2970ec9 0xffc086480f84ea 0x204e1fe84949023 0x1892406c2a71019) (w 0x56a312c6730cea 0x37c0ab481581be 0x1cea40cc721102f 0x206e0ab80dd01be)))) (q (q (q (w 0x20763b486ff0029 0x18a240fc5990ce1 0x19442fd46298c56 0x9f41ff855a9043) (w 0x208e25784b30f86 0x1252412c1fd0565 0x18ac2fe482786ca 0x172a414c5c10bfb)) (q (w 0x19ec309482b8b22 0x17762ca85dc905b 0x186a417c6750bad 0x1c0c00a45dd8bba) (w 0x20b433847038eda 0x1c5c3c180149063 0x1c143b780149067 0x1d4437a80148e0b))) (q (q (w 0x20de08e811f106b 0xacc41cc1dd0551 0xb1c2c685ee9077 0x19fc2be483d8b6e) (w 0x1fee3fd85d08cff 0x20fe22b845305b5 0x1f92407c279101d 0x11dc3c247e587ce)) (q (w 0x164c2df484188ea 0x11c423b87868b27 0x211612d824a9087 0xb6c423c7090029) (w 0x4b409880149093 0x1da437f87851097 0x107a426c47508ee 0x173a427c2c10586))))) (q (q (q (q (w 0x12cc2ba45958b2a 0x19a430548518962 0x181e33d86068c17 0xb6c29c833d0ae9) (w 0x1ce4378801490a7 0x16fc328868090ab 0x215e0f585bf8afa 0x216613880dd0209)) (q (w 0x7ac2e1c5970b85 0x182c2fc485b8c22 0x217e22782da90bb 0x1cfc39d83d50e95) (w 0x218e303862290c3 0x632432c6750ce5 0x1c5c40741b5836a 0x219e14a82990f8a))) (q (q (w 0x203a434c8511015 0x1cd43a186f1052a 0x1e2c37f818c8de3 0x21ae2f282c6901f) (w 0x1c5e3e287170319 0x16360bc858d0b6d 0x4ac2dbc0d702ad 0x12cc29781b490db)) (q (w 0x6d60b885570ab2 0x21be25684b30a1d 0x21c60b8817504b1 0x4cc097812b0e05) (w 0xafc16183ca90e7 0x18405a801490eb 0x3bc0ad815704aa 0xa1c41785c890ef)))) (q (q (q (w 0x14ac2874879849a 0x21f6096815690f7 0x188c2fac67b0be9 0x185243fc3530cf7) (w 0x220630486158cea 0x124a408c27d1021 0x15fc3d8488386be 0x160c3a548858b02)) (q (w 0x1f7c2e548878e7e 0x8fc0dd818c8b97 0x1f7e0ee85570ab2 0x1f7c0b8817504a5) (w 0xacc29f83ff1046 0x52c062488984e2 0x52e054823d0766 0x222e086810b0922))) (q (q (w 0x2ac446c1430189 0x222c0ab83af047a 0x222e13880dd10b2 0x223e3e483770f39) (w 0x2246376871f0029 0x224e43a88710029 0x2ac1d981450189 0x1eac2c187ca828b)) (q (w 0x12b4259850c912b 0x22660b881a0912f 0x1552341c62b0d05 0x1cc244dc4af0966) (w 0x1e5a44ec72107aa 0x227e36d87b30866 0x9fa450c1cd0511 0x195a451c181030e)))))) (q (q (q (q (q (w 0x11d43cb46578cd2 0x1cf40cc879c914b 0x15a440f8652914f 0x207e11c82a88ca7) (w 0x198a454c6630a91 0x164433b47ef8fde 0x522c8c6670ad2 0x13ba333c0ed01d2)) (q (w 0x219433246778962 0x7b42e582468ccb 0x22b62e581ec9157 0x15ec10681cd1155) (w 0x22be33685849157 0x22c60bc80010b5e 0x1eb20e7c1c7039e 0xf842a348b388e2))) (q (q (w 0x22de33a8654916b 0x31245cc1cd03d9 0x42c14988bb875e 0xc3c02648bd820a) (w 0x161c2c28000917f 0x161e09687048b0b 0x175c460c6750b75 0x6040c182a89187)) (q (w 0x1d8c0e68730918b 0x232623887ae918f 0x108a465c4710e7d 0x11c445248cd8266) (w 0x15ec106828a914b 0x23460cc81ec919f 0x22d22cbc5970bbd 0x31c0ae45df84ca)))) (q (q (q (w 0x234e0cc84bc916b 0x80c10682910ead 0x235e26f856691ab 0x56246cc5190ae9) (w 0x112c42f48db80c6 0x234242fc41f0897 0x66445548d18af6 0x195646086549157)) (q (w 0x230628184df11b1 0x176c323c6510c8d 0x15d411f853891b3 0x237e106828691bb) (w 0xa22470c1cd09b5 0x191226dc4db11b2 0x23662e486458cea 0x24a471c4710e09))) (q (q (w 0x165c14248e583f6 0x23a623887aa91cf 0x23ae16082c3084d 0x1802476c8ab11d1) (w 0x19b62f286018cda 0x272477c5190a8d 0xe2c21348f1861e 0x18d6334863491e7)) (q (w 0xb6a47ac44505b5 0xcdc21148f78756 0x23ee096815c91f3 0x23f61f183e905b5) (w 0xe8c47fc3fb05b5 0x156411d853a9203 0x110c47a423b8aa6 0x241610182909207))))) (q (q (q (q (w 0x15dc10686530a0d 0x230646084d68ca7 0x52483c1bb0ab1 0x1c0a355c6b30d56) (w 0x242e074890988ea 0xa22486c4750f35 0x7a42dd858f0bae 0x8e4159490f839a)) (q (w 0x1664338856a9223 0x24341af82da9227 0xfa4485800f07c6 0x7ec0278094922b) (w 0x92a04ac0810132 0x7340cc88d10b96 0x1c8c3cf879d00f6 0x17922e5c4750af6))) (q (q (w 0x17961638001115e 0x2fc05d803f0076 0x167c01fc0fb01fa 0x80c12485c70b32) (w 0x21cc0ac80630522 0x1a5c0af85cb0eaa 0x1adc36c87a304ca 0x1dac3cc87010e7a)) (q (w 0x2fe028857b08ea 0x2fa01fc15f007d 0x124c22c8343012a 0xfa416d8325122a) (w 0x31c1e683eb07c6 0x243400780df01de 0xbfc17640bf9216 0x2fc2e3c4950782)))) (q (q (q (w 0x88a05fc90b001e 0x82c45845cb8466 0x8fc29e48af840a 0xa5c23448d18ae2) (w 0xd9416d49158532 0x12441d2833b122f 0x243405f83bf092a 0x124205fc90b001e)) (q (w 0xb6c1e2890b874a 0x5248cc87511fa 0xd84042417b82f6 0x184403890d1232) (w 0x2dc17683ca9233 0xfa403088751212 0x56c0ab8919092a 0x226412c40bf817e))) (q (q (w 0x21c443b80b504de 0x55c03088751126 0x214c154487182b6 0x124c248830707d6) (w 0x106c0be817f0e12 0xb0c09981231096 0x1bd2429c3850716 0x1c5428d82910ca6)) (q (w 0x20cc0b981750e26 0xaca329c01510aa 0xaa445186f583ba 0x24260c5891690ef) (w 0x2424113829110ed 0x564329800d00c6 0x154c259823a8ca7 0x12bc18482da9233))))))) (q (q (q (q (q (q (w 0x111c22286531232 0x125424884290892 0x55c07780df077e 0xe2c1c2838d10a6) (w 0x194e05f82c306de 0xbfc429c2bf05d9 0x246e1f584950782 0x199a48ec08102b1)) (q (w 0x109c0ab815900ca 0x171c47e87091096 0x1fbc14345c7888a 0x1dfc28d820d0a8e) (w 0x1d442e582650a22 0x4cc39c86b311a2 0x3bc06f83cd021e 0x1e043c183c1084e))) (q (q (w 0xafc160877510ea 0x111c2e380130df6 0x246c2bd85770886 0x21222e3c0bf0ca6) (w 0x19c096830707c6 0x108c2498491066a 0x194c2e3884f083e 0x8a412c40bf817e)) (q (w 0x23f4484885110ee 0x124c1af83ed07d6 0x4cc091838b0836 0x23f22e3c3a302ae) (w 0x171c48686539106 0x1c004802f0796 0x56c01883c9000a 0x143a384c0bf01da)))) (q (q (q (w 0x243446884a1051a 0x23f438484590272 0xfac2e3890d072e 0xc41e583c90746) (w 0x3b40ad8157005e 0xc00280070012 0xcec24840bf817e 0xb5420485c7892a)) (q (w 0x12fc2aa4709859e 0x564057815a8fdf 0x21de05f88409093 0xc82484c4770f15) (w 0x2cc2138423066e 0x2c009812d02ae 0x1242486c877066f 0xb4416484930fe6))) (q (q (w 0xb423b881c9237 0x19448d841d02ae 0x2fc484890d10ee 0x246e10e8290883b) (w 0x60c13681a104a5 0x247e1fe88268343 0xaca41ec83d02f1 0xb2448082730fbe)) (q (w 0x128428747df859e 0xaa429e86f5049e 0x240637f82d10592 0x1f7c48082190341) (w 0x18c48f80f11236 0xe5423b86ff103a 0x109c0168449088e 0x243443b81571016))))) (q (q (q (q (w 0xb4416480bf1212 0x7bc27d41a1883a 0x16ec2b581e909be 0x175c2cc858f0ce2) (w 0x10a418682890baa 0x1e3c2498495039a 0x1c842bd857706ca 0x1dc05f87950ea6)) (q (w 0x21dc0d08133021e 0xc1c24841a188ee 0x684223841d8926 0xeb42ba41a190ee) (w 0xd7c27882db0aef 0xc841d1841e89e3 0x163e427835f05b6 0x1244427880b0262))) (q (q (w 0x2fc48481a10926 0x11dc3b4459990ee 0x1664221844505b6 0x21dc05f89090342) (w 0x166623b87208343 0x163a2eac52b0ae9 0x24242498491060e 0x6840ac88770262)) (q (w 0x66443c458f817e 0x1e44075873b041a 0x11dc42687530f1a 0x1f7e063810f0af6) (w 0x56a480c3090929 0x6840ac81330fbe 0x209a3efc877017e 0x1444468891b87f6)))) (q (q (q (w 0x1da407582db0b96 0x243423b884d0dfe 0x2fc484813302b6 0x163c20d84450886) (w 0x1f7c0d0815910ee 0x163e2cb82868343 0x2fe05f81a10b31 0x6863c281170dad)) (q (w 0x1bfe39084730e45 0xb6a250c4ad0941 0x3c2024c1850092 0x1f7e21388f30166) (w 0x119623282d508cd 0x108c233c3b10a19 0x6fc2ab43898712 0x23e4213484d8aa6))) (q (q (w 0x85e10b825490ef 0x151a47cc3610925 0x146c33cc57d0cf2 0x24363f584869213) (w 0x104c490c6150cf9 0x9a407e49238afa 0xc6c2f2403d807a 0xfac1e24269862a)) (q (w 0x107c0338320924b 0xd0427749278846 0x1374141850889df 0x104c48986129253) (w 0xac182804e8c27 0x218c245402b837a 0xdc42f248638776 0xfdc16d491386f2)))))) (q (q (q (q (q (w 0xfd447f43fd87fa 0x245e1af891691ff 0x27404c8025009d 0x24b621784169257) (w 0x186c281862b0cb1 0x24be09181588cb3 0x54a3fdc7fb0491 0x165430749318102)) (q (w 0x1a042be45958492 0x17ee2fd86510d03 0x122a328c07702a5 0xf84243493386b6) (w 0x24de0fd82b2926b 0x183a49cc1af1131 0x15f2341c57d0d06 0x10f4486493b8cfa))) (q (q (w 0x1ccc14e86cc927b 0x243214ec42f0862 0x19d433e493f885e 0x19ce2b2857d0ce6) (w 0xaca2f7c5ef058d 0x3fc049467d837a 0x183e315860e81ff 0xeb44a0c3b10921)) (q (w 0xa2c2cb86849287 0xbb41e049458afa 0x1bb438f884a85db 0x17462f185d09097) (w 0x251e06882650ff5 0xd61e080350789 0xaca4a4c0750131 0x6fc159494b84b6)))) (q (q (q (w 0x253e1e68490929b 0x2262176c03505d9 0xce12982550066 0x1c6a4a8c2e3076d) (w 0x86428749538266 0x17a416349558a5e 0xf5c13e86ac8bd3 0x175c33a893a92af)) (q (w 0x154a33ac2890baf 0x14642b44959874e 0x1c7c376866692b7 0x1bb615589528ccf) (w 0xf1a4a9c3eb05d9 0x31c0ad43c785ba 0xd5c24b495d80ee 0x17b62f682c692bf))) (q (q (w 0x14f224cc4990a19 0x25862868517046e 0x12dc25e81a9098d 0xf1406c86ac8353) (w 0x12224b1c3cd07c2 0x1a324b2c3510cf6 0xa9c36649678402 0x19b633682c692d3)) (q (w 0x186a43fc87f0915 0x4dc213461b8c56 0x25b6155871a92d7 0x55a4b7c3e305d9) (w 0x175c1434971816a 0x25ce1d682ec8baf 0x25d629884530ae9 0x10a421785750e65))))) (q (q (q (q (w 0x1fae3f5848892ef 0x24862be89210829 0x124c4bcc3ab0929 0x25f641f857492f7) (w 0x242a4bfc2e3069d 0x43c0ab490b8746 0x55c030815a9303 0x261613987189307)) (q (w 0xeda4c3c5c705b5 0x9cc2ab49898d06 0x12860bb84a09317 0xe4a114c1750451) (w 0x12cc29c43938586 0x14ee259853a8a73 0xe5a113c175044d 0x5cc0e943978586))) (q (q (w 0xe56161839483a7 0x88a112c1750449 0x12cc402422382ea 0x14f6259853c900b) (w 0xc8a190c2c10641 0xb043f943238582 0x133e25784ce8fe7 0x2342404c1751011)) (q (w 0xabc37648d18762 0x131625384c48ddb 0xc7a294c4ab0a51 0x129c263431f8572) (w 0x149e2558526898f 0x67a109c16d0425 0x12a4274419f82d2 0x139e25484e689d3)))) (q (q (q (w 0xdfa1c1c2bb0705 0xaec1c0437f8576 0x12760b7849c8703 0x1bc224fc16f093d) (w 0x160c2ef46f184e2 0x24b6236892c8bbf 0x20022e5c1750b95 0xaac43c480182da)) (q (w 0x73e0b581ce90f3 0x9a2431c46f10c5 0x123427842698572 0x13c6236893e8573) (w 0x2489c2bb1225 0x162c00045898b12 0x8e2cd80228003 0x5e22c5c5af02f1))) (q (q (w 0x16cc0bc459b8b62 0x5e62da81788b5f 0xb1a2d8c5e7058d 0x17c417e42c78bd6) (w 0x15f6342857c85fb 0xbf22d0c6690b41 0x18ac2d142fd8cd2 0x16a631585a88b47)) (q (w 0x16aa2d2c5e30b49 0x178c01145ab8bc6 0x166e337859a8047 0x18fa2d8c66f0b61) (w 0x19842d745b38cc2 0x16d633085e88b5f 0x16e22f1c64f0c5d 0x193c16345b98c9e)))))))) (q (q (q (q (q (q (q (w 0x16263108588858f 0x22f3c6210bd9 0x5c400a40018bc2 0x5fe0bf801482e3) (w 0x520bbc1770029 0x5d400a417382e6 0x5f60be801482eb 0x522f0c6f90029)) (q (w 0x1c2c00a45e98e0e 0x17b638980148bd7 0x522f8c6cb0029 0x1c3c00a46218e2a) (w 0x5634580148c57 0x632003c0070319 0x440c6400d801a 0x63637d818c8023))) (q (q (w 0x127a24ec2bd0939 0x129424e449f857a 0x127e252849e893b 0x1282317c775108d) (w 0x12cc468463f858a 0x5de16281768c9f 0x17a215ac2b50bc1 0x1dd40c645e18ee6)) (q (w 0x17a63bc85ea831b 0x17c22f5c77f0bd9 0x1e0431045ed8daa 0x18863bd862a8be3) (w 0x228200ac6930029 0xd9415c462b855a 0x13c62c084f08573 0x1432330c31912fd)))) (q (q (q (w 0x242c38f84a11286 0x19a638f872905b6 0x19822fbc6150bed 0xaac4c2466186ae) (w 0x1a1608b82868cdf 0x1a2e15580ef0e31 0x1c7c365c4a10a19 0x1bee05c850e8df3)) (q (w 0x124c22c828d0271 0x143c4c1815706be 0x1bec1c985c7077e 0x1be416a871f0942) (w 0x1c0ba46f98cd2 0x1bec1c94707801a 0x11d439146fb8a1a 0x1c3e18c84188e17))) (q (q (w 0x248a389c6151275 0x171c33447158632 0x211e22b88828eeb 0x1c7c250872912c2) (w 0x20f2450c66905aa 0x3c2468c4c10986 0x242e0ac8157005a 0xaa410e8221051a)) (q (w 0xffc2a784590dea 0x14bc2e3888307d6 0x1c7c25085170a56 0x228637c88a10cd2) (w 0x15a433884750fd1 0x3ac49c49238852 0x1c64159825504a6 0x15a249cc71b0556))))) (q (q (q (q (w 0x193c249493f8852 0xa440ed81d29287 0x263600580b712ff 0xfac2a783931272) (w 0xb541af87751286 0x1be4450850b0cd2 0x20fc49187328eeb 0x146439187290e3e)) (q (w 0x248e33885689143 0x228424949398fd2 0x19a437c877506be 0x15fc42387328eeb) (w 0x228633488478e62 0x13ec37a81fd0e0d 0xd042e3854b0a9e 0x124c1af87290e3e))) (q (q (w 0x1c7c25085170442 0x250e334835f0a5e 0x11642e3854f1075 0x14ac1af89430926) (w 0x228633488a10a5e 0xe4c37a81fd0021 0x152c1f5854f09f6 0xb5439483410b8e)) (q (w 0x14bc1af849306be 0x1be43ba88a1108e 0xcd424946f98cd2 0x19a422288828eeb) (w 0xe9423346698df2 0x143c1d3851688cf 0x211e08781588df3 0x16c0a748a180ee)))) (q (q (q (w 0x1a4a1c11f02b2 0x2cc1c9498f8546 0x2a411e80c29323 0x23e24c9c157029e) (w 0x18c0e9499588b2 0x5641488295132f 0x266e00086049333 0x3400880071121)) (q (w 0x267e1b78510933b 0x4e24d0c2df1225 0x260c04289a3800a 0x56a4d2c15b02ae) (w 0x1c4c20b49a780ee 0x87c07382549353 0x26ae1b783b8843f 0x17e24d6c1230d99))) (q (q (w 0x19844d7c5030cae 0x1c841bb872d0936 0x19a4397871f05da 0xe941d584750e56) (w 0x1ccc334872f0a36 0x110c391873108a6 0x26c638f872905b6 0x1c7c394897905b5)) (q (w 0x20c6418841492f3 0x220620a88810771 0x18e24bcc9b112f1 0xb8c25b84130c36) (w 0x1cb424d86398632 0x254c39049b186ee 0x1cbc2a984bf1362 0x1c8c1d284290cd2)))))) (q (q (q (q (q (w 0xec41d5872b0886 0x25e438f872905b6 0x9dc13d899c9363 0x254c37f49b38e52) (w 0x110c1d289791362 0x1bfe38f872905b6 0x15a24bcc1ef1295 0x1c6a418c1171062)) (q (w 0x19bc38d468b8d16 0x26c618c84128cdf 0x15a434285010829 0x26de37f8490936b) (w 0x26e607580e71121 0x151a4ddc0d10771 0xb7c13445918b22 0x19024dfc2e5137b))) (q (q (w 0x432149c18bce 0x126c28d89ae9387 0x1cb439587330cc2 0x1ca438f84930572) (w 0x19a4397872106ee 0x1ca416d89b707c6 0x198639886ff0e3e 0x192e27385e70c95)) (q (w 0xedc26b86470c19 0xddc18c82e30936 0x26be041815a8c1b 0x22424e2c1330849) (w 0x19c1e28035015e 0xe144e3c41f0846 0x1c6407081069393 0x1c6c448820d0082)))) (q (q (q (w 0x249a070c129024e 0x26dc1d181298e3e 0x1ca416d86610e46 0x1662330c6ff0e3e) (w 0x56a385c70b1392 0xf8c2cc49cb81d6 0x1ca416d86610e16 0x20c22ccc6ff0e3e)) (q (w 0x31c0ab46618866 0x26da385c10f0dff 0x1ca416d859907ea 0x14d42ba45998e3e) (w 0x26de189841e9063 0x17f41de834f06de 0x273633f87f90c16 0x26d24e7c5190aad))) (q (q (w 0x14e24dac433022e 0x19642094539847e 0x248e41689228cb3 0x26644e8c293044d) (w 0x55c38d80ef01d2 0x248c20b810f022e 0xc6432c83770e42 0x1b34395872d0936)) (q (w 0x1cbc28d842908b2 0x166439188830e62 0xcf446e48838cd2 0x220c39984570926) (w 0x166416a86690e52 0xfe2d2803e9107 0x24e246ec0310795 0x14e42ba49238a36))))) (q (q (q (q (w 0x274e21889688a73 0x1c8a4eac36f0781 0x1dc1aa49d793a6 0x1cac171815913b3) (w 0xc644eb8417021e 0x17f449d86150e46 0x275e390872d0ff2 0x13a24edc2e50bc9)) (q (w 0x277626e84d703ae 0x13ea4ebc9d70e65 0x1ca44ce49df8402 0xe024f0c2a1133b) (w 0xdbc4d849e38cda 0x24ec30a82ed0e5a 0x1c8c4eb89d30e3e 0xd1c24149b18e66))) (q (q (w 0x185431483b70826 0x19fc49d87f90c16 0x135c24d872a93af 0x2796396831909be) (w 0x15144f3c1ad0989 0x1f8c24d84ff0cf2 0x18f432489dd0cfe 0x1c541ba85b10b6a)) (q (w 0x13fe49d86450632 0x120c1ad83590e5a 0x1c7439387f90c52 0x18f64d887248b63) (w 0xdbc4d8c0df0789 0x117422f82da93bb 0x117e087865088bb 0x26724eec9dd0e29)))) (q (q (q (w 0x27a615082b304f2 0x15da326c58d0c99 0x16c439245778756 0x135a2d8c3cd0e62) (w 0xc6449d86450932 0x1cb416d85310746 0x1ca438f84df09d6 0x55416e89d88933)) (q (w 0x105c1b7810f0796 0x37c39683190e2a 0x24ec3fc86150bfa 0x27660fc899c8a63) (w 0x15dc20685310805 0x1ccc2d8872f0932 0x14e224cc7230c7a 0x274c24c45318aee))) (q (q (w 0x126639987230e4a 0x13fa2d8c9290831 0x13fe241835b06b2 0xf241e080b3072d) (w 0x139e32484e68c7b 0xf8435689dd0e59 0x24a639883cd113a 0x13fc4eec51b0ad1)) (q (w 0x18a443289290e5a 0x1c7439387f91276 0xdbc20a44ff8e62 0x5844b449eb821e) (w 0x1264168853892d3 0x103c4f2873308f2 0x10a449d864509fa 0x12da24cc4ff085e))))))) (q (q (q (q (q (q (w 0x13ac39944ff868e 0xe641cf82db0aca 0x279626f87290e3e 0x25a435683f11361) (w 0xe7c4f285650e66 0x2941ad835913c6 0x219431484170906 0x1fe4486836f0c2a)) (q (w 0x1cb418c87151276 0xed438e872709be 0x151425f89de93cb 0xd744f1868d073e) (w 0x2941ab835b06b2 0x185431484170906 0x19fc49d87f90fc6 0x279439683190e2a))) (q (q (w 0x1cc438e8727076a 0xd524f2c9290932 0x27b617283bb0036 0xd5426e82e30939) (w 0x1614029805713df 0x179c435863113da 0x105c241835b06b2 0x185432285fd0c52)) (q (w 0x19fc49d87f90c16 0xde41b8872d0632 0x1c9c4f2872113ae 0x24a424c86eb0e3a) (w 0x10bc4e987328933 0x8bc29444998932 0x249a117c5450a92 0x274e38f892989d6)))) (q (q (q (w 0x69c00c8245033d 0xbf41a984bb0a92 0x16e4163835b0982 0x1f8c31a871d0e4e) (w 0xe0c28d85668033 0x1ccc21c80190c06 0x10a439184df13a6 0x1fe42fe893b10ca)) (q (w 0xeec050839d06de 0xb8c33f860b076e 0xcb4194834e833f 0x14e416a8926834f) (w 0x259c27d42458e3e 0x16e61ab835d05fb 0xd3c02a801b0001 0x2842dc801b86a6))) (q (q (w 0xb8c44e83bb076e 0x17bc38e86eb0e42 0x146c2a284bf0982 0xe0c27e82450e66) (w 0x67c0d380190c06 0xeec1b7839d0142 0x182c3f185fd076e 0x1c9c171867f0ff2)) (q (w 0x126439187310e3a 0x6644e87210852 0xedc1dd80a10705 0x1a3410089e8833f) (w 0x16e64b486ad02c6 0x18124b3c12302a9 0xeec05083830036 0x64395401b876e))))) (q (q (q (q (w 0x31c03b89668033 0x15d41d385388707 0x19b40cf4245848a 0x18160918422874f) (w 0x19b62a289e70a8d 0x19404180b31121 0x564211842502ae 0xa840fd899c92cf)) (q (w 0x58c34682a50566 0x16d430f844093cb 0x187e152899c8883 0xdfa4f3c36f0a19) (w 0xdfe2828503014e 0xaca4f4c29f0019 0xd7434689f18402 0x15418f49f384b6))) (q (q (w 0x12d424d8353069e 0x17cc30089f306fe 0x151426085b510d6 0x1c7439389090a36) (w 0x17f433f87e30cae 0x15621a84390ff2 0x1b34214838b0c09 0x154395431f887a)) (q (w 0xc7c39783b50e62 0x15624c87230032 0x20c17580430071 0x12f40c7884b01da) (w 0x122c1ae83470d1a 0xc5c21284410b72 0x140c26b851d0626 0xb6c177872b0936)))) (q (q (q (w 0x1cb4493836f070a 0x91426f84ed09d6 0x1c7439387290e3e 0x18d400c84290e62) (w 0x24ec322867f0cae 0x15439987f90c52 0xe627e84990e46 0x12fc49384eb13bd)) (q (w 0x1c7c2f3865f045e 0x1c8c214871d0e4e 0x10dc4d640438e66 0xd641ae868d0086) (w 0x108c398835706b6 0x1c8c397838b0852 0xb7433383ca8087 0xc4c0338043069e))) (q (q (w 0x1cbc1c5841f0846 0x1f8c2fe80550072 0x64214867f0ff2 0x1cb201cc4990e46) (w 0x195c1bf872b0936 0x146c43586010cfe 0xed438e87270872 0xf22021c3db07be)) (q (w 0x37c25b805585ba 0x249c1b785030a86 0x1c7c4e4853909d6 0x126c27e83cd0e62) (w 0xca426b40678e5a 0x19c391422f8662 0x1cac33f86570c6a 0x6421480430e66)))))) (q (q (q (q (q (w 0xe41f086ad0932 0xe2c4e340438e62 0x19c021872e80cf 0x10a400c8039079a) (w 0x192200cc4990e46 0xb8c39540398b66 0x13ac493836f076e 0x21944ee8733048a)) (q (w 0x1c7c33f893b0c16 0x1c8424c87230e62 0x16e2021c4fd0032 0x1144175c6cd054a) (w 0x21944ee87330653 0x1cc4021893b121a 0x10e00c84990e46 0xe9a25ac58d0c85))) (q (q (w 0x1cac17189390a46 0x1264398871d0e4e 0x19fc30580430e42 0x18a4241835906b6) (w 0xd52021c0190ff2 0x27943668383136e 0x14644e985748707 0xdbc1c1825b0cf2)) (q (w 0x1cac17183b70776 0x17f433f860b121a 0x1ccc19487330ff2 0x1cc4390890d0086) (w 0x10e00c84990e46 0x146c397838b0d95 0xe0e38f89390a32 0x147638f89290489)))) (q (q (q (w 0x1b34212814301c1 0x16e43f285090626 0x13ac1b7838d09ae 0x91428e84df09da) (w 0x25a435687290e3e 0x126c194872d09fa 0x19fc32b872b0e5a 0x26b2070c93b0c8a)) (q (w 0x9161c5842313ca 0x914194c56d13bd 0x96c25f84a10a1a 0x1f8c38f86790a8a) (w 0x1b2a122c38b0cfe 0x1cbc1c582450a32 0x1a341c1873301c2 0x18a4241835706ba))) (q (q (w 0x1cc438f87f9121a 0x126439180430032 0x15a431284868033 0xdfc053899a8087) (w 0x150c0ce85030a0a 0x1c6425b84bd00a2 0xd407282dd1122 0x1c744b183c50782)) (q (w 0xf6c1ea83cd0dd6 0x135a070c3e10d5a 0x17bc2c5831709ca 0x65402880010b0a) (w 0x38c38c8891041e 0xb7417383c901ca 0x150c28f84b70972 0xdbc1c685030a12))))) (q (q (q (q (w 0x1bac38e872701c2 0x1c8c1ed83df079a 0x1cac24d83e10d5a 0x24ec31a86570c8a) (w 0x2274397872d0cfe 0x38624c87310032 0xf34070838b1361 0x1ab424c8723113a)) (q (w 0x66398801907c2 0xe52070c9d10521 0x952072c425016e 0x1c7c4054245816a) (w 0x2dc00c87250e52 0x245c2494317872a 0x1ca438f82d50707 0x1ca438f838287b7))) (q (q (w 0x126616880190e4a 0x1662272c4df09f5 0xddc38a43db87b6 0xf6c21484450e46) (w 0x6439285990e5a 0x4a21edc72f0e42 0x24fc16882cf062e 0xf6c398872f0a36)) (q (w 0x4a649d88650e66 0xddc38a84290931 0xf6c39681290e46 0xeda094c72f0e42) (w 0xb8c4b0831786de 0x1c7c1e6872b0942 0x125416887210e52 0x19a41b2867f0c16)))) (q (q (q (w 0x4a600c87250252 0xeea1edc0b91319 0x52c086449985c6 0xf8c248414b8216) (w 0xbfc31e451d8706 0xfa441345b385a2 0x12522dcc8830b6b 0x147409445f38b66)) (q (w 0x64392871f0e52 0x190c22285b88c87 0x6439281290b32 0x6439281290b6a) (w 0xcf416a85388253 0xcf620e84930b32 0xef41e882e504d1 0x44c0ab80c70772))) (q (q (w 0x185420a8413021e 0xddc33f893b0c16 0xbbc39886eb0e4e 0x1c841f485f287a3) (w 0x111c366872307a2 0xcf4214883f08b6 0x1c9409487290e3e 0x109219ec72f0032)) (q (w 0x2c05b83d18642 0x12622dac927072a 0x55c3958499818e 0x182c30a8417021e) (w 0x1cb418c867f1276 0x209c2dc83cd0e42 0x107422387230852 0x64392833d0cd2))))))))) (q (q (q (q (q (q (q (q (w 0x87412940198252 0x43405480c48253 0x26b40aa433d8216 0xd4c2448077087a) (w 0x27344108629018e 0x16e617186810ff2 0x1ab42f9c27d13e1 0x190e0b181610d1a)) (q (w 0x1ab404081650d19 0x55c40c81590cce 0x9f40a546498e42 0xf3434686ad008e) (w 0x11e241816302c2 0x135a333c12302ad 0x48c4b345638ac6 0x13ec264892a9107))) (q (q (w 0x26cc13e81e103be 0x1a3410082b304f6 0x227600c835706ba 0xdbc18985630a05) (w 0x1b340918423084a 0x22742444929887a 0x195c32286291252 0x126c33f893b0ff2)) (q (w 0x1ccc39687230e56 0x1896312856a913b 0xb8c44880e90e41 0x5640d4802d0102) (w 0x10d42f3864102ae 0xd641ad871d0e4e 0x1ab249fc35d0d1a 0x3a406b872107ae)))) (q (q (q (w 0x56401680811122 0x24fc486896382ae 0x18d439980190a7e 0x24fe1ae868d0cfe) (w 0x10841d4c3a91325 0xc4c02d89431032 0xd4c1a8808505c6 0x5644b18077005a)) (q (w 0x1cba40cc12302ae 0x1b3244ec725113a 0xd7434686431106 0x190c36648838032) (w 0x18a449484831032 0x1fe432b86451042 0x126c33f893b0d02 0x1cb400c88830e56))) (q (q (w 0x1dc1a948198e66 0x24a603b81589107 0x1c8c39788191139 0x13ac2ba48198e4a) (w 0x14141b78519124e 0xc4c460489d8a12 0x2306211842506de 0x20c10689cb0e31)) (q (w 0x2304099884b0e36 0x24ec32b8645113a 0x1a34395849b0cfe 0x2276396871f06ba) (w 0x96412b82310451 0xf2417187208463 0x9640c78037097a 0x80c106871901d6))))) (q (q (q (q (w 0xf34143c71b050e 0x258e08781331096 0x191431488c10916 0x1fe431a8657105e) (w 0x1cac24d867f1276 0x1c8c396872f113a 0x230409182ea913b 0x19fc49d86570c8a)) (q (w 0x206444e872b0936 0x1cb439187250e5e 0x4cc143884a85d7 0x258c49f4287821e) (w 0x19fc31a8489121a 0x1fe4314893b105e 0x192424c81569033 0x120432186cd0246))) (q (q (w 0x56417188828903 0x120c1e682870c92 0x208431488190902 0x1fe43058635105e) (w 0x126c33f893b0d02 0x10a439680190e56 0x13241948552850f 0xd5c1ae83cd0d1a)) (q (w 0x642148489121a 0x11a194c7f90c52 0x182c31483290902 0x1b34395867f0ff2) (w 0x10a4143844b08a2 0x64394871f05d6 0x11e39187250e5e 0xa1e1f783e505b5)))) (q (q (q (w 0xbae21a83cf0905 0xca620083f905b5 0x8ea1fcc27d0565 0xcec3ee44018762) (w 0x132411d44518756 0x39420f449985a2 0x496092842281cb 0xb8c1a3856306fd)) (q (w 0xc2411d45638352 0x1244023423b85a2 0x1ca411d84948c87 0x1c8c32184450b32) (w 0x124211dc019008e 0x1c8c11d8643888e 0x195c281423b808e 0x1fcc24947dd8cfe))) (q (q (w 0x11141fa87f381ca 0x1c8c38f872911fe 0x11c00c823b07d6 0x8ee11f853a808f) (w 0x166616882d50b31 0x179240cc3570929 0xb9c170805709c2 0x126c25b84dd09ae)) (q (w 0x18d4322892d0e56 0x24ec1ba837d0c36 0x1c9c38a87f90cfe 0xc6439786eb0e3a) (w 0x12fc023842f0e5a 0x7441be80009107 0xa742f7871b0b62 0x1c74393842d0856)))))) (q (q (q (q (q (w 0x1c52215c4dd0dd6 0xb84390842b13aa 0x12dc16e82e305ce 0x195c322872b0936) (w 0x19fc49d861b0c6a 0x1cb418c872f0ff2 0x16c625f8725008e 0x1464282820d1309)) (q (w 0xa7438d85530ab2 0x19fc32b872b0936 0x1c94023872d0e5e 0x1c6a14ec5b10032) (w 0x141410182830522 0x43c0e185530a32 0x195c322841709ba 0x1fe433f893b0c36))) (q (q (w 0x16c414e872b0936 0x1cb418c872f0032 0x18f4390429d808e 0x24622d8c2dd05c6) (w 0x18d42d884b7097e 0x103c395849b0cfe 0x64023872d0e5e 0x124244ec29d0b32)) (q (w 0x10a424848c1907e 0x6a401c84e8927f 0x137417c832f03ae 0x19141a784b709ae) (w 0x19fc49d85fd0c6a 0x1cac24d85b10ff2 0xa742cc889d0aba 0x14fc393872d0632)))) (q (q (q (w 0x1cbc023840f0032 0xee438584188073 0xb7c0698268853b 0x16c64b484868abb) (w 0x16c244ec37712a1 0x12dc17382e10856 0x220c18c849b0e66 0x188c39284bf0e5a)) (q (w 0x195c31a861b0fd2 0x1ab449d86450cfe 0x183c44e872107e6 0x11c1e6872b0ff2) (w 0x220e01c80190e5e 0x120c0b2835705f9 0x1c9421784f105fb 0xfcc35687e90c46))) (q (q (w 0x1fe4307889d0e42 0x220c01c8019079a 0x191424d84d709be 0xc64395872f1276) (w 0x1c92441c0470e5a 0x1ab43f486230b62 0x183c44e872107e6 0x11c1e6872b0ff2)) (q (w 0x220c39980390e5e 0xb8421545b18032 0xb8624d831905ce 0x12f41ad801d0855) (w 0x16c4170834f06aa 0x191439683190936 0x17f430d86350cae 0x1cac3fc867f1276))))) (q (q (q (q (w 0x7639780470e4a 0xa72170c6831139 0xc643fc860f0c36 0xfac39083770e5a) (w 0x11c01c83cd003a 0x25da00ec0190e5e 0x9cc2ac403989d6 0xa7611c861e808f)) (q (w 0x10ae38f854b0d95 0x152e1a08339083d 0xa1a2d8c44f0ba9 0xbb22a5c38b0a96) (w 0xc0e1e0871f0606 0x192230fc33b05b5 0x13c430d892d021e 0xed439683190ff2))) (q (q (w 0x27ba324c3cd0e4a 0x179c02b80530c62 0x24b41ad83591226 0x186c322848313da) (w 0x24ec31185fd0c1e 0x1cb418c87e90ff2 0x192439089d706e2 0x1bac38e8727085e)) (q (w 0xf34392801d09fa 0x243421582fc80a7 0x1ab43f48623063e 0x1c7c1c583f30a96) (w 0xf3439280190e52 0xbf600e80530e46 0x128417183170a19 0xbac00d43178e56)))) (q (q (q (w 0x1c94240890c85d7 0xc7e00c87f90c1e 0xd6418f8435074d 0x1cac17182eb06b6) (w 0x1fe431185fd0c1e 0x1c8c17e87210fd2 0x1c74393873300a6 0x1c9400e84fd0dd6)) (q (w 0xe438a4053879a 0xa1c250850d06de 0x14ac39287290e3e 0x1cb400e80530032) (w 0xe418b87208073 0xf3438f87f90c1e 0x7402980190a56 0xa1c2a585b08073))) (q (q (w 0x14341b7898885d7 0x1c8439584a105c6 0x14ac01c872305d6 0x1ca438f83cd00a6) (w 0x1c5201cc019003a 0x14e39684a113ce 0xbae12787fb0e31 0x10bc00e871f00a5)) (q (w 0x10bc4ad87330e4a 0x1ccc3f486710e4a 0x1a340db89d880a7 0xbf61ab835d09f6) (w 0xbaa181c38b0605 0x96c25085170406 0xf1406383030ab2 0xe400c871f0716))))))) (q (q (q (q (q (q (w 0xbae00e80530e46 0x14341b78957076d 0xe439280190aae 0x262181c2e3003a) (w 0x1dc34684f500e2 0xd3c1aa835706ba 0x159416d899d09a2 0xc0c28c852d0a5e)) (q (w 0x1cac25082e3096e 0x12fc39684cb0992 0x7400c87290e3e 0x1fa433887330e4a) (w 0x18d43fc860f0bfa 0xc0e17587210cfe 0x137c17e89570905 0x156428c852f0aca))) (q (q (w 0xbac39083030aa6 0x743f486230ce2 0x1ccc01c87250032 0x6c23e85b885d7) (w 0x10d427e86eb0e3a 0x1cac17187250e66 0xbac21480670e42 0x1c8c3fc85fd0c1e)) (q (w 0x6e00e803900a6 0x6c1ad847b074d 0x1c74393872b05c6 0x10d43fc860f09fa) (w 0x1c8439287330872 0x1c8c175842900ce 0x6e01c801d00a6 0x14ac2ab884d0539)))) (q (q (q (w 0x6400d801d0072 0x19a41fd89008037 0xe600c801d0036 0x24e2029c21d0065) (w 0xfec01c85530a32 0x6400d801d0cd2 0x19a41fd893f0e66 0xe600c801d0036)) (q (w 0xfec29589010aa5 0x6c00c801d0cd2 0xf5c4dd40198072 0x112c41882da8037) (w 0x14841038504803b 0x19e15289e08073 0x12e214ec2d108c5 0x149a0cac4c3032a))) (q (q (w 0x26aa175c5e70cbe 0x7f44ce42fd818e 0xc5e1c783c48607 0xc7e16782d50805) (w 0x122a1d3c2030a1d 0x22c026442b87aa 0x4961c8812488f7 0x14e223ec3a3072d)) (q (w 0xee2240c2d509d6 0xddc1db44d186ee 0x152e07381568a43 0x94a2b2c5dd0511) (w 0x132c03345b18406 0x17761d882da8b73 0x26cc4ce85370aa9 0x1552318c1f703fa))))) (q (q (q (q (w 0x192627689b30ade 0x1b2e2ba84510aa5 0x160c398854f0565 0x156413d80669063) (w 0x13ec36588311107 0x1ccc2dc86310c92 0x1c942c185810e62 0x154a365c7290e3e)) (q (w 0x20fa418c3f51282 0x240624a849307f6 0x126c2af85610cb1 0x1c8439783770c1a) (w 0xf341fd83eb0cd2 0x125418c857f0e62 0x158600c872b0e5a 0x1ccc394871f1201))) (q (q (w 0x150432c460d8ac2 0xc6424d83770c72 0x13ec0fb83028a83 0x1cbc37d85330ada) (w 0xfa418687210a82 0x124c2148453107e 0x1cc4395872d0942 0x1ccc394871f0c1a)) (q (w 0x1c8c00c86cb0ac2 0xc0e00c86cb092a 0x1cc448b84f31061 0x64394871f0afe) (w 0x1ca438f82b88a67 0x124215cc5330e66 0x1ccc15c891708a6 0x1c7c36583030a66)))) (q (q (q (w 0x13ea15cc0190e52 0x1cc42dc86310c92 0xc0e2c087330b06 0xb6c299c3a3124d) (w 0x8342c7454189d6 0x95428187190cb6 0xe341df849b0452 0x1cb438d810f06de)) (q (w 0x394212841f0e56 0xa8414c85190a9e 0x17542ba83350e5e 0x11442a0801d0aee) (w 0x1cc43998303060e 0x1ca438f85830b02 0xe0a00ec2b90032 0x1cc447f83f5088a))) (q (q (w 0xe36394871f0afe 0x1c7c33485410a61 0x124a2a0c4470e52 0xe343998561888e) (w 0xae400c801d0e4a 0xfd419a80e48aef 0x19a42a088ff07d6 0x1ccc2238577060e)) (q (w 0x1c7c00e8725071a 0x7615c80190e52 0x6418184950e49 0x110c2484303803a) (w 0x1ccc2c08725122e 0xae400c87290e3e 0x220a181c303003a 0xc0e181801d0b72)))))) (q (q (q (q (q (w 0xae42bf86430e65 0x1cc42c18725003a 0x8ea00cc0190606 0x121a00ec5570762) (w 0x14ea15cc43d0c4a 0x1552181c555075a 0x39c1144335847e 0x10a1c6c25304ae)) (q (w 0x58c021453b887a 0x146c2c84043887a 0x45c20a45418af2 0x163e08e88548aef) (w 0x21841f080df0d5d 0x105a2dcc4790e96 0xd7424445d58632 0x163e08f858e8c1b))) (q (q (w 0xb6a051c0a31001 0x109a312c45908aa 0x3442a46318266 0x18e600387430022) (w 0x190e1d683a30a19 0x23d2324c3a30725 0xe8c4c846598756 0x1b2e18c84dc8cb7)) (q (w 0x101e20382d10815 0xaca205c7430c71 0x20060fd863984f2 0x20c6151829f0815) (w 0x2740e083111255 0x86c297850e8383 0x23d601883c89107 0x1d243f188ef0a1d)))) (q (q (q (w 0x10cc20b85410c2e 0x43c099873d0632 0x1ce425087471332 0xa5c36782990e9a) (w 0x102c0fe82b304b6 0xfa30bc2950526 0x104c309861d09c2 0x164428c850d06de)) (q (w 0x1f7c39e83190866 0x14404080650d1e 0x2c401682270ffe 0xa340ac8157018e) (w 0x96c13c86af0c2e 0x1b3c20581fd0566 0x12843a682970526 0x1ce414a82990e8e))) (q (q (w 0x1cd43a086ef0e6e 0x1c643a5857b055a 0xa54149840a807f 0x53c0ef80728943) (w 0x184e08b862a8b23 0x185e13a82790815 0x7a2200c4010aa5 0x3a447d48ef8b86)) (q (w 0x240623e83c891f7 0x5d249fc0ed0e09 0xe9430f49418162 0x88a30fc427084a) (w 0x254628b850d046e 0x238a4abc4e30acd 0x56c0ac80ed0262 0x23ee42188a511f6))))) (q (q (q (q (w 0x214a43ec0e910f9 0xf2c1e2895b8602 0x259e1c5851692c7 0xe2c28682370a2d) (w 0x25a4111851692d3 0x4b447149778716 0x1c0a4c2c8a50262 0x161a4c4c0ed01d2)) (q (w 0x96446545878262 0x230e4618284931b 0x15ec45981cd03d2 0x23cc46488d50e4a) (w 0x23b445948d59086 0x1c940f782b304b6 0x1d5c46488cb00ee 0x18c03288f301c2))) (q (q (w 0x3a447d80ed11c6 0x2294421815701de 0x23cc070875711aa 0x3a4471806500c6) (w 0x55c07788cb01da 0x229447d80771086 0x8a4455898c9167 0xacc12d823911d2)) (q (w 0x4b403b872503de 0x232401781330eae 0x261401883cb0716 0x229447d88b302a2) (w 0x80c4c648ab9086 0x16ec417828b119e 0x15ec0e688ab03d2 0x1d5c08780770e4a)))) (q (q (q (w 0xe2c464802f0266 0x5444c280310796 0x210c45288fb1166 0x3a40ab48438f5a) (w 0x210e2388842914b 0x22ae35a80e90d55 0x952459c1990bd1 0x22640c181b10452)) (q (w 0x64c45841b18462 0x70c48241938336 0x1f0a0cdc1e7049a 0x22dc28348c99136) (w 0x232e2e181e68a0f 0x22c2467c20d048d 0x7aa46ac2bd094a 0x15c411d48e380f6))) (q (q (w 0xf14018895a8477 0xbc11848e98796 0x230c0f641b18362 0x1561e680549187) (w 0x23b607580e71039 0x25ac1ca83a50849 0xc00580f0884b 0x2416476815c91f7)) (q (w 0x79c142818f0b61 0x25022d8c5c30b2e 0x256e12b825301d6 0xaa24b5c1990f55) (w 0x231444c49858302 0x263612a825301d6 0x264606b80db0e05 0x1a6034806b1161)))))))) (q (q (q (q (q (q (q (w 0x7b2035c2e306a5 0x66442b45bf8b7e 0x25ae4b5873e90af 0x15f24cdc43d090d) (w 0x1c2f548e791ce 0x20d24d5c7bf001a 0x26b63ad800d000e 0x16da4dbc1330521)) (q (w 0xabc4b649bb825a 0x271e156871892db 0x2726138896d0de2 0x26724e5c5f706a1) (w 0x27362508295055e 0x272413c827504e2 0x274600889ac9393 0x106e20d83a5072d))) (q (q (w 0x274e28786f91009 0x9624eac02f02b5 0xc644b249d7816a 0x25962bd857906ba) (w 0xc824ecc3770cc1 0x1ba2190c42710ee 0x1c124efc42f0862 0x27863ab812f0256)) (q (w 0x279636681610d59 0x279e37383e10d4d 0x27b63d183e10d6d 0x15ec2bc835d10fd) (w 0x21c6077887090ff 0x263e20682d3131d 0xa8c4d649ef9392 0x27bc1f48669055a)))) (q (q (q (w 0xe2c1c38139000a 0x55c01888e90792 0x14001823102b6 0x3bc438826f04da) (w 0x9cc43880ef13aa 0x26b4155840a8463 0x1cfc4b2868e90e3 0x10c436849ad8e8e)) (q (w 0xaac3ad49d58eae 0xd424f7c0110816 0x8c44e349f38bea 0x18cc24e49f58556) (w 0xc641a849f78b1a 0x27ee08e88a493f3 0x1cd24fec38f12c5 0x8c611889f512da))) (q (q (w 0x26b2452c12b1149 0x1cf43a6873f087a 0x10bc4b249ad8d9e 0x27fe077889293eb) (w 0x280613b827b000d 0x562501c35d0915 0x20c449428f851e 0x23a2502c0ef0102)) (q (w 0x224c480c0311202 0x26ca503c12f0266 0x9dc139840b055e 0x1ec4d649b384f6) (w 0x26ca4d6c2af0d1e 0x1cf2504c231052a 0x1cb2505c723055e 0x2152396c68d12ca))))) (q (q (q (q (w 0x1cfa4b2c891055e 0x1e92506c725055e 0x277e4ef86d9087a 0x283e352851b0d41) (w 0x8c24b2c9ff12c9 0x18fc2874a118532 0xf241d18805072e 0xc4099828d0796)) (q (w 0x2824076815b02ae 0xe5e5088231114a 0x1244509c5c708d1 0x1cb63968a0c942b) (w 0x57c39685991429 0x1a3436687330866 0xbb2396ca0b0d5a 0x285e50a82d1074a))) (q (q (w 0x1b3c0af89ad0922 0x1cb4157868f0d5e 0xa5c0408077001e 0x3bc0ac80650fbe) (w 0x22944b2812f02ae 0xfe2bc803e8e5b 0xefc31f864312c1 0x9fc11381850e5a)) (q (w 0x28244e482390522 0x3bc0ac80631422 0xe5c4b2812f02ae 0x2202118c231114a) (w 0xabc39043978af6 0xf341cb472d8e76 0x4843668a150866 0x1664399840f021e)))) (q (q (q (w 0x220624d87448fbf 0x1d24b2c2e30e89 0x26b6049809b067e 0x26cc3a583d9007d) (w 0x1cb44e486af052a 0xbd4134403f8462 0x20b407e83bb082e 0x18b431185a50c0e)) (q (w 0xe5c243837906e2 0x15ec2bc83d713ca 0x344375872704b6 0x8c439689c90d5a) (w 0x1bb45058121021e 0xabc0978891002e 0x107217ac12b007e 0x1bb433482cf122a))) (q (q (w 0xe5e01f82af0b32 0x1cbc1bb82990fbd 0x272435680d1072e 0x282c15782310e5a) (w 0xbd4506803f0dda 0x10cc14c873285eb 0x48450586cd05ea 0xbd601f82af0dda)) (q (w 0x23ec01689411331 0x1c7c118815702b2 0xbd44e4803f055e 0xbd603180e0807f) (w 0x26821cbc2931399 0x7f41cb45a585ca 0x41201fc03f0566 0x36c022810b1176)))))) (q (q (q (q (q (w 0xc6c18a8912872f 0x1bb60dc81048637 0x267a393c1750521 0xb4423447df8a32) (w 0x277c44f4891859e 0x22ee448841c913f 0x253a48ac27b0565 0xd9c16d494f8852)) (q (w 0xb8c0d4436186c2 0x266626784fa8353 0x17524cfc917091d 0xb6a4d0c93b0c2a) (w 0xa1c324436986d2 0x26ce0e684d88c93 0x1f62414c82903d5 0x273644287b30b06))) (q (q (w 0x1a02504c27304a5 0x26a23f8c49b0fe2 0x4224d4c2ad022e 0xf643584a0b9392) (w 0xf643574a0d8ec6 0xaac4e34a118e96 0x1aac1ec85f0938f 0x256e0b8895a9433)) (q (w 0x286e1ea83d90d71 0x286c36283d70f61 0x1e1c1f086b4943b 0x288613782b2943f) (w 0x275e07389d70a95 0x171c24883090bb9 0x2e411445dd892a 0x12ea285c2370a16)))) (q (q (q (w 0x287c3c944bb85c6 0xc643e94a1d943a 0xf1428582549447 0x289e449881c944b) (w 0x28a63d683d70d81 0x28ae36183d70f5d 0xf6439080ef100d 0xb6c18480470e62)) (q (w 0xf342cc85c7092a 0x289238fc7290e3e 0x1c84337898b01de 0x1c941f083d70e62) (w 0xf344e386ad0e3e 0x2672337c2ad0502 0xacc0ee823d0372 0x1c6406e8a0b0216))) (q (q (w 0xaac15689c9079a 0xc2c02642ab8cde 0x3400886208cdf 0x9ec13b87bb1402) (w 0x10a4211889e8e3f 0x7f40fb840a900f 0x7d40fd840a9403 0x289647e84949417)) (q (w 0x2152516c3e90cb1 0x210a517c0d701b6 0xefc32d40bf817e 0x8ee1d8823a8cb7) (w 0x13ba1d8c0b70835 0x3bc476441b8962 0x185e138861689df 0x28ba476ca1b143d))))) (q (q (q (q (w 0x443834a1b81ba 0x27762bf89dc8e0f 0x26ba268c47309a1 0x27bc4384a1f81b6) (w 0x16ce18385b290e3 0x126244ec4751139 0x200c482449985a6 0x23560b788d4920b)) (q (w 0x249a324c2c30c91 0x225c4b049ef909e 0x278e15d89e292c3 0xb82175c4ab05d5) (w 0x23ac30f42e188ea 0x177625785dc8c3f 0x2521cbc183072d 0x15fc48440958006))) (q (q (w 0x10e2c080429213 0x23420c9c1690325 0x213c2da48d1894e 0x16c615685b08b6b) (w 0x6a383c18d0e0d 0x11cc290401b88de 0xe5e00283968a43 0xd4a38ac4750e29)) (q (w 0x11bc171835d00f6 0x27463ad89d0945f 0x28c637c853d0a1d 0xcd246ec02d11b9) (w 0x10a4211433584ee 0x28d624d84b89467 0x5744d1c0031345 0x12541ae8724946f)))) (q (q (q (w 0x26640e0830d0d1a 0x26740ef81e109f6 0x24444e4826f04e6 0xd5c4e382ad0566) (w 0x15ec2bc82b88d1b 0x28e61ae86a48573 0xae251dc35d0d11 0x39c10b42b98556)) (q (w 0x28f61198254842f 0x28fe137826d1339 0x152419988d10e55 0x14942d587e30282) (w 0x189c15c843d0a46 0x122c39987e70c5a 0x2794033873103aa 0x27241378273147e))) (q (q (w 0x15ec2bc82b304b6 0x1bac34689c70556 0x43c15686cd0e3a 0x28fa15cc2ad0e4a) (w 0xe0a199c2b30546 0x3c033870908d2 0x26e413782731096 0xacc06e868b01d6)) (q (w 0xccc15c859902b6 0xab414081590e52 0x1444c42b9938e 0x9cc15943338452) (w 0x1c8c42583208b33 0x6c444e80050016 0xdbc063850d0e5e 0x151c1db83bb0a32))))))) (q (q (q (q (q (q (w 0xd4c2fc87e30c16 0x9cc390873105c6 0x1cac159825b0462 0x15e415c80770c7e) (w 0xaac15682810af6 0x95a155c68d138e 0x15e429d42b9805a 0x4742a5453b8af6)) (q (w 0x18b605b85168b57 0x1a2e006818d02e1 0x9aa346c0e702e5 0x42135c59b0ba6) (w 0x9142a54217842e 0x47c0ac424581ce 0x174e06e81568b37 0x19c366c2331319))) (q (q (w 0x28fc0fe899d053e 0xa044e382ab03ee 0x442f84067855a 0xaae3e18007001a) (w 0x21d2156c13102b1 0x13be004881d09de 0x274a375c2e30f91 0x18fc5184723843a)) (q (w 0x1cae1bb85028e4b 0x4a2398c45911f9 0x1f12399c053035e 0x1f9e3e187bf0a36) (w 0x17c4419851b1355 0x1f9c003800d0022 0x3400881768fcf 0x1c1a425c4ad000e)))) (q (q (q (w 0x10cc3d14215842a 0x10cc3d049b98dce 0x146c3a549c78dca 0x2846508873a93cb) (w 0x4fc05d80bd00d1 0xe2c28640698282 0x2f61c580348177 0x4fe2bd85791269)) (q (w 0xf2c43a830111ed 0xf642684301878a 0xae601782b891ef 0xc2618483070ab1) (w 0x23da49ac36f1465 0x15fc4914a338c0e 0x10543ef85689247 0x1fa430d86710fbf))) (q (q (w 0x290623a8a3f8ff2 0x132c023c303008d 0x12440dc814a9487 0x83412441b98566) (w 0x19c01f86b0948b 0xed407688aa948f 0x3400886aa9157 0x292635e80070d7a)) (q (w 0x4400680070c41 0x212c5184a4b8f76 0x1a42526c27304de 0x19c38d4a4f80f6) (w 0x19540f3471b8032 0x170c3fe46558a0a 0x12f41a684dc94a3 0x164c31b864703da))))) (q (q (q (q (w 0x6640e682850bb6 0x26742f48a4b0936 0xa644e8820d00ce 0x212c383887b1356) (w 0x2324008800d000e 0xd3615082a50a7e 0x5c41a682530815 0x343838011000e)) (q (w 0xa940c6853f1192 0x73426d434d8542 0x19ec24244db80ce 0x294e18c8796890b) (w 0x295603382af0e69 0xd3452bc1fd1229 0x154c2468574869b 0x12cc29a891694b3))) (q (q (w 0x25f252cc4fb14b2 0x2964257854d0992 0x9dc15282b1031a 0x267a4bec34d04f6) (w 0x23fc2a985350ada 0x13b40c684b109d6 0xd3413b827b12fa 0x13e441f84968a6b)) (q (w 0x63447f85350992 0x25f425884ed09d6 0x13ae1a6827b04ee 0x6644d988d9048d) (w 0x9dc276899c89f3 0x13e229ac34d04f6 0x13e610682af0936 0x17a427c829913a1)))) (q (q (q (w 0x292c43d85eb0a6a 0x343838011000e 0x137c276840b1096 0x9cc13b825b0962) (w 0x2702276c34d04f6 0x6ac263832b073e 0x1374284850505e6 0x13e40f384b9097a)) (q (w 0x18dc2c9849b039a 0x172445b85cd0c8e 0xabc0cc820d048e 0x274429ac71f09f3) (w 0x17a443d89ab0532 0x14fc0ba85e1056a 0x212c139840b04b6 0xd3413b827b031a))) (q (q (w 0x21ec29a89aa856b 0x14fc14085359012 0x212c139840b04b6 0x15b61a6827704f6) (w 0x1edc2b682990eb5 0xad400384a30ee2 0xad61a6827b04ee 0x1edc14c853513a1)) (q (w 0xad400684a30ee2 0x9cc205825b0a7e 0xd3413b827b1096 0x118c05d87be856b) (w 0xa9c525857509f2 0x9cc205825b0a7e 0x1dc425182d71096 0x154c16c84050f6e)))))) (q (w 0x9f427582d3095e 0x44259829913a2 0x9dc13d84ed056a 0x9ec13b899d069a) (w 0x15ac2a5069a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,6308741166),(13,12618009843415447429145),(14,9298280542512569057464),(17,130868802688602808906743815),(21,109413823348873),(25,101167352135848),(26,118761685926023),(28,13651153627726985224245),(30,693282995252667918627511648273),(31,12550848575),(33,37783211944483109132804113),(35,76171514204269010885206196),(36,7822338328240803946633),(41,1094477526137757864),(42,118207567044679),(51,516155),(52,3166841946425577551089311086220187494791651334),(53,12322888963682485272590),(74,7674746338161263214731),(81,282280554095039643588122443803),(93,1099011914909573335),(94,1094495120471548039),(95,95),(112,8929066404872709161106),(114,8929215044004330766538),(127,55919313100224310939861132),(146,1094495670428213395),(148,1094477526137757862),(159,106389936675052950703570969),(162,121508115734677),(165,995414277253963912),(184,873790146729820294),(185,873792345753075846),(186,873796743799586950),(187,124804368777350),(188,14905419600110310195234),(189,873791246241448070),(190,873793445264703622),(191,873797843311214726),(198,107214464712872),(201,2089335797133173826439968242941962),(202,13208413748962376736809),(205,51513710587401913503921931202173648918),(207,6937420966373282454330931436748870),(208,8043744272225300602907),(211,1504253958830006342),(212,891425031574011810672575963208),(216,8929061901821495361679),(218,9187573042176412975271),(220,1013428675763576985),(224,8597119583838369095820),(231,2170465435547780508135207559380998),(233,11544125578),(265,11289920813158069854226),(266,8412557571359201657000),(267,8412544060559849750675),(271,133603012305043),(273,837769598330101906),(274,1089973376620331187),(275,1089971177462849682),(276,1089973376486105234),(279,1630361895557636173),(280,14429921343),(285,16443654365),(290,12349530259),(308,247615514018863101733507317766),(309,247605237042488134778759692312),(323,9187505488733838868674),(327,12550758542),(334,8265136760399987286172),(341,1116991675178483832),(342,14698004619),(346,2072825),(348,101167351849095),(355,14794739153262386675778),(368,38689869442725882091987006),(373,297140974714950986839901093940),(374,972895731106513090),(378,73146911988708436817862795),(382,12618523288958145331287),(384,8412710711340798935190),(385,76171514204269013099806900),(388,136903225057464),(395,1094493471136465043),(397,247615514129579596624601300998),(399,1117015867454570701),(400,120410617364618),(401,14631395466),(404,9187505488733100589209),(409,8929061900174174257319),(410,16712007861),(411,1794195),(414,65289816507438526236926088),(432,8412728724089973784721),(436,8412670175645214982289),(447,916177787583101432530488442964),(448,12470512451469814947858),(449,1026944424864284866),(452,1094498968963555482),(454,8929061902373466046630),(457,981902380739747986),(458,1089988771796639890),(459,828755250638954631),(467,134156727894067),(468,66498705311953524133896332),(472,133055739748507),(483,972895731106103367),(488,990912328236220554),(493,14161502355),(508,16711549081),(510,8412728726838417309849),(512,76171514204269013838307544),(515,1117015867454570648),(517,819754099772031030),(525,138554371711148),(526,15101296841),(530,599229175598864247485581377675),(533,871548477747684348347026112544),(544,2515266406971510306941989988876316),(549,9335079443522806939842),(552,1026942225639678146),(558,9335079443521531822237),(559,10066550799),(562,1135030266232520860),(563,133605831188693),(573,7379494858986439647366),(574,1089990971155439762),(576,1139547061408727245),(578,101251116484464441448595488),(588,1135044011537137865),(590,194621209362531),(591,194621209395299),(592,102816552386614),(602,13318999609771288756258),(605,1612345848116207654),(610,1621353597059530792),(611,1621361843598065704),(615,136355079848104),(616,12618090910408166268950),(621,3984978645767281827866),(626,127557308907629),(627,1783485382936592428),(628,1639378441399271468),(631,878302542450212950),(632,4612122917624927993888),(639,13208337187768711651403),(643,1878064824006098994),(645,134704335896755),(654,1026944424864309442),(656,12618090910408166268998),(659,13724918087124272185396),(660,13724936101522781667380),(664,9335169527061367455961),(665,8117553800061904322754),(668,9335169527061367455956),(669,37783211944479808920223773),(670,1135043461982617780),(672,37783396492987540009639992),(677,12282183827),(686,16617195862012337758505639367315480582),(688,139103322202320),(689,152227352245898735853438927594917568786319055415146388936003821640),(690,1562783159517790234),(699,104575551798932480008347677),(702,237503102304318),(706,14351864145614343323654),(707,1008926723457204320),(708,14942159955973048975366),(709,14315123789751604543522),(710,15089887040847405711394),(711,819741454247182390),(712,66498447057536491931697290),(713,3481903),(714,12654745688531666354198),(715,3547451),(716,16711606448),(717,10537255051),(720,3449113),(721,3514649),(722,247615514129579597174290006026),(724,3514653),(725,12282208403),(727,14647165183078376472610),(728,130873009199293903900368938),(729,1089990971021205705),(730,8929215044004330766540),(731,10336018579),(732,9150404798711757217846),(735,38689094494803009225408526),(737,3547439),(738,3186995),(739,15101264077),(741,102266796662930),(744,3547447),(745,12282183833),(746,12765628835850359627802),(747,4722789855323438333978),(750,1103510016911671490),(751,13872496542762679066649),(752,80273610948709),(753,3285347),(754,2028448957264014187361744988487686),(755,14942313105852063088706),(756,80273610948710),(757,1089951383434608754),(758,702641815480746012),(759,15052993570294320398402),(760,1116972981198831736),(761,16711360657),(762,3383631),(763,2842959),(765,184176788357182),(766,3514703),(768,3187027),(770,120960977617053),(771,3383639),(773,3449175),(774,106390194929471084095078417),(775,3514711),(777,11585037213481465929757),(778,3416411),(779,101716369547318),(781,3514715),(783,8412701700842472407194),(784,80273610948714),(786,8412728729037172129949),(788,3514721),(789,1414189110826229786),(790,1094498966211616915),(791,125903880405126),(792,120410617757883),(794,3449191),(795,3481959),(796,11812544665),(798,8929206035155875692742),(799,227),(801,133605831155925),(802,3416427),(803,3481963),(804,75264044968212307621019794),(805,269902968788159846498022473772),(806,13466573562360965169186),(807,16645005533),(808,10335993871),(809,8412728728488557338818),(810,2353044269853599608671035514503206),(811,3449203),(812,68917073748282960992862402),(813,119861331779735),(816,316950433268988321034756644893),(818,3121529),(819,14698127510),(820,133605763907630),(822,931039717589282765552942252104),(823,941344690761965702),(825,38690238436163497690366014),(826,4722789855323438268442),(827,138554371571884),(828,38690090862203211029659704),(829,2892111),(830,11812544649),(831,230906032537662),(832,233105055793214),(833,188574834868286),(834,11584965139944509423645),(837,68915413320611904489668742),(838,7158160953349493571718),(853,684627416971264024),(869,1630361895557619754),(870,9297996783847657087132),(885,133048558084167),(886,6789199049178161004692),(888,101715093700662),(890,1507501),(892,133605831123122),(893,9003105606939157643476),(895,1261591),(897,981864992377716826),(898,1008886590141939808),(899,1026919683100868776),(900,1117016417008984216),(901,221207),(903,12765628835850292445210),(905,190773858123838),(906,4722848418613416312894),(907,1135006073687965820),(909,12483018798),(911,136901614207082),(913,76171477315281164759933111),(914,1135043461848137906),(915,58639802099289691192901766),(917,13651113095330339184727),(918,117659958689855),(920,68917073748281861346967709),(921,1094477526137757873),(954,123709823754443),(1005,1094495120471548102),(1006,38689906390261073732845630),(1007,63145348115199028455494670217797918746),(1008,2941231),(1009,3449209),(1010,8412692696941886718105),(1011,76171477310752275358351477),(1012,227057741840446),(1013,38689205319407381120532512),(1014,38689205319405182097276960),(1015,136905573728361),(1016,316947410622438425180156444710),(1017,599231896087867832412541731028),(1018,124524082223690521447628832),(1019,91277699689437103546294314),(1020,235304079048766),(1021,38689094494807957900247062),(1022,91277847263391892245962766),(1023,8965991420966902775942),(1024,11342651537),(1025,118209782169742),(1026,1135043461982617785),(1027,9298167934925336166493),(1028,837771247731761298),(1029,8412728728488691384474),(1030,10537107514),(1031,963869287847886934),(1032,1121520012542247048),(1033,123709018415257),(1034,14429659278),(1035,14429667481),(1036,15101263953),(1037,84672663699510),(1038,963850593868234838),(1039,1135009373095297180),(1040,3481935),(1041,125909182128248),(1042,1507497),(1043,15101264073),(1044,12359597778953730048014),(1045,3449143),(1046,3383643),(1047,3416379),(1048,100066833702966),(1049,1134987379708313724),(1050,837749804301860922),(1051,837755852756664378),(1052,1135009372759793820),(1053,1135009373028253852),(1054,2028448957264014187371642338213922),(1055,9335079445721964413122),(1056,14631485535),(1057,1835103),(1058,11437814525719537303574),(1059,1163291),(1060,1204366),(1061,124806650757288),(1062,136905573990569),(1063,14765744323),(1064,16980418780),(1065,13423403142),(1066,819735405792378934),(1067,316943783365179566349508534286),(1068,100615582810248),(1069,12654745684133082873870),(1070,2810191),(1071,76472970792326687528386754),(1072,9150593984536427307062),(1073,316941969755201819257287737366),(1074,3416445),(1075,102816753590396),(1076,9335065932174168965274),(1077,14315123807345938333762),(1078,12550611091),(1079,16309330098),(1080,6863008549519725232191),(1081,102814740168794),(1082,14430003350),(1083,120410617782426),(1084,2176963526167573512214),(1086,14698602643),(1087,29319698067898341047541774),(1088,819718361281486902),(1089,1121529913046163637),(1090,136354475286653),(1091,1117015865105063990),(1092,136904298651801),(1093,123707340300424),(1094,954862087452139666),(1095,1089990963436904531),(1096,1135028616763613340),(1097,7932924192900087103622),(1098,136354475286630),(1099,16309330130),(1100,11275657350),(1101,16711983288),(1102,12618090917005437370455),(1103,1135030266030686301),(1104,221199),(1105,1116994424628682904),(1106,14429937811),(1107,981884780365078567),(1108,15200693644016407478328),(1109,968357492902936600),(1110,11474154062865580212238),(1111,16616688732438838669006218255830958086),(1112,2028404384168011861222355525255174),(1113,5387070839942736633895),(1114,10335928343),(1115,3416435),(1116,91277847263391892178780174),(1117,1135030815786868892),(1118,56524071171448703609356424),(1119,977373487780929670),(1120,9335079445721628868802),(1121,18740527145033272645697550),(1122,138550948733084),(1123,1116994970223206443),(1124,15369437304),(1125,15975159617400802197542),(1126,120960977617083),(1127,93695994050526330485137446),(1128,2454431560583041301546289728946210),(1129,13208332681418425950255),(1130,29922832695026112912244742),(1131,1711498159119638644),(1133,11476877451),(1134,118211594018951),(1135,11585073226335566356506),(1136,13355929156954310008879),(1137,11142112670088899641361),(1138,761188061149233288),(1139,4722789855323438333994),(1140,118211594076303),(1141,14698438810),(1142,1008923974476701785),(1143,15975159617400802197518),(1144,8006823787225169404044),(1145,1094495120404332698),(1146,972895727079514247),(1147,103367622207080622914215958),(1148,123709823754385),(1149,963870386017198219),(1150,8412728726839155589314),(1151,9187505493132019597506),(1152,73148055835457595490033799),(1153,8412728729038447247554),(1154,824243403734728790),(1155,1121515066820534441),(1156,37783396492988639521259576),(1157,963870386151424146),(1158,38689205319407381657403424),(1159,32341053336695239856046094),(1160,1482928),(1161,2028466291749516060052333485178886),(1162,16711549097),(1163,1026944424327389378),(1164,9298280542513307254996),(1165,16711950537),(1166,10335953035),(1167,15101141145),(1168,38689094629935189986885658),(1169,4612231017210527318078),(1170,1121520016703504534),(1171,990912328639283394),(1172,1261583),(1173,62871522110316104501043340),(1174,12765709902292852490266),(1175,14698127502),(1176,84672462856331),(1177,106390194929471083826978848),(1178,120406858768467),(1179,12349415569),(1180,4722929496601049923646),(1181,228707009282110),(1182,316950432568012044583183843357),(1183,8265109701964690702432),(1184,873796744135131270),(1185,120956816359563),(1186,38689094494809606832078874),(1187,316949223531480426020239458329),(1188,515044718053547159299254501514),(1189,1441849),(1190,15637807273),(1191,15100256345),(1192,8966135548799832473746),(1193,9187491976835109552322),(1194,1121529913046130869),(1195,14020102025498824892461),(1196,1121523865061335251),(1197,7158165463545855164550),(1198,188431),(1199,123709823844433),(1200,9298276039463033012434),(1201,118211594076294),(1202,100061397180470),(1203,1094498968963571890),(1204,1094498968963571893),(1205,1008906378531954727),(1206,12482764855),(1207,8302003224201265742018),(1208,12013715603),(1209,9039872987149647806658),(1210,1139544312227045589),(1211,73450582456316567458594962),(1212,466993),(1213,15101239504),(1215,102816283836554),(1216,1228827),(1217,1228939),(1218,1135009372759728284),(1219,8412728726289198416066),(1220,981902926401323098),(1221,136905573990583),(1222,9297996783847657062556),(1223,5030592244435262059823261145038983),(1224,981868841540862042),(1225,8117522241875204046988),(1226,123708816728209),(1227,11544125583),(1228,9150648024434629542056),(1229,871548477895258300936769241117),(1230,98967590600750),(1231,8412728728488490205378),(1232,38689574254288856049762330),(1233,981886983818403975),(1234,981886983818363024),(1235,1228815),(1236,316941063208429071974319644701),(1237,8929034874177625145458),(1238,53199082445646305766228104),(1239,10067517575),(1240,118761685926041),(1241,13355929156955920621615),(1242,517286693199637728055689100903967705489437),(1243,120409074057386),(1244,9150566931049000927325),(1245,14698094739),(1246,2028466291749552949036331521163270),(1247,247615514129584100224161562642),(1249,13318846477486608433158),(1250,120960977551547),(1251,8929206002164486258781),(1252,12416393279),(1253,1562800753113382926),(1254,138555109933185),(1255,136903694680181),(1256,837768498281513018),(1257,9298276039463032791218),(1258,8264979100320718872634),(1259,12282282131),(1260,2596457949340327102683570799861789),(1261,16617114724943864953791974275622780938),(1262,1711436585998639196),(1263,1135026963334570077),(1264,1008891537675518010),(1265,282280555275775397087943393298),(1266,9150404784419448447030),(1267,9150287705671201398812),(1268,1026915284316037259),(1269,12766097243746845032539),(1270,9150566928848098377817),(1271,120960977617100),(1272,1507473),(1273,1860038328519835662),(1274,309517352166097972557712072718),(1275,282281160255261575416230772770),(1276,12322906978081263190030),(1277,14429692051),(1278,1094492917018550406),(1279,968374534997622918),(1280,100067639173174),(1281,106390194929471083826642961),(1282,968374534997680271),(1283,599227965676834866890716364943),(1284,136901480038566),(1285,819754100107386934),(1286,9150422813659485626426),(1287,9298248963432396005392),(1288,9150548930945954291766),(1289,76170628665970186218274972),(1290,9298172442927037055132),(1291,623989790031627765500310208668),(1292,74959009283906837427200087),(1293,84122774093878),(1294,1117015867252736089),(1295,10268844167),(1296,12282364073),(1297,138546787344459),(1298,8412728725739174199490),(1299,6752183951195412414550),(1300,1008889886528970839),(1301,8929233021562488823895),(1302,68917073748282960992985282),(1303,12322888965331752443921),(1304,9298276039463032750258),(1305,124826055505240290765250582),(1306,13208386729564038815782),(1307,8043618171440029876359),(1308,1134986279256858705),(1309,702640713217220636),(1310,101167352160406),(1311,4929066279031579845472555744346138),(1312,601692661014597148005957615642),(1313,76171514204242622539006121),(1314,93695994050526330485137430),(1315,100065759191064),(1316,810742502202212376),(1317,98967590600810),(1318,76171292586608009307111596),(1319,837748699420811279),(1320,130870167855770997717590030),(1321,1008926170479853643),(1322,102266795712559),(1323,2039977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577036,get4 s2577036 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577036 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d1a1a6c07b03d9 0x1c0a251c735039a 0x13ae2f687050862 0x3400880070e09) (w 0x17b40b1801489db 0x13e60068011000e 0x14d60b181610d0d 0x233a2b6c5830fd9)) (q (w 0x11d4387477180ce 0x21ee4fc87468e1f 0x13b2467c00d0029 0x20ac2fc44ed8f52) (w 0x4400385e88bf3 0x26aa46cc7b7001a 0x80c019497d8022 0x232e465857c9357))) (q (q (w 0x14224e0ca510af9 0xc0421149f9814a 0x1f6a180c38b10ee 0x175a17fc2ff060e) (w 0xb40ab430780ce 0x155c2ee85588baf 0x234026455987fe 0x12bc2a9408d8616)) (q (w 0xc643e345dd8966 0x29461a9835105c6 0x1d1c52cc1990f8d 0x258252dc1eb0ffa) (w 0x297616282c3059a 0x189a2b2c565082d 0x10d42f345a18b42 0x56408f881c8c4f)))) (q (q (q (w 0x10e421a85ee94bf 0xe9e28c83a694c3 0x189a499c3df1265 0x14944fb44398872) (w 0x4742db46278a36 0x27de32384d88b6f 0xdfa531c11f1239 0xe442884a658c02)) (q (w 0x299e03387e88723 0xd82273c5af09cd 0x12542d7c49108aa 0x29ae4ca83fd14d3) (w 0x54e06b811d02a5 0xe4e28b86f90725 0x1b5c21e835d0fd5 0x15ac269841694db))) (q (q (w 0x219430a87de89a7 0x29be151880e8fbf 0x29ba538c911122a 0x9dc2ab4a6f853e) (w 0x125253ac52f14e7 0x2c44b84a7786c2 0x22fa4b8c2330446 0x8f408481050052)) (q (w 0x287433c40298472 0x29ee218857694f3 0x124253ec36b092d 0x29e253fc38307ea) (w 0x19c46f4a799086 0x124c1fb836091bf 0x8341834a818922 0x2a1647d81389507))))) (q (q (q (q (w 0x2a1e03384310fd5 0x29ca544c2a5101d 0x12744d945378a6e 0x70427d449d89c6) (w 0x2a2e0cc878c94e7 0x6444574a8d83da 0x2a3e0e281cb032e 0x29ba1efc3df0905)) (q (w 0x2a32538ca7103fa 0x170c39d815900ee 0x43c03385810afa 0x2a460e6878e951b) (w 0x2a363c38843151a 0x2a4433ac0670ce9 0x210c3a98a8d1523 0x1c843ca87870b02))) (q (q (w 0x2a3621785689087 0x239e03381cd11cd 0x22d612680771169 0x445786330939) (w 0x7b40cc81970322 0x170c3c781cd11ce 0x1d9c49d857d0c8a 0x13f403386fd0f12)) (q (w 0x1e1442081190236 0x56403b87930afe 0x65c2c2449d821e 0x148c0e6886b03da) (w 0x15ac2b4878f09c2 0x24ec2be88650b86 0x19c37e87890ece 0x44417780bf0afe)))) (q (q (q (w 0x110c36b82db022a 0x202c21484450892 0x43c0ac8077093a 0x4463c987690f16) (w 0x4443c9857f1521 0x1cec39087951086 0x31c42241118ea6 0x1dc0f7815b0566)) (q (w 0x44224ec1ed03ce 0x23fc4134111817e 0x202c1c4844505b6 0xa240878a710342) (w 0x1da43c585bb105e 0x43c14441a180ce 0x1dc2e48159105e 0x73403381ed093a))) (q (q (w 0x18fc0e681a1093b 0x6863c681990f1e 0x23fa270c8ff0929 0x18ce249849508b2) (w 0x1c8439d81a10221 0x932088c8430ea6 0x20bc41588df0e16 0x83403385bb0b7a)) (q (w 0x68424e878e8343 0x44439d87910332 0x4463c687530e42 0x88a0d0c2a11511) (w 0xdac24946fd8172 0xa24385824a8ecf 0x16ec2de882f1056 0x1fa2421c0671083)))))) (q (q (q (q (q (w 0x210c24e4845817e 0x1cec3c78a8b039a 0x210e05f857c893b 0x164c538c0bf0d01) (w 0x20940d04a8983ce 0x1c843a9849d04b6 0xd8c1b441118222 0xda60e6828486c7)) (q (w 0x12760ff81f9101d 0xd424d5c9ab11cd 0x19342744a8b80f6 0x8cc11c825289d3) (w 0x238618c88e08c9b 0x265431988ff0b5d 0x115448b86329523 0x204e1b388129527))) (q (q (w 0x8cc0c1802904a1 0x94613980328053 0x2a56088826f0341 0x2a5415981fb0341) (w 0x2a56278873c8343 0xef23fac35d0fe9 0x234a54bc2b70576 0x2a6e31a8a9985c6)) (q (w 0xb7c1e9835b10c5 0x121c1ea86a290c7 0x28ec215460d8c1a 0x28e42154a9d8dce) (w 0x183454e843d0fb2 0x183611d85568857 0x1d3249cc42f1271 0x7fc3834a95952a)))) (q (q (q (w 0x225c3df41f983f2 0x66417187f083ff 0x25f63df897c953b 0x94a54fc07b0d41) (w 0x94e003800d02e2 0x2a86352842f0d2d 0x2a8e21d84370bdd 0x20a60cc882900d5)) (q (w 0x1512552c203060d 0x105a253c4ab094e 0x24ec3f58615064e 0x8540194aa7885a) (w 0x1c00888ce842b 0x8de11b8706919f 0x113622680c1029d 0x95a129c70704a5))) (q (q (w 0x231c3e841b38366 0x2aa60018852918f 0xf7a555c5fd145d 0x66425d43df86b6) (w 0x2ab6228814e8977 0x3400380110bd9 0x24c608f8930955f 0x1e64380876b1079)) (q (w 0x1f4c217879e8ed7 0x162608d8588907b 0x42a10bc21704a5 0x4642c441b38366) (w 0x16261ac891284a7 0x28d2489c2990221 0x29b43ca4ab18332 0xad43e84a6d8d2a))))) (q (q (q (q (w 0x441c94ab38fa6 0xf5433c4ab58e0e 0x1f1c517869e956f 0x1d7451786909573) (w 0xa94150884a9577 0x2afe3838392957b 0x1e8a560c23f0a1d 0x1d8c3e886e70c26)) (q (w 0x2b161b787149587 0x230a10bc18d042d 0x295438d48c3839a 0x126c4d94ac7807e) (w 0x444258abe9367 0x340038702957f 0x1d8a564c79b0022 0xf843434acb87c2))) (q (q (w 0x121c244835d0d46 0x1ad40b28694959b 0x340038014959f 0x233e34d88ce95a3) (w 0x14d435381650d11 0x29240b08aae8a6b 0x1b1c1f087d895a7 0x2b2e56586b095ab)) (q (w 0x122c243842f1471 0x2b342178ad495af 0x1b1c1eb879495ab 0x2b5656a8ad695b3) (w 0x11a56bc1fb1229 0x60c0d781bb0252 0x9bc412412984de 0x2b6e03d8696904b)))) (q (q (q (w 0x59435b842f0d8d 0x24244be4add9542 0x29240b086de95bf 0x25543834ad395a6) (w 0x1c1a4aac63f0066 0x18fc3914ae19192 0x258a029c05315c7 0xde12b83cb006e)) (q (w 0x25ca572c64312c1 0xe2c05d880505a2 0x2264001832292e7 0x13cc2328257068a) (w 0x77c0f083bf0c92 0x142c4c585550546 0x9cc44d89550066 0x27b45014323871e))) (q (q (w 0x142e5668ad51542 0x192613687071499 0x1a2e151829f0d15 0x13c015830f0791) (w 0x255616a840c8057 0x2932392c1830e49 0x9cc57149ed84da 0xaaa501c21d04aa)) (q (w 0x27a2526c71715be 0x49c21049e98546 0x2b361ae86a0824f 0x2b563b281cd0fa5) (w 0x9cc44d82950429 0x9bc0c18a42842b 0x188c1ae89f29487 0x22a63f488a893e7))))))) (q (q (q (q (q (q (w 0x8524eac9d50ea9 0x5c45044a439486 0x1c1c00381718022 0xa7c151800d031a) (w 0x6ec1fc4adf9136 0x2b8e14f804715be 0xe32573c2330065 0x1a7a199c0330666)) (q (w 0x1f1a574c69111ce 0x29b2575c75d11ce 0x2bb63f486230856 0x292a557c6df155d) (w 0xa8c0fe89d11356 0xc8a4d5c29f0566 0xc8e07780370716 0x2bac5748aab14d9))) (q (q (w 0x14d423c83230ff2 0x29b64d5898d0406 0xc15c81391209 0xdc12b838b1132) (w 0xde10f83b501de 0x26ac29a8a6d15da 0xb8c1eb887e920b 0x11e4191875300f6)) (q (w 0x19c34880670eba 0x26ac4c68219130a 0x21fe55d87528647 0x188c01b8a6d8bea) (w 0x10f41918763027e 0x19c35887650da2 0x263410c8985120a 0xcca01bc9ab0a6a)))) (q (q (q (w 0xa7c159813f83fa 0x28e421e8a3a8647 0x23141198332920b 0xde01b8323131a) (w 0x1d4a191ca290f1d 0x1b5a199c6b107ae 0x256a4c2c6a707ae 0x55c0ad811f0572)) (q (w 0x26362d580ef10ea 0xab24d5c1fb0319 0x3ac4d742ad8102 0x2aae14f818c9453) (w 0x56a01bc9f1006d 0xfe2502ca0501de 0x1320d7cadf035e 0x20e20d9c10b0366))) (q (q (w 0x6cc20183f9035e 0x86444982c9059a 0x95412b82b912b6 0x55c0ad8061043e) (w 0x100c08441af81ba 0x8a411a82c9059a 0x95415c895b131a 0x3740ab815b00c2)) (q (w 0x20e20d9cae30b56 0x6bc0d982b30052 0x2a9441a402981ba 0x184087824504aa) (w 0xa450f815702b6 0xde23c803701ba 0x6be0bb824f13a5 0x55c09184f10e05))))) (q (q (q (q (w 0xf840b28067035e 0x17c400a88351066 0xdc13982710d56 0xa8c4f641af8b56) (w 0x6ce08f8157049e 0x142c0e68ab9159d 0x165c311887f0516 0x1a042be87e91042)) (q (w 0x1d7c0b289f4843f 0x1ac43b286910eaa 0x9cc138821f00ce 0x1dc0ab8123021e) (w 0x56c01782590406 0xdc0d981af01d6 0x23741c3898e805f 0x9b423c802f0792))) (q (q (w 0xc4137827304e2 0x6cc0d780eb02b6 0x2384371402f806e 0x18fc4b941af8db2) (w 0x21fc33d842a8367 0x87e57680670ea6 0x87a114c0610109 0x22644eb421f8a6a)) (q (w 0x18409c4235800a 0x95e0ab815b04ab 0x87c07788750366 0x8d4017827304e2) (w 0x2372017c03704de 0x5f4324428b8716 0x18bc137827314ba 0x18be096854a8807)))) (q (q (q (w 0x24c04c830b009d 0x100c12789828617 0x28a4139863f13a6 0xbc01b826f046a) (w 0x20cc0338908805f 0x93e2f585f1106a 0x100e0ab822902b5 0x1f9c03383e10cf1)) (q (w 0xa8c52489d10556 0x9bc138826d04b6 0x87c01b8273005e 0x87e01b827104e6) (w 0x8d4324c1b102b5 0x9bc10f867b81de 0x93a10fc02f006e 0x20e651485ab14c6))) (q (q (w 0xc2c0408235049d 0x287441c881f03be 0x96c23c82010cf6 0xdc137827304e2) (w 0xbe10f8a29005e 0xc2401bc67709f5 0x132c0da8405059e 0x85414a8a090e66)) (q (w 0x1be407780dd04e6 0xa4c31f8a031462 0x1ec35141b5843a 0x236012808c842b) (w 0xa2210fc0df1155 0x19c142424f80ce 0xa260338684850b 0x1ff2184c00f09dd)))))) (q (q (q (q (q (w 0x11dc035440580ce 0x13be2368a7a80d7 0x24ca0dcc2790371 0x132c128468588e2) (w 0x1cce033890e84a3 0x28f21efc58307bd 0x12a432547fd8472 0x189e0b786268c97)) (q (w 0x139a2b2c0670ac9 0x5b454744e78952 0x215e15788569073 0x2512274c4a909d1) (w 0x19c52d487f80ce 0x11ce2398a509133 0x24e2455c16d115d 0x11dc54e48af8b02))) (q (q (w 0x11e139804688ef 0x10aa487c0671369 0x57c034442b88de 0x11be2bd8ac680d3) (w 0x2912184c0130611 0x160c342457b80ce 0xf7e23883de8d0b 0x1752238c5811519)) (q (w 0x19c1b4447588ea 0x1756255862686d3 0x11da236c46d115d 0xabc4144477855e) (w 0x20a61ae83508c4f 0x14ea212c0650849 0x10c3f4869b09f2 0x10f44ee83d50ce2)))) (q (q (q (w 0xaac3f38aaf101e 0x7f4100871712fa 0xa5415982970526 0x2abc569899a8087) (w 0x151c3358629052e 0x1c5c15587e7143a 0x96c137826d0c2e 0x6d452182410086)) (q (w 0x10e017829508f2 0x22940ab8a0702b5 0x11e40da804301de 0x3ac346402f805e) (w 0xe9416a83d08087 0x1c9a0dac321072a 0x152c01684250086 0x4cc475815902ae))) (q (q (w 0xf4614c802e8087 0x13e63488a6d0fe9 0x2b4a29dc2a70a69 0x24a4202466b854e) (w 0x15f433a85c3021e 0x27445258067039a 0xacc15081ef03fa 0x26cc2f44405854a)) (q (w 0x44006800709be 0x191421488510aea 0x2adc49d890d0a32 0x203c4be8a4b00ce) (w 0x9bc12d89d10556 0x10141388a1d04da 0x19ac23c802f07a2 0x9bc1368271054a))))) (q (q (q (q (w 0x19ae1e8802f080a 0x9cc15982a1027d 0x4fe01783d10cd6 0xf46348807b1051) (w 0x2b42335c1fb1441 0x10a411a885106ba 0x10143f6890d04de 0x13e403382a50542)) (q (w 0x9c429d802f0532 0x203c155840507aa 0xa6415082a5104a 0xe9c55b44f9805e) (w 0x165c202825b050a 0x292c033857d039a 0x19ac4e8884b0556 0xa6427c81a1054a))) (q (q (w 0xad401782a1027e 0x28dc4b1413f805e 0x9bc12243a791d2 0x3bc0ad867b0362) (w 0x224a202c2990363 0x56c03082450572 0x4e2122c0ef02ae 0x23741c584f9854e)) (q (w 0x55c0ad80611126 0xa6429dc23501de 0x4fc122826f080a 0x2c212413f805e) (w 0x10964ec86b6880b 0x143233dc4470df5 0xae44f0468d8586 0xa613880288e4f)))) (q (q (q (w 0x5642a580810e09 0x298c382454b9452 0x198436d85ab0feb 0x27842c3879706ee) (w 0x13b22a5ca290a96 0x161e41282950526 0x774276829f0d99 0x146c53c825b0566)) (q (w 0x19c41287b10f66 0x1ebc09f85870eae 0x152c2c38029027e 0x1e1c3d787b30a36) (w 0x1022014c13f0f62 0x1d522a5c49512f6 0x19c33886b11466 0x1a0a2c3c92313ba))) (q (q (w 0x1d943d288f700ce 0x253c48445ab8d8e 0x150450687528cc3 0x1a9a2a0c92300ce) (w 0x146c1ec8a0d084a 0x1a0e2198922884b 0x1a0a366c0670e25 0xaca341c6d700ce)) (q (w 0x9c4445815b0116 0x45c374408b81ba 0x1d5421986d09127 0xddc3668576915f) (w 0x1b363d189b90ec6 0x203c03383d90cf1 0x274452487e70556 0x23dc38584149267)))))))) (q (q (q (q (q (q (q (w 0x27743388607105a 0x2b24407843306ee 0x25f438b8a490556 0x181e14b8293155e) (w 0x56c012808b0099 0x209406e891f1116 0xa540218606809b 0x8a2021c04d104a)) (q (w 0x31c0ad81570572 0x19c3fc860f11ee 0xaac564880f13a2 0x77402688251492) (w 0xdec4ed408b8566 0x14417983310e02 0x134454b83b90776 0x5fc2a284a70ace))) (q (q (w 0xe6433186710c16 0x10243f4867f059a 0x10a4457849100ce 0x146c06380e70b0e) (w 0x31c45d85ab084a 0x1b9c36687d88453 0xcc411487fc8663 0x3ac15c815a8453)) (q (w 0x1d4c34187848573 0xa7c11487950f26 0x10c15c804d0116 0x139c2b5408b8052) (w 0x167c3388315007a 0x19d43f489a9038a 0x10cc0af8a9f0e66 0x1ff437280c7022e)))) (q (q (q (w 0xf64033822b053e 0x1d843eb897d0f42 0x1b0c3c887d50d42 0x7bc0ee808b0e22) (w 0x10c02688250566 0x19c457408b8052 0x146c21285410cf2 0x19c17087cc8453)) (q (w 0x1b1c3b287a507b2 0x24cc15183310452 0x1b5c21985408453 0x1e543c9878514de) (w 0x7343e742298452 0xa8c37281170cea 0x8a43b0897d0f42 0x134412825b04da))) (q (q (w 0x22a114c0290086 0x22e11482b30402 0x10241d789430109 0x24bc2248491083a) (w 0x56403284268453 0xe54164817f0262 0x1082164c97b0a96 0x124403283318746)) (q (w 0x245c098844302b2 0x10821bdc751106a 0x4c40ac842180ca 0xe8c166817f084b) (w 0x1dfa204c4910812 0x245c3c187811246 0x19c20484290886 0x62c164836506f6))))) (q (q (q (q (w 0x77410082290552 0x18bc02682b30572 0x13ec186854a8453 0x19842a042b9892a) (w 0x1e5403587cc8593 0xd5c16486a500f6 0xcc424842c98572 0xd4409884430626)) (q (w 0x8542f88331922e 0x1a0441082c90f02 0xae41ab837b00ce 0x3ae07586488593) (w 0x17ac54f88210661 0xd5c16486810efe 0xdac15c837b00ce 0x7dc0f082b901d6))) (q (q (w 0x96c13689330312 0x10c045862f0452 0xa60148825009a 0x10e14a82930555) (w 0x22e14a829312f9 0xe0a075c3fd0929 0xb26248822987ee 0x2b84003800d02e1)) (q (w 0x14fc1498129031a 0x4a60ee82731136 0x5c60c181bb008d 0xe3400380110d15) (w 0x7740948ae70552 0x9cc15981711136 0x9442aa40298052 0x4a61398233047e)))) (q (q (q (w 0xeec26882e30f39 0x2b24223886882e3 0x73433a810f022e 0xa9c4e88aaf1496) (w 0x2094276818d0532 0xa4150813f054a 0x144c17e82588053 0x1eb4473875684a3)) (q (w 0xbf61ab854a84b3 0x7744e882190065 0x1254478892a8433 0x14c10c82b28663) (w 0x124210cc029104a 0xdee31f864308ce 0x27440f082b9122e 0x86413682710562))) (q (q (w 0x4fc3ab875b0ea2 0x866014882500a6 0x1a7c326818f11c5 0x164c2d881cd1496) (w 0x7bc03386810afa 0xacc10082b303ba 0x9421c6c219104a 0x80c28c88cb031e)) (q (w 0x23b412c8a79039a 0x182c3d887870f5a 0x27b20c7c0670cfe 0x9b452588e70406) (w 0xdec52e891684a3 0x9440c481e10572 0x9c410c88250052 0x19d2128c38d0562)))))) (q (q (q (q (q (w 0x22a40d585250146 0x63c53c81cd03aa 0x1eb427688ed04b2 0x9443d887a70f66) (w 0x13f409f82410c7e 0x19c014882500a6 0x9c4136825b0432 0x45c3ce4053871a)) (q (w 0x19ec42840a38dc2 0xe0a0c7c4b305b2 0x4437c8393088e 0x13b40c6818f0e0e) (w 0xa8415288250c7e 0xa6014813f00a6 0x14e3a983d50ead 0x1c6c14982951339))) (q (q (w 0x1254337810c831f 0x63e412818e8433 0xf543ca42418052 0x1c9401942518f66) (w 0xce31f821d0e46 0x292210ec11708e9 0xa8c46c42598546 0x289c1e688f484e3)) (q (w 0x9b4118812f149a 0x22940ab815b04b6 0xa541da80ef048a 0x9040d88241104a) (w 0x8d40d982548573 0xc24122815702b6 0xcc41283b501de 0x19d20d9c2410572)))) (q (q (q (w 0x7340778157021e 0xa7c4e88a4b046b 0x1c6c41281b30546 0xce12082b90066) (w 0x11d20d9c3190ac9 0xa6401942418c36 0x1c6c0d880288573 0x91401441b18572)) (q (w 0x14ea1bdc2b90e36 0xa40d8837b04de 0xa615c80330e36 0x203c15583d509d9) (w 0x9be02987628363 0x4bc09581210bd9 0x42445f81048573 0xe3653185f086f7))) (q (q (w 0x5be0b6816f0a11 0x102626886eb0775 0xbb2273c0b50c59 0x1448045138756) (w 0xf8c32d89608a77 0xfac2ee454187d6 0xb0c15f83c08afb 0xb5419c80e4857f)) (q (w 0x1f0c3c082da8673 0xafa2c3c3eb07d2 0x3b44d7459f87d6 0xc5e07483168b57) (w 0x16c63a3862b0e69 0x56a303c38712a5 0x207a315c84901e2 0x2542316c2b31146))))) (q (q (q (q (w 0x18be16282c30026 0x19263e984750f49 0x1b02326c8930f49 0xb41e4466184ca) (w 0x19c38a466f8062 0xf2433788528cf7 0x1faa340c0ef1006 0x1a7c360835d02ca)) (q (w 0x2702341c0bf0f5a 0x19c341867b15b6 0x45c2b2467b817e 0x22a2345c0bf0d07) (w 0x1b9c35386cf04ca 0xc6434546cd817e 0x149e32e85268dd7 0x189232ec0ed1281))) (q (q (w 0x2a9451f4701904e 0x1baa385c0bf00ce 0x8d44044723839a 0x1f0c1598a310afe) (w 0x62c3dd87c50bba 0x1254380863f09ee 0xa0438d8317142e 0xb442304235817e)) (q (w 0x19bc0424725859e 0x1ec4f984888e67 0x1cca3a9c0bf06ba 0x37c0ab815b023e) (w 0x28c40f789108e67 0x273401485cb0cf6 0x2fc31f82810e36 0x16040b287528cf7)))) (q (q (q (w 0x292c27680150632 0x1c0068a491592 0x1ccc33d829f14ae 0xa0438d82a3062e) (w 0x205c0e0467b817e 0x19ec10084fb0292 0x118416b833b0686 0x18fc176846706de)) (q (w 0x119421482a30836 0x1a920a4c2350e4a 0x19ee05f8a391516 0x244404e81bd0e2d) (w 0x208433d820113e2 0x104c19d83430c32 0x119c1b7831908c2 0x1c6c31f82ed0fa6))) (q (q (w 0x5243d987a50546 0x1c9423282810852 0x16fa0a4c0bf046a 0x1eb211ac0bf0332) (w 0x63a2dfc0bf1342 0x13b2399c0bf005e 0x1e9e52b82a3053e 0x80427d83f90381)) (q (w 0x7061a183410676 0x1252385c1170e15 0x12b451847fd86ce 0xe3c11148038316) (w 0x214e05f8a669013 0x143428782771011 0x2452404c98b0aae 0x261a434c27b120e))))))) (q (q (q (q (q (q (w 0x1faa445c2ed074a 0xa411147eb817e 0x1f0c401838f0afe 0x200e05f818b112e) (w 0x1c6c37184e3035d 0x151c292852311a2 0x1b34322866304ca 0x1b2436986a70d9e)) (q (w 0x24ec3f486e70dc2 0xa0403380290e16 0x1bac3e841af817e 0x6bc2bf88c70dce) (w 0x138c3cf41af8502 0x148c26184c10ed6 0x15ac2b485490a4a 0x1cf4432866304ca))) (q (q (w 0x15fc014893b0fd2 0x6bc3d186b70f3a 0x200c39888fd064a 0x19c21483eb07da) (w 0x2fc0a483cd0502 0x43c30a8474835f 0x103406f81571276 0x1eb403387a7017e)) (q (w 0x2212291c3ab0852 0x11943cb85230f4e 0xdbc46e45238e4a 0x2fc23a84150c42) (w 0x120a2a4c0bf0e26 0x20c314869706ba 0x4742a487030ff2 0x37c0ab810f023e)))) (q (q (q (w 0x10342a4c0bf102a 0x11941e680670852 0x148c2c083ab0e4a 0x52364c149035e) (w 0x102c11a86cd80f6 0x23645258007039a 0x44006871b0e66 0x19c0e08a570546)) (q (w 0xa7c05f82d70502 0xeac23084650b02 0x5240d786c90a46 0x23a44f58156835f) (w 0x185405f881501be 0x2b5c13845239276 0x2b5412746c9853e 0x2fc32682810e36))) (q (q (w 0x1934324861d0b2e 0x1f140a484290e62 0x19c2a446d3835e 0xf34214840d139a) (w 0x6bc3d9872508ca 0x15260a483ab0da6 0x1c6c0b284850cf5 0x10a40e08a390d4a)) (q (w 0x1e943e983190502 0xfcc36383cd017e 0x1b4c3d984610a92 0x5260a483ab035e) (w 0xf220d7c9170929 0x1a0407781391552 0x1eb410e86da81df 0x25440588516890b))))) (q (q (q (q (w 0xb3c14e4549878a 0xc640e68564853b 0x1e6c36f87bb022e 0x3bc1114565817e) (w 0x14341c7850f0542 0x3be0a482810c7e 0x3be07788270539 0x3be07782a70291)) (q (w 0x1a0627685830555 0x1eb22a4c63f0a91 0x1c6c0e688c70b06 0x1e5a369c0bf0502) (w 0x3ba389c7a30b06 0x2544c440ef8c9e 0x2022392c25701be 0x3bc295884d157a))) (q (q (w 0x20fa077c1490502 0x2b143dd473387d2 0x1854242476b912e 0x10a43b5893b0e66) (w 0x1a0a242c0bf00ce 0x1eb436d86d314a6 0x1c6c24285650e66 0x52407782810852)) (q (w 0x12160a482a7017e 0x103403384290a45 0x11e407783ab053a 0x6ca291c0bf090a) (w 0x1b4c37387d1022e 0x11e421485230b06 0x52415380bf090a 0x37c1c783a68367)))) (q (q (q (w 0x24340b186970e4a 0x11441e680670852 0xa043d187970b06 0xd0c14e840d0db2) (w 0x1e6c39983ab08c6 0x2fc0a480ef0366 0x522077c149054e 0x1182077c0ef056a)) (q (w 0xb2c1668a5d0b3e 0x3bc184862e8293 0x25ba077c3b50502 0x18fc2a041b3874a) (w 0x11d40878a1702ae 0x10a44b6893b0c2a 0x1194077875f0eaa 0x15fc0198735017e))) (q (q (w 0x2fc07787650ec6 0x26644a684fa8613 0x100c1498006874f 0x196c1d381fd0402) (w 0xcec1a08295142a 0x6cc234896105ae 0x119418488910c7e 0xfac3038a148367)) (q (w 0x6ce0d984651122 0xc2634e81990d1d 0xf1a231c7ff12fd 0x91452a43c786de) (w 0x25841b787150462 0x1d8c2bf863f08ce 0x10a43af87650e36 0x6cc14b80bf01de)))))) (q (q (q (q (q (w 0x6be1f581ae8463 0x70452a85fb07a1 0x1d5c2308581005e 0x1d9438d8319035e) (w 0xa5c05f875b0ebe 0x8c4077863f08ce 0xa5c3aa402f8366 0xbe0d980ef005e)) (q (w 0x144a0d7c99702b1 0x20641a841b3874a 0x2fc348871b00f6 0x104c30c88210ffa) (w 0x15243af836f0632 0x1ccc41f87550852 0x3bc01780bf0eb6 0x1406c89628383))) (q (q (w 0x3661768951081a 0x3641b7896d0e29 0x1d7c214863f0366 0x1d8c2c187350eaa) (w 0x70414e80ef0eae 0xba06cc02f054e 0x19fa06cc0d9056a 0x211431141b3817e)) (q (w 0xbc14c80d88383 0x8c605f892081b3 0x2fc18c89cb0825 0x20fc3998826874b) (w 0x1d6c01485830eae 0x36401780bf0ec6 0xad4017829901de 0x15c4286402f805e)))) (q (q (q (w 0xbc16282c30292 0x36605f83b6805f 0x121a077c0bf0915 0x2fc20b4149817e) (w 0xf4605f8414876f 0x1222206c0bf0825 0x2fc2414413817e 0xeee05f83ba882b)) (q (w 0xee21dec0bf0779 0x2fc20c43b9817e 0xd4605f8350882f 0xd3a1a9c0bf06a5) (w 0x2fc1aa434f817e 0x106605f890c86ab 0x1fea230c0bf1211 0x2fc4a34483817e))) (q (q (w 0x121e05f8678890b 0x1fe2244c0bf1275 0x2fc43f448b817e 0x67e05f819e8a27) (w 0x69a291c0bf121d 0x2fc00c41a7817e 0x150605f87ec8033 0x15da2a4c0bf1351)) (q (w 0x2fc3f84565817e 0x15de05f87dc8ae3 0x19ca2cfc0bf10f5 0x2fc49145fb817e) (w 0xc1e05f83068c0f 0x134a2b6c0bf0ad9 0x2fc47344d3817e 0x196e05f87de8c33))))) (q (q (q (q (w 0x215a339c0bf150d 0x2fc3134679817e 0x19fe05f8aa68c4f 0x2a0a33ac0bf0ce9) (w 0x2fc09f4683817e 0x5c605f8170827f 0x142a38dc0bf1051 0x2fc0c7450b817e)) (q (w 0x1c9605f88a8831f 0xa23b5c0bf1279 0x2fc0194029817e 0x2fe05f84088067) (w 0x10262c082b50fad 0xa8c3d3c29f12f9 0x13a3efca570fbb 0x125404d83fb004e))) (q (q (w 0xdac52b83f902b6 0x13e03b8a9f0402 0x6640e6884103d9 0x9cc14a87490ec2) (w 0x295c159897d04b6 0x1f243e785791222 0x21a2027c72f009e 0x60c265827b0606)) (q (w 0x742484303856a 0x15523f4c27d07fe 0x25f413b823b8476 0x13dc27a81f70926) (w 0x1a32027c303009e 0x183c1dd468d858a 0x1fc631f850c8fdb 0x34412485f906a5)))) (q (q (q (w 0x1af43a1807b05c6 0x245c34d87b70f16 0x124c2bc835706d6 0xfac10183ff04b6) (w 0x15e42ca83b88493 0x2b8414a82228b2b 0x9242aa84cb0466 0x226c1c142498a7e)) (q (w 0x2e4334824904e6 0x1a343f8863f0a1e 0x216c1dd424987f6 0x15562bc80d10332) (w 0x153c24984f70565 0x14bc55a42498492 0x92424845f98df6 0x9241fa848e8493))) (q (q (w 0x19a427985528cd3 0x13c12483f50a5a 0x6dc20d84fa8493 0x246c48141b78302) (w 0x111c31f86fa8a5b 0x20fa334c52b08a6 0xfac2ee85530992 0x1326295868d0cd2)) (q (w 0x7dc09985990c5d 0x177448188eb031a 0x284a295ca7510d2 0x14ac01785f90546) (w 0x21a4413863f08ce 0x13c12484c90bba 0x153c37a8ab48993 0x295c37d84b30a5e))))))))) (q (q (q (q (q (q (q (q (w 0xfac1fa804f0c7e 0x1bd4383452b8992 0x1a3428b852f0a9e 0x153e1fd86590586) (w 0x80c50080d10b29 0x13ec12d827306de 0x225c3c586bd0a1e 0x12cc25784b11136)) (q (w 0x18fc52b854f0316 0xfac1ff848d0a56 0x13c12484c9079a 0x155403d869a809f) (w 0xb8c3a181ef0402 0x1e2c35e804709f6 0x62c25784b10f6e 0x78427d4047856a))) (q (q (w 0x9260fb86f50aa2 0x9dc48884f50475 0x11c32c8249031a 0xf341f583fb091a) (w 0x13f415a87e90606 0x11e2bc8019009e 0x177420084f30929 0x13c27e82b5008e)) (q (w 0x13cc4ac89ee808f 0x17744cf848f05aa 0xb5c3f9423b909e 0x8ec1fa83eb0b6a) (w 0x11e02784fd008e 0x8ee171807b0aa9 0x92618c84730f1d 0xc0e3ce806b0f09)))) (q (q (q (w 0x14ea1fac60d091d 0x10b420943fb805a 0x2942f2440186b2 0x4742f5439d873a) (w 0x10b64988a1f02ae 0x11ce04180810bd5 0xd5c0e0c1c10829 0x11362268394891f)) (q (w 0x13262c183d50381 0xfe40f786790f91 0x132626487d50812 0xe5421781270f41) (w 0x250c15380c10fae 0x1d243c884c90852 0x1b0c06e80df08de 0x1940b2872f159a))) (q (q (w 0x298c2cd86a100ee 0x35c2f540c18016 0xa9c3eb439581b6 0x51c472897c8993) (w 0x56401382a3053e 0x59435084730bd6 0x9e06083950d86 0x123c25f84e50ad5)) (q (w 0x211413287250ce2 0x7ec56b85810faa 0xa7c153897d0fae 0x51e39782af0546) (w 0x1f5c21784230f41 0x28ac0a38429054e 0x39c05787910e92 0x1a8401380e90166))))) (q (q (q (q (w 0x3041ca86c302ca 0x3fc4f8402788f2 0x564059c05d0402 0x1b0c35083950102) (w 0x9c372816102c6 0x9e413a897c804f 0x39e49b897c8183 0x70207fc02702ad)) (q (w 0x1f5c1e68581085e 0x302085c2a70216 0x19c566810b0546 0x17ac3b087a1004a) (w 0x4740908123085a 0x15aa085c15b00c2 0xc641cf83df0c96 0x11b43148671062a))) (q (q (w 0x122c42282310a92 0xfe43eb89cd0faa 0x1df40ea81f5054a 0x10c4033872f08f2) (w 0x70606089f0828f 0x4b43b087a1028e 0x58c35084730256 0x43c0ad810b0dca)) (q (w 0x56a07fc02701fe 0x42e0ab811d08e6 0x5940b086a10dca 0x9e01380ff0d86) (w 0x39e151829f01cd 0x1d9c07fc14d0139 0x25f40de836b028f 0x39c15182b11222)))) (q (q (q (w 0x92a073c0270f5e 0x19d42e8814d9072 0x34403384851086 0xacc3a4825b0032) (w 0x1f5c0fe88250afe 0xa9c087806712fa 0xa5c2c88761053e 0x1e4438483af1286)) (q (w 0x1dfc3df851d0706 0x1f54151877d0f7a 0x39c01387af0fbe 0x6dc15940e78d86) (w 0x183c05f43df83fa 0x34439782af0916 0x1e842bf80290e92 0x116c22487910fae))) (q (q (w 0x1f7c3ea80e70e62 0x1ebc3bf87bf079a 0x124205fc6c3004e 0x1efc05f80e78e02) (w 0x2fe01387af0efe 0x10b6033803f0ec1 0xf7c247c57309f5 0xcc21efc2b3037e)) (q (w 0x24441ef897d03be 0x1a84100836b0ece 0x1b0c05f86e502be 0x7aa05fc0270f5e) (w 0xc1c33a85c31072 0x1ef454f84f39086 0x1d8408b84f58efa 0x8040fe872f0116)))))) (q (q (q (q (q (w 0x1d2421683a703de 0x1e843eb857f0052 0x20fc3ea83410dca 0xffc1fe86251206) (w 0x1dfc3df84950926 0x2fc01387af123e 0x42406d82188a57 0x17440f1824a8433)) (q (w 0x1cbc27a88430cea 0x23408341e3818e 0x1d8408b81e302b6 0x3043ea82950afe) (w 0x10b410c825b04fa 0x1f5c02681b90e92 0x114c1d986e50f42 0xfdc24886250886))) (q (q (w 0x247c295836b122e 0x9c3d7877f0f7e 0x5140834027817e 0x65c45540bf8922) (w 0x5160e68512820f 0x78e2c184090fa9 0x227210cc5f706a1 0x8c2204c06b10ba)) (q (w 0xddc20b44f586ee 0x7740ef809c882f 0x185408783d08a27 0x66410686548a57) (w 0x75c127453b8af2 0x153e3fe88c083af 0x23022a9c2bf0ed1 0x4c00a4555904e)))) (q (q (q (w 0xd5c1a84595801e 0x1d7433c87348bef 0xddc1de45f99132 0x1966219870a8cab) (w 0xef232dc4330cb5 0x9241a843bd8c1e 0x141e28384888493 0xca334c82114e1)) (q (w 0xacc13987930afe 0x4440d082010f2a 0xdac1ef87668067 0x9e435a81610f0e) (w 0xacc14b880f0dae 0xcc10082951222 0x1b5c0a98a5e8067 0x1e1c567869502c6))) (q (q (w 0xa5c08841538066 0x54c40e80610ba6 0x1a540b186d70b6e 0x54e0198787159e) (w 0x94088814310b1 0x36c0ab815b0242 0x58c56786d702a6 0x54e01986950f0e)) (q (w 0x1b5c0af804d0d69 0xcc34a882514de 0x7f431c415382a6 0x203c0af86b50343) (w 0xa5c14982950dae 0xcc34a81530222 0x247c31282c88067 0xf7e217814882a7))))) (q (q (q (q (w 0x203a346c0891559 0x29c235ac293052a 0x17440cd46fb8c6e 0xa643ca419b8b86) (w 0x1c2e14b86d68e03 0xeda3e4c07b0cf1 0x99424347df8862 0x1e5421e870a8fd3)) (q (w 0xdac3c387eb0532 0xd5c39680330222 0x1ec33c878c8e17 0x1cec0f782010d2a) (w 0x43c1db47f18e42 0x1e3c37d8ab08fe7 0x106c19c46fb8f22 0xc643c281e10cee))) (q (q (w 0x1e3c24d84df09ae 0x29c432387910f1a 0x1fc427d43398e5a 0x1e3437d84bf0672) (w 0xce6396873b0e42 0x1ec34a829b0939 0xa6e3c681ef0cf2 0x10a422387eb0f0d)) (q (w 0xc641a38785138a 0x13ec26f84d70626 0xcc08883390536 0x6643c785710936) (w 0x1e3437d84bf0f22 0x29c4323873b0e42 0xd94235429b8e5a 0x187c14b829905a2)))) (q (q (q (w 0x1e144e281330676 0x1ec1a883130632 0xa6c1ab870b0d2a 0x4443c7848b0bfa) (w 0xa6e390872d0f16 0x15fc3c98a570d69 0x44414d87010673 0x127626683a68537)) (q (w 0x187e08881fd0d69 0x91a33bc42f0fd5 0xce442185d11296 0xabc30f89130f2a) (w 0x444101873b0332 0x70c49481ec8c3f 0x196c24446958522 0x4cc3c282970dae))) (q (q (w 0xce42e18695021e 0x187c3ca83391086 0xabc08889130536 0x2b02088c73b0332) (w 0x1e3210dc21b0c7e 0x1c3a088c7210222 0xa6e39e874706ee 0xce616d89030a65)) (q (w 0x1cd230fc9030921 0xaca32dc067007e 0xb8c1dd46958c2e 0x160421e87ea8d6b) (w 0x1bee08b87de8daf 0xb8c380c7ed0915 0x1c3e365873c8e17 0x1b8a1b2c3651205))))))) (q (q (q (q (q (q (w 0x106a390c7d30866 0x2a6220dc1e10ae6 0x99435145738c6e 0x13c3ea472d8d0e) (w 0x16c03a473b8afe 0x124a03ac09b013a 0xf6c19045f78bee 0x25f209ac00b026a)) (q (w 0x210a3c2c1f703fa 0xf5c343478791de 0x106449a83b88f1b 0x19523c9c1b30c16) (w 0x223c1dc465585c6 0x1bc18547958e16 0x232410b406f8006 0x1d5a10bc53f04e6))) (q (q (w 0x9ce46386d30b06 0xeea369c5dd14ed 0x1c9a3efc3d701a2 0x174c014813f1112) (w 0x272423780dd02b6 0x1c5a06ec57900ce 0xaae155813f8afe 0xa22e9c73b0fad)) (q (w 0x160c3514727939a 0xa84340473b8d32 0xad44128681854a 0xa4c09f80428fdb) (w 0x1fc61b780d8827f 0x1fc23fcc3d50291 0xdbc4f747f185c6 0x1ff615686208ff7)))) (q (q (q (w 0x161a401c9bb143e 0x113c240458787c6 0x1fde15787f69013 0x230a1efc58107bd) (w 0x10cc375481980ce 0x1be0c0806e8dd7 0xbb209fc299027d 0x6f401542ed857e)) (q (w 0x6de0df81b68057 0xe723b5c5810ed5 0xafc44542bb8576 0x8d61578234873b) (w 0x1a09bc1370809 0x1b6a202c27904ea 0x1fb4014481d822e 0x2b9c41d47278e4e))) (q (q (w 0x1fb415884fa8fdb 0x1c9c20d8495061a 0xd9422487ed918a 0x111422187c505b6) (w 0xa4223857f0f06 0x133427d48298e4e 0x1c5c426c1fd1083 0x20a4149841b052a)) (q (w 0x1f143c182db06ca 0x111c22284430afe 0x2132414c7270052 0xb6c1b280430836) (w 0x1e0422284430f86 0xd943f687271052 0x20a43e1878105b6 0x111c22284490886))))) (q (q (q (q (w 0xce424840438e4e 0xe0c16a841d0673 0x1c9c3c087c30086 0x13438483388fdb) (w 0x15fc3e287830a3a 0xa4021841d0fda 0x4cc40543398e4e 0x20a617186be8fdb)) (q (w 0x21441c1835f0a65 0x1244299c561109e 0x10c3938339109b 0xce608b84da8087) (w 0x215e3d1857f0f49 0x2166352857f0d45 0x4e2124c2490605 0xa9c0ac884900ba))) (q (q (w 0x24440ef82ab027e 0x19ac1b582010132 0x233a04cc0430e4e 0x63c03d88590542) (w 0xc0e41280770132 0xa9442c807b0031 0x1dc04c85790606 0x78453940998052)) (q (w 0x22ec1d3430383be 0x7dc0f082a50546 0x1d8c2bf87648cd7 0x86610c83b690b7) (w 0x45c326857f0dcd 0x734390464d90ae 0x8642ff8597049e 0x19ac1ab809906a2)))) (q (q (q (w 0x15e400c872710ae 0xa414a885b0c9a 0x86602182a3054a 0xc64326c57f0fa1) (w 0xa9401488570432 0x86418c87d30086 0x10c152802910ae 0x13602687268433)) (q (w 0x91445d84f70a95 0xaac1368911009a 0x209402187270052 0x20842fb404d8432) (w 0x93c34585db0852 0x292c18c81cd022e 0x2b24557829913a2 0x10c393804d0542))) (q (q (w 0x8640c788250132 0xa415382aa8087 0x8644128043053e 0xa2021c2170053) (w 0x1b5c4c2404d8b32 0x10a04cc54115b2 0xa40fb81fd0252 0x241420c4029809a)) (q (w 0x10bc35b40438a82 0x3bc20983d715b2 0x88428b404d876a 0x288c3d24129871e) (w 0x85e1cd89e2831f 0xeb429e40a5814a 0x91611083908433 0x1f5a136c2e301b1)))))) (q (q (q (q (q (w 0x12c19e4391938e 0x188c2fa834e8097 0xd3e0148110867b 0xee43a280d10d7d) (w 0x940ad43ad84da 0x183c35a44f781b6 0x3bc1ad8a608b33 0x31c24145f58292)) (q (w 0x289447e85ae8bef 0xfac1ce45af932a 0xff4025883e8d6b 0x116c0c1818504f2) (w 0xfa025c45708a6 0xc641a8403f8052 0x7ec02480748e43 0x1d60e686748093))) (q (q (w 0x676174819d0979 0x27f2393c8f3005d 0x13f424c4825800a 0x72c03e82348933) (w 0xc9c19784d690bb 0x6b40d284b8864f 0xe1c1f383c4834b 0xf9e2c085fa870f)) (q (w 0x17ee3af849b0eb9 0x124a43dc8810e8d 0x17f41aa487f8c4a 0x221600580e09103) (w 0x8d40d984d51535 0x1356171866906aa 0x1792334c8131205 0xdd4365805705ce)))) (q (q (q (w 0xd5419382f106fa 0x1c8438a849b08ea 0x29c432388210632 0x19d202bc48b0c36) (w 0x1502178c3071072 0x24ba1bac35d02ca 0x1e221bec1230bae 0x12943cc87bd0e56)) (q (w 0x183c1dc44a58956 0x160c2c08ab28baf 0x187e409861e8bcb 0xd2395c2ad0bd9) (w 0x193c05d403595ca 0x523c4c38b0846 0x3a4076821f02ca 0x1e661f58494843f))) (q (q (w 0x1ba41cc1f707f1 0x25b432d406f8102 0x11be014846e9113 0x30233bc5810ced) (w 0xd94512488b852a 0x4bc2f5488f8a3a 0x224e0ad815901da 0x4bc44bc3fb0bd5)) (q (w 0x229444981570266 0xb417a85ea9133 0x2294449889902a2 0xa444242f58052) (w 0x1e1e54f8786910b 0x16ac53189fb0bd5 0x10b6014842c9127 0x89c058812b02ad))))) (q (q (q (q (w 0xe5403188849133 0x22f2442c15702b2 0x56c01281211116 0x221409785eb072a) (w 0xa643eb439590da 0xf643ca4885887a 0x10b40458a570faa 0x1e44014874901a2)) (q (w 0x10b40d9860b05ea 0x22a17ac3950d86 0xf341f087d510d2 0x10623cac7af0d86) (w 0x1ebc3ca8885085a 0xda1cac395004e 0x22c01bc1fd099a 0x1dfc481844506ca))) (q (q (w 0x1fb414a84470f7e 0x22e17a877f0f7e 0x22c14b83950dc9 0x1ebc14c85d28117) (w 0x14c2045c08b03c6 0x136c34584df0852 0x1efc18c81cd0aaa 0x1b9408b804f0efe)) (q (w 0x78c3d785d3054e 0x1cbc3e787a10ec2 0x54c36142f58116 0x1d243bf87bf01a2) (w 0xbc412543958052 0x7bc266c2b304b6 0x136e42185d109e6 0x1e4408e811f112d)))) (q (q (q (w 0x31c1ca815702b6 0x1d243de877d09b6 0x1d8454f842d0052 0x94c12e8178823b) (w 0xa0c0cb81910906 0x170c0f481eb038a 0x54c47d41799086 0x94e3bf87bf076a)) (q (w 0x96c24181070495 0x7bc0f981f10566 0x1e4406f86c302f2 0x31c016808504a6) (w 0x46c423815700ee 0x210c2e8811d021e 0x10b43de877d0e22 0x1a843d080290e92))) (q (q (w 0x1cbc045876105ea 0x136c06389a4820f 0x41c3728117153e 0x1d2421687bd0efa) (w 0xbd43d087610052 0x22c2083c72f0116 0x7140cb81910456 0x7a40f5897d0396)) (q (w 0x1c440f781fb03ea 0x1d2421687bd0efa 0x334455411d8052 0x25f406081a30d86) (w 0xa43a487bd0efa 0x161406a838082f3 0xc54036859d0c02 0x15240a08569073e)))))))) (q (q (q (q (q (q (q (w 0xa943eb83910462 0xc1c0e581c502f2 0x47448882b30cea 0x18409c8077013e) (w 0x1c44063815702b6 0x21c01487490efa 0x210c2e1848b0b52 0x45c216848910ca)) (q (w 0x9c3d087610dca 0x210c2e884cc80db 0x1b0c2ac87d48283 0x92c12d826104c6) (w 0xc1c17881c51156 0x210c2e8877f0cea 0x1ef421680290e92 0x136c03f807d0efa))) (q (q (w 0x10b43de877d00da 0x1b9408b80290e92 0x42a036c7a10ec2 0x7ec3d3407d818e) (w 0x1d243de877d0282 0x10b403e82a30052 0x1a340de814680fb 0x2a448882b304fe)) (q (w 0x55c08e85b71522 0x211c03b847314d2 0x1b403e810f0232 0x1dfc3df88430b86) (w 0x1e843b08029085a 0xbd4045872f020e 0x1f615386e480db 0xbac0dd822b12f9)))) (q (q (q (w 0x15ac28c832f0ab6 0xfe413e81dd08e2 0x28ac1ea83cf0faa 0x1fac43283cd07a6) (w 0x10b43be848909e2 0x85a03fc7af085e 0x19cc277841906b6 0x100430d87bd0862)) (q (w 0x2a6216848b0c52 0x2b343f5842f0991 0x41e013842d1126 0x2a41a480a109b5) (w 0x10c42a4867309de 0x9c08386e5022e 0xa43a487bd0efa 0x1e44216848b0c36))) (q (q (w 0xd4408d85888143 0xc6c24585fd09b6 0x150443182e50696 0x28ac06887df0036) (w 0x1ef43be87110d86 0x122c30780290e92 0x2a63d780a1085a 0x41e56682a50381)) (q (w 0x2a4083867300f9 0x284013807f0fae 0x1e8417a806d0f5e 0x1b604587610e5e) (w 0x30415982a10f09 0x1134093407d854a 0x21440b806500b6 0x24bc091837d08e6))))) (q (q (q (q (w 0x1f43eb843d0dca 0x1f6214806d1376 0x1f5c152853712f9 0x21a43ee86e50dae) (w 0x1f436183e10faa 0x9c3f58541079a 0x11ca03ec42d03c6 0xacc0de809b066e)) (q (w 0x26ec2f5407f8402 0x25f428983030082 0xab4100891100fe 0x1b403e8357159a) (w 0x247c48182c88083 0x1fe3df877f00fb 0x1e1a04dc4471099 0x8040688485029a))) (q (q (w 0x223c316879103de 0x1ef43be84450892 0x26c2e988430ba2 0x1efc3bf842d0ec2) (w 0xa43a487d504ca 0x1644e140a18d86 0x82c17982e5098a 0x1c0401e835109b6)) (q (w 0x1c94068870b090a 0xf343c886a1153e 0x124428e876706ae 0x1f5413280a10926) (w 0x168c3de877d0e22 0x26c2e9848b0bfa 0x1fc36180270ec2 0x22c03680410f5e)))) (q (q (q (w 0xa43a487bf0efe 0x29fa013c42d0e5e 0x1efc013803d8a5a 0x1b402087af0efe) (w 0x106132824a804f 0x9aa02cc83f0901 0x694282820d0412 0x19c431a865712ae)) (q (w 0x118428d88450366 0x126c02c86c70afe 0x1af435d86a9004e 0x19c36286bf0d66) (w 0x1af4214851c80b3 0x15fc2b4406d8d66 0x2114338806d0d8a 0x1b1435880670afe))) (q (q (w 0xbc28e406d87d6 0x1464045c0bb00ff 0x16431f86c700da 0x1acc47e86c10d62) (w 0xf341f583e90d7a 0x16441f851c80b3 0x16635e86b307d2 0x1f24356406d8532)) (q (w 0x28601486af03de 0x1a1c05088d709f5 0x96c2a289f1097e 0x211424386630ce2) (w 0x245c35f83cd007e 0x16435e86b307c6 0x1b1403686c70afe 0x22c013405987d6)))))) (q (q (q (q (q (w 0x1b1c02c85190a36 0xfac362863f00da 0xe7202cc6b30d7a 0x164248406d904e) (w 0x16602c86bd00da 0x1b601782ff1205 0x16ac53189fb0d55 0x2864b380268117)) (q (w 0x2a62c182b50d89 0x174412681990d7d 0x16043588843041a 0x23cc363802701c2) (w 0x19406386ad054e 0x48c355806302ae 0x1ae41be887d125e 0x3060148a470d5e))) (q (q (w 0xab42d5887d0d55 0x30635c80c10a6a 0xa22054c0a90d8d 0x1b0423a861d0b2e) (w 0xa4357820d0862 0x9c09786b1021e 0x41e35c808102b2 0x2542054c5810151)) (q (w 0x291c118836f0c7e 0x564097810f0052 0x10c405481070d56 0x1aac04086b90d6e) (w 0xc6436041078b56 0x229435886ad0a92 0x2a43538431020e 0x2a606086b70d72)))) (q (q (q (w 0x41e12585990b9d 0x1832085c2b504e5 0xffc13e804f09fa 0xffc24885e50f5a) (w 0x44208cc5e50f5a 0x45c35a887901a2 0x29fc54986e31176 0x1e7c36087c70332)) (q (w 0x13c106803d0232 0x1dec0148747056a 0x4662f287ad0f76 0x4762aa87330a39) (w 0x49e22385330aa9 0x3443e38199020d 0x155408e83cd0222 0xa43a3857904ca))) (q (q (w 0x17943d687bb0ef6 0x155441f8228820f 0x2b5408386c1123e 0x1d7c08c88c70afe) (w 0x17943d687bb0ef6 0xa541498a4a820f 0x1f4c2bf87d114ae 0x2b52083c1070532)) (q (w 0x73408587570b02 0x6643ae410b820e 0x1c842ff85d10496 0x1ac403d826501a2) (w 0xd5c1b583f70d22 0x15542bc84930706 0x1d54014811d0222 0x51e3a8875b024e))))) (q (q (q (q (w 0x23ec0a6c02d0109 0x5e6014815702b2 0x268c20180af01e1 0x123a0d2c02902f2) (w 0xff418681a50402 0x115c22d883f091a 0x4740938555028e 0x1d4401484a3118e)) (q (w 0xad408381cd0eb6 0x15fc3c041478532 0x61415541bb8f06 0x7f409f41c18316) (w 0x245c28e8341074e 0xa540dd81c111fa 0x51c1f583e907c6 0x7f40db82b283c7))) (q (q (w 0x123414a82930556 0x1824295819a83e3 0x2b241bb84d10c22 0x23640688199008e) (w 0x13c52b8a011492 0x7bc21480290af2 0x4441e682b30dea 0x78c0f883ff0052)) (q (w 0x7ce158819b828e 0x15440f9841b09f5 0x51c0f8848d0336 0x1ec204419b8526) (w 0x1f2a0f8c3570f9a 0x7c42bf82150812 0x2164493802710ae 0xd5c1b583a30c86)))) (q (q (q (w 0x18fc24983830e12 0xa540e082ab04f2 0xa408883cd0376 0x7ce2b985cc83e3) (w 0x23640cc849b0496 0x82e524840b01a2 0xa42bc804f052a 0x96c0f8827b07fe)) (q (w 0x4440cd8293020e 0x66e0a3802903c6 0x2924467823b11b1 0xffc52b89f11402) (w 0x78c0888293079a 0xacc0f786f50052 0x7f415541e38336 0x66c15986f503c6))) (q (q (w 0xe920cdc1470526 0x119c013837700f6 0x245c214885910ae 0x12441ab836b06ca) (w 0x295c0dd863f092a 0xa5409f41e3830a 0x9dc13e820a842b 0x82e014857904b6)) (q (w 0x1ec00e895f0c4d 0xa4c25088cf11b2 0x82c15989f103de 0x13c27e82950052) (w 0x51c08381e3042a 0x17741ce41e38336 0x8540e0839c842b 0x78c0888491104e))))))) (q (q (q (w 0x66c0a38029052a 0xba4011863a8337 0x1a4403c803b033a 0x98410789f1039e) (w 0x92c126825b04ba 0x1d642bc80d103e6 0x8e0cc81cd0e9e 0x125c03d83570c4d)) (q (w 0x27c40f7801d0d22 0x1ac41fc827d07fe 0x216c02784fd0046 0x85200ec1cd0eba) (w 0x4441f5851d104e 0x216c02785fb003a 0x66c25187510eb6 0x41c0e68029028e))) (w 0x3b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,507950),(13,12618009843415447429145),(14,123703715553323),(19,1982578),(20,183),(21,7932933201199121899654),(23,133605495619799),(25,14362001441),(26,76171477315281166639186055),(27,9298095874035783401641),(28,13651153627726985224245),(30,1121521666642108610),(31,1531967),(32,93696215411453014768295958),(33,623968933220035436399846473760),(35,136904298946689),(36,524949448326766572244862992529),(37,9335065932722246852761),(38,7140032168157253376597763792961568),(39,136904298209394),(41,8265105217604838694970),(42,118207567044679),(43,174243681686432774924282416069688022024206),(44,123709487775768),(51,516155),(52,386577386038278509654456906192164514570246),(53,1504258906229702670),(54,73450656270317760542286018),(55,792728652374745227),(58,576519580135317530),(62,1026944424797028505),(63,8966144564247572177090),(69,968360241749172248),(70,114910240563337),(74,7674746338161263214731),(76,5111697105610750441275393653063712),(77,16980386011),(80,1017933926738837618),(81,981870487519322139),(82,282280555386464868729455443995),(84,67707778701016043375304728),(89,5719179796615808532619),(93,1099011914909573335),(94,1094495120471548039),(95,68010047157495888950247560),(96,8265127751547974066200),(108,1540279456911474758),(110,10268172335),(112,8929066404872709161106),(114,8929215044004330766538),(115,1026944424595701917),(117,8412728721890614984857),(119,12987084341976047943712),(127,8154397726069675401352),(133,1008908579769802795),(136,14362787926),(140,1121467232829268015),(142,1139536065151557826),(146,1094495670428213395),(147,1139536065151590594),(148,1094498968694907027),(154,14698373267),(155,8929210537654111821963),(159,1116995523469181057),(160,29245612303305374038459724693263040534),(162,4722848400468722704410),(164,12987084341976316444704),(165,995414277253963912),(166,83022792745098),(169,1026944423119003801),(183,203417369329699),(184,12618554794363924963350),(185,873792345753075846),(186,873796743799586950),(187,124804368777350),(188,117658080182416),(189,873791246241448070),(190,873793445264703622),(191,873797843311214726),(198,107214464712872),(199,138553095848011),(201,2089335797133173826439968242941962),(202,13208413748962376736809),(207,846853145309220565352855535686),(208,1384601),(210,8043744288722673402000),(211,183624683593798),(212,891425031574011810672575963208),(215,11544125594),(216,74961665921321318558793817),(217,28186771518),(218,8929210537651897254026),(219,1135028616092393641),(220,123709555024025),(221,138555109695617),(224,1135043460908548225),(231,2170465435547780508135207559380998),(233,11544125578),(235,1414190210337841178),(248,343045836488262223594174797851205842247727),(252,1026919683100909713),(255,15369650290),(261,5050778081113810456729980198641711),(265,11289920813158069854226),(266,9187491980134047211720),(268,1135043461982658740),(269,16308986037),(270,12765628834750780629021),(271,7932780074412939157537),(273,837769598330101906),(274,1089973376620331187),(275,1089971177462849682),(279,1630361895557636173),(280,4722780864068645797914),(282,4722830383870988599310),(283,1103507265045233832),(288,1932103070188789786),(290,1099011914439549075),(292,1504322136671125518),(295,172627285327898),(296,9298167937122211668057),(298,8043618171440365453455),(299,981886983818363026),(300,810740302440759320),(308,247615514018863101733507317766),(310,1540287703315832914),(311,9150593984536695742522),(312,98967322075238),(322,172627285393450),(323,9187505488733838868674),(324,1414180314733232157),(325,1094495120403849351),(327,12550758542),(333,104580126996799920915529754),(334,1008927827197239452),(341,9298276004824792498305),(342,14698029195),(346,2072825),(348,102814740168732),(349,2028471242300489109506482273075206),(351,14497276099),(355,14794739153262386675778),(356,1026944424864137369),(368,38689869442725882091987006),(374,118761685926088),(382,9150598488137263153233),(383,1094495120404390089),(384,8966144560948835467414),(385,936845491127386257),(387,70372704010266),(388,819734300173066256),(389,53198934853679317580349574),(395,133605160050835),(397,247615514129579596624601300998),(399,1117015867454570701),(400,120410617364618),(401,1008923974476578905),(403,1630361895557537869),(404,9187505488733100589209),(408,68009751991583457846370444),(409,7896044216647773003834),(410,16712007861),(411,1794195),(412,32644945142695013541863453),(414,194069171617862),(422,11142112669538808283153),(423,1753174),(424,183623811153934),(425,183623811121166),(426,183623408467982),(432,8412728724089973784721),(433,1026937277300359313),(434,8412728729038447321282),(436,1414189110826254383),(442,4722803380416172728337),(445,55616786497414924738887814),(446,14698127495),(447,916177787583101432530488442964),(449,1026944424864284866),(451,1094492921246458006),(452,1094498968963555482),(454,9150292205975515480184),(457,8966135553199758000274),(459,828755250638954631),(468,66498705311953524133896332),(470,12618392685118304739410),(472,133055739748507),(475,1558296054712582170),(476,1540279456911474710),(477,1540279456911376406),(478,1932092074401251350),(483,972895727079022663),(488,1558296054712647706),(493,14161502355),(495,12987070831177367224352),(499,4612208495364301094974),(506,9187568543526735708344),(508,16711549081),(509,1089990971020664967),(510,8412728726838417309849),(513,10067509382),(514,1026922431410020487),(515,1117015867454570648),(517,819754099772031030),(518,1558296054712647754),(521,12987084341976316379168),(522,12987084341976316444752),(523,12765664862997775466522),(524,4722803382616941117472),(525,1941725),(526,15101296841),(528,8117553796209653702795),(530,120960977617035),(533,7140032177224344669734709418975264),(540,122408351372412926619615298),(544,2515266406971510306941989988876316),(549,9335079443522806939842),(552,1026942225639678146),(558,9335079443521531822237),(559,10066550799),(560,4612231017210124419128),(561,8965991420965225054342),(562,1135030266232520860),(563,133605831188693),(566,563013731606028350),(567,63),(568,1711436585662947419),(570,1558304301117038618),(571,38689869460746877603864623),(573,7379494858986439647366),(574,1089990971155439762),(577,4722645736836559159318),(579,4722911482202137542712),(580,27918336062),(581,28723642430),(588,1135044009792184435),(590,9150648038179061760169),(591,194621209395299),(592,102816552386614),(593,837769589873303595),(594,1666464917665529957),(595,1693423836756484184),(602,13318999609771288756258),(605,13208337187767973240879),(610,1621353597059530792),(611,1621361843598065704),(615,136355079848104),(616,12618090910408166268950),(617,7708172342585058639872490431930394),(618,316944992623153168144899891214),(621,21269676336945844846341055246007189518),(624,9187505493131415617730),(626,127557308907629),(627,133605830647955),(628,37480722140563735033741346),(629,67707889381477186628796509),(630,1008905284121591904),(631,12765583798204147130397),(632,4612122917624927993888),(634,38689869393186286123597850),(635,10268778631),(636,9335034388280784339082),(639,13208337187768711651403),(643,4722888963653842223154),(645,7140032177226632102037444595818528),(649,114360820310152),(654,1026944424864309442),(656,12618090910408166268998),(657,7708172398800220013494626989596701),(659,14757935755252007075892),(660,13724936101522781667380),(664,9335169527061367455961),(666,702645114417979425),(668,9335169527061367455956),(669,21436154476303134535663187721095340074),(670,1135043461982617780),(672,4722803380417380991008),(676,38689020838445948128845853),(677,9150598488137800417432),(679,9335079445721628819601),(681,14497112150),(682,1139536065151566018),(686,16617195862012337758505639367315480582),(688,139103322202320),(689,152227352245898735853438927594917568786319055415146388936003821640),(690,12765561280206010277917),(694,4464548963385447268384),(696,38689869460746876463071270),(699,4722888963654916128830),(701,11437499272096421175318),(702,136904567431383),(706,14351864145614343323654),(707,1013429227600052344),(709,14315123789751604543522),(710,15089887040847405711394),(711,819741454247182390),(712,66498447057536491931697290),(713,3481903),(714,107212048482320),(715,3547451),(717,10537255051),(719,12323244746403310125070),(720,2892057),(721,3514649),(722,247615514129579597174290006026),(725,14429593735),(727,8412728725738234290321),(728,11585393047879471718426),(729,1089990971021205705),(730,8929215044004330766540),(732,9150404798711757217846),(735,67704568697298251298619418),(737,3547439),(738,3186995),(739,15101264077),(741,102266796662930),(744,3547447),(746,37783396502000237560561704),(747,1932092624492707862),(750,16711983320),(751,13872496542762679066649),(752,80273610948709),(753,3285347),(754,8657911905),(755,14942313105852063088706),(756,80273610948710),(758,702641815480746012),(759,15052993570294320398402),(760,1116972981198831736),(761,16711360657),(762,8276094666767776804783863443767328),(763,5571493205101207019570),(764,91280762389425426790735886),(765,102262299713594),(766,3514703),(768,3187027),(770,120960977617053),(771,563016481593065534),(773,3449175),(775,3514711),(777,11585037213481465929757),(778,3416411),(779,101716369547318),(780,576519580135342127),(781,3514715),(783,68917073739274110926790801),(784,80273610948714),(786,8412728729037172129949),(788,3514721),(789,963870386017124486),(790,76171477058551796005568664),(791,133603750527158),(792,120410617757883),(793,9187505493131415535773),(794,3449191),(795,3481959),(796,11812544665),(798,8929206035155875692742),(799,227),(801,133605831155925),(802,3416427),(803,3481963),(804,12766281925968196763674),(805,32947139672586426409041964),(806,136348099911786),(807,16645005533),(808,10335993871),(809,8412728728488557338818),(810,12618090917005437362198),(811,3449203),(812,8965694149300729634845),(813,12214329398),(814,968380584526274698),(816,684613670927802423),(818,3121529),(819,14698127510),(820,68917073748282959448973457),(821,1117016417277444269),(822,931039717589282765552942252104),(823,118761685377159),(827,4612122917624391122976),(828,4722830383871055749134),(829,100954603745421208274419759),(830,11812544649),(831,38689205305888334693007386),(832,1139547060200341633),(833,576523978181894170),(834,1585333595798052896),(838,4624926718783162830414067023356047),(842,96768567222326),(853,684627416971264024),(858,9187505493132288123080),(868,136899734937702),(869,1630361895557619754),(870,5387097863744825712655),(873,9187491977384999534737),(875,4612122911575868964893),(885,4612167953619255377949),(886,6789199049178161004692),(888,101715093700662),(892,133605831123122),(893,12765583798203610259485),(894,950361788171845811),(895,1261591),(896,4722762847470307754006),(897,981864992377716826),(898,1008886590141939808),(899,1026919683100868776),(900,1117016417008984216),(901,4722830402015614976022),(903,109415830275254040306040874),(905,1117015867520983130),(906,4722848418613416312894),(907,1135006073687965820),(909,1504255606821888014),(911,136901614207082),(912,1504261105521393678),(913,3948017612971301003293),(914,4722911475605067776056),(915,1094496219915960474),(917,8080376546100734115868),(918,9150269686871960772624),(920,68917073748281861346967709),(921,76472970819354333613318338),(925,1117015862554927120),(937,38689205310390284046303249),(947,15101296785),(949,4612122915973915475997),(952,11437499272096421175334),(954,123709823754443),(964,9150679559528901173402),(966,5608458770086332391440),(969,4442229027421021012352150330933270),(972,136904298914000),(1005,1094495120471548102),(1008,2941231),(1009,3449209),(1010,8412692696941886718105),(1011,76171477310752275358351477),(1012,38690090862199910749888537),(1013,4722803382616404246560),(1014,8412728728488691384507),(1015,136905573728361),(1016,1540347077950373975),(1017,1558330689396105290),(1018,8264848490437457002592),(1019,11142297321521979711530),(1020,106390195037559124419862560),(1021,120960977567827),(1022,986368592474849386),(1023,8965991420966902775942),(1024,11342651537),(1025,120406792085610),(1026,1135043461982617785),(1027,9298167934925336166493),(1028,1139547061408719053),(1029,8412728728488691384474),(1030,10537107514),(1031,963869287847886934),(1032,1121520012542247048),(1033,123708548259985),(1034,14429659278),(1035,14429667481),(1036,3947868971642804027406),(1037,84672663699510),(1038,8264843959346414444571),(1039,1135009373095297180),(1040,3481935),(1041,125909182128248),(1042,133605092409491),(1044,83568722763800),(1045,3449143),(1046,3383643),(1047,3416379),(1048,100066833702966),(1049,1134987379708313724),(1050,837749804301860922),(1051,837755852756664378),(1052,16711524505),(1053,1135009373028253852),(1054,1135026959979126877),(1055,9335079445721964413122),(1056,1062963874759049385),(1057,28992077886),(1058,27717009470),(1060,1204366),(1061,124806650757288),(1063,14765744323),(1064,16980418780),(1065,27717009467),(1066,819735405792378934),(1067,1135043460169998426),(1068,1135043455203942416),(1069,1135043458022514746),(1070,4722830386070548766731),(1071,76472970792326687528386754),(1072,9150593984536427307062),(1075,102816753590396),(1076,16711876777),(1077,14315123807345938333762),(1078,12550611091),(1079,16309330098),(1080,6863008549519725232191),(1081,102814740168794),(1082,14430003350),(1083,120410617782426),(1085,100063276458038),(1086,14698602643),(1087,8412728721890346549405),(1088,235850210787342),(1089,1121529913046163637),(1091,1117015865105063990),(1092,12483739711),(1094,954862087452139666),(1095,8412728727938667217090),(1096,1135028616763613340),(1098,136354475286630),(1100,1089973926376145075),(1101,16711983288),(1102,12618090917005437370455),(1103,1135030266030686301),(1104,221199),(1105,1116994424628682904),(1106,14429937811),(1107,981884780365078567),(1109,2028404386284037923462673126735878),(1110,11474154062865580212238),(1113,5387070839942736633895),(1114,93697432896561880404115471),(1115,3416435),(1116,91277847263391892178780174),(1117,1135030815786868892),(1123,136351925076011),(1124,15369437304),(1126,120960977617083),(1127,810742502202146832),(1128,2454431560583041301546289728946210),(1129,13208332681418425950255),(1130,29922832695026112912244742),(1132,98967590600806),(1133,11476877451),(1134,118211594018951),(1135,1414193508872806426),(1136,13355929156955450859567),(1140,118211594076303),(1141,14698438810),(1143,15975159617400802197518),(1145,1094495120404332698),(1148,123709823754385),(1149,963870386017198219),(1150,8412728726839155589314),(1151,9187505493132019597506),(1153,8412728729038447247554),(1157,963870386151424146),(1160,1482928),(1162,16711549097),(1163,1026944424327389378),(1164,9298280542513307254996),(1166,10335953035),(1170,1121520016703504534),(1174,12765709902292852490266),(1175,14698127502),(1179,12349415569),(1183,8265109701964690702432),(1184,873796744135131270),(1185,120956816359563),(1188,515044718053547159299254501514),(1192,8966135548799832473746),(1194,9150593986187239162008),(1198,188431),(1200,9298276039463033012434),(1202,100061397180470),(1204,1094498968963571893),(1205,1008906378531954727),(1208,12483739827),(1210,1139544312227045589),(1211,73450582456316567458594962),(1212,466993),(1213,15101239504),(1215,102816283836554),(1216,1228827),(1220,981902926401323098),(1224,981868841540862042),(1225,8117522241875204046988),(1226,123708816728209),(1233,981886983818403975),(1235,1228815),(1237,878300895263424657),(1238,53199082445646305766228104),(1240,118761685926041),(1243,120409074057386),(1245,14698094739),(1246,2028466291749552949036331521163270),(1247,247615514129584100224161562642),(1254,138555109933185),(1255,136903694680181),(1256,837768498281513018),(1257,9298276039463032791218),(1258,8265123232005697019962),(1262,1711436585998639196),(1263,1135026963334570077),(1264,1008891537675518010),(1265,282280555275775397087943393298),(1266,9150404784419448447030),(1267,9150287705671201398812),(1268,125355601141899),(1271,120960977617100),(1272,1507473),(1275,1914089222441812010),(1276,13651108582381641228307),(1277,14429692051),(1279,968374534997622918),(1280,100067639173174),(1282,118209782104209),(1285,819754100107386934),(1287,9298248963432396005392),(1288,9150548930945954291766),(1290,9298172442927037055132),(1292,74959009283906837427200087),(1293,84122774093878),(1294,1117015867252736089),(1295,10268844167),(1298,8412728725739174199490),(1302,68917073748282960992985282),(1303,12322888965331752443921),(1304,9298276039463032750258),(1306,13208386729564038815782),(1309,702640713217220636),(1312,601692661014597148005957615642),(1316,810742502202212376),(1317,98967590600810),(1319,837748699420811279),(1323,2039977),(1324,58277807644711),(1326,138555110088899),(1329,10537279627),(1330,963229180482502800010052812884),(1333,8412728714190879137937),(1336,28455206974),(1338,136905506881717),(1342,123709823844497),(1343,1121521666642116802),(1344,8412728728487013326993),(1346,4422095188154644224748008728879250),(1348,4722645732437975711782),(1352,9187505493130475708561),(1353,9187505493132287951005),(1354,623987672972052396215984635936),(1356,13208332681419566800943),(1360,9298140877039728304144),(1361,123314123386407213708361757),(1365,107213927809181),(1367,810742502202245148),(1368,108203104088588605979025455),(1369,8322482282),(1375,73450656238788712510881960),(1376,133605830860978),(1377,94909827406695933970153519),(1380,981883686357368922),(1381,9150422813660022513722),(1385,54408008319310178454085665),(1387,16711491729),(1390,76170370100764090078830625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577036 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8e27685810e2d 0xad452b803b8526 0xa644e64079852a 0x7600e810b00f2) (w 0x41e3d585810f99 0xea085c8e902b9 0x17943d6403b852a 0x1fdc3f08ab0828f)) (q (w 0x1cfc2c0874c8337 0x1fbc0cd419d8052 0x7ce259823683c7 0x85e3a6857f0e95) (w 0x1b4c1b083ff0661 0x8de14c89708453 0x13f4112c8990449 0x8ee1198029009e))) (q (q (w 0xa4155829512e1 0x1642129c23b0466 0x119c16a864314fa 0x2d405c80ad12c2) (w 0xa42e582a90016 0x2b631f81810466 0x1fa05cc029042d 0x56401680f10f12)) (q (w 0xa34110863902ae 0x6140dd8029015a 0x89411d82530c7e 0x2362056c2330052) (w 0x292c0f9804f03c6 0x7740fe8a010556 0xa405681ef0562 0xa411b8233003a)))) (q (q (q (w 0x1d5c2c18762815b 0x1d5c2c0876483c7 0x66445a881883e7 0xa142ec882b112a) (w 0x172c44381e3016a 0xa42bc8299056a 0x194440c42178406 0x172c0f980b1016a)) (q (w 0x66403c82030052 0x85c4e6819d020e 0x1e600e80ad028e 0x1dc2056ca571399) (w 0x164c41587f712f2 0x83414285db0bb2 0x257412542178332 0x17642c9882b03da))) (q (q (w 0x92a112c5790bb6 0x5640638077115a 0x894127810f02ae 0x6642bc82b304b6) (w 0x674056803b03e6 0x2b040114225803a 0x85c013822503ba 0x18fc0ce8079003a)) (q (w 0x41c056803b03e6 0xee4e980268047 0x2e442d80ad842e 0x1e400e82b307f2) (w 0x2b405c41078c7e 0x2b631f8079003a 0x1b3c0cec6eb0e79 0x1ce43a68831007a))))) (q (q (q (q (w 0x9ec08c82170e86 0x7401480ad009e 0x1ad40d240ad8046 0x27441518a7f1176) (w 0x1d443ad827b007a 0x8c11c80ad10b6 0x2492083c2b3020e 0x344281811106de)) (q (w 0x1364125855f018e 0x16f432288b71056 0xd3401485790b76 0x233c524849b0332) (w 0x9ec38f84a10e2e 0xa42bc804f04fa 0xacc12d8293052a 0x7ce00e8023020e))) (q (q (w 0xfec45d82fd0491 0x100c0ab815b0266 0x20ac2fe824b018e 0x274c0f685bd0b82) (w 0x21640cc863900f6 0x96c0f980b9027e 0x41c14b82950566 0x1e400e85790c7e)) (q (w 0x15fc3e541078046 0x295c46c413f8f9a 0x7ce14a8293027e 0xa8c27d84cb11b1) (w 0x1c8437084df06ae 0x244403d86eb11c2 0xa142ed88210c8e 0x1f1c01e820d0f3a)))) (q (q (q (w 0x1a743ae87450ef2 0xa402787b70f9a 0x8c08381f3003a 0x1f32083c107027e) (w 0x896159880d015a 0xaa428e81f1092d 0x7c60118181036e 0xaac13f807d0cd5)) (q (w 0x8ce011802903e2 0xfe452b83030e2d 0x244415982250466 0x41c1b587c50f06) (w 0x1e6408842258046 0x292c02782b30416 0x8c1b580290556 0xc441fc84ce8417))) (q (q (w 0x784181851309f6 0x41c488836b0416 0x6ec0f8420b8046 0x24441b582b314ae) (w 0x82c0c28023020e 0x1f2c0568762820f 0x8942bf82b314ae 0x2b608382970416)) (q (w 0x1b8203fc07f0221 0x1f1c3ae829f0dd6 0x7dc0fe88d90f9a 0xa4c083c01d015a) (w 0x1de43db803d114e 0x8c0fb81fd11b2 0x1b3a0f8c0ad0052 0xa4c14f87350dd6)))))) (q (q (q (q (q (w 0x28043a6803d114e 0x6643a187390e8e 0x8c00e80ad03e2 0xf438741f18052) (w 0x1d0c39c874710f6 0x1d7a105c04f0052 0x46652581190526 0xa4c112c6cb1591)) (q (w 0x157c29d4047808e 0x11c19a871713a2 0x126c0cd84d9097e 0x79c2dd8645009e) (w 0x7cc08340478af2 0x1de43db803d0f3a 0x19141058119008e 0x15e40f881e70b76))) (q (q (w 0x8c0f781f703fa 0x1f4a023c01d015a 0x1fc013404f8c9a 0x1b2c1aa849b05c6) (w 0x1fe014840f0632 0x14741ab806b0221 0x9a083c0290926 0xdbc24d81198a2e)) (q (w 0xf34088826d1532 0xd942228495144a 0x1ec03f8857020e 0x191430586350bfa) (w 0x1fdc2dd85bd0b82 0x1e4014863f027e 0x6ec00e802303de 0x21640fb81c10172)))) (q (q (q (w 0x11c02780ad0402 0x1dbc2c187808047 0xc4c4798712808f 0xd44390810f0222) (w 0x20bc2fe824f00d6 0x1ec0f685bb0b82 0x15e41ab83630e76 0xa44438199008e)) (q (w 0x11c24e84fa808f 0x7f40c280790df2 0xa640f188950c7e 0x8c15a801d028e) (w 0xa410b8886808f 0x13c0238026809f 0x7414c81e3112a 0x143a023c023056a))) (q (q (w 0x8c02380790ade 0x126c44a404f8c7e 0xa142ed864709b2 0x221c14c81e3041a) (w 0x13c0138029056a 0x51c00e804709be 0x8c15a86810046 0x11e09c8158803b)) (q (w 0x1b5414c87230ea1 0x13e011877b0eda 0x49c28e83f70349 0x21443b384910706) (w 0x1c8c5644079831a 0x2abc03c8429088e 0xa941508a4b13a2 0x740118299054e))))) (q (q (q (q (w 0x20fc48b884080f3 0x111c229841b009e 0x7f40c2801d0852 0x13e01182a700f2) (w 0x1d9c31c851d0349 0x7403fc1fd030a 0x13c153829900f2 0xc6419c40ad8046)) (q (w 0x1dec3b687510daa 0xa642ba84df015a 0x2b60278023054e 0xa4166862f0a71) (w 0x2b42b7807f056a 0xa9c14c8079003a 0x49a03fc04f0046 0x74027807f109e))) (q (q (w 0x7603c81850046 0x1372011c849008d 0x9a023c1d1063a 0x143c013404f9462) (w 0x15e400e801880f3 0x9a03fc70b003b 0xbc54040ad904a 0x1aaa05cc3ed0c3e)) (q (w 0x74245410782ca 0x51e4df8350827f 0xc220c6c01d0bed 0xe2c013419b80f6) (w 0x6ee2978026834b 0x9a0e0c50d004d 0x145401341d18a22 0x79e3ff802683c7)))) (q (q (q (w 0x3ba0f8c4fd044d 0x740a440ef803a 0x7ce00e85468293 0x9a105c01d0a89) (w 0x742b54227871e 0x8de00e85668467 0x105211dc01d0825 0x742b44249803a)) (q (w 0x886110802684a7 0x246212ec8f3004d 0x7420c426189fa 0x9ae1c4802684c7) (w 0x120a136c961004d 0x25d40134273803a 0xa1627e863c84f7 0x121a155c01d1089))) (q (q (w 0x7433642b1803a 0xbae00e884285cb 0x12220d9c01d0365 0x7453842f1803a) (w 0xbf600e871485eb 0x9a186c467004d 0x7429143118df2 0xcbe3ed8026863b)) (q (w 0x392198c4fd0b69 0x13f42d940e589fa 0xb8600e82e0866b 0x214a19cc4fd0a61) (w 0x4940134341803a 0xd264bb8026824b 0x15021a6c969004d 0x220c0134351803a))))))) (q (q (q (q (q (q (w 0x38627e80e086cb 0x15221c0c4fd0761 0x742b84389803a 0xe3e00e85768717) (w 0x9a1c8c4fd141d 0x2ec01340bd817a 0xe5600e87ea8177 0x9a1cec4fd0fcd)) (q (w 0x2544013439f94ba 0xc1e00e8306874b 0xe9e00e8a41004d 0x9a17fc2ff004d) (w 0x7426943018602 0xf4e00e86188763 0x2a221c9c393004d 0x7425343ff803a))) (q (q (w 0x102600e86788803 0x10aa209c01d0cfd 0x7423b4415803a 0x106e00e86828833) (w 0x1c92215c01d0a15 0x13f409b442d803a 0x113627e8808826f 0x9a1fdc4fd07f5)) (q (w 0x743a9445389ce 0xbe017802688cf 0x8c211ac01d0469 0x18bc0134231803a) (w 0xc5e18b802688e7 0x11de013801d0cb1 0x13d2231c463004d 0x13f40da4481803a)))) (q (q (q (w 0x120e55f8026836b 0xfd2242c01d0bf1 0x29d401343f589fa 0x86e10d8026890f) (w 0x1e4a244c01d0ff1 0x74380448b803a 0x13600e804c891b 0x11f204cc01d0131)) (q (w 0x74021447d89fa 0x123e00e85068087 0x9a24bc86f004d 0x740a2449d8e4e) (w 0x129e00e87e8828b 0x9a264c01d0be9 0x91401341298252 0x132e00e885c848b))) (q (q (w 0x1d20a0c01d0281 0x742df4075803a 0x15e00e8056899b 0x1292267c01d09a9) (w 0xe1c01344a589fa 0x134e00e84da870f 0xdd201ac035004d 0xa2c013401d803a)) (q (w 0x1b603680268517 0x2a02013c0b9004d 0x20ac0d940b98cd2 0x4fa26ac24d06eb) (w 0x90623784330482 0x215226dc1a50641 0xec412744dd93fe 0x9ca1d8c1170866))))) (q (q (q (q (w 0x126c4fb44e7841a 0xf543d144f385ea 0x2ac439a44f58f2e 0x1fd227ec75f0eba) (w 0x275413145038b56 0x8340a245078eae 0x163c2d5868e8a17 0x1cfc32d829d003a)) (q (w 0x14360b08262853b 0x1abc14e81230d9e 0x196c1f483f10e7e 0x1aba14ec3cd0852) (w 0x181c3a583f30a1a 0x240c3a686cf0e7e 0x1ce43a1844b0246 0x1d1a1f4c3cd0852))) (q (q (w 0x4fc30d844b88ea 0xfa439e8429021e 0x143e303874c87d3 0x196c1f445118e96) (w 0xf1414e8381078a 0xa9434a429d8702 0x58c34783e98402 0x101c23582630a2b)) (q (w 0xf34214865b0e7e 0x158422786cf0756 0x1cf409186070e9a 0x196c14e81110902) (w 0x1ce42288429021e 0xaca14ec74b0e86 0x1abc34782010202 0x196c131816102c6)))) (q (q (q (w 0xff45424101879a 0x1cfc22384570e66 0x1b3c14e80af0202 0x1d3421487430e72) (w 0x196c214874b0c0e 0x40608b8480815f 0x98c0b0881b0d5d 0x181c3a687330e7e)) (q (w 0x1ce43a1874b015e 0x196c1da83cd0852 0x143439f40af8d9e 0xa761f983eb0d5e) (w 0x196c1e68429015e 0x1dac3a640af8d9e 0xf34214829c8757 0x5843b5429d8d9e))) (q (q (w 0x1d2c14c850e889f 0xeaa14ec429053a 0x1abc39f81610532 0x1b3c1e683f307d6) (w 0xfec0ad43ab8cb6 0x1d0c329445781da 0xa7632d829d0e72 0x1b3c286c43d0c0d)) (q (w 0x145e3a5865b0a1f 0x1cfc28b82990e99 0x2bc14ec3ab053a 0x2be39c87430ca6) (w 0x13fa1d5c2cf12a9 0x135c0e4851f11a2 0x1d1443d84f306fe 0x6cc32b86350dde)))))) (q (q (q (q (q (w 0xb1c30182f50c8e 0xd441da87370e82 0x13ce3a382ef079a 0xc4c3a3887b09ad) (w 0x13cc16d838510be 0x1cf419c84df0756 0x10a4218843b086e 0x113c13186470e9a)) (q (w 0x1ce43a1874b05ea 0xa7439a865b079a 0x2bc39f816101e6 0xad43a643398d9e) (w 0x1cfc32d83cd089e 0xce619c86cf015e 0x1cf2279c5150291 0x1d342798431089a))) (q (q (w 0x1d2c1a086230a1a 0xce435787e507e6 0xa7439a80af0e7e 0x1b3c1e687390e86) (w 0xe8c19840af8cb6 0x11e4057831f13de 0x1b3c218873d0852 0x1d1443d81a8853b)) (q (w 0x196c3a081b30c6a 0x190429f80af0222 0x1cdc3a0835b0bce 0x3bc14e84370876) (w 0x188a0d4c6cf079a 0x6a632d81a90556 0xa764dd82ad10a9 0x58c357868f143e)))) (q (q (q (w 0x6a419cc1610663 0x6a636784310e7a 0x1b3c1e6833904c5 0x1cd21a0c1a90cb6) (w 0xd0439e81010532 0x44432d86cf0352 0x45c14d4101815e 0x4fc30d82990e6a)) (q (w 0x44432d86cf0e7a 0xe8c07241a9815e 0x1d0c09340e5883e 0x40439f81a90e72) (w 0x11143ba80e48203 0x1cf43a1873911fe 0x196c09f860f09a2 0x3960578111079a))) (q (q (w 0x1cfc22783310ed5 0xf34268873d01ca 0x1d3409f860f0d9e 0x196c05781110202) (w 0x58c2f9868e81cb 0x1cfc227876b0d5e 0x49e3a686cf079a 0x1fb408785b10031)) (q (w 0x6a639c874302ae 0xa6e1758597088a 0x1cf421989810901 0x31c09388ff0536) (w 0x1b3c39c874301ca 0x2bc08881010e9a 0x6a439e40e58cb6 0x1b3c4ee84290866))))) (q (q (q (q (w 0xaac17585970ce2 0x4043a680e50e96 0x1cf2093c0c70cb6 0x277421981a980fa) (w 0x1d3214dc7390e86 0x1d2c32d81010a1e 0x19c414d433181ca 0xcc439f86cf0556)) (q (w 0x196c080874d0e96 0x45415d429b81ca 0x163426281d705d2 0x190414d86af04ce) (w 0x23342f785e70e6a 0x277411b8429087e 0x1b3c39b86ef0e82 0x6b417585970ce2))) (q (q (w 0xbcc268873d08c2 0x198c3a5820b091a 0xdbc07289e50556 0x1cfc09383b906e6) (w 0x1d3409f860f0662 0x4441e6865b0202 0x1ce40a980af815e 0xcfc4c940e58e86)) (q (w 0x1a342c8410185b6 0xb541f183af11f6 0x124c0ac81570202 0x49e0918449083a) (w 0x77c02d808900e5 0x105a039c14f02aa 0x32c039810f137a 0x3641dc801f018e)))) (q (q (q (w 0x4fc1bb860f0c36 0xe641f183af0222 0xf34377874105aa 0x49c39e86af0cb6) (w 0x124c3a1873901ca 0x182c0d9401f815e 0x7c1c1407389a2 0x144200fc7430e72)) (q (w 0x10a4228845b0c66 0x196c39c8743003e 0x2b5c418401f815e 0x1b3c0b0873e8113) (w 0x1ce43a1845d107e 0x27ec53188548197 0xa9c36740d98b56 0x102a0a7c16101cb))) (q (q (w 0xa941b080490542 0x116c367815f0d1e 0xb3c168814f0e7e 0x1ce43a186af0196) (w 0xa84152840a8197 0x1a3c0b1873f0096 0x394065873907d2 0x5843b3873e8097)) (q (w 0x1abc02586cf0197 0x1cfa0a7c2a707d2 0x57c0b186af0592 0x53c34782a70d9e) (w 0x12e39c87430096 0xb5439c87430705 0x1cd418e8476829f 0x1a3c30b89370942)))))))) (q (q (q (q (q (q (q (w 0x1cfc0b086af02c6 0x4fc30d82ab0ce2 0x12c3a682eb0b2e 0xc4c37d41558cb6) (w 0xa540f08735068a 0x4fc30d815500e2 0x1cfc0b1868f0cb6 0x1a3c50f829d0e7a)) (q (w 0x1cfc0b086af02c6 0x11da038c6cf029e 0xacc3a586f10a1a 0x12c3a6865b07f2) (w 0x1a3c50f829d0e7a 0x1cfc0b086af02c6 0x1a3c1b18070835b 0xb540a7873f02c6))) (q (q (w 0x1c636787390e86 0x1b3a0a7c1f502a9 0x1cf4367814f035a 0x1d0c5408a1f053a) (w 0x32c357414f8e72 0x1242065c6cf029e 0x58c357873f07fa 0x1d0c065868f02be)) (q (w 0x1c603886cf0e72 0x12c39f833908c9 0x2042065c6cf00e2 0x4320a7c3f90122) (w 0x2460fa80910c2e 0x159429280a70425 0x94c3038117060e 0x1d2c04882b30de2)))) (q (q (q (w 0x4fc338861b029e 0xff416d83b30556 0x204c214865b01d6 0x1d0c39c80b90e7a) (w 0x16b42e2804b0e9a 0x11e404380f302ce 0xacc081809c8123 0xcec1a185c70402)) (q (w 0x32c36780710122 0x80448a82288123 0x171c00f802f0e12 0x1d0c16a84450686) (w 0x24406580710e72 0x1d0c1b584e0813b 0x29e04e80cb0e72 0x12c234836b12f5))) (q (q (w 0x2e604e80cb00e2 0x240c22183670091 0x29c451827f0172 0x1ce43a182b31222) (w 0x27404880cb00e2 0x9043a340498402 0x4c439e874d021e 0x57c357815b1436)) (q (w 0x12c0ac80490d1e 0x16941dd40918d9e 0x14420180c70772 0x14637787410006) (w 0x55c08784290895 0x183c30d80511436 0xfb439e8111027e 0x12541928445079a))))) (q (q (q (q (w 0x196c39c874301d6 0x124347815f0d5e 0x14636780710196 0xd4c19582df0c95) (w 0x165c11983b10712 0x1cd433885fd0c36 0xa54155813f05d6 0x103c50a83990e32)) (q (w 0x12c3a6865b0e6e 0x7541ab80770852 0x6e4046814b0c2e 0x1ce402884510122) (w 0x57c35781110e86 0x1c406580490d1e 0x1ce406581a90d9e 0x1a3c0af86af0e86))) (q (q (w 0x206a04ec6cf0092 0x2741da80df017e 0x6e4046814b04ea 0x1abc048805108a2) (w 0x1d0c024868f02be 0x32c36780710e72 0x20404188548093 0x1240d0883080a3)) (q (w 0x1ce43a1887e80e3 0x24610181d0811b 0x1241b5841d0119 0xc3c50580fe811b) (w 0x1d0c046862508a2 0xda046c0490e72 0x1d0c312845908a2 0xde024804b0e72)))) (q (q (q (w 0x43c12784a30e31 0xbac4a185970b22 0x196c1af8383075e 0xdc24982970e6a) (w 0x1ce402488310546 0x39a01bc08d0e86 0x124046c7390e86 0xdbc0e04037806e)) (q (w 0x183c28c863f075a 0x44432d813f0562 0x96c3a580d9143a 0x1a3c50580890566) (w 0xdc39f804902ca 0x96c23080710d5e 0x2241598a1d0e96 0x5943478a0b01b2))) (q (q (w 0x1d3432d80370e7e 0x1c435780490096 0xdc14f8048806f 0xd5422f83b6806f) (w 0xde406380cf04d2 0xeb4171807f06e2 0x17f435786ef0e82 0x196c09f861b0c1e)) (q (w 0x1cf40888a110e8a 0x10a42a582ef0892 0x16bc548836b0926 0x1263a1873914d6) (w 0x124c39889650221 0x17f42cf835506ae 0x196c3a38319027e 0x49c39c87430e7a)))))) (q (q (q (q (q (w 0x1c62025c7390e86 0x124347804b00f6 0x1ce43a1808d02a6 0x12e224802e8093) (w 0x1c63ab89d50729 0x922044c63705e9 0x14c283408d86ae 0x20743cb40538ec6)) (q (w 0x9d413c800c813b 0x2e6074893e814f 0x1a5c36c815f0d6d 0x83408783068197) (w 0x19f404940cf82ae 0xab443e87048127 0x57c36d40d98b56 0x39e29a86990d72))) (q (q (w 0x3ae4678163155d 0x38207fc3ed1361 0xc02081c12f035e 0xd2405084530162) (w 0x1ce4143864e8163 0x21dc31f87430176 0x25a086c1a50846 0x1d0c1ae868f03f2)) (q (w 0x25c19e823a812f 0x13841364097806e 0x17c04b873f088e 0x215416e830500ca) (w 0xbfc08680bd065e 0x21dc16d84290626 0x1ce4135842304ba 0x284110834d034a)))) (q (q (q (w 0x17e3a1863f0162 0x17c3a181330161 0x24628c809080bf 0x181202fc63f00bd) (w 0x13c439e83ad06de 0xdc1318429015e 0x182c00f873f079a 0xca414381110366)) (q (w 0x110204bc7390e86 0x1d141d6889d06e6 0xf341ad87370e82 0x7c39f80af0276) (w 0xa1c0888329065a 0x98c04b87430e72 0x1cfc1e6803706a2 0x25e0d9860b003e))) (q (q (w 0xbe42f3864105c9 0x1d0421a89e50416 0x7c39f83cd0e6e 0x2ba05ec74b065a) (w 0x13c4086c74d054e 0x1cf400f873f0cb6 0x108a0a5c037079a 0x1f9408887450fe2)) (q (w 0x98c21487430e72 0xdc1e6801f0e7e 0x2bc09181b30c16 0x108426e414f8296) (w 0x24bc0ab837d077e 0x48c0a7840713f6 0xf3413180970852 0x7c39f80af006e))))) (q (q (q (q (w 0x2f204bc65b0296 0xb1c301837f0936 0x1d2c3f1820b05f2 0x1cdc192874106a2) (w 0x98c21a81b30cae 0xf3439f84f113ca 0x25c18f83b5006e 0xeac06e8747003e)) (q (w 0x43438c8097003e 0x1d1c2b18744817b 0x195c31a80bd0a7e 0x21ec17886450366) (w 0xb1c30184390c82 0x1d041a884f106b6 0xdc1e68263086a 0xc94086801f0e7e))) (q (q (w 0x222200fc737012e 0x7e057801f052e 0x244204bc35d06a1 0x99423040bd8402) (w 0x34403987a50f46 0x1184121848e81bb 0x1b141bb80730a36 0x43635786b70d8e)) (q (w 0x1a62022c0450209 0xa4070414b8f1a 0x5562378018829f 0x59e09681311069) (w 0x21c20d4c23f1075 0x6240c2818b007e 0x6b62238850807f 0x7fa0dcc203092d)))) (q (q (q (w 0x7060c584970dfa 0x83400c83d30f75 0x21c43ad87430382 0x62c0c480290532) (w 0x4bc48e41d5830a 0x82e13e889a83f3 0xbb424d836f071d 0x146c23083cd0362)) (q (w 0x75438b847905a6 0x6140c488d90f76 0x91a109c53f0316 0xbac2e882130372) (w 0x6140c488d90332 0x6401487430316 0x13ec0f784088373 0xb4c34d836d00f6))) (q (q (w 0x1d0c25884af05ae 0x61446c84790052 0x84e394818b0312 0x27c43e1825b0371) (w 0x1d0c39482af0416 0x1d6a105c2130052 0x113c3b886df052e 0x177410183cd00f2)) (q (w 0x12b412d827f048e 0xbac2e881990966 0x62446c81d50e2e 0x1ca4157818b030a) (w 0x82c35e80290e86 0x232413281b883ab 0xabc10586bd03aa 0x6e601487430e52))))))) (q (q (q (q (q (q (w 0x75614c80290381 0x92c2be80d1101d 0x6140c5825b04fe 0x1ea401f87430312) (w 0x82e35e80290372 0x1d6c099810312fd 0x146c0f88505041a 0x1d0c0d986570936)) (q (w 0xcdc3dd8029007e 0x6e43d481ad0e2e 0x40e0c58189030a 0x80c09986ff0499) (w 0x12b408180790382 0xbac2e881990966 0xa401f80190e86 0x1b7c21982fc8207))) (q (q (w 0x7fc38b829706de 0x6140c581d50382 0x6b6014803f0312 0xa6435e839d094d) (w 0xa143ad83cd07da 0x1e2c11282dd039a 0x6b420c849b0716 0x62c3dd81030f36)) (q (w 0x66416c8189030a 0x643a182f10c8a 0xa40dc87a9007e 0x208c10541038a7e) (w 0xbac2e881031192 0xfc00c87430332 0x1edc01481b90f52 0x40e1de813e807f)))) (q (q (q (w 0x27a20c2c2510fb1 0xfc2d74189807e 0xbac0cd88ee8317 0x2a5439f419b87fe) (w 0x11bc08680dd006e 0x43601f82da81bb 0x23f20d6c03f1015 0xfc48b41b9807e)) (q (w 0x4601f80108383 0x1a006c03f0019 0xfc28e4007807e 0x7fe01f838283ab) (w 0x1cca105c03f0e0d 0xfc3984213807e 0x8a601f8624844b 0x120a11bc03f06c5))) (q (q (w 0xfc2a7423b807e 0x94601f85548487 0x1fb20a9c03f02a5 0xfc2024267807e) (w 0x9b601f86b484d7 0xf203ec03f00f9 0xfc447403d807e 0xa1e01f8a7e850b)) (q (w 0x47214dc03f0591 0xfc013411d807e 0x1b601f806c804f 0x40214ec03f1525) (w 0xfc0934101807e 0x29e01f80a6824f 0x28b2058c03f0161 0x8a40ff403f807e))))) (q (q (q (q (w 0xaee16582d5059e 0x19c00c802912d5 0x1060688040858f 0x1dc0ac810f00e9) (w 0x1eb416388b90593 0x19c17585c30032 0x3541dd40198eae 0x8c41db831b068e)) (q (w 0x186c307847f06b6 0x51c1a94067827e 0x66404484bc828f 0xadc3bb871d055e) (w 0xa439b4089857a 0x11ac4f740898112 0x12dc1e38508855f 0x3b4041815c856f))) (q (q (w 0x16ac1c6415d8266 0x27ec50242bd93f6 0xb3e1f08262858f 0xdd2168c8f90371) (w 0xd740a542d388de 0x26623780990086 0xbaa09fc46f027d 0x11bc155414b88de)) (q (w 0xb5623783508557 0x1b5a139c46f04e5 0x2140ac42d788de 0xb6e237848085b3) (w 0xb7e23781990081 0x7aa036c06d0921 0x11bc0f441eb88de 0x7b623781ec83d3)))) (q (q (q (w 0x91a125c46f0495 0x11bc126424788de 0x73e04481ce849b 0x1182131c46f04c5) (w 0x11bc27842e588de 0xac623782b085d3 0xbc20d9c46f0365 0x11bc17a42eb88de)) (q (w 0xbc623782fc85df 0x179a000c0890001 0x22443542f58112 0xbfe044858485fb) (w 0x64a170c46f05c1 0x11bc1c541938112 0xc16237838e8603 0x1a2183c46f0729))) (q (q (w 0x22432540698112 0xc4e2378606861f 0x15b218dc46f074d 0x224455431d88de) (w 0xc96237846c863f 0x104a194c0891545 0x11bc216432b88de 0xcbe237876a865b)) (q (w 0x1fa118c46f0461 0x11bc245407f88de 0x10e23780428663 0x132219cc46f094d) (w 0x11bc0a0433b8112 0x11bc26641418112 0x11bc0448056867b 0xcfe23783e680af)))))) (q (q (q (q (q (w 0x134a1a0c46f099d 0x72044c08908de 0x11bc0c6401d88de 0x66e237819a831b) (w 0x40a04bc46f012d 0x11bc273410388de 0x1ce23780728687 0x19da1a2c46f0a0d)) (q (w 0x11bc45c434988de 0xd7e23784d486a3 0x1c2029c46f00a5 0x11bc020407188de) (w 0x19e23780668083 0x1252167c46f059d 0x55a1b0c3ed00da 0x244139436381da))) (q (q (w 0xf341df80918562 0xa441842b1818e 0xdb60148a0086cf 0x18aa1b9c0290b95) (w 0xa7414343758052 0xde6014862c853b 0x1a7c18483010d39 0xe0e0d2842286ff)) (q (w 0x175a1c5c1290161 0xce4139813f0a02 0x8ca1c6c26501a2 0x59435f41d783ae) (w 0x41c00a438f8d3a 0x5944f8872c820f 0x6fc272439584b6 0xacc488827f0466)))) (q (q (q (w 0xd5c1ae86870402 0xaac31486710492 0x1b1c35b842f027e 0x8d403b828e837f) (w 0xa3e0aa85e90386 0x5cc14780290e71 0xe760148472851f 0xe74014821710a9)) (q (w 0x70c147883502aa 0x9a20e1c5e902e6 0x220409f4217879e 0x18fc027428f85c6) (w 0xa44fd829f0b96 0xe8e1008378873b 0x91a1cec39d0a6a 0x1b8410183950332))) (q (q (w 0x55414b821b009e 0x17440b0839d0c7e 0xe5601480370296 0x16ac419842f0e05) (w 0xe764fd8aa114c6 0x109c058806502ed 0x48c497837d052e 0xe9e43e81a50052)) (q (w 0xeae2d5887d0e55 0x5640aa810f0281 0x17b412b8081018e 0x26b20a0c6d10dba) (w 0x2c074822711d2 0xa6415981bd0282 0xeac1508ad303f6 0x58429a85ab054a))))) (q (q (q (q (w 0xa9c1ca8029006e 0xf8419c4141872a 0xce20dec6a30722 0x20cc1f082578a36) (w 0x6f42d58a63057a 0xa401b89fb054e 0x33a0dec14102ca 0x1b442bd80cf818e)) (q (w 0x52c37485d10532 0x279c373826505ca 0xdc0b08141037a 0x3d412641418052) (w 0x2b4a07ac20d0ee2 0x2b5c36882950526 0xa8c14b89d0837b 0x2b5c0b081bd053e))) (q (q (w 0x76418f41bd8282 0x92c0f481970322 0x174408d82830466 0x9cc04486710b86) (w 0xe7408dc2ab0296 0x96c1a183a70e06 0xa9c41982010566 0x564063807702aa)) (q (w 0x27ec53185e102ae 0x106c08c41d98b56 0xa401b823106de 0xa0c153839c8507) (w 0x76408781230e06 0xa8c531820b1096 0xa401b829f13f6 0x6f456b85ab02ca)))) (q (q (q (w 0x234289420b8282 0x3a408d802b01ee 0x96c03b85ed02aa 0xc2c03786e9113e) (w 0x77c0fa82a50566 0xaac05e8623155e 0x16ac23c8029006e 0x1b740a081bd15ae)) (q (w 0x82c0b083ab0db2 0x56c2cd821e8057 0xa8c52b88ce811b 0xac29a829f017b) (w 0x8c2015c1650282 0x2a429a40f786de 0x2b7418940a988f2 0x46e36282a70d8e))) (q (q (w 0x2b7443483cd0491 0x41c1ae82a70312 0xaac311811b07f6 0x1a1c4fd84790182) (w 0xac054808b011a 0xa7c43482588237 0xf420a0c02b0152 0x2b741248623105a)) (q (w 0xdbc08782a70d6e 0x41c10f88dd02ae 0xf341f280c31286 0x46c017829f0282) (w 0x2341ae84790182 0x2a4045868713f6 0xea41e040c38056 0xb7402d80611286))))))))) (q (q (q (q (q (q (q (q (w 0x17f43378353020e 0xa9c0df813f079a 0x46c017835d0186 0x22c343808d00ee) (w 0xac06080a913f6 0x1ae2015c02908f2 0x27ec281405980b2 0xa5c01580188117)) (q (w 0x278448e8704811b 0x2a62d58281114a 0x1b6c219841b0635 0x3063ab809d0f2e) (w 0x13b406082a10f65 0xc2a060c1fb03ea 0x1742e580c10126 0xdc005808102b2))) (q (q (w 0x2a406c85ab0052 0x23436d815f0d32 0x1eb2005c02b00b2 0x1c140aa80ad0a16) (w 0x1d5c04e800b0172 0x1a642d580d90152 0xdc04686db02be 0x2e01580590052)) (q (w 0x236121821305a1 0x141417f84ab0b15 0x5ac10681c50396 0x1d8c12b87648127) (w 0x72c46a8092813b 0x65c0c8809d038a 0x170c32b81e903d6 0x6cc115802f079a)))) (q (q (q (w 0x4424984950296 0x7bc0fd81f5011e 0x2dc492808d06f2 0x1dc0a88013013e) (w 0x1882049c0230272 0x59c0bb80b10a16 0x276087803710fa 0x14641e683390b0d)) (q (w 0x106c02581e30922 0x20dc0bb83730586 0x24c4fd818b132a 0xa401b810f013a) (w 0x16ac005802b00b2 0x12441df81188097 0xa8c4d54093805e 0x17b414f82b30316))) (q (q (w 0x106c139811704b6 0x31c4c48093041a 0xdcc2d5883502ee 0xfac1fa409381d2) (w 0x99415985f1011e 0x2c4106827304b6 0x3a40bb88350126 0x12c0ab8159018e)) (q (w 0xac02c8029006e 0x1972025c5ab0016 0x4cc4db815711d6 0x28541f5839e811f) (w 0xa64014829701c2 0x23c452865d059a 0x22940e1829102ae 0x90431040938b56))))) (q (q (q (q (w 0x23c38182991066 0xae408788a50386 0x2c02585ab0126 0x22ec1b580948097) (w 0xab448e808d00ba 0x2c025800f14c6 0x1a440af86d08097 0x23603d808880bb)) (q (w 0x56c06386dd0d12 0x1a8c39680908127 0x12441e683bf07d6 0xbc048c0c70836) (w 0x17420d809302be 0x47c030813102b6 0x1640148037021e 0x24e005804b0056))) (q (q (w 0x127406581170121 0x55c014803704ba 0x24c0ac80650016 0x12c09d805d02be) (w 0x1a5a048c02b00b2 0x9cc08b872d007a 0x174048820d0836 0xa401b813b02be)) (q (w 0x3c025802b00b2 0x2c0498157018e 0x1b9c13282b08123 0x124c1f183eb0202) (w 0x16424e8491083a 0x2440ab800f0056 0x2c049815900ca 0x1b8204ac029006e)))) (q (q (q (w 0x52c2e880f50332 0x176014803700ba 0x2761f182251325 0x125422483350451) (w 0x25402e809d0922 0x12c01580590122 0x56402d800b001e 0xfec042405b8126)) (q (w 0xfe01f8023005e 0x8c04289a306c5 0x75401f85c7050a 0x8e02d804b0016) (w 0xfe349815f0da9 0x12c01580590046 0xa9c17287828047 0xf342c38265074a))) (q (q (w 0xb1416182cb057e 0xac02c8029006e 0x6e202dc00b13f6 0x11540e0405d8576) (w 0x17602e8491092a 0x8e005802300b6 0x16e352815f0dd1 0x23a048c02f0925)) (q (w 0x23e09983630386 0x18c032814f0939 0x56447581ad011e 0x16a047c8a50266) (w 0xbc21482970626 0x23c007811d03aa 0x2561b182d88127 0xf0c04ec3cd05c9)))))) (q (q (q (q (q (w 0xc604281510062 0x3b400a815f0571 0xe0402d803102b6 0x99445280950242) (w 0x7540178029006e 0x254090803f023a 0x12c01580590126 0x560058023011e)) (q (w 0xc6373815f0d45 0x124414c88910429 0xac02c803107d6 0x2c011808f0096) (w 0x2e0118297002a 0xb2c1da85870aa5 0x2e0058154802b 0x1a011c96b06bd))) (q (q (w 0xae071826b008a 0x1bb2018c6290491 0x2ac008863904f2 0x1c1538396807f) (w 0x2054030808504d6 0x2c15082a5102e 0x106c05084f8808b 0xfc0bb88350446)) (q (w 0x1142d58299054a 0x37c01480370542 0x205c087881500c2 0xdbc08c40458016) (w 0x10bc025c1770462 0x5ec38280a11592 0xfc0bb883302ea 0x16ac40b810f00c2)))) (q (q (q (w 0x37c40a8875004e 0x164056817c80b3 0x16ac43a881700c2 0x13a02cc0df102a) (w 0x4e2027c17702ea 0xa2c00282a3052a 0x16e40a881700c2 0x1402d888d0055)) (q (w 0x1606f8387102e 0x78a015c14306f5 0xac13e880501ee 0x28456480eb085e) (w 0x20cc0ba817b0e0a 0x2054030803f02ee 0xd841c38817021e 0x1406f887500b2))) (q (q (w 0x742015c00b008a 0x2d418b83f30432 0x14015817d044e 0x11440b881500c2) (w 0xae00580df10ea 0x4141f884f708f5 0x2054488823d0212 0x2c13a818301be)) (q (w 0x17a2015c02b00b3 0x18403b81550812 0x77401f81ef102a 0xfe40b80df0566) (w 0x2dc06f88e91029 0x7ca02dc00b102e 0x1c141e684710cca 0x23e06f80ff078a))))) (q (q (q (q (w 0xe0424883250e09 0x184381808f08fa 0x48c40f408f8a36 0x17c40be808f0266) (w 0x9f443a805b1066 0x18406f803f04b6 0x1140058817102a 0x16401480370056)) (q (w 0x96c04e866e807f 0x16c20d876280b7 0x2fa02dc83b021e 0x199c1fd408f87da) (w 0x1a943d981630dd2 0x23c2d580450056 0x16440a803f004a 0x23e005881701be))) (q (q (w 0x16a049c3fb1029 0x4cc091883b04fa 0x23c0498815102e 0x1140158059007e) (w 0x2e01480370016 0xae1e4847d0795 0x124201fc1ef0909 0x2dc07f4045824e)) (q (w 0x43c1b9804a80b3 0x298c4fd81230e06 0x106c153839d0b56 0x21c0ec810f0246) (w 0x27ec41a82c710aa 0x22c025ca630b56 0x1541a9405b852e 0xa7c4008a4a80ab)))) (q (q (q (w 0x1fc3e340878546 0x34423c83230117 0xa43a3800b0066 0x292a047c0870d82) (w 0x1b0414f82a30342 0x23e047869f02ca 0xa9405389371495 0x2cc0ad40938542)) (q (w 0x58c34f808102b2 0x23c37181610d82 0x4fc0338030812b 0x188406b8157021e) (w 0x1ee43868a1f012a 0x2c01487470066 0x1b04401879f0862 0x1b8c0b1869f02c2))) (q (q (w 0x17cc3e84031811e 0x1a7c360803107aa 0x23c371816302c2 0xc1c018c00b0066) (w 0x1882033c79f0862 0x23e50f886d03f2 0x1f4c0eb830f0465 0x1d7c08b84310126)) (q (w 0x24e401879f011e 0x2244d880d50f1d 0x56c03b815504d2 0x24c310809f01ae) (w 0x13bc195836f0736 0x19c430d882f0df6 0xbdc155813f05d6 0xc43dc870d00ce))))))) (q (q (q (q (q (q (w 0xf3450f80290e8e 0x1e7c047875f022e 0x98c04386e31006 0x1e7c04386e30862) (w 0x292a043c0311006 0x23e0d082a1054a 0x21c34f8031012d 0x21a411f8a4a810f)) (q (w 0x2dc31040938aae 0x774049406180c2 0x182049c27d07f2 0x20544d888170cde) (w 0x24c3e883d50f1e 0x22a030c087079a 0x11e43c7832301a2 0x18436080290e8e))) (q (q (w 0x1a7c0ae87fc810f 0x1b8c55982d706ba 0x14fc0188135052e 0xcec559408b810e) (w 0x33406480f90002 0x132c1068771049a 0x18fc3e380b10332 0x1d1c01887b90e1a)) (q (w 0x14fc03086c10052 0x188c045875f010e 0x5540a585d10556 0x7dc037869e8117) (w 0x624371806706ba 0x1be030808b0302 0xc413183cd10d1 0x10c415386e28127)))) (q (q (q (w 0x1bc5258093107a 0x94a037c08b0f3e 0x98c1e68ab3139e 0x9dc14f86e30862) (w 0x1e7c15586710a7e 0xc0a04ac0310116 0xd74525869f03ee 0x10c4033809306ae)) (q (w 0x254030808b0f3e 0x74076805480cf 0x1a7c310807b06ba 0x19c371805b13f6) (w 0x4fc2fe809500de 0x1843608479010e 0xba43e9405582aa 0x1f441f08031054e))) (q (q (w 0x1b8c03086c100aa 0xe0c09280f080cf 0x5242ef84290a36 0x1f4c15586230cc6) (w 0x48c1be8157054e 0x1d1c01880670f3e 0x1543e883e10052 0x19e37180610d82)) (q (w 0x1d7c08a81cb049d 0x1f4c41780010532 0xcbc17582f90652 0x1c3418e832d04c6) (w 0x9940aa80310f72 0x19c02a87d107c2 0xa43a380c9019a 0x9ca000c0610d82))))) (q (q (q (q (w 0xbd432f8529045a 0x3bc2d080fc80df 0xcb403782f905f6 0x1f4400083e104ca) (w 0x1d1c03086c100aa 0x10dc3dc80310052 0xce4033843d0876 0x1b0402a87d107c2)) (q (w 0x98c014874700c2 0x1b0402a87d107c2 0x1f42037c03100c2 0x1843608055059e) (w 0x4f446f40878062 0x17242d1882f01f6 0x1d7a045c57b0b9e 0x10f43e9808b0532))) (q (q (w 0x19c000806f010e 0x1543e8826507c2 0xa43a380610d82 0xb843a240018062) (w 0x180417e40318e7a 0x10d41ad8055833e 0xb543058821034e 0x1860d982ef04c6)) (q (w 0x5c2033c0d100fd 0xc40d980d10c16 0x1be03f86e08063 0x21e0b5816903d9) (w 0x1f02045c89f04c5 0x9bc1ef40938802 0xcf43cb40958eae 0x72427184d8812f)))) (q (q (q (w 0x1b840a986be813b 0x1d92055c7ab0153 0xbb2056c7550692 0x1262059c38507ca) (w 0x19843e840b587de 0x2e600087ac816f 0x1d8a060c20907a5 0x30e0cc86b10082)) (q (w 0x116c0db823904fd 0xdac10087670566 0x32614e81530052 0x229c4c880410d6d) (w 0x8341b440418f46 0x834067824c8197 0x1d5404a8764819b 0x295c2438270812b))) (q (q (w 0xf7c1d883cd0dc2 0x33e3ae87cd0f3a 0xccc243883913a1 0x1d543b283df079a) (w 0xb241a840d994ae 0x19ba06fc14b0b86 0x16ac0ad8043079a 0x28a021c37d01da)) (q (w 0xd741a440e38332 0x80450f837881d7 0xc12077c37d082a 0xc1c2a184290ff6) (w 0x299417e40f585aa 0xc1c1d08543045e 0x19140d9865705aa 0x80427240f785d6)))))) (q (q (q (q (q (w 0xd741a3869109ae 0x234c25f80f706ae 0xa4207815509fa 0xbac32281b30c6a) (w 0x1a142fd875d0eb2 0x3de1da813f0c52 0x6403882a70159 0xd2c01f84fa80e3)) (q (w 0x234c25f807106ae 0x135c26f815509fa 0xa407b87550632 0x18d40a585c30172) (w 0x6417586450366 0xfe3b185fb0eba 0xfc1a7841902a9 0x55201fc0b90eba))) (q (q (w 0x165c05c803f0196 0x74348403f8296 0x205c15683cd0d62 0x2cc0b3883504c2) (w 0x15a00ec04310fa 0x1d54056842f0696 0xd3c25f80b5003a 0x1d9420c84fd11a6)) (q (w 0x1d64379875d0bf6 0x55415a86350052 0x640aa80cb0366 0x2e40a58597007e) (w 0xfe0f7819a803b 0x554021c19901bd 0xa844e888d900e3 0xe92056c2a50342)))) (q (q (q (w 0x2b450e83ad06de 0xd3c19b813f0c1e 0xad405c80290162 0x2b2c1a240b18c7e) (w 0x37c07180748167 0xad415381550166 0x2c605c80b1015a 0xcc40d0829f0361)) (q (w 0x48c0ab80c701e2 0xaa2059c0290546 0xacc11c80b582fa 0x2cc20a8201055a) (w 0xd02059c34f01de 0xa8c49788d900ee 0x80411b830281c7 0x6a413e80991492))) (q (q (w 0x5540dd801b01c6 0x464188807906de 0x18a41a780b314ae 0x18fc09f80a10c1e) (w 0x2c405c833706e6 0x212050c01d0032 0x205414f8005001a 0xa8c025842b0342)) (q (w 0x205c12a8814800b 0x3bc1d1842a81df 0x277c13183cd062e 0x1609f8629000a) (w 0x6c438b82e91591 0x3de15181a1053e 0x1d41d68411114d 0x2874131815501be))))) (q (q (q (q (w 0x183c314809501ee 0x6405c8029027e 0xec43734095869e 0x19c40c283d509ea) (w 0x14c131861b0b2e 0xd3c09f814b0556 0x2e4002809513be 0x2b22002c0190162)) (q (w 0xa7c05e871701d6 0x12e52b82a30096 0x78403c854d09f5 0xdcc31f82a903ee) (w 0xd5c24383171076 0x277c1318307079a 0x1b24370404b8096 0x66406740538c26))) (q (q (w 0x3642cb867101be 0xaac30d862902aa 0x1409f804b0296 0x2e400c80b10142) (w 0xba4030404b803a 0x8410882fe80c3 0x12e425b82fd056e 0xe8411788610b72)) (q (w 0x1d0418382d501ea 0x195c31a801f0dde 0x4fc31486850366 0x11c3a2873f0e96) (w 0x86175864510f6 0xab402882a71291 0xd5c1ae868f0402 0x113401082a50052)))) (q (q (q (w 0xad405c873f066e 0x1bec07240218052 0x8404ac73d0632 0x1cfc39a813f0c36) (w 0x86014804b0172 0x64c10889f90289 0x27402380df0182 0x1d043a2887b02aa)) (q (w 0x19140d986570052 0x1cd4010874d05d6 0x86014804b0172 0x122421b843b00a9) (w 0xd3c43086cf05c6 0x1d04207805f054e 0x18a4342860f0e8a 0x1cfc15a874b027e))) (q (q (w 0x4fc30d80950052 0xa405c873f0e6a 0xdb41fc86ae808f 0x1e403081bb07ae) (w 0x2cc3a2863f05c6 0x17c19b834f06e6 0x11c3a6873f0e82 0x12c09f86290042)) (q (w 0x2b5c2dc40558052 0x43c347836702ae 0xec4496835d0d9e 0x1cf418c82e90692) (w 0x186c2cb867100aa 0x1cd409f814b0556 0x11c3a680b90e7e 0x86014804b0042)))))))) (q (q (q (q (q (q (w 0x11e1908123055d 0x295c36a82a31555 0x11c3b680050762 0xaac30d85970ce2) (w 0x2c43c1813f0296 0x1d443b7801d0172 0xb0c166800f0596 0x7340aa40058042)) (q (w 0x11e1ec838c803b 0x17440658a590199 0x1f1a025c14b0b2e 0x1563ce80a308ea) (w 0x554068810f0119 0x112030c34f02f2 0x1e7a022c0290892 0xdd203cc6e30512))) (q (q (w 0x1ac2046c1591346 0x1d7c03f80ad01a2 0x1f4416f86c0812b 0x254021808f013b) (w 0x23e0aa814b0ba2 0x15413d842903fd 0x12c47082a709be 0x23c3ae879d0f8e)) (q (w 0xbac30d864502aa 0x26c1e6834f027e 0x2860028251023a 0x1d443bc80710ef5) (w 0x1ac2050c0a100e3 0x92c05b8265003a 0x1dc0f2815b018e 0x7bc0cd8485118e)))) (q (q (q (w 0x1140aa83790746 0x52c2e885c300fa 0x16440b40458052 0x22841a0405981de) (w 0x2c63aa875f08ea 0x75c18a8371061d 0x45c1c485650466 0x37c3e986e30f3e)) (q (w 0xd3c25d84c10162 0x554561819900b2 0x186c14d81530852 0x19c40a58597027e) (w 0x1140d986350556 0x12c527848480b3 0xde41d1815503de 0x170c0ea802f00ba))) (q (q (w 0x2ce02280290296 0x66406180df0139 0x55404ec14b0ba2 0x16602c80b3069e) (w 0x32402e80610d39 0xec405486e101e6 0x1ed43e387cd0f3a 0x19c402280590eba)) (q (w 0x52c155861b0b2e 0x1c40508005027e 0x186058875c80bb 0x178c12983710a4d) (w 0x1e424f8565040a 0x2a643e986e30f3e 0x18402a80430096 0xd3c2cb86710c6a))))) (q (q (q (q (w 0xaac0d9861b02aa 0x224409f826d0296 0xa74143803d0852 0x1c4025c2b50a7e) (w 0xca02ac00500ba 0x287c2f440338016 0x1b8202ec2ad1376 0x18635f8161054e)) (q (w 0x20c09681230169 0x2444156815b02ae 0x58435f40798402 0x17403040a18dc2) (w 0xa406f804312d6 0x17600281550172 0x17413780950eb9 0x17600280330016))) (q (q (w 0x165c20c80cb0eb9 0xdcc01d40618296 0x8041598061066e 0x18fc002803300ba) (w 0x1a4201dc0b902aa 0x4fc2fe8a2f0086 0x1b8414f80e280bb 0x1a741c781630342)) (q (w 0xcc01d801900ba 0xee05c8155000a 0x2b4153809d0141 0x55400280330032) (w 0x10bc05840958172 0x185402187550eca 0x138c2ea409d85d6 0x238419281910d96)))) (q (q (q (w 0x1f343ce80df039a 0x6404e875d0f96 0x55401d82eb0c8a 0x25400280330172) (w 0x6c41481028077 0x1e41b783f9018e 0xcdc1d280190402 0x18fc014806108e6)) (q (w 0xec15a81b30c16 0x1401980b902aa 0x1d74029879c8037 0x10c04e875680a7) (w 0x52c2cb801b00a6 0x2e40aa803b056a 0xfe200dc0050066 0x1d741c781cd007e))) (q (q (w 0x64019802900ba 0x554002803b0036 0x2c48540058172 0x1ce401b80208033) (w 0x222002c029000a 0x234051807701a2 0x1f1c05682a70d7e 0x24c04781550eba)) (q (w 0x198c04d8251079a 0xcc00580050556 0xce200dc07100aa 0x2ac27183d90baa) (w 0xec447086cb0322 0x1e743e681cd01be 0x5543ae87cb0f8e 0x19c423c804500b2)))))) (q (q (q (w 0x165c09f861b0556 0x1417586450296 0x1c400d80550066 0x8601781d48037) (w 0x1c400d804b0009 0x26c10e873c8037 0x124421483130e9a 0x1d1c02486cf015e)) (q (w 0x45c03a402f8052 0x1cd404d81550e7a 0x1d1c00280490d9e 0x5e201dc01b0052) (w 0x43c03e805f0746 0x5541d885b10e7a 0x165c017803b0e9a 0x4fc0a586710c36))) (q (q (w 0x1cd43a587470556 0x1402486cf0e72 0x672017c0290036 0xad401e874d003a) (w 0x1ce439a802f0e8e 0xa400d80490d9e 0x12d42634005800a 0x7637f83308037)) (w 0xbe35b86550d7d 0x1201dc2810009 0x3d852e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,868449),(2,186),(3,98967590600839),(5,1761313),(6,98967590600843),(8,98967590600851),(10,123709488128120),(12,819739804778512417),(13,297137347420929252496962289698),(14,8080367511959618904096),(15,119309226369078),(16,1013429777355784306),(17,67706560945637868213493782),(19,8302003213752079622258),(20,183),(21,8043748798918967836787),(23,103371201042077302919462934),(24,8043600134497370824729),(25,704545),(26,76171477238713925323776114),(27,12214255649),(28,13651153627726985224245),(29,59),(30,157),(32,51512615414044064514044184480373465135),(35,544998782669348889),(38,871585958027008451779867836448),(39,623996740358795194363834056818),(40,819735406262214710),(43,284758551601791844287768707086),(45,123159732002961),(47,986406528108871734),(51,463919145969704985),(52,47189622319117936396342877935039029254),(53,1504258906229702670),(54,8302007728900337582194),(55,702609926220120086),(57,517963990832963606),(62,123709756555417),(63,56630755123222),(67,166029410197518),(69,76170591758937147069628448),(72,1013429777355898994),(75,1008926169741623322),(76,5111721881941108215357835066400800),(82,282280555386464868729455443995),(83,101716369547403),(92,1835114),(93,1099002568590942322),(95,68010047157495888950247560),(110,5111781306087595994025131221123159),(112,6899902032168378056819),(115,1008892088639684641),(133,118211594109078),(134,116561924391106),(136,14362787926),(140,124258908258418),(148,1017931725836279922),(155,8080637777418975797363),(159,428),(163,6774572423133787505701352387002382),(165,432),(166,83022792745098),(167,842266599142604915),(170,46),(183,203417369329699),(185,873792345753075846),(187,124804368777350),(188,117658080182416),(189,873791246241448070),(190,873793445264703622),(191,873797843311214726),(198,83016886444082),(199,138553095848011),(202,13208413748962376736809),(208,1384601),(210,120410953375858),(215,11544125594),(217,420),(218,8080637759277235257459),(223,623996741244247920396930318360),(231,264949393471234821048244518918),(233,11544125578),(243,7158178972145177116786),(248,819754100241612915),(267,16617317566374991582825625049872089094),(269,12550840434),(272,102816350888050),(282,463901001343385614),(285,8043744285425212391538),(288,563008783400542234),(290,1098998718152204402),(291,1396146674501828646),(293,1396146674501730326),(302,986406529451376754),(305,53332488683552),(307,1013430877135847611),(309,101716369547399),(327,56630687907854),(341,413),(348,102814740168732),(359,544988887400054809),(361,311),(365,517964540790104090),(367,93696215596118192817561625),(368,517970588104065111),(373,416),(375,424),(376,58830046847058),(384,517972787932479526),(387,53332488618016),(388,819734300173066256),(390,124259646742642),(403,1630361895557537869),(407,563003285641101341),(411,1794195),(415,563013732344275036),(416,3948067150367910387726),(422,1017933926738862194),(425,183623811121166),(426,183623408467982),(432,1013428126678720626),(434,1121520564580032626),(447,6715263424403234742288),(453,8338914727844826472562),(457,8338910223695174844530),(475,1558296054712582170),(493,14161502355),(516,463901001410535438),(517,819754099772031030),(518,1558296054712647754),(523,12765664862997775466522),(530,120960977617035),(555,119861196939379),(561,7158178958401281769586),(563,3579082722150455705617),(570,1558304301117038618),(594,1666451723256750181),(621,986406526230020210),(622,968354193495605302),(628,37480722140563735033741346),(629,67707889381477186628796509),(656,12618090910408166268998),(670,1135043461982617780),(677,9150598488137800417432),(686,16617195862012337758505639367315480582),(713,3481903),(714,107212048482320),(725,14429593735),(744,3547447),(756,80273610948710),(766,3514703),(775,3514711),(778,3416411),(781,3514715),(784,80273610948714),(788,3514721),(792,120410617757883),(794,3449191),(795,3481959),(799,227),(802,3416427),(804,12766281925968196763674),(807,16645005533),(811,3449203),(829,100954603745421208274419759),(853,684627416971264024),(870,5387097863744825712655),(900,1117016417008984216),(907,1135006073687965820),(909,1504255606821888014),(912,1504261105521393678),(947,15101296785),(972,136904298914000),(1017,1558330689396105290),(1024,11342651537),(1027,9298167934925336166493),(1034,14429659278),(1035,14429667481),(1040,3481935),(1045,3449143),(1049,1134987379708313724),(1075,102816753590396),(1078,12550611091),(1081,102814740168794),(1103,1135030266030686301),(1106,14429937811),(1107,981884780365078567),(1113,5387070839942736633895),(1117,1135030815786868892),(1133,11476877451),(1149,963870386017198219),(1166,10335953035),(1184,873796744135131270),(1215,102816283836554),(1235,1228815),(1243,120409074057386),(1264,1008891537675518010),(1265,282280555275775397087943393298),(1272,1507473),(1288,9150548930945954291766),(1292,74959009283906837427200087),(1294,1117015867252736089),(1295,10268844167),(1306,13208386729564038815782),(1309,702640713217220636),(1323,2039977),(1368,108203104088588605979025455),(1387,16711491729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577036 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1201fc2930009 0x4cc002404383ce 0x1260978004808b 0x12025c28d0009) (w 0x4ac00240538242 0x16614c800480ab 0x1202ec2950009 0x21b400240618442)) (q (w 0x1d6439800480e3 0x1203cc3db0009 0x53c002408986ca 0xee01d89e0811b) (w 0x12047c8a50009 0xae40024093826e 0x26e4bf8004812b 0x1204ec4630009))) (q (q (w 0x86c00240a190ce 0x2a631880048147 0x12055c0e10009 0x4a400240ad84ce) (w 0x2c61228004815f 0x13a002c9b70009 0x6941c5834d006a 0x14f41868424806b)) (q (w 0xd3405d81a5006a 0x12ac254833e806b 0x2541208074809f 0xf5c0184095821e) (w 0x17a2017c02f0063 0x19e3558a1900ce 0xe4a008c05d0021 0x97c123404b8096)))) (q (q (q (w 0x71c00d40b3840e 0x6e20482350356 0x654282820f039d 0xe411a801b0a36) (w 0xc0417981b30cae 0xbbc31b8ab10332 0xe60b980aa8037 0x2d60ac814d02ad)) (q (w 0x2ac0f8818703a5 0x20c0ac40b78136 0xe646d80388107 0xddc21782170819) (w 0x1b1c06a835b05c2 0x1aa435786bf0d6e 0x183c018802f009a 0xbe09f86290c36))) (q (q (w 0x1360888a1d01b9 0x24e19b80930369 0x232031c0630155 0x92a01cc0290072) (w 0x31c02880811166 0xacc0ab815904b6 0xe2028c0290402 0x1e44034081811e)) (q (w 0x1e5c1bb82f1007a 0xa402c81110172 0xcdc252802f066e 0x195c01c809f00e2) (w 0x20402c81110366 0x20c05a402f8052 0x2001c02f0006 0x5f402c8717012a))))) (q (q (q (q (w 0x12401d817b02fe 0xdfa000c00300aa 0xc1c01582dd06ba 0x16ac02c889f012e) (w 0x43c014815501da 0xc022805500a6 0xfc003402b8002 0x1ada017c1a100ba)) (q (w 0xbc16d87970062 0xac02c8111113e 0x43c02280530002 0x42000c0290006) (w 0x13405a803f15ae 0x164014801911f6 0x2da001c1570016 0xc06b801180c6))) (q (q (w 0x56400580290126 0x1a5a001c00102ae 0xcc16d86d902c6 0x58450f86b68057) (w 0x1d43cb86d90056 0x114029889f05b6 0xcc02c8003021e 0x11c3d140018002)) (q (w 0x26a001c73d0d6e 0x564016891d1282 0x3a4008402b82ae 0x5e4014815902ae) (w 0xa4008402b8056 0x460ac802b00e2 0x12431080951065 0x174003402b80aa)))) (q (q (q (w 0x2b5c003402f94ae 0xaa018c03f00ba 0x164008803f005e 0x1cc2ae8520805f) (w 0x10a424883cd003e 0xddc20b82db02de 0x186c32b84a50006 0x44409f81b30c1e)) (q (w 0x1c2408683990052 0x14c00088bb021e 0x1640158017005e 0xac22b8011008a) (w 0xe008804500b2 0x314082805d04d5 0x56c01280bf07ee 0xfc02c802b01b6))) (q (q (w 0x15402980010006 0x1940ac40018022 0xe022825d09b6 0x4604180f102ad) (w 0x11400281db035d 0x9616982de803f 0x11400f80610031 0x193c05880108033)) (q (w 0xa402280ad02f2 0x2b5c11d401f8002 0x1ec2017c05d007e 0x9635c87ab004a) (w 0x114014801d0221 0x19ea00ec0250116 0x40014039831e 0xee2d580508007)))))) (q (q (q (q (q (w 0x9041ee811313c5 0xd6434b868705e2 0x28ec02782f706ba 0x208401d8039008f) (w 0xbbc18382631056 0x2bc1da80b90366 0x18fc02c8003113e 0xe60aa8001007a)) (q (w 0x18542d580470c91 0xbac18382630056 0x2e401c810f076a 0xf402c8003113e) (w 0x80c01140398002 0xdbc0858119018e 0x1e5c04b82f1021e 0x55405c80290072))) (q (q (w 0x18fc02c8003113e 0xd02001c001007a 0x26434c87ab00f6 0xac006809c8047) (w 0x8c018805d15ae 0x22405c803d02aa 0x44402c80010c7e 0xd2011c0290006)) (q (w 0xae014800100b2 0x1640888a1d0039 0xa40aa80230006 0xb404e4003807a) (w 0x40ab815911f6 0x1b43cc401d8052 0x12a011c00107d6 0x8c00e804500aa)))) (q (q (q (w 0x8200ec0010c7e 0x7431f80010056 0x51c03587b48047 0x1dc0088087013e) (w 0x5640bc88fb0082 0xd5c014811102ae 0x1f3421980688023 0xc2435f87b50dc2)) (q (w 0x92c0b681990057 0x169c0638041031a 0x5c0d9882b0556 0x66401588a6805b) (w 0x1aec0a386b68057 0xac12580d101a6 0xb40ad8077010e 0x68c0fe82b304b6))) (q (q (w 0x1741b5803f000e 0x12402a8067002e 0x164c4108011021e 0x6cc17785a71056) (w 0xa408881550556 0x4341cc854b06ae 0x16401e801f1176 0x4600e80230e12)) (q (w 0x2b5c20540038006 0x119a00bc02900ba 0x22400b868f0632 0x17c39e843102aa) (w 0x401e86cf0e7e 0xb3c3a5401d8052 0x10c405c863f003a 0x1b3c357805f0e7a))))) (q (q (q (q (w 0xa439f8001007a 0xf5c197401d8006 0x7402c81110e9a 0xc36786af0e7e) (w 0x8200ec029007a 0x74000800300be 0xc643a340218052 0x1ec022828f0e7a)) (q (w 0xfc00b868f02f2 0x84088874502aa 0xd4a00bc0030052 0xd5c41080c7134e) (w 0x22ec2a582ef00fe 0x284408882e300b2 0xf400b801f0052 0x840018745003a))) (q (q (w 0x400c40038052 0x1ba00bc0030052 0x940df80d102c2 0x1640aa802f143a) (w 0xa401b80330016 0x401e80e7002e 0xc01b80110006 0x5dc1c940038052)) (q (w 0x402480450086 0x4601f800c8017 0x40b980430009 0x1140ab80db00e2) (w 0x272002c0110006 0x29c05080b9012a 0x1740008a1f13e2 0x1c04240118006)))) (q (q (q (w 0x205c40a80490146 0xc02e81a10002 0x401f823a802f 0x1740028011002e) (w 0x1f4002c0030342 0x9c11d40118006 0x1401f880100ba 0x4600880010006)) (q (w 0x34003800b0169 0x1c401f81a100ba 0x4002801106c2 0xe00480018006) (w 0x2002c2c30001 0x4c0004007801e 0x2e16080008013 0x2006c6f70001))) (q (q (w 0x294131400f8ee6 0x13ac02b82f1076e 0xcc3b4805b0ef2 0x1c841ac835b0c36) (w 0x4fc2fe871b0b2a 0x1dec054876d0632 0x1c006800f0ede 0x1400080090006)) (q (w 0xa3c3bc40118016 0x1db418c80110027 0x4002877b0152 0x13ac23a40118016) (w 0x1dc0ac810f00a6 0x186c054876d0022 0xc003877b027e 0x2c00280010012))))))) (q (q (q (w 0x135c19384e88023 0x126c05984c30036 0x18d40a585d1146a 0x1c8417586450366) (w 0xd541738011002a 0x17f4054876d0632 0x8d40e38199027e 0x343bd84dd0ef2)) (q (w 0x240038001001e 0x24400580050006 0x1db439083570022 0x1dec09f85fd0152) (w 0x3600580050002 0xc6400680130ed1 0x43bd80a90eda 0x1fca006c00b000a))) (q (q (w 0x1b343b381590852 0x186c008800d00ee 0x2a43b68319027e 0x2400180070ef6) (w 0x55400580050002 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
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
  intro h39 h55 h56 h59 h61 h79 h80 h94 h95 h96 h111 h120 h123 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u117 := (R u127 (R u120 (R u119 Z2834 119) 120) 127)
  have u115 := (R u127 (R u120 (R u119 Z2837 119) 120) 127)
  have u87 := (R u127 (R u120 (R u119 Z2841 119) 120) 127)
  have good : Claims4 f s2577036 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u120 (R u96 Z1228 96) 120),Z2269,Z3697⟩,⟨(R u79 Z328 79),Z1447,Z2453,Z3884⟩,⟨Z601,(R u98 Z1827 98),Z2922,Z3997⟩,⟨(R u82 Z906 82),Z2088,(R u63 Z3267 63),Z4100⟩⟩,⟨⟨(R u1 Z104 1),Z1280,(R Z2324 u111 111),Z3756⟩,⟨(R u1 Z421 1),(R u96 (R u94 Z1539 94) 96),(R (R Z2537 u115 115) u117 117),Z3915⟩,⟨(R u79 Z647 79),(R (R Z1901 u103 103) u117 117),Z2972,(R Z4023 u87 87)⟩,⟨(R (R Z966 u87 87) u115 115),(R u34 Z2128 34),Z3434,Z4130⟩⟩,⟨⟨Z172,Z1341,Z2354,Z3799⟩,⟨Z498,(R u98 (R u65 Z1692 65) 98),Z2655,(R Z3935 u117 117)⟩,⟨(R Z695 u30 30),(R u98 Z1948 98),Z3082,Z4042⟩,⟨(R u82 Z1012 82),(R (R Z2217 u111 111) u123 123),Z3542,Z4149⟩⟩,⟨⟨(R u65 Z231 65),Z1402,Z2376,Z3854⟩,⟨Z546,(R u39 Z1752 39),Z2761,(R Z3955 u115 115)⟩,⟨Z790,Z2052,Z3191,Z4062⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2242,Z3613,(R u94 (R u82 Z1120 82) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1242,Z2273,Z3718⟩,⟨Z383,(R (R Z1471 u30 30) u61 61),Z2459,Z3896⟩,⟨(R Z614 u80 80),(R u98 Z1837 98),(R (R Z2938 u59 59) u61 61),Z4004⟩,⟨(R u82 Z912 82),Z2096,Z3325,Z4116⟩⟩,⟨⟨(R u65 Z117 65),Z1286,Z2329,Z3762⟩,⟨(R u65 Z434 65),(R u94 Z1551 94),(R u34 (R u18 Z2560 18) 34),Z3920⟩,⟨Z654,(R u34 Z1910 34),Z2990,(R Z4027 u87 87)⟩,⟨(R u18 Z974 18),(R u98 Z2152 98),Z3456,Z4134⟩⟩,⟨⟨Z186,(R Z1364 u59 59),Z2359,Z3813⟩,⟨Z515,(R u98 Z1730 98),(R u120 Z2690 120),Z3941⟩,⟨(R u94 Z707 94),(R u39 Z1962 39),(R Z3096 u59 59),Z4047⟩,⟨Z1032,(R (R Z2221 u111 111) u123 123),Z3574,(R Z4155 u115 115)⟩⟩,⟨⟨Z249,Z1414,Z2380,Z3861⟩,⟨(R u79 Z551 79),Z1766,(R Z2779 u56 56),Z3960⟩,⟨(R u18 (R u1 Z833 1) 18),(R u120 Z2056 120),(R (R Z3200 u30 30) u61 61),Z4082⟩,⟨(R Z1153 u55 55),Z2254,Z3635,(R Z1153 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1254,Z2283,Z3724⟩,⟨Z398,(R (R Z1499 u95 95) u125 125),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3902⟩,⟨Z624,(R u98 Z1841 98),(R (R Z2961 u123 123) u125 125),Z4011⟩,⟨Z922,Z2109,Z3333,Z4121⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1316 82),Z2333,Z3773⟩,⟨(R u65 Z446 65),(R u96 (R u94 Z1643 94) 96),(R u98 (R u82 Z2586 82) 98),Z3924⟩,⟨(R u79 Z659 79),(R u34 Z1922 34),Z2997,(R Z4032 u87 87)⟩,⟨(R u82 Z998 82),(R u98 Z2160 98),Z3489,Z4139⟩⟩,⟨⟨Z194,(R Z1388 u95 95),Z2365,Z3830⟩,⟨Z522,(R u98 Z1736 98),Z2706,Z3945⟩,⟨(R u79 Z761 79),(R (R u39 Z1982 39) u55 55),Z3117,Z4052⟩,⟨Z1043,Z2226,Z3579,(R Z4160 u117 117)⟩⟩,⟨⟨Z289,(R u96 Z1426 96),(R u63 (R u39 Z2390 39) 63),Z3873⟩,⟨Z562,(R u34 Z1800 34),(R u120 (R u119 Z2888 119) 120),Z3984⟩,⟨(R u82 (R u65 Z859 65) 82),Z2065,(R u94 Z3222 94),Z4088⟩,⟨Z1185,Z2258,Z3654,Z1185⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1265,(R Z2302 u61 61),Z3738⟩,⟨(R Z403 u80 80),(R u96 (R u94 Z1530 94) 96),Z2488,Z3909⟩,⟨Z637,(R u39 Z1866 39),Z2965,(R Z4017 u87 87)⟩,⟨Z935,Z2117,Z3341,Z4125⟩⟩,⟨⟨Z139,(R u94 (R u82 Z1325 82) 94),Z2343,Z3791⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1666 1) 34),(R (R Z2616 u55 55) u59 59),Z3931⟩,⟨Z669,(R u98 Z1937 98),Z3015,Z4037⟩,⟨(R u82 Z1008 82),(R Z2193 u59 59),Z3503,(R Z4143 u117 117)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1393 u95 95) u123 123),Z2370,Z3840⟩,⟨Z542,(R u98 Z1742 98),(R (R Z2722 u55 55) u61 61),Z3951⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u39 Z2013 39),(R (R Z3122 u123 123) u128 128),Z4057⟩,⟨(R u18 Z1089 18),Z2233,Z3593,Z4167⟩⟩,⟨⟨Z306,(R u96 Z1437 96),Z2435,Z3880⟩,⟨Z575,(R u34 Z1811 34),(R u120 Z2897 120),Z3991⟩,⟨(R u18 (R Z900 u2 2) 18),Z2077,(R u63 Z3236 63),(R Z4092 u115 115)⟩,⟨(R u120 Z1224 120),Z2265,Z3683,(R u120 Z1224 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1235,Z2270,Z3703⟩,⟨(R u79 Z331 79),Z1464,Z2456,Z3885⟩,⟨Z611,(R u98 Z1828 98),(R (R Z2933 u59 59) u61 61),Z3998⟩,⟨(R u82 Z907 82),Z2089,(R u63 Z3270 63),Z4102⟩⟩,⟨⟨Z113,Z1282,(R (R Z2325 u111 111) u125 125),Z3758⟩,⟨(R u1 Z423 1),(R u96 (R u94 Z1540 94) 96),Z2541,Z3916⟩,⟨(R u79 Z648 79),(R (R Z1904 u103 103) u117 117),Z2977,(R Z4024 u87 87)⟩,⟨Z970,(R u98 Z2145 98),Z3437,Z4131⟩⟩,⟨⟨Z174,Z1344,Z2356,Z3800⟩,⟨(R Z509 u66 66),(R u98 (R u65 Z1694 65) 98),Z2656,Z3937⟩,⟨(R u94 Z703 94),(R u98 Z1949 98),Z3085,Z4043⟩,⟨Z1023,(R Z2218 u111 111),Z3543,Z4150⟩⟩,⟨⟨(R u65 Z232 65),Z1403,Z2377,Z3858⟩,⟨Z547,(R u39 Z1763 39),Z2762,(R Z3956 u117 117)⟩,⟨Z792,(R u120 Z2053 120),Z3194,Z4063⟩,⟨Z1130,Z2250,Z3620,Z1130⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1247,Z2274,Z3719⟩,⟨Z385,(R Z1473 u61 61),Z2460,Z3899⟩,⟨(R Z616 u80 80),(R u98 Z1838 98),Z2948,(R Z4006 u115 115)⟩,⟨(R u82 Z914 82),Z2102,Z3327,Z4117⟩⟩,⟨⟨(R u65 Z118 65),Z1288,Z2330,Z3763⟩,⟨(R u65 Z437 65),(R u63 Z1566 63),(R u34 (R u18 Z2561 18) 34),Z3921⟩,⟨(R u79 Z656 79),(R u34 Z1911 34),Z2992,(R (R Z4028 u87 87) u115 115)⟩,⟨(R u18 Z983 18),(R u98 Z2154 98),Z3458,(R Z4135 u115 115)⟩⟩,⟨⟨Z187,(R Z1366 u59 59),Z2361,Z3816⟩,⟨Z516,(R u98 Z1731 98),(R u120 Z2691 120),Z3942⟩,⟨(R u94 Z716 94),(R u39 Z1965 39),Z3111,Z4048⟩,⟨Z1037,(R (R Z2222 u111 111) u123 123),Z3575,(R Z4156 u115 115)⟩⟩,⟨⟨Z261,(R Z1415 u32 32),Z2381,Z3863⟩,⟨(R u79 Z555 79),Z1781,(R u120 Z2793 120),(R Z3981 u87 87)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u120 Z2057 120),(R (R Z3201 u30 30) u61 61),Z4083⟩,⟨(R Z1154 u55 55),Z2255,Z3637,(R Z1154 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1259,(R Z2297 u61 61),Z3733⟩,⟨(R Z400 u80 80),(R u96 (R u94 Z1527 94) 96),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3905⟩,⟨Z625,Z1852,(R Z2962 u123 123),Z4012⟩,⟨Z924,Z2112,Z3335,Z4122⟩⟩,⟨⟨(R u65 Z128 65),(R u94 (R u82 Z1319 82) 94),Z2339,Z3774⟩,⟨(R u65 Z447 65),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R u98 (R u82 Z2587 82) 98),Z3927⟩,⟨(R u79 Z660 79),(R u34 Z1924 34),Z2998,(R Z4033 u87 87)⟩,⟨(R u82 Z999 82),(R u98 Z2161 98),Z3491,Z4140⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1389 u95 95) u123 123),Z2367,Z3833⟩,⟨Z528,(R u98 Z1737 98),Z2710,Z3947⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R (R u39 Z1983 39) u55 55),(R (R Z3118 u123 123) u128 128),Z4054⟩,⟨(R (R Z1072 u87 87) u117 117),Z2228,Z3582,(R Z4161 u117 117)⟩⟩,⟨⟨(R Z296 u66 66),(R u96 Z1427 96),(R u63 Z2394 63),Z3874⟩,⟨Z565,(R u34 Z1802 34),(R u120 (R u119 Z2891 119) 120),Z3985⟩,⟨(R u82 (R u65 Z862 65) 82),Z2067,(R u94 Z3223 94),Z4089⟩,⟨Z1188,Z2259,Z3665,Z1188⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1268,Z2309,Z3739⟩,⟨(R Z404 u80 80),(R u94 Z1533 94),Z2499,Z3911⟩,⟨Z638,(R u39 Z1867 39),Z2966,(R Z4018 u87 87)⟩,⟨Z936,(R u34 Z2119 34),Z3349,Z4126⟩⟩,⟨⟨Z146,(R u82 Z1329 82),Z2344,Z3792⟩,⟨Z460,(R u34 (R u1 Z1668 1) 34),(R (R Z2619 u55 55) u59 59),Z3932⟩,⟨Z671,(R u98 Z1942 98),Z3016,Z4039⟩,⟨(R u82 Z1009 82),(R Z2195 u59 59),Z3538,(R Z4144 u117 117)⟩⟩,⟨⟨(R u65 Z221 65),Z1394,Z2371,Z3841⟩,⟨(R u79 Z543 79),(R u98 (R Z1745 u66 66) 98),(R (R Z2724 u55 55) u61 61),Z3952⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u39 Z2016 39),(R Z3123 u128 128),Z4058⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2235,Z3594,(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨(R u39 Z310 39),(R u96 Z1438 96),Z2446,Z3881⟩,⟨Z588,(R u34 Z1815 34),(R (R u120 Z2911 120) u128 128),Z3992⟩,⟨(R u82 Z901 82),Z2080,(R u63 Z3246 63),(R Z4094 u117 117)⟩,⟨(R u96 Z1225 96),Z2266,Z3684,(R u96 Z1225 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1236,Z2271,Z3706⟩,⟨(R (R Z349 u87 87) u103 103),(R (R Z1469 u30 30) u61 61),Z2457,Z3886⟩,⟨(R Z612 u80 80),(R u98 Z1829 98),(R (R Z2934 u59 59) u61 61),Z4000⟩,⟨(R u82 Z909 82),Z2091,Z3317,Z4114⟩⟩,⟨⟨(R u65 Z115 65),Z1283,(R (R Z2326 u111 111) u125 125),Z3759⟩,⟨(R u1 Z424 1),(R u96 (R u94 Z1541 94) 96),(R u34 (R u18 Z2551 18) 34),Z3917⟩,⟨Z651,Z1905,Z2978,(R Z4025 u87 87)⟩,⟨(R u18 Z972 18),(R u98 Z2148 98),Z3439,Z4132⟩⟩,⟨⟨Z175,Z1349,Z2357,Z3803⟩,⟨(R Z510 u66 66),(R u98 (R u65 Z1695 65) 98),(R Z2670 u56 56),Z3938⟩,⟨Z704,Z1955,(R Z3092 u59 59),(R Z4044 u115 115)⟩,⟨Z1025,(R (R Z2219 u111 111) u123 123),Z3553,Z4152⟩⟩,⟨⟨(R u65 Z233 65),Z1404,Z2378,Z3859⟩,⟨Z548,(R u39 Z1764 39),Z2763,Z3958⟩,⟨Z795,(R u120 Z2054 120),(R Z3198 u61 61),Z4064⟩,⟨Z1141,Z2252,Z3632,Z1141⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1248,Z2275,Z3721⟩,⟨Z386,(R u94 Z1479 94),Z2472,(R Z3900 u87 87)⟩,⟨(R Z617 u80 80),(R u98 Z1839 98),(R (R Z2959 u123 123) u125 125),(R Z4007 u117 117)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2103,Z3328,(R Z4118 u115 115)⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1297 18),Z2331,Z3764⟩,⟨(R u65 Z440 65),(R u63 Z1568 63),(R u98 (R u82 Z2577 82) 98),(R Z3922 u87 87)⟩,⟨(R u79 Z657 79),(R u34 Z1916 34),Z2994,(R (R Z4029 u87 87) u117 117)⟩,⟨(R u18 Z985 18),(R u98 Z2157 98),Z3469,(R Z4136 u117 117)⟩⟩,⟨⟨(R Z190 u66 66),(R Z1367 u59 59),Z2362,Z3817⟩,⟨Z520,(R u98 Z1732 98),(R u120 Z2692 120),(R Z3943 u87 87)⟩,⟨(R u94 Z717 94),(R u39 Z1971 39),Z3112,Z4049⟩,⟨Z1038,Z2223,Z3577,(R Z4157 u115 115)⟩⟩,⟨⟨(R Z270 u2 2),(R u96 Z1421 96),(R u63 Z2385 63),Z3866⟩,⟨(R u79 Z556 79),(R (R Z1795 u103 103) u115 115),(R u120 Z2794 120),(R Z3982 u87 87)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2059 u103 103),Z3220,Z4084⟩,⟨(R Z1155 u55 55),Z2256,Z3639,(R Z1155 u55 55)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1262,(R Z2299 u61 61),Z3735⟩,⟨(R Z401 u80 80),(R u96 (R u94 Z1528 94) 96),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3907⟩,⟨Z626,(R u39 Z1854 39),(R Z2963 u125 125),Z4014⟩,⟨Z926,Z2114,Z3337,Z4123⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1322 82),Z2341,Z3787⟩,⟨(R u65 Z449 65),Z1659,Z2597,Z3929⟩,⟨Z663,(R u98 Z1932 98),Z3003,Z4034⟩,⟨(R u82 Z1000 82),Z2170,Z3495,(R Z4141 u115 115)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1390 u95 95) u123 123),Z2368,Z3835⟩,⟨Z532,(R u98 Z1739 98),Z2719,Z3948⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R (R u39 Z1984 39) u55 55),(R (R Z3119 u123 123) u128 128),Z4055⟩,⟨Z1076,Z2229,Z3589,Z4165⟩⟩,⟨⟨(R Z298 u66 66),(R u96 Z1432 96),(R u63 (R u39 Z2396 39) 63),Z3875⟩,⟨Z571,(R u34 Z1803 34),(R u120 (R u119 Z2892 119) 120),Z3986⟩,⟨(R u82 (R u65 Z864 65) 82),Z2070,(R (R Z3224 u125 125) u128 128),Z4090⟩,⟨(R u96 Z1222 96),Z2261,Z3680,(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1274,Z2311,Z3741⟩,⟨(R Z405 u80 80),(R u94 Z1536 94),Z2512,(R Z3912 u115 115)⟩,⟨(R u79 Z645 79),(R u39 Z1868 39),Z2968,(R Z4020 u87 87)⟩,⟨Z937,(R u34 Z2122 34),Z3372,(R Z4127 u115 115)⟩⟩,⟨⟨Z158,(R u94 (R u82 Z1331 82) 94),Z2345,Z3794⟩,⟨Z471,(R u34 (R u1 Z1669 1) 34),(R (R Z2620 u55 55) u59 59),Z3933⟩,⟨Z678,(R u98 Z1943 98),Z3017,Z4040⟩,⟨(R u82 Z1010 82),(R Z2196 u59 59),Z3539,Z4147⟩⟩,⟨⟨(R u65 Z225 65),Z1397,Z2374,Z3847⟩,⟨(R u79 Z544 79),Z1746,(R (R Z2726 u55 55) u61 61),Z3953⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u39 Z2020 39),Z3177,(R Z4059 u115 115)⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2236,Z3595,(R u94 (R u82 Z1113 82) 94)⟩⟩,⟨⟨(R u39 Z316 39),(R u96 Z1439 96),Z2448,Z3882⟩,⟨Z590,Z1824,Z2912,Z3995⟩,⟨(R u82 Z902 82),Z2083,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4097⟩,⟨(R u120 (R u96 Z1226 96) 120),Z2267,Z3686,(R u120 (R u96 Z1226 96) 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1239,Z2272,Z3716⟩,⟨Z353,(R (R Z1470 u30 30) u61 61),Z2458,Z3895⟩,⟨(R Z613 u80 80),(R u98 Z1836 98),(R (R Z2935 u59 59) u61 61),Z4003⟩,⟨(R u82 Z910 82),Z2093,Z3318,Z4115⟩⟩,⟨⟨(R u65 Z116 65),Z1285,(R (R Z2328 u111 111) u125 125),Z3760⟩,⟨(R u1 Z426 1),(R u96 (R u94 Z1542 94) 96),(R u34 (R u18 Z2557 18) 34),Z3918⟩,⟨Z653,(R u34 Z1906 34),Z2989,(R Z4026 u87 87)⟩,⟨(R u18 Z973 18),(R u98 Z2151 98),Z3451,Z4133⟩⟩,⟨⟨Z185,(R Z1363 u59 59),Z2358,Z3806⟩,⟨Z512,(R u34 (R Z1729 u2 2) 34),(R Z2673 u56 56),Z3939⟩,⟨(R u94 Z705 94),(R u39 Z1959 39),(R Z3094 u59 59),(R Z4045 u117 117)⟩,⟨Z1027,(R Z2220 u123 123),Z3572,(R (R Z4153 u115 115) u117 117)⟩⟩,⟨⟨(R u65 Z238 65),Z1410,Z2379,Z3860⟩,⟨(R u79 Z550 79),(R u39 Z1765 39),(R Z2776 u56 56),Z3959⟩,⟨(R (R Z802 u15 15) u32 32),Z2055,(R (R Z3199 u30 30) u61 61),Z4081⟩,⟨(R Z1151 u55 55),Z2253,Z3633,(R Z1151 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1251,Z2276,Z3722⟩,⟨Z389,(R u94 Z1481 94),(R (R Z2482 u111 111) u128 128),Z3901⟩,⟨Z618,(R u98 Z1840 98),(R (R Z2960 u123 123) u125 125),(R Z4008 u117 117)⟩,⟨Z917,Z2106,Z3331,(R Z4119 u117 117)⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1303 18),Z2332,Z3771⟩,⟨(R u65 Z443 65),(R u63 Z1571 63),(R u98 (R u82 Z2583 82) 98),Z3923⟩,⟨(R u79 Z658 79),(R u34 Z1917 34),Z2995,(R Z4031 u87 87)⟩,⟨(R u82 Z997 82),(R u98 Z2158 98),Z3488,Z4138⟩⟩,⟨⟨(R Z191 u66 66),Z1370,Z2363,Z3823⟩,⟨Z521,(R u98 Z1735 98),(R Z2697 u115 115),Z3944⟩,⟨(R Z719 u80 80),(R (R u39 Z1979 39) u55 55),Z3113,Z4051⟩,⟨Z1039,Z2224,Z3578,(R Z4159 u117 117)⟩⟩,⟨⟨Z276,(R u96 Z1425 96),(R u63 Z2388 63),Z3868⟩,⟨(R u79 Z557 79),Z1799,(R Z2804 u117 117),Z3983⟩,⟨(R u18 (R u1 Z840 1) 18),Z2064,(R u94 Z3221 94),Z4086⟩,⟨Z1182,Z2257,Z3641,Z1182⟩⟩⟩,⟨⟨⟨Z88,Z1264,(R Z2300 u61 61),Z3737⟩,⟨Z402,(R u96 (R u94 Z1529 94) 96),(R (R Z2487 u80 80) u128 128),Z3908⟩,⟨Z628,(R u39 Z1855 39),(R (R Z2964 u123 123) u125 125),Z4016⟩,⟨Z934,Z2115,Z3339,Z4124⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1323 82),Z2342,Z3789⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1663 1) 34),(R (R Z2615 u55 55) u59 59),Z3930⟩,⟨Z664,(R u98 Z1936 98),Z3004,Z4036⟩,⟨(R u82 Z1007 82),(R Z2191 u59 59),Z3496,(R Z4142 u115 115)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1392 u95 95) u123 123),Z2369,Z3837⟩,⟨(R u79 Z539 79),(R u98 Z1740 98),(R (R Z2721 u55 55) u61 61),Z3950⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2011,(R (R Z3120 u123 123) u128 128),Z4056⟩,⟨(R u18 Z1083 18),Z2230,Z3591,Z4166⟩⟩,⟨⟨Z300,(R u96 Z1433 96),(R u63 (R u39 Z2399 39) 63),Z3876⟩,⟨Z572,(R u34 Z1810 34),(R u120 (R u119 Z2895 119) 120),Z3990⟩,⟨(R u82 (R u65 Z866 65) 82),Z2076,(R u63 Z3235 63),(R Z4091 u115 115)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z2262,Z3682,(R u120 (R u96 Z1223 96) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1277,(R (R Z2323 u111 111) u125 125),Z3745⟩,⟨Z406,(R u96 (R u94 Z1538 94) 96),Z2513,(R Z3913 u117 117)⟩,⟨(R u79 Z646 79),Z1877,Z2969,(R Z4021 u87 87)⟩,⟨Z938,(R u34 Z2125 34),Z3432,(R Z4128 u117 117)⟩⟩,⟨⟨Z159,(R u94 (R u82 Z1332 82) 94),Z2349,Z3795⟩,⟨Z472,(R u98 (R u65 Z1689 65) 98),Z2647,(R Z3934 u115 115)⟩,⟨(R Z694 u30 30),(R u98 Z1944 98),Z3071,Z4041⟩,⟨(R u82 Z1011 82),Z2200,Z3540,Z4148⟩⟩,⟨⟨(R u65 Z227 65),Z1398,Z2375,Z3848⟩,⟨(R u79 Z545 79),(R u39 Z1751 39),Z2753,Z3954⟩,⟨Z788,(R u120 Z2051 120),Z3188,(R Z4060 u117 117)⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2240,Z3596,(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨(R u39 Z319 39),Z1444,Z2450,Z3883⟩,⟨Z599,(R u98 Z1826 98),Z2920,Z3996⟩,⟨(R u82 Z903 82),Z2086,(R u63 Z3265 63),Z4098⟩,⟨(R u120 Z1227 120),Z2268,Z3688,(R u120 Z1227 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
