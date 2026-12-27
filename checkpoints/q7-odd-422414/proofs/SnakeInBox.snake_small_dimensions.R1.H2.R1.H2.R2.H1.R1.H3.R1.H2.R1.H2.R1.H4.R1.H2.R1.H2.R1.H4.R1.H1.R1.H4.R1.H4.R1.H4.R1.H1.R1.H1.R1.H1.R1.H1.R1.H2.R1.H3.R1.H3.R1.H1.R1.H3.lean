import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s1864987 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 811075) (lf 1990891) (lf 16912449626)) (node (lf 10403094675) (lf 132506252353737) (lf 3440987) (lf 10403094675)) (node (lf 10403111055) (lf 68725718605901) (lf 126453501706256) (lf 10403111055)) (node (lf 12685058227) (lf 15906726115) (lf 126455514972206) (lf 12685058227))) (node (node (lf 11208351879) (lf 1630279) (lf 3482023) (lf 133056342933606)) (node (lf 47830433718291) (lf 14832804051) (lf 3506535) (lf 47830433718291)) (node (lf 15302295714) (lf 12986944727638820388896) (lf 128653061865496) (lf 15302295714)) (node (lf 828762948696850582) (lf 1657386792527921200) (lf 131953610063926) (lf 828762948696850582))) (node (node (lf 10403045515) (lf 15638077641) (lf 3227941) (lf 10403045515)) (node (lf 84628054144109948558278664) (lf 118761685926038) (lf 3391859) (lf 84628054144109948558278664)) (node (lf 1053937981793255562) (lf 1908965) (lf 138548935098396) (lf 1053937981793255562)) (node (lf 16711622809) (lf 134706483585203) (lf 138550948364346) (lf 16711622809))) (node (node (lf 11745239183) (lf 14027432077) (lf 3162443) (lf 11745239183)) (node (lf 837755303000948874) (lf 123709622493337) (lf 3441021) (lf 837755303000948874)) (node (lf 11879702673) (lf 66528037642313) (lf 15704809578) (lf 11879702673)) (node (lf 12685058205) (lf 66528306077753) (lf 14362034262) (lf 12685058205)))) (node (node (node (lf 1597575) (lf 1859779) (lf 2072701) (lf 133055940280416)) (node (lf 14161207443) (lf 1728595) (lf 3318163) (lf 14161207443)) (node (lf 10335993998) (lf 139103322218709) (lf 138548129792016) (lf 10335993998)) (node (lf 12416622741) (lf 68727060930667) (lf 136351119769646) (lf 12416622741))) (node (node (lf 13356032135) (lf 5839052807) (lf 3457297) (lf 133057014022256)) (node (lf 10268893319) (lf 14564368533) (lf 3457387) (lf 10268893319)) (node (lf 127005338427527) (lf 1859683) (lf 10940022812) (lf 127005338427527)) (node (lf 100617260679318) (lf 132506990739664) (lf 12482797626) (lf 100617260679318))) (node (node (lf 15944059559947) (lf 1663051) (lf 3162419) (lf 15944059559947)) (node (lf 972861642219094152) (lf 66526963769431) (lf 3375481) (lf 972861642219094152)) (node (lf 1433647) (lf 1612345848116297798) (lf 12215148598) (lf 1433647)) (node (lf 12685107371) (lf 2007157) (lf 1597530) (lf 12685107371))) (node (node (lf 1187857) (lf 183623811153990) (lf 3440975) (lf 1187857)) (node (lf 85835946946058649289785356) (lf 9150593986187843240136) (lf 83572547584016) (lf 85835946946058649289785356)) (node (lf 1466419) (lf 136905372803303) (lf 16241680498) (lf 1466419)) (node (lf 483383) (lf 1693419987324829752) (lf 128657222615126) (lf 483383)))) (node (node (node (lf 1335443) (lf 1679555) (lf 1711436585126035516) (lf 15705350250)) (node (lf 15944596496403) (lf 63227623530515) (lf 3473761) (lf 15944596496403)) (node (lf 53328528744465) (lf 139103322218653) (lf 100065759117336) (lf 53328528744465)) (node (lf 9002857885867424759956) (lf 68727060930637) (lf 13087719478) (lf 9002857885867424759956))) (node (node (lf 109960827576454) (lf 963880284776317062) (lf 3408153) (lf 138555109113976)) (node (lf 12282159251) (lf 1540279456911474758) (lf 3375473) (lf 12282159251)) (node (lf 3825606697) (lf 106994141370980030466244642) (lf 13087506460) (lf 3825606697)) (node (lf 66524279021593) (lf 1990771) (lf 123157785346106) (lf 66524279021593))) (node (node (lf 112709673787531) (lf 6107521035) (lf 3547567) (lf 112709673787531)) (node (lf 1269787) (lf 66526963769369) (lf 3473785) (lf 1269787)) (node (lf 792729753094504590) (lf 128108608643239) (lf 14362001443) (lf 792729753094504590)) (node (lf 1548349) (lf 68727597867061) (lf 15436636262) (lf 1548349))) (node (node (lf 82209907429036952849055752) (lf 1712209) (lf 3359063) (lf 82209907429036952849055752)) (node (lf 103914386186389) (lf 1558296054712647754) (lf 95667175669776) (lf 103914386186389)) (node (lf 133602945179827) (lf 1080992019110461640) (lf 102266258800686) (lf 133602945179827)) (node (lf 12685090993) (lf 136905574121688) (lf 15033172058) (lf 12685090993)))) (node (node (node (lf 4764852231) (lf 1876169) (lf 3187075) (lf 16644874360)) (node (lf 954848893111279762) (lf 1089987672217763986) (lf 3309923) (lf 954848893111279762)) (node (lf 1400995) (lf 12986944727638820388896) (lf 10201284632) (lf 1400995)) (node (lf 3691405351) (lf 1135039063399366860) (lf 12214640694) (lf 3691405351))) (node (node (lf 5033271307) (lf 14027399367) (lf 3391773) (lf 5033271307)) (node (lf 14429905047) (lf 119311441748119) (lf 3482023) (lf 14429905047)) (node (lf 102816082649227) (lf 827491) (lf 15369207836) (lf 102816082649227)) (node (lf 12416639129) (lf 1666395090623021106) (lf 128655343566906) (lf 12416639129))) (node (node (lf 1140973575) (lf 7315497035) (lf 3293509) (lf 1140973575)) (node (lf 10537361547) (lf 123709622509769) (lf 3219847) (lf 10537361547)) (node (lf 96218677297294) (lf 127558852591782) (lf 15033720928) (lf 96218677297294)) (node (lf 68723570745373) (lf 139104933028021) (lf 16241279043) (lf 68723570745373))) (node (node (lf 936828446616682632) (lf 62128917192777) (lf 3490135) (lf 936828446616682632)) (node (lf 990878240020267148) (lf 1810525) (lf 9664413712) (lf 990878240020267148)) (node (lf 8929061900174174208146) (lf 59930565173323) (lf 11677679662) (lf 8929061900174174208146)) (node (lf 1507504) (lf 1121530463204868280) (lf 15704342618) (lf 1507504))))) (node (node (node (node (lf 1138823) (lf 1630403) (lf 1990843) (lf 15369764960)) (node (lf 12013707411) (lf 123709085524113) (lf 3473755) (lf 12013707411)) (node (lf 1261718) (lf 68725718605853) (lf 131951059927056) (lf 1261718)) (node (lf 12148170901) (lf 15772442795) (lf 128654538260526) (lf 12148170901))) (node (node (lf 13355835527) (lf 5839069255) (lf 3514795) (lf 138553901154406)) (node (lf 47832447000599) (lf 14295916693) (lf 3342697) (lf 47832447000599)) (node (lf 1368103) (lf 15101296856) (lf 131951596797976) (lf 1368103)) (node (lf 101167352135846) (lf 1657386792527724592) (lf 133053121708086) (lf 101167352135846))) (node (node (lf 11476787339) (lf 14027399305) (lf 3260709) (lf 11476787339)) (node (lf 84628054252200188107210772) (lf 118761685827734) (lf 3424627) (lf 84628054252200188107210772)) (node (lf 1053944578863022218) (lf 1941733) (lf 11677319203) (lf 1053944578863022218)) (node (lf 1116994424628740248) (lf 16309313715) (lf 14362001475) (lf 1116994424628740248))) (node (node (lf 11745222795) (lf 15906611405) (lf 3457357) (lf 11745222795)) (node (lf 1286173) (lf 136904298930377) (lf 3473789) (lf 1286173)) (node (lf 16174686383) (lf 66528037642281) (lf 16107044899) (lf 16174686383)) (node (lf 16980091061) (lf 1693419988130267224) (lf 123159664394326) (lf 16980091061)))) (node (node (node (lf 1204363) (lf 630857) (lf 1711436585663037532) (lf 136354475212896)) (node (lf 12013756563) (lf 50033618231379) (lf 3375457) (lf 12013756563)) (node (lf 18143888220177) (lf 123709890928797) (lf 85772107743256) (lf 18143888220177)) (node (lf 16443187381) (lf 62129722712141) (lf 138550143057966) (lf 16443187381))) (node (node (lf 13745036271623) (lf 98531217821732469624815622) (lf 3490065) (lf 136355548954736)) (node (lf 12282175639) (lf 16443482325) (lf 3506539) (lf 12282175639)) (node (lf 127005875298439) (lf 63229100089443) (lf 95667980976156) (lf 127005875298439)) (node (lf 1515577) (lf 132506990739632) (lf 13087752250) (lf 1515577))) (node (node (lf 24740957921293) (lf 6107537483) (lf 3211577) (lf 24740957921293)) (node (lf 972878684850667668) (lf 53332287348761) (lf 3408249) (lf 972878684850667668)) (node (lf 97318524510351) (lf 1612345848116297766) (lf 12482723875) (lf 97318524510351)) (node (lf 12685107355) (lf 68727597867123) (lf 15033983072) (lf 12685107355))) (node (node (lf 9346855575561) (lf 183623811153934) (lf 3457359) (lf 9346855575561)) (node (lf 85837127537679366701088780) (lf 8265118743802991411352) (lf 85771570872336) (lf 85837127537679366701088780)) (node (lf 92484965266054652776169490) (lf 132506789404873) (lf 16644333688) (lf 92484965266054652776169490)) (node (lf 483375) (lf 136905641238745) (lf 131955757547606) (lf 483375)))) (node (node (node (lf 1597587) (lf 1745091) (lf 16980353213) (lf 16107044965)) (node (lf 46731190542357) (lf 63228026216531) (lf 3490145) (lf 46731190542357)) (node (lf 417827) (lf 1135028616360984732) (lf 102264782405656) (lf 417827)) (node (lf 1499191) (lf 68727060930605) (lf 117659958689846) (lf 1499191))) (node (node (lf 109961364447366) (lf 1035937878814244998) (lf 3473689) (lf 109961364447366)) (node (lf 14429642899) (lf 1540279456911474710) (lf 3408241) (lf 14429642899)) (node (lf 7046897705) (lf 8634112179769926238370) (lf 117658213859356) (lf 7046897705)) (node (lf 11511308765289750364200) (lf 1666395641519816786) (lf 12483076154) (lf 11511308765289750364200))) (node (node (lf 112159850864778) (lf 99740291233316286277107722) (lf 3178821) (lf 112159850864778)) (node (lf 50029725442067) (lf 66526426767385) (lf 3506553) (lf 50029725442067)) (node (lf 96768768688294) (lf 128108608413863) (lf 14362632278) (lf 96768768688294)) (node (lf 33539064438813) (lf 139104933028083) (lf 15705071722) (lf 33539064438813))) (node (node (lf 97316511015053) (lf 7584096337) (lf 3408215) (lf 97316511015053)) (node (lf 121508719730843) (lf 1558296054712647706) (lf 100065222246416) (lf 121508719730843)) (node (lf 102816485367955) (lf 1117020816129425608) (lf 11677491246) (lf 102816485367955)) (node (lf 12617973936) (lf 136905574121656) (lf 827482) (lf 12617973936)))) (node (node (node (lf 9597689991) (lf 1745101) (lf 3326211) (lf 16913309820)) (node (lf 954862087250813074) (lf 1744981) (lf 3342691) (lf 954862087250813074)) (node (lf 1466531) (lf 1585320401323098144) (lf 123155503644696) (lf 1466531)) (node (lf 101717107957911) (lf 1974385) (lf 15369420854) (lf 101717107957911))) (node (node (lf 5033287691) (lf 14564270279) (lf 3522845) (lf 5033287691)) (node (lf 118209782145159) (lf 119311441649815) (lf 3506545) (lf 118209782145159)) (node (lf 129205167055019) (lf 860261) (lf 126454307012636) (lf 129205167055019)) (node (lf 16711622839) (lf 16443662563) (lf 131953878499386) (lf 16711622839))) (node (node (lf 3154255887) (lf 100344827939109294114947084) (lf 3342661) (lf 3154255887)) (node (lf 12550643867) (lf 136904298930391) (lf 3375485) (lf 12550643867)) (node (lf 1450033) (lf 127008761233574) (lf 1876131) (lf 1450033)) (node (lf 12685107381) (lf 9150688575524852891828) (lf 16241942642) (lf 12685107381))) (node (node (lf 1204243) (lf 62128917192721) (lf 3539287) (lf 1204243)) (node (lf 990895282651873428) (lf 68725987057755) (lf 123154966773776) (lf 990895282651873428)) (node (lf 1482805) (lf 1630362445917470794) (lf 123156980039726) (lf 1482805)) (node (lf 581699) (lf 2072819) (lf 16107044954) (lf 581699))))) (node (node (node (node (lf 1204359) (lf 1663171) (lf 1925307) (lf 126458870415456)) (node (lf 10403111059) (lf 132506252353681) (lf 3490139) (lf 10403111059)) (node (lf 1261710) (lf 68725987057693) (lf 133050571571216) (lf 1261710)) (node (lf 16443154611) (lf 1062978719843958954) (lf 131953073193006) (lf 16443154611))) (node (node (lf 11208417415) (lf 6912811079) (lf 3383707) (lf 136355146301546)) (node (lf 10268893331) (lf 14832836821) (lf 3359083) (lf 10268893331)) (node (lf 100617059360903) (lf 15101296848) (lf 136349643374616) (lf 100617059360903)) (node (lf 101167352135830) (lf 1657386792259289136) (lf 136351656640566) (lf 101167352135830))) (node (node (lf 11476885643) (lf 15638143177) (lf 3309861) (lf 11476885643)) (node (lf 84628054252200188107210760) (lf 118211594469526) (lf 3506547) (lf 84628054252200188107210760)) (node (lf 4094009387) (lf 2007269) (lf 11678277678) (lf 4094009387)) (node (lf 1531963) (lf 16309182643) (lf 14362894422) (lf 1531963))) (node (node (lf 11745222791) (lf 14832738445) (lf 3359055) (lf 11745222791)) (node (lf 33537319477275) (lf 123709622395033) (lf 3539325) (lf 33537319477275)) (node (lf 16174686353) (lf 62129453998121) (lf 16107462768) (lf 16174686353)) (node (lf 16980091037) (lf 1693419988130267192) (lf 15369683030) (lf 16980091037)))) (node (node (node (lf 1335435) (lf 11953940565911115726914) (lf 1711436585663037500) (lf 138553498501216)) (node (lf 14161240211) (lf 47834460741651) (lf 3408225) (lf 14161240211)) (node (lf 53328528777241) (lf 139103322218701) (lf 10939990040) (lf 53328528777241)) (node (lf 12685058197) (lf 62129722712109) (lf 102266795671606) (lf 12685058197))) (node (node (lf 22541666230281) (lf 127008023060679) (lf 3522833) (lf 138554572243056)) (node (lf 14429659287) (lf 14832803989) (lf 3244397) (lf 14429659287)) (node (lf 1035923583015338118) (lf 106993846205060452603936802) (lf 100066027552796) (lf 1035923583015338118)) (node (lf 66524279136281) (lf 132506990543024) (lf 117660227125306) (lf 66524279136281))) (node (node (lf 42333143965709) (lf 58829979623499) (lf 3309887) (lf 42333143965709)) (node (lf 972878684850667656) (lf 66526426882073) (lf 3424633) (lf 972878684850667656)) (node (lf 97318524477583) (lf 1612345848116068390) (lf 12483584058) (lf 97318524477583)) (node (lf 12550758555) (lf 66528306159701) (lf 1876163) (lf 12550758555))) (node (node (lf 82209907429036952849072140) (lf 183623811121166) (lf 3490127) (lf 82209907429036952849072140)) (node (lf 85837127663781805736280084) (lf 9150562459341049888920) (lf 9663963152) (lf 85837127663781805736280084)) (node (lf 102816619602099) (lf 136904835915977) (lf 16912769148) (lf 102816619602099)) (node (lf 450607) (lf 136905641107641) (lf 136353804124246) (lf 450607)))) (node (node (node (lf 873787397950750854) (lf 1679561) (lf 1139544861982818492) (lf 16108003440)) (node (lf 10182981059645284720658) (lf 50033618214931) (lf 3514795) (lf 10182981059645284720658)) (node (lf 811043) (lf 1843297) (lf 13087473688) (lf 811043)) (node (lf 3825655859) (lf 110016382146554406048989228) (lf 12214550582) (lf 3825655859))) (node (node (lf 1138699) (lf 7047028807) (lf 3490073) (lf 1138699)) (node (lf 12282159239) (lf 1540279456911376406) (lf 3441009) (lf 12282159239)) (node (lf 7046766601) (lf 8929260084949279064226) (lf 10469720092) (lf 7046766601)) (node (lf 12416639157) (lf 1666395641519816754) (lf 15369453626) (lf 12416639157))) (node (node (lf 1171471) (lf 112163810721930) (lf 3195205) (lf 1171471)) (node (lf 50031738724379) (lf 123709622509781) (lf 3539321) (lf 50031738724379)) (node (lf 96768768688270) (lf 127558852821190) (lf 737315) (lf 96768768688270)) (node (lf 68723570860061) (lf 136905641320661) (lf 16107044931) (lf 68723570860061))) (node (node (lf 97316511015049) (lf 6510223377) (lf 3424599) (lf 97316511015049)) (node (lf 121508719730837) (lf 1558296054712582170) (lf 102264245534736) (lf 121508719730837)) (node (lf 133602945163411) (lf 1117024664621449416) (lf 13087653934) (lf 133602945163411)) (node (lf 1540280) (lf 136905573990584) (lf 1876058) (lf 1540280)))) (node (node (node (lf 11208302727) (lf 1876181) (lf 3350935) (lf 128658296356966)) (node (lf 954862087519248530) (lf 7852433491) (lf 3359079) (lf 954862087519248530)) (node (lf 1859747) (lf 1585320401323032608) (lf 15369175064) (lf 1859747)) (node (lf 101717107859607) (lf 62129722695729) (lf 126456051843126) (lf 101717107859607))) (node (node (lf 9597722763) (lf 15638012103) (lf 3178789) (lf 9597722763)) (node (lf 7896026202252887867526) (lf 118761685926086) (lf 3539313) (lf 7896026202252887867526)) (node (lf 129204361715851) (lf 893029) (lf 131951865233436) (lf 129204361715851)) (node (lf 12416622745) (lf 16443662547) (lf 133053390143546) (lf 12416622745))) (node (node (lf 9731956875) (lf 14832771277) (lf 3211591) (lf 9731956875)) (node (lf 12550627475) (lf 123709622509721) (lf 3391869) (lf 12550627475)) (node (lf 62125695688721) (lf 1908841) (lf 15435874339) (lf 62125695688721)) (node (lf 12685107357) (lf 9298262528114529304756) (lf 16644595832) (lf 12685107357))) (node (node (lf 5570207763) (lf 132506252353741) (lf 3359067) (lf 5570207763)) (node (lf 990895282651873420) (lf 53332555816989) (lf 9664503824) (lf 990895282651873420)) (node (lf 7852204085) (lf 1630362445917470762) (lf 11677769774) (lf 7852204085)) (node (lf 614467) (lf 2072811) (lf 16241279066) (lf 614467))))) (node (node (node (node (lf 1335431) (lf 1728707) (lf 138554707361978) (lf 131956428636256)) (node (lf 12013723795) (lf 1080978823225868432) (lf 3539291) (lf 12013723795)) (node (lf 1228942) (lf 68725718556701) (lf 136349106503696) (lf 1228942)) (node (lf 12685090997) (lf 1941613) (lf 133052584837166) (lf 12685090997))) (node (node (lf 13355901063) (lf 6912925767) (lf 3375377) (lf 138554169589866)) (node (lf 100615582834835) (lf 16443449557) (lf 3391851) (lf 100615582834835)) (node (lf 127005875364007) (lf 15101264080) (lf 138548666662936) (lf 127005875364007)) (node (lf 101167352037526) (lf 132507057660081) (lf 138550679928886) (lf 101167352037526))) (node (node (lf 13624369291) (lf 14564270217) (lf 3326245) (lf 13624369291)) (node (lf 828746454143238280) (lf 1777753) (lf 3252619) (lf 828746454143238280)) (node (lf 7315234829) (lf 1892455) (lf 12214255651) (lf 7315234829)) (node (lf 103916399583387) (lf 1099011914909499570) (lf 737347) (lf 103916399583387))) (node (node (lf 783705509597364358) (lf 5436432455) (lf 3408207) (lf 783705509597364358)) (node (lf 33537051025421) (lf 136904298930329) (lf 3383707) (lf 33537051025421)) (node (lf 131953275027600) (lf 108807456308923179341512744) (lf 16241279011) (lf 131953275027600)) (node (lf 1135011022429913244) (lf 1693419988130136120) (lf 126458199326806) (lf 1135011022429913244)))) (node (node (node (lf 1597579) (lf 1646787) (lf 1711436585662906428) (lf 15436914790)) (node (lf 14161436819) (lf 63228026200147) (lf 3440993) (lf 14161436819)) (node (lf 53328528777233) (lf 123709890863261) (lf 95667712540696) (lf 53328528777233)) (node (lf 16443220149) (lf 68726792478797) (lf 12214362166) (lf 16443220149))) (node (node (lf 40133852274697) (lf 127008023044231) (lf 3277077) (lf 136355683172466)) (node (lf 100615582834823) (lf 1761367) (lf 3285391) (lf 100615582834823)) (node (lf 1035927981061849222) (lf 106994141352965631956762658) (lf 102265050841116) (lf 1035927981061849222)) (node (lf 66524279119897) (lf 132506722107568) (lf 12482986042) (lf 66524279119897))) (node (node (lf 42334217707533) (lf 7181393995) (lf 3350935) (lf 42334217707533)) (node (lf 972878684850651272) (lf 66526426865689) (lf 3449251) (lf 972878684850651272)) (node (lf 96218744414351) (lf 1612345298024710182) (lf 1597603) (lf 96218744414351)) (node (lf 846779546229620890) (lf 68727597867093) (lf 15435874371) (lf 846779546229620890))) (node (node (lf 82209907429036952849072136) (lf 183623408467982) (lf 3539279) (lf 82209907429036952849072136)) (node (lf 85837127663781805736280076) (lf 9150593986187708924056) (lf 10939924496) (lf 85837127663781805736280076)) (node (lf 100617462112403) (lf 1117024664621465828) (lf 100067235512366) (lf 100617462112403)) (node (lf 174826241572910) (lf 136904835801273) (lf 138552827412566) (lf 174826241572910)))) (node (node (node (lf 1543626759) (lf 1745097) (lf 3162371) (lf 16242221170)) (node (lf 99516339626131) (lf 963886882651390098) (lf 3539297) (lf 99516339626131)) (node (lf 1368227) (lf 1585320401323098192) (lf 117657945423896) (lf 1368227)) (node (lf 3825655831) (lf 1135037413930598604) (lf 123157516910646) (lf 3825655831))) (node (node (lf 1006739467) (lf 99135754527527676485877768) (lf 3522841) (lf 1006739467)) (node (lf 14429642887) (lf 1540278906820018198) (lf 3457393) (lf 14429642887)) (node (lf 1400875) (lf 8929278099347788546210) (lf 123155772080156) (lf 1400875)) (node (lf 136901614297269) (lf 1666395641519685682) (lf 126456320278586) (lf 136901614297269))) (node (node (lf 1140973579) (lf 1679437) (lf 3260741) (lf 1140973579)) (node (lf 10537361555) (lf 136903762043093) (lf 3187075) (lf 10537361555)) (node (lf 96768768655502) (lf 127558852821158) (lf 1335386) (lf 96768768655502)) (node (lf 68723570810909) (lf 136905641320629) (lf 16107724912) (lf 68723570810909))) (node (node (lf 114910844559503) (lf 7583965201) (lf 3473751) (lf 114910844559503)) (node (lf 846763051944411276) (lf 1558295504352788506) (lf 13087408144) (lf 846763051944411276)) (node (lf 8929043885775664726162) (lf 1925227) (lf 117659421818926) (lf 8929043885775664726162)) (node (lf 1540272) (lf 136904768684216) (lf 15435874394) (lf 1540272)))) (node (node (node (lf 10134610055) (lf 1026937276964864194) (lf 3449251) (lf 131956831289446)) (node (lf 1237015) (lf 14564368595) (lf 3457383) (lf 1237015)) (node (lf 10773348927599370633250) (lf 1585320401054597152) (lf 126454038577176) (lf 10773348927599370633250)) (node (lf 100617327796375) (lf 1657386792527921232) (lf 128655075131446) (lf 100617327796375))) (node (node (lf 10403029131) (lf 14564335817) (lf 3195173) (lf 10403029131)) (node (lf 1253401) (lf 972895731106496662) (lf 3359091) (lf 1253401)) (node (lf 837765199679471754) (lf 1876195) (lf 136349911810076) (lf 837765199679471754)) (node (lf 16711622837) (lf 16443662515) (lf 136351925076026) (lf 16711622837))) (node (node (lf 9731956871) (lf 15906513101) (lf 3490121) (lf 9731956871)) (node (lf 12550627467) (lf 136904298930389) (lf 3416479) (lf 12550627467)) (node (lf 62125695672337) (lf 66528037642343) (lf 15436374118) (lf 62125695672337)) (node (lf 16980091067) (lf 2039929) (lf 16913031292) (lf 16980091067))) (node (node (lf 10134659219) (lf 123709085556881) (lf 3391835) (lf 10134659219)) (node (lf 990895282651824268) (lf 51133398294557) (lf 15369109520) (lf 990895282651824268)) (node (lf 12416622771) (lf 1630362445917274154) (lf 15369355310) (lf 12416622771)) (node (lf 680003) (lf 2072763) (lf 16643981402) (lf 680003))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x182a24ec4e70939 0x1332319c60506be 0x133c25a4635899e 0x18e61d28637899a) (w 0x133431dc4cf091d 0xf8a31fc31f0c7b 0x1274264464186be 0x187c13d85008c87)) (q (w 0x127e210849e8c8b 0x134a323c4e70961 0x125421544238846 0x18e631c86408857) (w 0x192613d8111063d 0x422224c4d70891 0x8fc161464b8172 0x18dc1d0464d8472))) (q (q (w 0x193e1c4835f07d2 0x33a328c1bd0241 0x137c246465385ce 0x2b4081465589ba) (w 0x154c00a46578aee 0x18c00a46598b8a 0x15bc2c885490cb7 0x177c32d858a8cbb)) (q (w 0x109426d465b8ada 0x197e24a8492884b 0xfe2235c4b908d5 0xd1430c81c105ce) (w 0xa0419343f98682 0x11b624a846c8cc3 0x122c23ec4e708f9 0x17242ab80148cc7)))) (q (q (q (w 0x172623e84da8aaf 0x177e2b685df0029 0x19962ac85cb0029 0x199e2d5854d0029) (w 0x116a334c1e703e9 0x19ae223820d083a 0xc361868309043d 0xf9a2adc55b0029)) (q (w 0x133c23a44238846 0x19be27384708cdb 0x152400a46718992 0x2ac06346738b22) (w 0x108c23c46758372 0x164c16485a48847 0x19bc24546778b2e 0x19ee26f84dc8cf3))) (q (q (w 0x17942a981db0241 0x15b4090467d8b5a 0x1524328456d8c36 0x16d432845498b36) (w 0x154c09046518a9a 0x114c10645538bca 0x6f41ff856c8cff 0x15342da81208d03)) (q (w 0x47c20e84468a9b 0x111e23882b4883b 0x40a238c0630209 0xfd2341c0dd014a) (w 0x46c0d4468587a6 0x3742ab4687822e 0x81c162468981be 0x1094232468b8406))))) (q (q (q (q (w 0x1a362738464884b 0x137c23f468f8916 0x194a348c47308ff 0x58c31646538382) (w 0x180c09046938b16 0x127c23b45598ab2 0x48223bc2b5069a 0x68a24fc3f5031e)) (q (w 0x127c34ac1170236 0x7d41ef82e707f2 0x3d404e42e78372 0x68a07ac18d055a) (w 0x1fc07a43f98302 0x33c066832300ff 0x49c1fc812081eb 0x3c404e43f98d2a))) (q (q (w 0x40c154818d0102 0x7d4055867501ea 0x49c0ac40818372 0x188414985f681e3) (w 0x80c104835a81eb 0x18861af834c893f 0x15162a285750029 0x19d634586870029)) (q (w 0xdca096c1170259 0xeb61d683ab0482 0x1a1e0c283bf02f1 0x1a561a0834507e5) (w 0x1622210c421096d 0x17c225bc5770592 0x14de29b860d0606 0x17c61a1825f0731)))) (q (q (q (w 0xfa2306c4e70949 0x133c26146378c6e 0x129632384a48987 0xebc1d5825d072d) (w 0x12fe27384be899f 0xfa234bc18703cd 0x12941bf46998992 0x107c270437f8746)) (q (w 0xe5a20fc4cd081e 0x135c20b44a58686 0x47c000843d099b 0xf361e683e68d37) (w 0x130234ec2d107cd 0x91c01844c189be 0x106420b8000848f 0x106633d84b2882f))) (q (q (w 0x1a7234fc3cb076d 0xcfc19a469d835a 0xc142054335823a 0x119632384648d43) (w 0x41231bc6370749 0xf6a323c0450086 0x12e425443db854e 0x129e26f84a68953)) (q (w 0x1182351c36b0751 0xd741f4446189ae 0x1a961c4841089af 0xe8a353c18b0829) (w 0x11408246a98712 0x1ab6152821e8d57 0x87a357c3730751 0x87a358c2d505b2)))))) (q (q (q (q (q (w 0x23408142e385c6 0x1ad616683e68d67 0x5209ec13d02b1 0x7da286c5150a1a) (w 0x1ade0fc8515830e 0xce02e803300f1 0x83400084cd08a5 0x244017802b00f3)) (q (w 0x42c06180c50126 0x13360c081f488a7 0x87a35cc2a10645 0x17408246bb8502) (w 0xc9c12e83228d7b 0x85410d82ed0d7f 0x41404281068d83 0x19ae335811e8d87))) (q (q (w 0x1b16192823f0645 0x1b1e2f080d50a65 0xcca364c3030821 0x8ec1184333867e) (w 0x1b3613d831e8d97 0x692367c4950975 0x9fc19246d182de 0xb40d880c48da7)) (q (w 0x92c12880788dab 0x98e13183968daf 0x1e21bdc38906f5 0x87a1cbc2950516) (w 0xb8a36cc2e505c2 0x9f435d42e385be 0x98e13183a88d77 0xd7c168863f07d1)))) (q (q (q (w 0xbcc331831a8c7f 0x124e36784928db7 0xc6a367c2730745 0xc6a23ac4750c76) (w 0x139c223463b85a2 0x116e22d820c888f 0xaf223cc49508f1 0x9c16044e78466)) (q (w 0x6ac0fc46dd857a 0x139e36e84e68dbf 0x68c0d280250259 0x198e331831c8dbb) (w 0xaca370c2270561 0xc5a371c48f0cda 0x137c24686e584e6 0x106420544dd89ba))) (q (q (w 0xa411846e7873e 0xd52374c35506ae 0xda41f846eb86ea 0x1bbe16d84e68ddb) (w 0xc92378c37107ed 0x19e418b46f384e2 0x11641064679856a 0x121624a848488b3)) (q (w 0x139a37ac1e90ae1 0xa9419346f785aa 0x89c13446f9864a 0x1bf606881028df7) (w 0x15ba37fc041020d 0x6ec1fa47018376 0xcd610483348e07 0x5e2199c11d0665))))) (q (q (q (q (w 0x81c14b41798236 0xf761a283dc852f 0x8c219bc11d066d 0x46c0bb42318406) (w 0x81e103829882ef 0x50a09fc119027d 0x4640a041438232 0x81610282548283)) (q (w 0x8ca097c117025d 0xd041b742338406 0xa661a0837084ab 0xe621b7c34106e9) (w 0xd041b943758686 0xe6608d868686e7 0x1b2a1a2c34507b5 0xcec1b342038406))) (q (q (w 0x8ae0fd822a86cf 0x5aa129c1fd04a5 0xcf41ca41138226 0xcbe08a832e82d7) (w 0xcc2196c1150659 0x6e42a44115822a 0x4f6031813c8663 0xc8a1cac1f107f1)) (q (w 0x7f436b43db8616 0xe5e0ff839683fb 0x47a000c41b0001 0x10fc08f43f9887a) (w 0x10f6220811e8837 0x47a21fc443023d 0x11340f7411f888a 0x110622a820c83df)))) (q (q (q (w 0x8da106c4570419 0x118c12d423788be 0x10e626f843884b7 0x96a214c4b90851) (w 0x125421a425b8972 0x8de24a8236886b 0x10da216c4510859 0x114421d443788a2)) (q (w 0x106e26c841a8877 0x10f2220c4d90881 0x12bc21f443d898e 0x836257820c887f) (w 0x2221c48908b1 0x45c00a4001889e 0x47608e8014822f 0x5208cc1190029))) (q (q (w 0x157c00a411b8236 0x11362b48014888b 0x52227c5650029 0x15ac00a44518a52) (w 0x115e2b0801488ab 0x48200ac4ef0029 0x340904007800e 0x460088120801b)) (q (w 0xcba090c54f0241 0x804196432f8402 0x4561008114865b 0xcb2100c339065d) (w 0xce408a432d8672 0xcbe2e6855a822b 0xcda19cc2090665 0x82408e4337867e))))))) (q (q (q (q (q (q (w 0x4862e68120823b 0x1132222c5d10889 0x175c227444d8bb6 0x11462988450889f) (w 0x115a22ac5dd08a9 0x13dc00a44578ba6 0x116612786fa802b 0xbd422fc47f08cd)) (q (w 0x160c138824f08b2 0x14ac06a83270802 0x118e17c82a50616 0x104244c0070235) (w 0xad404f81070206 0x89c22c84690cda 0xb1c138817102ea 0x7a419183250ade))) (q (q (w 0x10042c1857f0aea 0x9c422c44958ae2 0x87c231849488b3 0x15c42bc85750afe) (w 0x1c02231c5810aee 0x2e42b7449583d2 0x1bdc23144af83d2 0x100c1e3857f043e)) (q (w 0x118e20085750666 0x118c15382ab0645 0x118e2ba857f043e 0x87c231829f0d71) (w 0x4b2231c5750afe 0x2ac04081a7003a 0x8c11944b98372 0xbb42578107058a)))) (q (q (q (w 0x15c40f4856f0972 0x118c10d84030d7e 0x131e04486b28973 0x15bc2a280210351) (w 0x41c0f481030082 0xae420183c50ae2 0x86c25c84c7052e 0x122225cc4630d7e)) (q (w 0x5c40ba84d9801a 0x100c2b881e90ade 0x137e2bf8575078e 0xb6c26f84c7052d) (w 0x15d419986bf0972 0xcce231821b0802 0x15ba231c6bf08c5 0xfb42b881e90dba))) (q (q (w 0x12e420183bf08c6 0xae40d243338666 0xf9c33882b28573 0x118e068810487db) (w 0x143a1d4c4a50751 0x27c05582b3059a 0x15402b8107072e 0x9ac27882290446)) (q (w 0x15bc138828504d2 0x15f42bb81e9064e 0x12e62c485710a86 0x9a4263c271064d) (w 0x1bb425c82bd0442 0x10441c4838f0b0a 0x11f4235866d09b6 0x35417a84830902))))) (q (q (q (q (w 0xa84155852b03aa 0x15c417c82a50616 0x172417a44b9849e 0x75418180d50822) (w 0xd640ce81f889bf 0x1541ae815b020e 0x9ac1cf83a30442 0x129c23684b304d2)) (q (w 0x9c083446d8956 0xca437582030046 0x7a42b7846d06f6 0x16141c485710afe) (w 0x129e11086ea88db 0xf6c16a82e308d9 0xe2426f852b0de6 0x12e412785710b0a))) (q (q (w 0x100c1fd858b0af2 0xccc2ba857f043e 0x1e21edc4010b06 0x24401b82290446) (w 0x3b4077826904d6 0x121c241843b08d6 0xc0c06a810b05ea 0x4ac08b403783aa)) (q (w 0x40c0d4804101ae 0xf407c4079820e 0x47207cc0d9020a 0xf0c03c80b50162) (w 0x5c40ba848880f3 0x11b607c8079078e 0x14ac26f838f006d 0x9c414284f108da)))) (q (q (q (w 0x15d40f483250ade 0x150c2b9857d0afe 0x15c41fd858b0666 0x160c2bc824f0806) (w 0xe5a01bc5770802 0x34417a82f70602 0x88c02a8057020a 0x9a413584f10452)) (q (w 0x15f41928271050a 0xdc28743978a86 0xaa414f82e1054e 0x12e41ed832305aa) (w 0xa6c19984010b06 0x162c2ba857f043e 0xde2bc840307f6 0xe8c1edc4190819))) (q (q (w 0x44003854488db 0x382244c00d090f 0x93c2c144ab800a 0x2ac36044b98802) (w 0x135c13144ef8172 0x6942c286350356 0xbd40ba83890902 0x12e429580e109be)) (q (w 0x15fc17c830f04ba 0xfec2c584010b06 0x10435f82c70b12 0x13bc08180d1020e) (w 0xdc2b881e90ade 0x1e4375425d8806 0x19c002802301c2 0x97419286d304fa)))))) (q (q (q (q (q (w 0x13bc08381030082 0x15fc2ba81e90ade 0x100c2b880370666 0x5d405881a480cf) (w 0x9fc13e816680f3 0xfcc1a881a284bb 0x79c1eb8181078e 0xa5c12e8325061e)) (q (w 0x6ec0fa81f900f2 0x7a435f856f05b6 0xccc03385710436 0xde1fd80370806) (w 0x15e2033c36904c5 0x8bc1624037806e 0x9762738576845f 0x1164131c45f05e1))) (q (q (w 0xbca199c24f0526 0x1a4415944598b92 0x109413444b985e6 0x10961c4824f0816) (w 0x40c110809f056d 0xecc06883290dd6 0xade2bf829305e6 0x12ea1f6c0a307d9)) (q (w 0xe7c17884d7890a 0x121425044df849e 0x93c113834905e2 0x1222242c5830656) (w 0x1b7a250c57f037e 0x18d41d283e502b6 0x103c27184e10842 0x160c202857103aa)))) (q (q (q (w 0x16041af86e70712 0x1092273c5850796 0x15d42c18337094e 0x161c2c483cb0afe) (w 0x116420744258b0a 0xada253c1d501aa 0x136c337847d097e 0x10142c183890816)) (q (w 0xf2c14984a70ae2 0x15c215bc5850b12 0x109420284af895e 0x139c15b85770582) (w 0x161c2c482f904e2 0x10142b842b7806e 0xa9415b8326884b 0x15e4185852b0542))) (q (q (w 0x15fc10f83090b16 0x138420542b78aea 0xecc35784c3070e 0x10142c1832b0666) (w 0x15fc14984a70ae2 0xdc2c385890796 0xa9417c825d0b02 0x15e4185852b0542)) (q (w 0x15fc10f83090b16 0x7ba12ec2b70aea 0x88c0ca838f0886 0x9a41db83e50816) (w 0x11ac261863509b6 0xbc4241848108fa 0x9c4374824f06ba 0x129c2b9857d0aea))))) (q (q (q (q (w 0xbe41e585770526 0x102a0f7c0370b0e 0x19ec17883b306f2 0x132c23e84bf0667) (w 0xc9a1bcc3cb0992 0x10142c1833703de 0x15dc14984a70ae2 0x14ac15282f90536)) (q (w 0x16241e585790616 0xc242c580370b0e 0x9742ba857f043e 0x1540ad806c83df) (w 0x39c0e8810503ee 0xbd420780d101ca 0x119c216847f0cf6 0xa14278826908de))) (q (q (w 0xc9c12782f904e2 0x88425784050b06 0xa940f782bd0582 0x15e4185852b0542) (w 0xdc2c385890796 0x15fc10f83090b16 0x15c2073c2b70aea 0x9c426f41ef892a)) (q (w 0x160c193838905f2 0x162c2c281ef080a 0x1014242425d8526 0x974376858103de) (w 0xc2417c85770526 0xfd401b85870af2 0xaac07383f106ba 0x15d42bf821f054a)))) (q (q (q (w 0xe7c232826884bb 0x160c1c4824f098e 0xfd42c281ef080a 0xaf411083f106ba) (w 0xa1437686ee850b 0xc242c582a104ba 0xa9415580e70af2 0x39e2ba857f043e)) (q (w 0x97605a80b10a89 0x45a142c6eb0b01 0x6b41f642a18042 0xede20f83e6856f) (w 0xf96114822303f9 0xa1202fc05f020d 0xa162bf8221044e 0x129a1f6c0e70645))) (q (q (w 0x78424343f18606 0xa1220fc57f03ea 0x12fc15883b30652 0x6ac1f384c90cde) (w 0x7f2142c589083e 0xe5c11482230142 0x19bc23e82b10566 0x6ac1f384c90d1a)) (q (w 0x15f407c8285083e 0xa4c154829b0a86 0x15dc170850f01ce 0x15d42bf821f05aa) (w 0x161c1e583ed058e 0x103a050c589006e 0x6ac26d81f503a2 0xde417883e708fa)))))))) (q (q (q (q (q (q (q (w 0x15c42028583049e 0x284295830307e2 0xa4c16385890796 0x87c1f682d50aee) (w 0xdc2c385750afe 0x15404f81068143 0x11ac336826b0566 0x3ea07cc4830902)) (q (w 0x34406a852b03ca 0x15c412780f905ee 0x162c1fe83ff0b06 0x9c415482c70142) (w 0x15dc14980e7064a 0x15fc10f83ed05aa 0x28601b85870aea 0x3e61c983910cd5))) (q (q (w 0xf840fc815b0749 0x59c0fc42858356 0x132414283e88553 0xa1626483e30962) (w 0xb86068809f0205 0x15e217bc1d103e9 0xb7c19140a18142 0x39c2ba857f043e)) (q (w 0x6e40fa40a18142 0xca621b845281cf 0x12221bcc1b90551 0x6411543978afe) (w 0x8ae09983668033 0x9ac134845d0031 0xe2420543678882 0xaf4044820687db)))) (q (q (q (w 0x12b40b540898586 0xff419b835482d7 0x9ac00c8268883f 0xec00b80008033) (w 0xf9a000c26d04d2 0xe5a00bc3e30456 0x7940fa422b83c2 0x9a401d825283cb)) (q (w 0x2ec117403b84da 0x5e10580168177 0x82e20786550635 0xd5a117c3cb07d9) (w 0xc6a11ec35b047a 0x22c0d242538dc6 0x119e35d832487db 0x33a235c2270569))) (q (q (w 0x1fe0fa80cd00fe 0xb5623382d50645 0x8e610b82390111 0x22610b822d0111) (w 0x8b610a836b0751 0x10421b5c4650745 0x75418e83a98caa 0x5fc0bc4485860a)) (q (w 0x4ac243c1a9034e 0x7040fc4489816a 0x129e1ee83f4892b 0x69a256c1c107ed) (w 0x6dc1f944c386a6 0x6dc1fa44c787b2 0x139e0c783dc89bf 0x13be10b821b0141))))) (q (q (q (q (w 0x1b82261c4c30589 0xf5c26f44f78526 0x14a611f822c89bf 0xfd2298c4030ae1) (w 0x43c18e41c18382 0x124c1d1431d84f6 0x156e1e5840e8a9f 0xe5a2afc63d0635)) (q (w 0x6ec0fa456183c6 0x15a61ae83588acb 0xc7a2b5c0470209 0x81a2c0c39f0926) (w 0x11e426245c9853e 0x131624983a488f3 0xaca2e6c27b0d9a 0xa4c15845d18526))) (q (q (w 0x174e05881028563 0xade1e58293056d 0xfd22ebc56103e9 0xda41aa45db87b2) (w 0x18f61c284068bbb 0xdd41e38047008a 0x17410d829f020a 0x2c4055854505d6)) (q (w 0x6941a8812b095e 0x15c40f4856f0346 0xe5c15481db0302 0xfbc12281f50532) (w 0xea418d404787d6 0x9141b743a9860a 0xf72023c04707df 0x1b3232ac3f3054e)))) (q (q (q (w 0xfca2a7c27b0a9e 0x1a461cb8687831e 0x68c0d380b102f1 0x1ace182820a8d5f) (w 0x82e182810f0415 0x1284023869103e9 0xc1426e840e808f 0x161c1e5822b0a56)) (q (w 0x1376163840103a2 0x1b3a31cc35f0c71 0xc1420884e30842 0x160c1c4822b0a56) (w 0x7440fc815b09ba 0x13762c4857b03ea 0xed414881950225 0x126c224832d0766))) (q (q (w 0x44e07c841d07f2 0x1092148c4dd0b09 0xe5c0da856f03d2 0x56c1c486ce865b) (w 0xf2c1f384d10842 0xcb42c143b38356 0xcb60fb82c70766 0x6d42b781e90a61)) (q (w 0xcb61968587072e 0xe5a1d9c2730749 0xf2c1db43b5830e 0xcb61da832c876f) (w 0xf441e780f90d9d 0xfa41f3836306c2 0x124424784210c6a 0xed62a185730afa)))))) (q (q (q (q (q (w 0xed4208839d07d1 0x1234247867b0c6a 0xcb4148439d8dca 0x162c2c280470b12) (w 0xf3c07c40478af6 0xd84089429187a2 0x7640eb81d506c6 0x102c1f383e30c82)) (q (w 0x12fc1e5840f045e 0x18d4246867b0916 0x4c41d94113891e 0xfa2098c36307d2) (w 0xe920ebc3630362 0xa42117c27906c2 0xfd42c4822f0262 0x18d420784110792))) (q (q (w 0x123424784210cf6 0x150c2b9857d0922 0x7d40e881f902b6 0xbec2bc41318dca) (w 0xfd40c7839684f3 0x1d4154432d83ea 0x143c05680cd020e 0xcb42c484b705a2)) (q (w 0x16140fc82790262 0xcb606a82f28263 0x11c2bd81310b15 0x16241da86e48263) (w 0x6ac0fb815b0942 0x12841ce85888767 0x9e40d583b303a2 0xa8c04e42798b0a)))) (q (q (q (w 0x8c00d82bf0192 0x41c06d80df0a8a 0x15c405686570d06 0x6f40dc856f03d2) (w 0x12dc16882c90a1e 0x4c413c84a10b12 0x11e023857b0b16 0x10404ec0d70ce5)) (q (w 0x4c605685108193 0x4c213cc68d04d9 0xc542d2867705a2 0xa8e12782f48263) (w 0xafe1b0836301f1 0x19ca04ec0d90139 0xe762cd8011001a 0x1b6a1d9c3fb083d))) (q (q (w 0x1c1ce43b585fa 0x2dc0598672883f 0xa7c14b4425858a 0x12de181852c8893) (w 0x54a26ec14302b1 0x18d41f145318286 0x195e06d810487c7 0x19ca33bc66f0d31)) (q (w 0x9aa348c0df01ba 0x166c20f468f8d1e 0xe760f0839c883f 0x78434cc1bd03e9) (w 0x1b2e0f081f48d73 0xd32366c1e1083d 0x1902321c3e90c86 0x76c20f46cf8c6a))))) (q (q (q (q (w 0x1b5e20085a28da7 0xa94294806705d9 0x168413b84f280cf 0xb1c25681308dbf) (w 0x9cc1d2831706ba 0x120c23e84210916 0x5540ad824f05ea 0x7ac2b744ad85fa)) (q (w 0x1142c6852d095a 0x2a43398691013a 0x21406882cb0a22 0x11f415144ad820a) (w 0x34425683170916 0xf240e042a3820a 0x169c04e852d07e2 0x10141fe80a90b1a))) (q (q (w 0xb1c09882cb0a22 0xbcc240866d0ba2 0x167c20085a30526 0x414068809f0546) (w 0x21c00f811a8383 0xfc62e482c28547 0x8ca256c0870235 0xb1416082338476)) (q (w 0x57e0af811e8b93 0x562370c127034d 0x155a371c119022e 0x7da372c0b70166) (w 0xe9e2f883a70d2e 0x40a2f8c0b7020d 0x5e40d246e78166 0x1aa424983208dd7)))) (q (q (q (w 0x124e34a86188643 0xb1416080230465 0x2d405886588467 0xc00580bc8ddb) (w 0x1bde37681088ddf 0x69c0d180b50959 0x124025869a8df7 0x34c04880ec8093)) (q (w 0x1c0613b83a481a7 0x13ea2c0c2730b01 0xc1418d44fb84ee 0xbf433182f48e0b) (w 0x34003844c8cc7 0x4640a947078c2e 0x45c090800d000e 0x199a384c00d000e))) (q (q (w 0x1c2e2da800d000e 0x155a384c1210e11 0x199a386c00d000e 0x18c32e870f83d2) (w 0x52408181050152 0x2a403281068e23 0x1c3e38786728e27 0x1c562d781e90b29)) (q (w 0x9aa37ac1ed0de9 0x9dc22fc2f508be 0x18c0aa4717849e 0xcbc38441398272) (w 0x4e634187130272 0xa8238cc2c90db5 0xa860aa81530082 0x4e238dc2930db5))))))) (q (q (q (q (q (q (w 0x7b41cb4139837a 0x4e40fb86d38da6 0x194209cc1bd0372 0x4e609c833103d2) (w 0x1c760dc81e90a91 0x52c031811b039d 0x1a0c0908713020a 0x115c02a87168237)) (q (w 0x114418184050dc6 0x344344844f002a 0x1c4c38bc0db01be 0x5840b186830236) (w 0x7c40de86810242 0x46e09c871d0ca2 0x4e60e7840302ed 0x46c1cb81ed0a91))) (q (q (w 0x1c2208dc1bd0372 0x119413541778022 0x6f613b824f0d52 0x2be09280af0351) (w 0xeac1d7825f0949 0x29406e810888cb 0x93c13a86628a93 0x1a060e681588ca3)) (q (w 0xf9a384c0d50ca1 0x8f4118455f8abe 0x6a404585d28463 0x1c6614987188e3b) (w 0x150617d82fd0a81 0x16ba38fc12502b1 0x16e427a852f0ca2 0x1c8e06880df0e43)))) (q (q (q (w 0x1c8606880dd0e41 0x114433386510d11 0x1c8c390801508ae 0x2ec119472181a2) (w 0x3742da80108177 0x1c9601081068e47 0x14ba393c0b9020d 0xe5a394c513021a)) (q (w 0x6d4391872b83d6 0x6a43938233024e 0x2e433a808d0116 0x160a119c0b90dfe) (w 0x9dc31f46518ca2 0xebe35d83ae8dff 0x40a391c02d0091 0x1bfa119c0b90466))) (q (q (w 0xf1405d46ff8222 0x140d48487020e 0x2e439280b90466 0x18c38742338466) (w 0x7a420f448780ca 0x8cc0df87258e16 0x107c0f485b48e4f 0x6fc393872d8022)) (q (w 0xecc2d347278466 0xf9c0eb83610522 0x108426983a3074a 0x95c2298433086a) (w 0xb1c15d83ef0d62 0x16442cc858f0b36 0x56c04f85a50a8e 0xfec18943b38b42))))) (q (q (q (q (w 0xc9c14382170112 0x14b41d983230d7e 0xece27985a104ee 0x19241258329092d) (w 0xecc2cb82d10cc6 0x16642c7812f04ee 0x168404f85a50a8e 0x56429684f30216)) (q (w 0x55438a816302c2 0x2743878035008a 0x41405980b701a2 0x46c28881ab020e) (w 0x8cc0f5856f0e4e 0xac024424b83d2 0x1b403781d70653 0x11bc234842d0c6a))) (q (q (w 0xb0411082c704da 0x58c2d08277084a 0x5ec0c381f702b6 0x16942a385990b1e) (w 0x1ec03180550e4e 0x324296810b011a 0x19432e80b30206 0x184279811b0a22)) (q (w 0x7a40f5856f0496 0x1c9c08d81c30466 0x194097408d8466 0x70a064c15502a6) (w 0x1c9c119824b8a2a 0xf3433543b38236 0x16e42de838b071a 0xa442e083fd07f6)))) (q (q (q (w 0x18d4117869d03ae 0x153c248848f0842 0x70c2dd817b0c92 0x6ac1d9815b02c6) (w 0x1bd42a585b30b52 0x16fc16882330b1a 0x46c04685130e4e 0x4140598486845f)) (q (w 0xbd414480d10582 0x1c542dc824d05e2 0xbe42c686f50802 0x16ac12b86b10646) (w 0xd7c2dd438b8b6a 0xc3404482810b6e 0x16d42d58323064e 0xd8412783668503))) (q (q (w 0x9c413e85bb06be 0x57a13ec5b30b52 0x75c1b086a90886 0x58c26782d482bf) (w 0xc8c17c86a486cf 0x9f41be86b1028a 0x1a34306867b0402 0x12c42598499023e)) (q (w 0x16ac157815f0886 0x152c2d985b50b52 0x9c41b0835f03ae 0x107424d8200828b) (w 0x96c254804f06f6 0xe2c180824d0906 0x152c2d98271028a 0x16f420085b90e2a)))))) (q (q (q (q (q (w 0x62027c35f03ae 0x56c13b824f06d6 0x1a5c22081f708ba 0xc94358830f04ae) (w 0xd84148804f064e 0xd9c2dd81d706be 0x16f420087150b72 0x10241e883cb079e)) (q (w 0x16d42d485ab055e 0x46c289854b0b66 0xf9c119858d0dea 0x16fc0d583e906ba) (w 0x105200cc727011a 0xc940e1825f030e 0xa0416c86b1061a 0x16fc2da85ab07f6))) (q (q (w 0xb5418483ae809f 0x13c2e0414582c6 0xfa41f383c90032 0x1c9c2df811b0356) (w 0xa0200cc233011a 0x13c0c583fb068a 0x93c134404f8b7e 0xcdc1aa822104ee)) (q (w 0xfec1fe87150b72 0x1aac0ac415f8b56 0x2cc05b84870e1e 0x6641dc8289058a) (w 0xd241a582210246 0x1bd41fe85b90656 0x16f425f849d0b1a 0x5142dd815f0b6e)))) (q (q (q (w 0x16ac2da858d0dea 0xfbc04441458d1a 0x7dc0b1825506de 0xfec0a281c3030e) (w 0x1bd4393811b009e 0x516119808d0b1a 0x100414d8089043d 0xd7c2dc82bf0b6e)) (q (w 0x56c1d286a90746 0x16ac0bd818703ee 0x152c2d985b50b52 0x1afc19382710386) (w 0x8cc39385bf0236 0x1b9a044c08d0b82 0x1c9c0e1415f81ae 0x1a6a0ccc2330236))) (q (q (w 0x9441b183930056 0x1c541d283a300de 0x121c03d827704d6 0x152c2d985a900aa) (w 0x14ba100c58d0dea 0x199c01a80d908a6 0x41404f80b3016e 0x1ac412b8201020e)) (q (w 0x16a42d581ab0112 0x144c2a585b30b6a 0x10b439385bf0236 0x108434684d5086e) (w 0x56c0bd85c109a2 0x5140cc818703ee 0x8bc2d880190992 0x16ea00cc233011a))))) (q (q (q (q (w 0x61c0fb801902c6 0x2342c686f50332 0x85c14340198466 0x199c06c82018626) (w 0x41c08280b3016e 0x9ac0fe8714849b 0x121c037807b0056 0x10b4346824d00aa)) (q (w 0x16ec04484bd0962 0x61c0fb815b02c6 0x1bd42a585b30332 0xb4c16780690b1a) (w 0x46c28987270b7e 0xc9c13886bf0646 0x16c41198019058e 0xc32044c08d045e))) (q (q (w 0xc9c04483fb0472 0x16c400c82c70646 0x2342da85ab045e 0xc8c16383e88033) (w 0x13c0a283110992 0x14bc39385bf0356 0x6408885b10216 0x8cc046811b0a26)) (q (w 0xc9413080fe809f 0x35c07b4089861e 0x934031848700a6 0x2243588323064e) (w 0x6240c381f702c6 0x16c4297804f0332 0x16ac00c81110216 0x1bd408d85130b6a)))) (q (q (q (w 0x1a4119808d0b1a 0x13e02281428033 0x2dc333804502a9 0x18408381050166) (w 0x1bd400c84f502c2 0x66119808d0b1a 0x5840aa81c703ed 0x2cc05b80df002a)) (q (w 0x22600c8107020a 0x52046c0dd0dcd 0x3fe032806100c6 0x22600c808d0112) (w 0x7da0a2c0b90ce9 0x4120c4c14b0392 0x66600c8189039a 0xa1c19283ff0625))) (q (q (w 0x199410782130422 0x42c37184050e42 0x14340aa845102c6 0x41405b80df01b6) (w 0x1a40e2811b020e 0x6404681990112 0x7dc0b187168393 0xffc0e5868b0bbe)) (q (w 0x19404480690202 0x6404681c900c6 0x45c0c3812080d3 0x113a0e6c15303ee) (w 0x7340ad8163037a 0x10142ef84570dca 0x1540cc808907fe 0x2340e4806300ca))))))))) (q (q (q (q (q (q (q (q (w 0x1a603481030032 0x2260e7817f0271 0x19d401183f10175 0x7b425040bb81be) (w 0x4e60df81bb083e 0x15ea0ccc403040d 0x13c42bc852b0ca2 0xb0c14f81988393)) (q (w 0x2dc0838023058a 0x1a409c4199811a 0x8be131826e839b 0x8e62bc81ed0b29) (w 0x9362a281ed0ce5 0x9562bd81ed0b2d 0x150429a83050c01 0x14241e5850484b7))) (q (q (w 0x5160a2824c84bf 0x161c126c303076d 0x986295858b0b12 0xc4a0ccc1990031) (w 0x168a131c3230d7e 0x14b42d285a7049a 0x70a134c26103da 0x2e408d81cd030e)) (q (w 0x6640a280df0206 0x2240348019011a 0x40c08280b90086 0x2340cc814501be) (w 0x502044c01900d2 0x5060bf81cf080a 0x15da0a2c2cd056d 0x12e20bfc59303da)))) (q (q (q (w 0x168c16683030526 0x144429685a50b4e 0x162c0a285868333 0x6640f6850f0b12) (w 0x36c11c83ff0806 0x5fc0df814101a2 0x22408d86ef013e 0xc0c16384b88283)) (q (w 0x34406d852b04c6 0x73a0ccc4ef0b16 0x9520e1c1050546 0x34425c82cb0332) (w 0x36c295858b0606 0x7360a083968333 0x5040e681ed083d 0x73623a85d08283))) (q (q (w 0x8ba12ac38f08a5 0xa4c181859d044e 0x168c2d3835b049e 0x100c1ff83370b3e) (w 0x1540108023080a 0x2240bf8141020e 0x36c29686910b22 0x9a2011c1cb0b2a)) (q (w 0x7740e881ab0806 0x4e42d282cd03be 0x144401181030282 0x8e4044817f0236) (w 0x161c14981988047 0x143c051840307fe 0x2240bf811b03da 0x98209cc0230472))))) (q (q (q (q (w 0x77c2c482cd0806 0x5040e884a103ba 0x2240bf81ab0206 0x46c01181ed0a1e) (w 0x8c0f685790272 0x4e60ed86d28047 0x16920a0c2a50625 0x8d41d2417f87e6)) (q (w 0x10ac34684bb04da 0x9dc017806f084e 0x8c09c81f48333 0x7dc0e381508047) (w 0x71e0ed81f48273 0x148c30a80070236 0x135c1d1422f82c6 0x93c1c4827705ea))) (q (q (w 0x13a40ac813b0a42 0x4e40ad8161045e 0x142c29380250606 0x1c4c08380d10a32) (w 0xffc0118065020a 0x4ee06f81048273 0x7d40ed81210dc5 0x1524117c0230276)) (q (w 0x6f42ab42398236 0x77c32d840508ae 0x58c22781f500aa 0x18c07f814902b6) (w 0x46c130c1f903bf 0x8e611c86830046 0x440ed8173039d 0x61c00841738296)))) (q (q (q (w 0x3740b981f903ee 0x8c031850d0a3a 0x412131c1390472 0x4ec286426981ba) (w 0x9a413181390472 0x5cc0fb413984c6 0x41403280630a1a 0x8c28e80db03ba)) (q (w 0x8e6341813b8272 0x8e40ef81dd03e5 0x46c09c802300ca 0x994029413b8276) (w 0x195a029c0f701f6 0x98207dc1390276 0x19408180bd00d2 0x41407d80bf0046))) (q (q (w 0x41c01286808273 0x101422b80650277 0x77e09c80df0046 0x8e6127827706fd) (w 0x8c032813b0271 0x2f4034822e8277 0x3ec05f80230202 0x196a034c1390276)) (q (w 0x41c02a81bd07fe 0x5840b18015089e 0x77c011814902b6 0x4e406f813b0aae) (w 0x76c0bb406980d2 0x1a406f832f03ee 0x1a601181390276 0xcfc10c83410dd1)))))) (q (q (q (q (q (w 0x140ed8011025e 0x9a403440fb8026 0x85410b83128273 0x77e12d85368277) (w 0x54a117c13b0d89 0x6f430840fb81f6 0x5cc30a85f509fe 0x1540ad81630ada)) (q (w 0x4c0e181db01f6 0x4e4030808d0016 0x40c1ff84050046 0x4e40c4806901ba) (w 0xafc26240238046 0x82c2a78649079e 0x87a034c10b04f6 0xcd207dc27f0506))) (q (q (w 0xdc209cc3850802 0x5ce1f983f5048a 0xf7415382170de1 0xd7c1d0418982e6) (w 0x83c35d822c8387 0x6ec0d1422d842e 0x98608d80ca84b7 0x98e2df82cd0a25)) (q (w 0x9a62d282cd0a21 0xfdc137c1bf083d 0xfd213ec3270482 0x9f410f82ab04de) (w 0x16442cd86bf0646 0x7d40c7841e84df 0xb2c2c9801907ea 0x714163826f0b2e)))) (q (q (q (w 0x78c100427d83d2 0x58c0b086cd083e 0xc9c19181f503f2 0x164c2cb80190d7e) (w 0x9f42d2826905a2 0x714163856f0a22 0x7e200cc1e903d6 0x8cc08381a7029a)) (q (w 0xe9c09c42018172 0x6a42f48127029e 0x58c045824f03f2 0x81414385d308be) (w 0x18c03086590dda 0x1784138805500ca 0x6740a8408b8402 0x584143414f83f2))) (q (q (w 0x1140a7815182c6 0x41c08286ed029f 0xc3418586c70116 0xbe42f285c5043e) (w 0x382045c1c50402 0x414058814f01e6 0xc8c35f8327020e 0xb3422a40f3858e)) (q (w 0x35c34b414f8a1a 0x6ec209814f0ba6 0x184143816303f2 0xc9c079806500c6) (w 0x3ce16383230d7e 0x22c079815103ed 0x1afc1938019038a 0x4ea045c2c70646))))) (q (q (q (q (w 0x6d40fa81e103c6 0x4ee0dd83f681e7 0x342a98011029d 0x53e10c80f3000e) (w 0x53a0a8c2190021 0x22c12082010276 0x71416383270646 0x45c37d408b8032)) (q (w 0x4840068011029f 0x7d40c78205800e 0x8ce0dd869507ea 0x9a630182c90925) (w 0x9f616482cd0a35 0x9f429282cb0c15 0x9fe10085ec84fb 0xa062f182d10a2d))) (q (q (w 0x8cc13e827f0402 0x640e282c70116 0x9fe058871c8117 0x6141e0808f02f1) (w 0x1274113834c8507 0xa8e21087008537 0x9f613e82810bd9 0xa0616082830349)) (q (w 0x1932021c04302a5 0x162416685770172 0xc9c10f82410276 0x15d416384ef0d7e) (w 0x2e414042ab8afe 0x16242bb81ef0e06 0xaac2bd82d10596 0xb1c00c808b0a1e)))) (q (q (q (w 0xe5a00cc1eb038a 0x2ac13081f5031a 0x22e08d82c70ade 0x4842a9826909b1) (w 0x9840d281830106 0x46c16380ab0402 0x9841fa81308107 0x165c20f818d031e)) (q (w 0x46c0fa82c70106 0x7a40f581c50116 0x90c01840838032 0xc8c0fc807f02c2) (w 0x1fe08d8713064e 0x20410f8243064d 0x15fc2b784ef0d7e 0xb1c041807f0aea))) (q (q (w 0x6600c81e903d6 0x1982021c04302ad 0x59a041c2150db2 0xcda045c6bb01f6) (w 0x2e437641318412 0x82600884d883df 0x1c92054c0a900bd 0x192c37b421f8e5a)) (q (w 0xa0600284888487 0x1c220b9c69502e5 0xc01942ab821e 0x3e619e80f88067) (w 0xa4215bc33b057d 0x4841044291867a 0x9d402d826c8413 0xf2c21142bf844e))))))) (q (q (q (q (q (q (w 0xac438a42c38562 0xb3e13684690cda 0x7e40fb818702ed 0x15bc16ac16305a7) (w 0xb660f4859b03d6 0x169c2ad830701f1 0xe92180c1e30a5a 0xc260ad814d0ad2)) (q (w 0xc2e0fc81bf02ed 0x884258859b0612 0x15416782270b3a 0x7140f5856f0032) (w 0xe04098430d83d2 0x58c1b483ab06aa 0x89c2ce830d0b42 0x15400c82cf0442))) (q (q (w 0xec40f481eb0ade 0xb6c137430d838a 0x7a4186826f8b26 0x169c181855a861b) (w 0x274008852d03c6 0x7d42ca810303a2 0xc3e2cd80890166 0xb642d0830905a5)) (q (w 0xb3c11082270b3a 0xc342d2830f0b26 0x136c258859b0032 0x714032848700aa) (w 0xb3e0f481eb0ade 0x14b408d839d03e9 0xc7c088810f0a22 0x18427980650032)))) (q (q (q (w 0xb660f481eb0ade 0xfec2cf83890b4d 0x58c2d083a30802 0xe7425b430d82b6) (w 0x16542cf85a70d4a 0xc3e0e8840107f6 0x7e40fb8187043d 0xb3c2d1830d0623)) (q (w 0x7ac2b782d90b2e 0x71424584b103d2 0x554200804e859f 0x94187404f82c6) (w 0x1aa40ad81f702ae 0x10041fd859f0b4e 0x7ac2b7804f0b42 0x41426d84b103d2))) (q (q (w 0x13e16781c5020e 0x163c0e881e10601 0x2f20aac17b0a8e 0x7e40ab811b004a) (w 0x58c180c1f90112 0xc360838105010a 0x41c08280850601 0xd841b181548603)) (q (w 0x7d40c783f30b4a 0x9c1ac415586ba 0x167404480bd0252 0x46c0df85a506be) (w 0xe8c10f835d02aa 0x1684180815b074a 0x21402785a3061a 0x7ac2b78107020a))))) (q (q (q (q (w 0x71426d84b103d2 0xd9421f404f859e 0xa7404a842f041a 0x3541da80ed00fa) (w 0x16642a3858f0032 0x87c0bd81630b42 0x7140b084f3021e 0x1c540f481eb0ade)) (q (w 0x124421d8421074a 0xe4c1c8831f092e 0x82c0878485060a 0x1b340f1852d0b4e) (w 0x2fc08d81f503a2 0x584279815b0032 0x15bc10f81630b42 0x1f60e281e903d6))) (q (q (w 0x14b42d3806902fd 0x7c4366818f03c6 0x16642a3858f03a2 0x56c288821f02f6) (w 0x16840b084f30032 0x7140f5856f02c6 0x7042ca406983d2 0x169c20a82f9020e)) (q (w 0xd841b183e70522 0x62c0df85930b4a 0x1a40fa81ab0112 0x108431a83a506ba) (w 0x153c248848f070e 0x1f428881110c92 0x58c27985a1043e 0x15bc00c815b02c2)))) (q (q (q (w 0x7142a3858f03d6 0x1a60e2831103d2 0xc42042c2930769 0x51c34d4095838a) (w 0x1b401581350072 0xe940bd811100de 0x168410f85110746 0x2540ad816300fa)) (q (w 0x125c248842d0842 0xb64135807b09e6 0x1a402a848700c2 0x7ac2b781c50b2e) (w 0x7a42cc85470b1e 0x1c5201cc04f0d1a 0x1a6a034c1c504a2 0x10b4037802b005a))) (q (q (w 0xc242d384bd0726 0x52c034813907fa 0x56c2cc85470b1e 0x58c2d0816109e6) (w 0x7ac2b7821f02f6 0x9b411081c503d2 0x13c346826b0492 0x35c0294069870e)) (q (w 0x14e00581e1012e 0x1bc036802b0e45 0x1a41d184bd085a 0x9ac2ca824f0b3e) (w 0x1a342cc85470b1e 0x58c2d0815b009e 0x42c361807b02f6 0x13cc10f80530a5a)))))) (q (q (q (q (q (w 0x7ac2b781c502c2 0xae361805503d2 0xc9433f8257050d 0xbc17c80930d8a) (w 0x10ec03880ef01d2 0x169a029c10b085a 0xe341c9859f07fa 0x74c02984bd0746)) (q (w 0x151c2c783f90092 0x584279815b0b32 0x87c0bd81630b42 0xac243810501a2) (w 0xe40f481eb0ade 0x1a1c0fa4049838a 0xd742d281bf00a7 0x12f426a83a503ae))) (q (q (w 0x58c2d0815b0032 0x7a40f5856f043e 0x88c1374069838a 0x1c0433f84bb046e) (w 0x13409985a50126 0x1c406286d50182 0xb4034842d086e 0x163c00c84170092)) (q (w 0x16840ad85990a8e 0x121c083809f02c6 0x15c02c80390056 0x7140b084f30216) (w 0x1260f481eb0ade 0xb403484370181 0x15bc0b084f30032 0x3a2016c1e903d6)))) (q (q (q (w 0x30c03581ab05ee 0x42c21b843b0182 0x103c14881b280af 0x3e420d83070896) (w 0x7440f185a70726 0x151c2c781ab03ea 0x5ec0b185a10b32 0x7a40f5856f043e)) (q (w 0x1a9c2d34059838a 0xbe40e881d503ea 0x10c421c80eb01d2 0xbc03580590186) (w 0x15c272810b043e 0x7ac2b7816109e6 0xe1c00c81c503d2 0xd841468442805f))) (q (q (w 0x6fc2c985a50566 0x16642c780190112 0x15bc10f81630b42 0x1660e281e903d6) (w 0xc1c01d823508b5 0x3b42d386a90606 0x1640fa81d103c6 0xfe408f841d08c2)) (q (w 0x10e4038804d0096 0x30421984310852 0x12f41d183a5005e 0x124048802d00ae) (w 0x151c2c780190216 0x13c337868d0b32 0x16840b084f302b6 0x27c10f817b02c6))))) (q (q (q (q (w 0x121c08280d1020e 0x7a40f5856f0056 0x1b5c26e402d838a 0x2dc01285930ba2) (w 0x6404e80d90b2a 0x4140f481eb0ade 0x960e28107013e 0x224017c6ef01c1)) (q (w 0x94083810503ea 0x7ac2b781c5090e 0x6c407c403b83d2 0xba024c3b708da) (w 0xa3c024402f855e 0xcb420085a30796 0x165412783030b3e 0x151c2c780190b4a))) (q (q (w 0x42c0cc817b08fa 0x16840ad816109e6 0x78c2d381d102c6 0x14b4016826b0076) (w 0xac3468487004a 0x87c027866f0a22 0x7a40e281eb0ade 0xb4017826e805b)) (q (w 0x121c0838105004a 0x19bc0f5856f0056 0x14440e28039009e 0xf9417a402583d2) (w 0x34414582950606 0xacc15a87110b2a 0x31c2d3809f014a 0x6340f185930a5a)))) (q (q (q (w 0xb74172803103c2 0x46c03f871303ea 0x640b0821f004a 0x16642a381eb0ade) (w 0x13c23e866f03d2 0x7f2012c1c50072 0xacc38a802b8516 0x16642a38019013e)) (q (w 0x1ec11482230cde 0x154136826b090e 0x164c180804f0d1a 0x71401281f90112) (w 0xb60f481eb0ade 0x7f401582ff0659 0x40c06b852d0b2a 0x88c114807b005a))) (q (q (w 0x121c2c9826d04d6 0x7e4180808900aa 0x151c0f5856f004a 0x1a340f481c50b32) (w 0x1c6a012c04f08fa 0x12aa015c01901aa 0x58c36f402d8006 0x166c01282d302c2)) (q (w 0x960f481eb0ade 0x1c0a017c1b502ed 0x854252403985c6 0x12605886d08077) (w 0x13dc1a7849b0229 0x1a34337849d0002 0x618b86790916 0x140429d82ab0bed)))))))) (q (q (q (q (q (q (w 0x692025c61d0c0a 0x4304404d8302 0x3d414982270ace 0x19b427b400183fe) (w 0x1b6c24086050c12 0x1622000c00105e6 0x13e0d581bb07d2 0x72202bc1b5072d)) (q (w 0x15c0fc40598802 0x7ac02b802480d3 0xd041a183aa80d7 0x1f60dd81f880e3) (w 0x188a03fc07105a5 0x1ac0fc4091844e 0x7c0d3406b80fe 0xee01d83728127))) (q (q (w 0x5ca04ac0d70ba5 0x5d40d44097824e 0x1f4012409d8162 0x15e417e802a817f) (w 0x14ac2bd85870aee 0x48408b402b83d6 0x11415040c1801a 0xd5c11e836e8187)) (q (w 0x31419f802e818b 0x9405f806b034e 0x7c058811881d3 0x55c0a9804301d2) (w 0x822074c025093e 0x7c0438171065e 0x10c0ab81a70346 0xbc032832e810f)))) (q (q (q (w 0x89c13c84c881d7 0xd7c32c83e904ee 0x113c222808901fe 0x1ac00c806508aa) (w 0x2740d58055017e 0x3a40218157010e 0x9fc0754087804a 0x2760218157004a)) (q (w 0x68c357818103e5 0x940e28087013a 0xd7c33b82b4810f 0xbe4379409d844e) (w 0x3ae024801081d3 0x3b6311835f0c61 0x3be05883ed0ba5 0x111422a86ff0a19))) (q (q (w 0x41c02080ff089e 0xbb419341158206 0x1b041078213050e 0x1040308665022e) (w 0x45608a8103020e 0xc9419384130281 0x47e0a886c1050e 0x182c2f1829b0509)) (q (w 0x47c30386330c0a 0x35c091801903ee 0x6d404481150206 0x49409381ab0236) (w 0x41c030806b017e 0x9404381f9033a 0xd341138552823f 0x18641af8285093a))))) (q (q (q (q (w 0x48c00c802f0c2a 0x1ac05f81b50112 0xbe043802503f2 0xbf415584010001) (w 0x14ec0258501021a 0xbc28f85e70bee 0xc5403d81230032 0x40c06b80d1023e)) (q (w 0x6ac08d8089022a 0x1ac05f8125024e 0x7e40ce810700c2 0x41a000c025010e) (w 0x9dc283802f80c2 0x1ab4193404b8c56 0x4c0a886c1064a 0x1ee30a80108027))) (q (q (w 0x89c2f280130bc5 0x1ec1af864304e6 0x4940918019022a 0x2240da81ab04e2) (w 0x7e40ce81270096 0x2fc0008025010e 0x9cc302404b80d6 0x12c03d860f0026)) (q (w 0x674044811b022a 0x9c40fc81ab036a 0x49405f806b0002 0x60128087024e) (w 0x640ea83cb0415 0x12e11780a08027 0x7ac00080690049 0x1a602b81f48003)))) (q (q (q (w 0xe6c035c0470ac2 0xc54035407b862a 0xe6c035c1eb004a 0x2fe0f585d6810f) (w 0x7d401b822b045d 0x2fc0e2840700ae 0xde0f5802500ae 0xa4c0d284af0aed)) (q (w 0x14ac0f3832d0302 0x7ac0128057038a 0x136c23e822b01af 0xfcc2bc85890ab6) (w 0xdc200858709ce 0x162c0fa81d109de 0x7ac0128057017e 0x284108808a806f))) (q (q (w 0xdc17c83250d8a 0x4043857b09de 0x21e1ae81eb0afe 0x3c360831308cd) (w 0x694257825d0156 0x63c0c081e107e6 0x71427785d703ea 0x9402b835d0afe)) (q (w 0x7ac0438585072e 0x10dc12a85828143 0xea42c384970802 0xd428783e10636) (w 0xc14105810f0026 0x162404f825d0156 0x7841f981a50a56 0x1a4c0e8818f0302)))))) (q (q (q (q (q (w 0x150c00c85d703ea 0x13c41ae85730afa 0xe5c012805702ca 0x15ec00080870b0a) (w 0x722043c1eb0142 0x2861fe857901aa 0xc6c05fc2fd0af1 0x5942788019021e)) (q (w 0x12e208ac1eb0002 0x161c2bc829301aa 0xc9c17c80670802 0x15dc00786bb08ce) (w 0x27c257825d0156 0x175c0fa8181034a 0x6408a857b09de 0x940f5857f038a))) (q (q (w 0x91401f8032822b 0x2ac01bc0370d7a 0xc940d282f904ba 0x7d42bd8181064e) (w 0x59c1d2827100f6 0x40ad81150b0a 0x122c043802503d6 0x64027403f8962)) (q (w 0x1caa027c1eb004a 0x21c264804f007e 0x28201fc1eb0a56 0x1ac0b284f1021e) (w 0x7ac000852b0af6 0x13c40878058809f 0x1ac2bc80d502ca 0x7ac000852b0af6)))) (q (q (q (w 0x69c1a983f280b3 0x4c05c82c50b12 0xa2402c85870056 0x43c2bc80d50db6) (w 0x82c1e48025017e 0x1ac0b284f103aa 0x7ac000852b0af6 0xda41f940138032)) (q (w 0x4c02786928057 0x42bd806b0736 0x35c2bc401383d6 0x11f403384010b0e) (w 0x2ac25785d7007e 0x22c19282f9064e 0x6040d2825d001e 0x13bc000802503ea))) (q (q (w 0x7ac009872b0afe 0xdc0b3403f838a 0xc9c19282f9007e 0x974055800f0116) (w 0x13bc0fa8181034a 0x15fc000872b0026 0x9402b802503d6 0x1b2c1cb401383d6)) (q (w 0x9402b81eb0026 0x60436e401383d6 0x15c1cb801303ea 0x1baa009c1eb004a) (w 0x1abc0968005016a 0x1bec0928116806f 0x1b0c05a8014807f 0x53413f404f820e))))) (q (q (q (q (w 0x9413b804f01fe 0x40b080130002 0x1a1c176404f8026 0x6d407981f50532) (w 0x9dc27f4059854a 0x1140788059001a 0xc9410081050156 0x940e28107064e)) (q (w 0x58403182710736 0x13ec0008013009e 0x9cc009800102c2 0x1660da81a0809f) (w 0x19e1f981850349 0x68a035c1710261 0x25c0d1407b82e2 0x12d2043c17107ae))) (q (q (w 0x4437140a187c6 0x2fe0908007001a 0x40ad80190c71 0x2841d240d7809e) (w 0x13c000815b0032 0x3400884448143 0x6431b40f1800e 0x3ce027800102b6)) (q (w 0x3fe30781b501e1 0x115208ac1b50021 0x1864003800d0022 0x4960da81bb023f) (w 0x92099c23106b5 0x2c41f64135824a 0x14004803e8273 0x5061c4854e800b)))) (q (q (q (w 0x3ac01f800908a9 0xc9433241478c32 0x19640f7868a8297 0xa6403341518012) (w 0xbf40a541538dc2 0x54c04f84b905f2 0x114406a81510526 0xa1c04386cb089a)) (q (w 0x83c10881210aae 0x1a54075803f0012 0xe6c0128019028e 0x40098161026a) (w 0xa641ca81f48013 0x2434a800d00a6 0x4c1cd81350002 0x9143434053804a))) (w 0x34029823303ea 0x2409a80250d2a 0xa7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1441851),(2,828762948495294599),(3,15302295687),(4,75874356305979),(6,15302295691),(8,15302295699),(9,1425467),(10,657604719695413264),(11,931039717331005828323848421453),(12,729147),(17,1532086),(18,1491003),(21,1121530463808970936),(22,102265051635847),(23,11745280145),(25,7674746338161263214731),(27,73148498426729669506531502),(28,75264635309063060177043639),(29,9298276036165035172070),(31,7158165463547801387146),(33,96768768655499),(35,1135039062526509102),(36,101167352160403),(37,9298172435227636629550),(38,851281496925184150),(39,7583965243),(41,136897251647547),(43,101717107916846),(44,824258249557852310),(47,10067517575),(51,9187523484988258820246),(52,103366375358510),(53,1053967119656853683),(56,16175112368),(60,133603012305043),(61,1094475876803190950),(62,16711606448),(63,16174678191),(64,123707340300424),(65,8892357587951592947865),(66,284755528844466903997535723546),(68,1761465),(69,68917073707745065244696750),(70,14429937811),(72,1135033558256771143),(73,828762947891355783),(74,12282208403),(75,75264635363083714307678375),(78,36574175471422336863240214),(80,544999334170394683),(84,10268844167),(87,824256600088977543),(93,599227965676834866890716364943),(95,125356406595726),(96,1026919682295349382),(97,7158129430351393734795),(98,1117024664487215270),(100,1035927981665935530),(105,703177750965524787600633831443),(107,544999334170386491),(115,12617965721),(116,15100256337),(118,9298276032309361516649),(119,12349530259),(120,126459139489894),(121,544997684298604600),(122,1089997560506671187),(124,2535581007851665260734022372622370),(125,8412728724089973784721),(127,126456253833318),(137,480499473734255572127530993747382554083357),(138,125356742205587),(139,873790146729820294),(140,873792345753075846),(141,1515673),(142,124804368777350),(143,16644472952),(144,1597620),(146,12416639096),(150,126455515504774),(151,126456052375686),(152,16242262243),(153,1040455773099180166),(154,12416122939),(156,101167351947411),(157,136904768684215),(158,129204361674891),(159,102266259726474),(160,309519165923789311318398599185),(161,128655344099466),(162,37783396492986990186651673),(167,7158165463545855164550),(175,14429692051),(181,14610325769466728251436),(185,1121530463741853880),(188,1089973376486105234),(196,623997044361407791260415492276),(222,37783101309053011197304846),(225,13577348635934797389872),(227,12550865077),(230,284755528881373903497283764246),(235,13872496541112807530521),(239,138553498763357),(242,16980050077),(247,100615448510550),(257,119311374540934),(258,125356675096756),(259,133055135768722),(260,15302295731),(261,37783211944479808718872593),(271,12483739828),(278,76171219020334487710736585),(279,138553566240924),(284,34156139382768386577874961),(289,824243403734728790),(291,119306676412550),(293,1116994424628707480),(294,309521584070549424159142117405),(297,29319845722928921511723030),(301,136901480038566),(303,9298248963432396005392),(304,118757524684948),(305,9150422813659485626426),(308,1031447472318914647),(318,1117015867252736089),(320,1089998115900416135),(321,134704335896755),(328,2535600817311215543840439949131810),(331,117661972979858),(332,131957033582792),(337,1914091971019145233),(340,131953744789648),(344,12618090910408166268998),(347,2535600816102142132265419658395682),(348,8006855317920656318642),(351,12322888965331752443921),(353,309521584070549424160954171448),(362,16175104175),(368,221207),(369,9187505493132019597506),(371,136904298651801),(389,136904499921071),(398,12987016787981905403921),(400,2535581007247682056356713288040480),(404,136123913954124955811270482328714163101705),(408,12416393270),(409,69293514628534381390676508779802746962),(412,15705358563),(442,138554573168844),(444,1080964527561056400),(458,8523422686684984516783),(459,12081020974),(460,134702658117778),(468,37782916796574629366071325),(470,9150670557827942875312),(493,1661896989761962044),(524,3121521),(526,15089887040847405711394),(528,3481969),(534,3547409),(539,3547417),(541,3547421),(542,14647165183078376472610),(546,1035908187906162790),(547,1860035030454681622),(548,119311374639250),(550,1089951383434608754),(551,1080944184179867760),(552,702641815480746012),(553,3122240455364105195389349438561857214248787978),(554,1116972981198831736),(555,1053922586415644778),(556,1715922041670615066),(561,1163291),(562,1135039612953886896),(565,1540287703315832854),(566,37783212016548399215509552),(568,11745312907),(571,31435871735624143372337174),(572,3039575),(574,3383643),(575,3416411),(579,837769597994287247),(585,15369437304),(586,16711549081),(590,3383655),(591,15503745190),(595,76171514204260216671240372),(598,873796744135131270),(604,27808651554922487624187926),(607,3383667),(608,3416435),(609,70428452356703584194584726),(611,1139547610493149365),(614,12349513907),(622,8633913992245169733770),(623,1121529912375042229),(646,684627416971264024),(660,9298244509318174679241),(664,8633913992795529724042),(678,12483723322),(681,14362771542),(683,80273610948698),(684,15033860192),(685,14020088512500852293692),(687,36574286124867380446691360),(690,16711647415),(693,13624262795),(694,16912908412),(704,4169450606599229603872),(740,1035946125889290374),(742,34155991763778151360233489),(744,12618090910408166268950),(745,12282183827),(749,1139547609419415733),(750,1121528813870399686),(751,1134987379708313724),(760,14429569159),(784,13208413754460270542886),(794,3449209),(797,12987052816778924392473),(798,76171255922827083860361386),(799,299615645461932312132019552281),(800,13872496542763753201752),(802,8855473062466563088465),(803,1400971),(805,118209782169742),(807,309521583996834513706558095408),(809,1121520012542247048),(810,76171514204269013099806900),(812,963850593868234838),(815,3514721),(818,1008886590141939808),(819,837749804301860922),(820,1135009373028253852),(822,3449175),(823,3383639),(824,3088727),(826,7932924192900087103622),(829,3416445),(830,117660428451898),(834,1139547611231617208),(835,1121523863249158325),(836,102814740168794),(837,14430003350),(838,3383631),(839,194069171617806),(842,16711983288),(843,1135011022429954204),(844,12617949337),(847,13651153631026661179442),(848,14020088509751603503133),(849,1085497268072218825),(850,14020088508102268911676),(852,13577366650333239574576),(855,8929061902373466046630),(857,37783211944479808718897181),(858,13872496542762007986201),(859,1482928),(860,12147990681),(862,10335953035),(864,1117016417008984216),(865,1204366),(868,14020088505352415838237),(869,12349513885),(871,15532703509397612847192),(872,828762948898046099),(874,693282995252667918627511648273),(878,1035929081647349934),(880,1040432681274695830),(887,963870386017198219),(889,15101296721),(892,15101239504),(893,873799495061913738),(894,1228827),(896,1657386792259026961),(897,136905573990583),(898,12987070831177165439005),(899,133052987752562),(901,102266662174778),(902,125356406358106),(903,837769596048064646),(905,11745304711),(906,12483739738),(908,299616249703458678613349761050),(911,824254950485901447),(916,6862891440531216744481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1864987,get4 s1864987 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1864987 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x18bc1e384010671 0xc0c25c82890526 0x6040f180d50c62 0x7d429f8395031e) (w 0x27c09a80190d96 0x9405c85ed0bfe 0x240298619001a 0x32029c0010026)) (q (w 0x2430c8087899a 0x4d40128053034a 0x25c0c2800c81ab 0x69c0d280d50d2a) (w 0x9409a800900a6 0x41a004c39b0026 0x356009805380c6 0x6a41ab833f0411))) (q (q (w 0xd741af80ff024e 0x2401281ab01e6 0x4e408440eb8026 0x3ac0d3803f029a) (w 0x400980250242 0x69c0a6810681d7 0x9406a80eb036a 0x12c206ac0130002)) (q (w 0x35404f8227088e 0x3e420840eb8032 0x2442fb82230606 0x7d429d81d103c6) (w 0x15740eb80bf0d96 0x5f4075851f0c1e 0x2405080f3053a 0x4093814d0156)))) (q (q (q (w 0x19ec012819d0026 0x7fc25a86350966 0x12c433782b50566 0x28600c80d5013e) (w 0xc0c20782910821 0x7440f180910bee 0x2fc36581f50a76 0xd841b1860f0aba)) (q (w 0xad40ff80a106be 0x12cc337867b0566 0x27c00480190962 0x4c0008127029a) (w 0x24601280d5033a 0x10540c882ad0131 0xa4407681e503c6 0xd8c1b083df0792))) (q (q (w 0xd7c2ae85cf070e 0x2861fd80f48133 0x173c15b828b0bed 0x3b2075c35f0aba) (w 0xd7c1ef80eb0142 0xbfc20740a182f6 0x78c07685f7056e 0x1b2c0fa853b03a2)) (q (w 0x28415984730cf6 0x157405f817b0132 0xe8c1af860f0b9e 0x56c00c8091074a) (w 0x27c00483df009e 0x49c0a680b10156 0x67c0ce80130002 0x1b22048c0d5004a))))) (q (q (q (q (w 0x17bc2f082250522 0x7d429981d103c6 0x127433d86210d96 0x3cc25884b30362) (w 0x179c06b835f074a 0x154c28b85510b86 0x48c093819d0122 0x2ac004804f02b6)) (q (w 0x4c01280d50172 0x13340d140918002 0x2407981ab0133 0x183a050c091004a) (w 0x284104855308d6 0x35405c809f0032 0x56c1d284b10cde 0x6ac0d1804f0002))) (q (q (w 0x244012800901e6 0x4f4035800c809f 0x127c062803f067e 0x2c41ef839b009e) (w 0x6ac0d1801301aa 0x244012800901e6 0x68c3078086809f 0x2d4222809101fe)) (q (w 0xd7c01280d50162 0x4c2027c009009e 0x3409e81b500f6 0x13c062833f023a) (w 0x35405880b50122 0x941cd800907be 0x4c409940098026 0x1140d1864b02e2)))) (q (q (q (w 0x4f40068159036a 0x13e093800300c6 0x113c01f81b5000d 0x1bea01fc1630c2a) (w 0x1854027803f022a 0x94093849f02c6 0xfe00480130002 0x162027c4710025)) (q (w 0x2c402cc01102de 0x414032814d089e 0x58c30a8025009e 0x13e00480010026) (w 0x5340808059089d 0x1660b1861500ca 0x16422780b1020d 0x4c0048163009e))) (q (q (w 0x6d400280250002 0x18540128059017e 0x24000801302c6 0x4c0298005809e) (w 0xf8412c845280a7 0xc0c207841105ea 0x78c04b862d0c56 0x19ec0fa81d1031e)) (q (w 0x11ec239843708fe 0x17ac11382b508ee 0x27c05580b90a46 0x17ec29e812300a6) (w 0x11406c81b502b2 0x1401a8063001a 0x184c30f804f01a2 0x140c2b185d50c2a)))))) (q (q (q (q (q (w 0x6401f816102c6 0x240098001004a 0x1616b87028003 0x2616883050abd) (w 0x186a009c0e90749 0x6630c86170796 0x11542ef83cb0e0d 0x64003800d0022)) (q (w 0x34008811c8033 0x822012c33f000e 0x4408b403582da 0x18b41e58628807f) (w 0x13e05185d0808b 0x14e35284190d51 0x24a02cc2cd0ba1 0x8fc1fb40218042))) (q (q (w 0x11642ad40638482 0x1ee149806b8606 0x1192043c27700a5 0x49c0d1403b8076) (w 0x24e33780588123 0x144a050c6550275 0x143206ac0010046 0x143206bc0b1016a)) (q (w 0x1c28e800d0022 0x1c22b40eb8a3a 0x3ce3088011001a 0x16c127868f0631) (w 0x3e6000857081eb 0xfca080c0010a99 0xbf407a410987a6 0x14bc2d885af09ea)))) (q (q (q (w 0x7b42c640f58b72 0x40208ac0f90002 0x43c00a411d836a 0x34008800708a2) (w 0x43c08684e8802b 0x3c630780f08247 0x1c1a099c1e303e9 0x9d407a41358022)) (q (w 0x14bc27a810f062a 0x4099854c81eb 0x4f606c86bc8273 0x16020a3c10d0751) (w 0x10f40b5414b8712 0x54e37986a882a3 0x7e20aac1e10aa5 0xfd20abc1f70d2e))) (q (q (w 0x1b2a0b5c3d7037e 0x42d6416f837e 0x31c00e824682eb 0x760c3818d0196) (w 0x31e0b981850311 0xa620bbc0430a61 0x1a14084817d848a 0xa6412283f48213)) (q (w 0x68a0bfc4c707b2 0x6820c2c181030e 0x1b7200ec181003a 0x62e0dd836902c6) (w 0x18b20c8c2930d3d 0x44c18e419984f6 0x185c09a41a1860a 0x142417d84f8826b))))) (q (q (q (q (w 0x6a601a86dc8347 0xfd2067c031019d 0x4422841b3831e 0x113a0e0c00d000e) (w 0x72600680070022 0x74e31382fb0bf1 0x13d20eac3d707e5 0x4520ebc5b7057e)) (q (w 0x4438641e58046 0x72630a81c883d3 0x16fa0f4c5f503d1 0x44427541eb85a2) (w 0x702091c1230a16 0x144a0f9c0eb021a 0xc8431241eb83d6 0x43429c41fd8c56))) (q (q (w 0x1aba0f9c1f301d6 0x44c2fe41ff830a 0x14d430085550bf6 0x26a100c5c70bfe) (w 0x26e07b80fd055a 0x7a207bc4930411 0x5740a040fd83c2 0xbec0d181d30bf6)) (q (w 0xa42e441418812 0x1c0a014c1a7058a 0x74e1de83c50572 0x8361f98351078d) (w 0x84615e83eb06a9 0x84415d83530275 0x69412d820d0776 0xaec1ad421183a6)))) (q (q (q (w 0x1c0c1f984c3033e 0x74c10883c3077e 0x68c0a08198833f 0x3020a0c31f0636) (w 0x282060c1f503c2 0x6a2033c1bb00ce 0x129a0ccc1bb0d2a 0x28414c8217048a)) (q (w 0x5b60dd86dd02da 0x1914281825f0c81 0x1c01f41a38a0e 0xbba01fc00d0242) (w 0x6a616082c50476 0x23c1418005040d 0x6ec0cf40058052 0x4408b825a8053))) (q (q (w 0x4841048007011f 0x80a08bc6b9001a 0x15920cfc0270576 0xac05081d3831e) (w 0x1a5408b420386d2 0x29e05386d0822f 0x62209dc3690275 0x5742e641898d2a)) (q (w 0x84629c81c0840f 0x14e40fa81db0381 0x14a41ea82ea8383 0x100409d802b0052) (w 0x82410e81a88053 0x2e40d28171078a 0x826365870a8353 0x6a413e800101ea))))))) (q (q (q (q (q (q (w 0x100403c83150052 0x6a636581008053 0xc01080e10485 0x2e40d3812d01c3) (w 0x3d210ac079055e 0x41df8703058e 0x52420081a90dba 0x75e0eb85ac81eb)) (q (w 0x18ec24582150d1a 0x14bc18280f50b7e 0x48c00085130b82 0xa60a480290352) (w 0x9a427f81110399 0x2e40a78155001a 0x4842b682fb013e 0x3f40d2870701d6))) (q (q (w 0x25436581f502f2 0xe042ee40f5862a 0xbac031823b0d46 0xac03382a70172) (w 0x5a015c13b06d2 0x102c20e81510946 0x18d40d881af03b2 0x123c00486b30cf6)) (q (w 0x7ac31d83cb091a 0x170429785bd0b7e 0x4289854b0b66 0x3d409181df0056) (w 0xd1c1cd831506ee 0xa420380290502 0x1605c8004802f 0x1a34002800103ad)))) (q (q (q (w 0x1c0c163831b0916 0x1b2c1cc812303be 0x52401b86dd0092 0x1600b8029062a) (w 0x382015c6cb006d 0xabc01b812d0092 0x642024c0b9034e 0x16bc2df85ad097e)) (q (w 0x424585c10b7a 0x5a4024827d0636 0xac09186dd03be 0xa418a8149000a) (w 0x160a482a9002e 0xaa200bc647027d 0x81c31640298292 0x840a7402b8a12))) (q (q (w 0x126081810701b2 0xae31680ed0055 0x25405c868b0091 0x12405a814e80c7) (w 0x1b2c090404980f2 0x12609e804900cf 0x83414f836d05d5 0x3860b884df07e6)) (q (w 0x14bc2dc8389028d 0x428985c10b76 0x100405c80e104fa 0x6140c786dd034a) (w 0x7440b281e702e2 0xc540a481f503f2 0x1bea024c0050092 0x15aa070c14f0256))))) (q (q (q (q (w 0x2d402f40ed80ba 0x4f4033814e80bf 0x19e002809500be 0x53c1ba80ed0c79) (w 0xd4417582130436 0xfd41f980b906da 0x6140c7804d0dba 0x5940f380170302)) (q (w 0x3bc02f856503f2 0x2d60008666802f 0x16b4297807b0b5d 0x42e085bd0b7e) (w 0x2d402e810501a2 0x7440f3804d0172 0x5c077805f03ea 0xc54002804900ce))) (q (q (w 0xc406640058292 0x159408b81e6802f 0x83c109801705d2 0x840a781710cea) (w 0x41c0208079034a 0x32a00bc0ab0206 0x60c107821305d2 0x840a7806302f2)) (q (w 0x40c0838041034a 0x12608b80950156 0x1240fa801d03cd 0x2d200bc0ab002e) (w 0x40c083804101de 0x1405580170152 0x18fc29d4005862a 0x5e285853d0a7e)))) (q (q (q (w 0x22002c11d0009 0x16f42df852f0796 0x1ca400085130b82 0x7342ab40498002) (w 0x2c404f844d03de 0x19e05580d680c7 0x20a03cc2190459 0x1c41d64083841e)) (q (w 0x1360c3804c80e3 0x72004c10d0011 0x6ec050401d830e 0x2a634a80c68143) (w 0x20a058c5f30401 0x80c0cc40838432 0x5435940b58376 0x154c164820b09fe))) (q (q (w 0x15b408f80190422 0x7440ee81db02ca 0x1c1200ac1f503f2 0x73a063c21103e6) (w 0x7c0cd803d0232 0x25408281030136 0x197c06380db03ba 0x6413e83e709a6)) (q (w 0xcc4090856d023e 0x64c00a81ab036a 0x52418a8403016a 0x2ec0834015800a) (w 0x2e401ec08d0206 0x560028403002a 0x6410883890d41 0x23607981c90ada)))))) (q (q (q (q (q (w 0x2d6283827b03f9 0x187205dc27b0345 0x2ec35483a506be 0x13b408940b5816a) (w 0x5c28284fd0a0e 0x108405d80b502ba 0xac24786350922 0x176415885c2802f)) (q (w 0x11435a402b83f6 0x116291862b0bd6 0x18a05ac0150051 0x40c02e80ab04fa) (w 0x18e02f8315020a 0x115432c87190899 0x34406f80dd0d12 0x31e02f80630177))) (q (q (w 0x174033810d08a1 0x17c08281030ba6 0x1740ef806280bb 0xc540fa81cb03ba) (w 0x48400680e080c7 0x159407781db02da 0x52405a80630d2a 0x142018015000a)) (q (w 0x4ac05d810280c7 0x11400b80c5033a 0x123c33786350056 0x77c0a080b10916) (w 0xc5413e81ab0246 0x59c0fb40178262 0x52400b802b83ba 0x18c0dc81bb002a)))) (q (q (q (w 0x4342864015800a 0x17406f80dd08a2 0x17c18a81df018e 0x26c03981f6802f) (w 0x36c0ee8095020a 0x6d40028015002e 0x101403181b90376 0x560028403000a)) (q (w 0x5405c803d0009 0xffc002c0050806 0x7d40f18101002b 0x4442894005800a) (w 0x474002401789ea 0x47409c4005802a 0xf60da8132802b 0x10407780210ce9))) (q (q (w 0x10605c8103020e 0x11623f84c10665 0x71a02ec0ef01c1 0x16c2031c559036a) (w 0x1403180678002 0x7a4166824c80c7 0x7440758211023e 0xc9c37c82ec80e7)) (q (w 0x8bc04dc287012b 0x5241bc86c10056 0x1b0404d402b80c6 0x144c04985ae8137) (w 0x24e2ad800109b6 0x24c058c0010b81 0x6d40158100816b 0x98c2d640298052))))) (q (q (q (q (w 0x414068807a8057 0x7a42a9809500ee 0x70409a856d023e 0x7440ee81db045e) (w 0x154a03bc1f503f2 0x1ce0ee856d00e6 0x10840ad82f902a5 0x134407981f7008a)) (q (w 0xa4c20280730996 0x47c0f485530d6a 0x15b407581c90032 0x1dc0d581b5026a) (w 0x7e2022c0630052 0x6e4040810700ea 0x61401b40738156 0x11402f8149025a))) (q (q (w 0x18c014807303ea 0x48409e805c80bf 0xc0c297407583ce 0x2e600080778b5e) (w 0x42df40b5816a 0x5d405880b50177 0x42de40b583a2 0x69404f80b5018f)) (q (w 0x17c03a86cb0302 0x7d40148073008a 0x1cc022811d00c6 0x842014c0630052) (w 0x34406d82f30606 0x11f402c809f0206 0x1ad414984c90cde 0x6408f81e90aa6)))) (q (q (q (w 0x6d409a856d01d6 0xb8417940458356 0x136c337847d00b2 0x154c18182930ab6) (w 0x15b4075811f03d2 0x7740ed8211026a 0x11602281f503a2 0x41c00d80730061)) (q (w 0x6e05580830102 0x4740fa4045808a 0x18c014804500bf 0x27c05c809280eb) (w 0x2ec0e8804d0162 0x6c08086cb02ea 0x18c014804500ea 0x18c0148045018e))) (q (q (w 0xa4022811c809b 0x47a014c04d00c6 0x76c2ac404583b6 0xa42b2800500ce) (w 0x1c006808e809b 0xf7c0ed812101ee 0x302031c1bb0d2a 0x79c35780070022)) (q (w 0x3ec028803280eb 0x1a542d586670072 0x6ec1fa82df05ce 0x4ac02680ef0002) (w 0x63c1f9818506da 0xaa403a81810dba 0x6ec2b2869500c6 0xfca01cc0290292)))))))) (q (q (q (q (q (q (q (w 0x6ec0c0818f0316 0x2841b48036809b 0x7e40318039009a 0x52401481bb0aca) (w 0xde1ff81008053 0x1aba014c029007a 0x100c02f4039807e 0x9c404a403f8052)) (q (w 0x170403b822f00a6 0x16e40f0807300a3 0x100c0ad81d10a9a 0xaa40008029007e) (w 0x5240f8840300ce 0x14e0028029007e 0x100c02980010b75 0x14e01484010052))) (q (q (w 0x1532028c1d100a1 0x100c08e405f8d6e 0x14e02981f90052 0x1b436a80d30651) (w 0x10b421b843b00de 0x16c127826b08de 0x98c04a810b04e2 0x16cc2df85ad0a26)) (q (w 0x1dc00d854b0b52 0x14bc04f80790b5e 0x5c40f081a50dba 0x5942a684f502f6) (w 0xfc0e881f902b6 0x16e42e080050b62 0xa402984030802 0x6d42a6401b8292)))) (q (q (q (w 0x401484030036 0x84200dc02907f6 0x642b680eb0012 0xa609380c48013) (w 0xfe2d682c90b61 0x16c427a81a10a5d 0x16ec2d985a90a96 0x14e00085c10b7a)) (q (w 0x138431a864101e1 0x3ac1c482cd081a 0x154c00c856d0392 0x16e0e881db01e6) (w 0x1b607c81db072d 0x156201dc03b00e1 0x6ac0da81250012 0x16c022400983ea))) (q (q (w 0x26004806f880a 0x3c427082c90d9d 0x1564046811f0032 0x76c202867d0392) (w 0x71400481b903ea 0x49c09880c48013 0x193c0794071880a 0x9f42b684050392)) (q (w 0x6d4092815b01fe 0x7d40fb80e70356 0x11c038800903ba 0x14c05d40098036) (w 0x7d2029c27d02c2 0xcfc0128395036a 0x2ac00e40258052 0x6e40fa801d83ce))))) (q (q (q (q (w 0xa60ab816100a6 0x6a2029c1e10201 0x11c0048029023a 0xb3432740098036) (w 0x15b407581c90aa6 0x6d409280ff01e6 0x56c0fa84050356 0x12a037c06f0053)) (q (w 0x6c360806f00e2 0x6c036404b8012 0x70a037c1b903ea 0x1014079838907b6) (w 0x7240e8815b01e2 0x11400c807103b6 0x7d40ed856d00de 0xa200cc04b0372))) (q (q (w 0x7d4073805700e2 0x6600d801903ba 0x47c038840500b5 0x7dc0fc81b900ae) (w 0x6600d80190d6e 0x19ec21080130ab5 0xd7c32084cb09a2 0x16ec2db82630796)) (q (w 0x42d685c10b7a 0x7d40e8815b0012 0x6407c8025023a 0x2600c80bb0036) (w 0x6e40fa81610039 0x6c00c80f900a6 0x2600481b903ea 0x2435b80190201)))) (q (q (q (w 0x4e03680688013 0x4c00cc16300fd 0x16e2004c01b0012 0x142009c4010296) (w 0x16e40fc81f502b6 0x3a41cf401d8802 0x19ec21081d10d4a 0x56c26584d103ee)) (q (w 0xd7c1c4864f07d2 0x7407782088053 0x17042df80290356 0x10042dc802b0b76) (w 0x17a00ec0010b6e 0x16c4009801702c2 0x3e42db835f003a 0xac2dd85c10b7e))) (q (q (w 0x6c00484030002 0x4c012805e8027 0x2420180f90002 0x49c0bb40138036) (w 0x33a00ec025002f 0xf1c14b8449042e 0x5c40c680a7015e 0x7e40b081f5031e)) (q (w 0xce400981010372 0x100c07c8401003a 0xea009c0090036 0x6c20180f902c6) (w 0x7600480130802 0x100c07c8163002d 0x4c200801b003a 0x4e02080098012)))))) (q (q (q (q (q (w 0x2600980890011 0x26004801507fe 0x732009c03f0b7d 0x4c41ad401585fa) (w 0x6e056802e802f 0x7636180bd020d 0x1c7a012c0b70e1d 0x5c407b401f803e)) (q (w 0xbe32f83168053 0x2400080230b79 0x7d40ed80c68077 0xee01d8135037e) (w 0x1ad2005c00b0185 0xfe02c83cb0ce2 0x16da020c0fb0649 0x61c343404587fe))) (q (q (w 0x1460df81d48097 0x1592029c02302e9 0x1a5401a405780c6 0xb6c1fa40358336) (w 0x16e0b081f880b3 0xf7c0dd84930409 0x159401481fe80bf 0x18e12d81bb07be)) (q (w 0x1460b5817d00a1 0x69a034c1b50131 0xd60dd825b006a 0x18a005c00f0015) (w 0x6dc0bf400f80ae 0xf4084803880c7 0x6ec1ef849300ae 0x17c00440398012)))) (q (q (q (w 0x5c40cf8016807b 0x69c12d85db00c6 0xca00bc0090376 0x17404582e304ca) (w 0x124c00085ab0082 0x91402b82e707be 0x63c38182df0096 0x15940dd81f9007a)) (q (w 0x5cc04b82a90012 0x6ec01e8069031e 0x1372019c0090aca 0x7e00f835b0706) (w 0x5a020c07d0011 0xe4093803d07fa 0xe60028066802f 0xffc019801701f2))) (q (q (w 0x1b7401480a8802f 0x5c00481bb07be 0x240dd86fa8053 0xcc02380050b96) (w 0x3bc332405d802e 0x14014805d0256 0xcc00481bb008e 0x9c00f4005802e)) (q (w 0xd424f84ad0042 0x6ec09380910dc2 0x14401e401f8012 0x86002801f0012) (w 0x5c01081d30311 0x2400f81bb02e6 0x15c0044005800a 0x5cc0c7800c803f))))) (q (q (q (q (w 0x6ec2b283df0926 0x22002c0050012 0xe4023400d801e 0xcc002800d024e) (w 0x1592002c01f002e 0x24020803d009a 0x58c0fc4005800a 0x11f413382f08013)) (q (w 0x8a006c2fb0526 0x427a400f800a 0x40224017801e 0xc0978042803f) (w 0xe0b180c90286 0x42010c1290189 0x194333401183c2 0x792013c10508e2))) (q (q (w 0x28c1294029800a 0x16fa019c10d0596 0x13d42ad8161092a 0x11cc08780e50cf6) (w 0xa42e880150972 0x163414980330a26 0x5600082fb000a 0x13d408786fd0109)) (q (w 0xa400a809f00b6 0xa4c01985130236 0x417d80050b1a 0x7d40d98668802b) (w 0x46c00a82c70026 0x16f414980330a26 0x1420480010b1a 0xabc07182fb062a)))) (q (q (q (w 0x12200ac401080a 0x16fc2c680d5035a 0xb1c13040338002 0x7440c684f50416) (w 0x7d433480ad0036 0x22407180050066 0x16f42df83cb0812 0xb1c2e6401b8002)) (q (w 0x13d41fa835d021e 0x5840c7804b0b76 0x7d4334815b02c6 0xa4000801b03f2) (w 0x1004204808901c6 0x1400a8053080a 0x174423c869e802b 0x6e1498197032a))) (q (q (w 0x1324269800d005d 0xf2c00d83e70586 0xbec18a85bf0026 0x4002858d00a6) (w 0x340b7854c801b 0x14bc20080010b7a 0x3600a8001080a 0x121c06c8025020d)) (q (w 0x1014297815f004e 0x140008015001a 0x224377400d8052 0x4e00281f50d32) (w 0x2f403d86530b7d 0x14bc068800500a6 0x58406c822f0062 0x41c009818d03a2))))))) (q (q (q (q (q (w 0x1b0c333800b017e 0x10142da85b1020a 0xa40008409001a 0xa3c15b82a2802b) (w 0x156c035846d09c6 0x42d4854b0796 0x1642df401b84ee 0x1a5c0c780150036)) (q (w 0x13d40bd801303a2 0x58c0b080bf0b76 0x2c297807702b6 0x41c2da866701b2) (w 0x16f408280d10d86 0x101400085b10802 0x2e2048029001a 0x144c2df81ab007d))) (q (q (w 0x1c4c029816f0d96 0x2c2f88007005a 0x16d400284010b7a 0x1014083809f020a) (w 0x144a003c0010052 0x22408d8053028a 0x1420085bd0b1a 0x26a005c4050002)) (q (w 0x34408180b3014a 0x14bc03b822f0036 0x16ec2a6801102f6 0x7d40ad816303a2) (w 0x16d42df800b03f2 0x121c20085bd09ea 0x16c40038061000a 0xa400684050002)))) (q (q (q (w 0x13c029400b8812 0x1c0425a866d05b6 0xfcc1fa835d058e 0x6340c786530a26) (w 0x6fc11781f50062 0x58c2dd854d02de 0x194002858d02b6 0xc2c2de806109ea)) (q (w 0x16c400384010016 0x400684050b6a 0x87a003c0290812 0x21a005c005037e) (w 0x7d400b815b03a2 0x1c2dc805b03f2 0x1dc00080290016 0x36000810102de))) (q (q (w 0x342dd816308c9 0x1c01480010812 0x141b48002801b 0x74404384f48007) (w 0x7e40fa815b02c2 0x16ec080816f00ee 0xa4005800d0006 0xe00080070b72)) (q (w 0x1b2c03b846305e9 0x1aa402a84b108fa 0x153427a8277037a 0xa40fc815b02c2) (w 0x400385b9049e 0x2c00485ba8017 0xb52004c0010052 0x46c125400b8b6a))))) (q (q (q (q (w 0x360048003000a 0x1b0c0ac81290179 0x8e402a8137020e 0x56c0b084f5037a) (w 0xe2404e85b7001a 0x144c051800b0b76 0x22408d80530056 0xc2df80090356)) (q (w 0x14000858d0b72 0x8c001c0070052 0xfec01d4007800a 0x1c5400185c08013) (w 0xec409840038002 0x165400385a68017 0x162c0038578801b 0x1c0f6800c800f))) (q (q (w 0x4541ff80050032 0xa003c0050032 0x3c00280890272 0x4635b8036801b) (w 0x314010814d0039 0x7c00883fd0016 0x144c0d680a3013a 0xac02985bf0b1a)) (q (w 0xffc2dd8005022a 0x60038001001a 0x4e2003c11b0271 0xdc0038001037e) (w 0x14001400187fe 0x1401180010007 0xe00780028003 0x180010011)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h39 h55 h59 h61 h79 h80 h84 h86 h95 h96 h109 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1864987 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u34 (R u1 Z1669 1) 34),(R u127 (R u125 Z3161 125) 127),(R Z4132 u109 109)⟩,⟨(R u65 Z437 65),Z2054,Z3737,(R u65 Z437 65)⟩,⟨(R u79 Z761 79),Z2337,Z3912,(R u79 Z761 79)⟩,⟨(R u82 Z1319 82),(R u125 Z2731 125),Z4028,(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1746,Z3335,Z4155⟩,⟨Z516,(R u98 Z2148 98),Z3791,Z516⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86),(R Z2461 u64 64),Z3935,(R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86)⟩,⟨(R Z1388 u95 95),(R (R Z2881 u55 55) u64 64),Z4046,(R Z1388 u95 95)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1837 98),Z3491,(R u65 Z231 65)⟩,⟨Z587,(R (R Z2219 u111 111) u123 123),Z3835,Z587⟩,⟨(R Z1072 u86 86),(R u98 (R u82 Z2583 82) 98),Z3960,(R Z1072 u86 86)⟩,⟨(R u96 Z1439 96),Z2948,Z4064,(R u96 Z1439 96)⟩⟩,⟨⟨(R u79 Z334 79),(R u98 Z1944 98),Z3661,(R u79 Z334 79)⟩,⟨(R Z669 u109 109),Z2262,Z3876,(R Z669 u109 109)⟩,⟨(R u96 Z1216 96),Z2664,Z4008,(R u96 Z1216 96)⟩,⟨(R u96 Z1538 96),Z3086,(R Z4114 u109 109),(R u96 Z1538 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u98 (R u65 Z1695 65) 98),Z3177,Z4138⟩,⟨(R u65 Z447 65),Z2064,Z3756,(R u65 Z447 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2367,Z3917,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u82 Z1328 82),Z2755,Z4032,(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u39 Z1764 39),Z3395,Z4162⟩,⟨(R u79 Z543 79),(R u98 Z2158 98),Z3806,(R u79 Z543 79)⟩,⟨Z962,Z2488,Z3942,Z962⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2906 u119 119) u128 128),Z4051,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z249,Z1852,Z3553,Z249⟩,⟨(R Z613 u80 80),Z2229,Z3858,(R Z613 u80 80)⟩,⟨Z1129,(R (R Z2615 u55 55) u59 59),Z3984,Z1129⟩,⟨(R u125 Z1482 125),Z2965,(R Z4084 u109 109),(R u125 Z1482 125)⟩⟩,⟨⟨Z353,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3683,Z353⟩,⟨Z692,Z2270,Z3895,Z692⟩,⟨Z1235,Z2678,Z4012,Z1235⟩,⟨(R u63 (R u31 Z1566 31) 63),(R (R Z3096 u59 59) u64 64),Z4119,(R u63 (R u31 Z1566 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1731 98),(R (R Z3201 u61 61) u64 64),Z4144⟩,⟨Z460,Z2074,Z3761,Z460⟩,⟨Z795,Z2371,Z3923,Z795⟩,⟨Z1337,Z2767,Z4037,Z1337⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R Z1794 u103 103),Z3433,Z4167⟩,⟨(R u79 Z550 79),(R (R Z2191 u47 47) u59 59),Z3826,(R u79 Z550 79)⟩,⟨(R u18 Z981 18),Z2513,Z3948,(R u18 Z981 18)⟩,⟨Z1414,Z2912,Z4056,Z1414⟩⟩,⟨⟨Z277,(R u39 Z1867 39),Z3620,Z277⟩,⟨Z618,Z2242,Z3862,Z618⟩,⟨(R Z1176 u95 95),Z2624,Z3995,(R Z1176 u95 95)⟩,⟨Z1500,Z2978,Z4092,Z1500⟩⟩,⟨⟨Z379,Z2011,Z3716,Z379⟩,⟨Z703,(R (R Z2297 u47 47) u61 61),Z3900,Z703⟩,⟨Z1265,(R Z2696 u84 84),Z4018,Z1265⟩,⟨(R u96 Z1643 96),(R (R Z3118 u123 123) u128 128),(R Z4124 u109 109),(R u96 Z1643 96)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u98 Z1737 98),Z3318,Z4150⟩,⟨(R Z507 u66 66),(R Z2115 u109 109),Z3773,(R Z507 u66 66)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2457 u47 47),(R Z3930 u109 109),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u31 Z1352 31),(R Z2805 u86 86),Z4042,(R u31 Z1352 31)⟩⟩,⟨⟨(R u1 Z201 1),(R u98 Z1826 98),Z3452,(R u1 Z201 1)⟩,⟨(R u79 Z557 79),Z2200,Z3830,(R u79 Z557 79)⟩,⟨Z1063,(R u34 (R u18 Z2551 18) 34),Z3954,Z1063⟩,⟨(R u96 Z1426 96),(R (R Z2938 u59 59) u61 61),Z4060,(R u96 Z1426 96)⟩⟩,⟨⟨(R u39 Z307 39),(R u34 Z1911 34),Z3639,(R u39 Z307 39)⟩,⟨(R u79 Z646 79),Z2254,Z3868,(R u79 Z646 79)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2645 u119 119) u123 123),Z4000,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1520,Z3004,Z4097,Z1520⟩⟩,⟨⟨(R Z401 u80 80),Z2028,Z3722,(R Z401 u80 80)⟩,⟨(R Z719 u80 80),Z2329,(R Z3908 u109 109),(R Z719 u80 80)⟩,⟨Z1286,Z2706,(R Z4024 u109 109),Z1286⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R Z3123 u128 128),(R Z4128 u109 109),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 (R u65 Z1689 65) 98),(R u127 (R u125 Z3163 125) 127),Z4134⟩,⟨(R u65 Z440 65),Z2055,Z3738,(R u65 Z440 65)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2339,Z3914,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1322 82),(R u125 Z2744 125),Z4029,(R u82 Z1322 82)⟩⟩,⟨⟨(R u65 Z127 65),(R u39 Z1751 39),Z3337,Z4157⟩,⟨Z522,(R u98 Z2152 98),Z3800,Z522⟩,⟨Z917,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3936,Z917⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2883 u55 55) u64 64),Z4047,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1838 98),Z3493,(R u65 Z232 65)⟩,⟨Z588,(R (R Z2221 u111 111) u123 123),Z3837,Z588⟩,⟨(R Z1074 u86 86),(R u98 (R u82 Z2586 82) 98),Z3981,(R Z1074 u86 86)⟩,⟨(R Z1444 u84 84),(R u125 Z2956 125),Z4081,(R Z1444 u84 84)⟩⟩,⟨⟨(R u79 Z340 79),(R u98 Z1948 98),Z3675,(R u79 Z340 79)⟩,⟨Z671,Z2266,Z3877,Z671⟩,⟨(R u96 Z1217 96),Z2665,Z4009,(R u96 Z1217 96)⟩,⟨(R u96 Z1539 96),(R (R Z3092 u59 59) u64 64),Z4115,(R u96 Z1539 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u34 Z1719 34),(R (R Z3198 u61 61) u64 64),Z4139⟩,⟨(R u65 Z449 65),Z2065,Z3758,(R u65 Z449 65)⟩,⟨Z788,Z2368,Z3918,Z788⟩,⟨(R u82 Z1329 82),Z2756,Z4033,(R u82 Z1329 82)⟩⟩,⟨⟨Z146,Z1770,Z3397,Z4163⟩,⟨(R u79 Z544 79),(R u98 Z2160 98),Z3808,(R u79 Z544 79)⟩,⟨Z963,Z2499,Z3943,Z963⟩,⟨Z1394,(R (R Z2907 u119 119) u128 128),Z4052,Z1394⟩⟩,⟨⟨Z261,(R u39 Z1854 39),Z3582,Z261⟩,⟨(R Z614 u80 80),Z2230,Z3859,(R Z614 u80 80)⟩,⟨Z1158,(R (R Z2616 u55 55) u59 59),Z3985,Z1158⟩,⟨(R u125 Z1483 125),Z2966,Z4086,(R u125 Z1483 125)⟩⟩,⟨⟨Z354,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3684,Z354⟩,⟨Z693,Z2271,Z3896,Z693⟩,⟨Z1256,Z2679,Z4014,Z1256⟩,⟨(R u63 (R u31 Z1568 31) 63),Z3111,Z4120,(R u63 (R u31 Z1568 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 Z1732 98),(R u125 Z3213 125),Z4145⟩,⟨Z472,Z2076,Z3762,Z472⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2380 u109 109),Z3924,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1341,Z2768,Z4039,Z1341⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R Z1795 u103 103),Z3436,(R (R Z191 u66 66) u84 84)⟩,⟨(R u79 Z551 79),(R (R Z2193 u47 47) u59 59),Z3827,(R u79 Z551 79)⟩,⟨(R u18 Z985 18),Z2537,Z3950,(R u18 Z985 18)⟩,⟨(R Z1416 u32 32),(R (R Z2933 u59 59) u61 61),Z4057,(R Z1416 u32 32)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1877,Z3632,(R (R Z296 u66 66) u86 86)⟩,⟨Z625,Z2243,Z3863,Z625⟩,⟨(R (R Z1177 u95 95) u119 119),Z2630,Z3996,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1508,Z2992,Z4094,Z1508⟩⟩,⟨⟨Z382,(R u39 Z2019 39),Z3718,Z382⟩,⟨Z707,(R (R Z2299 u47 47) u61 61),Z3901,Z707⟩,⟨Z1267,(R Z2697 u84 84),Z4020,Z1267⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),(R (R Z3119 u123 123) u128 128),(R Z4125 u109 109),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u98 Z1739 98),Z3327,Z4152⟩,⟨(R Z509 u66 66),Z2117,Z3774,(R Z509 u66 66)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2458 u47 47) u64 64),Z3931,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1370,Z2859,Z4043,Z1370⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1827 98),Z3458,(R u1 Z207 1)⟩,⟨Z558,Z2205,Z3831,Z558⟩,⟨Z1064,(R u34 (R u18 Z2557 18) 34),Z3955,Z1064⟩,⟨(R u96 Z1427 96),(R u125 Z2943 125),Z4061,(R u96 Z1427 96)⟩⟩,⟨⟨(R u39 Z310 39),Z1929,Z3641,(R u39 Z310 39)⟩,⟨(R u79 Z647 79),Z2255,Z3873,(R u79 Z647 79)⟩,⟨Z1182,(R (R Z2646 u119 119) u123 123),Z4004,Z1182⟩,⟨(R u96 Z1527 96),Z3015,Z4098,(R u96 Z1527 96)⟩⟩,⟨⟨Z406,Z2031,Z3724,Z406⟩,⟨(R Z720 u80 80),Z2332,Z3909,(R Z720 u80 80)⟩,⟨Z1288,(R (R Z2721 u55 55) u61 61),Z4025,Z1288⟩,⟨(R u34 (R u1 Z1663 1) 34),(R u127 (R u125 Z3151 125) 127),(R Z4129 u109 109),(R u34 (R u1 Z1663 1) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 (R u65 Z1692 65) 98),(R u127 (R u125 Z3165 125) 127),Z4135⟩,⟨(R u65 Z443 65),Z2057,Z3739,(R u65 Z443 65)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2345,Z3915,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1323 82),(R Z2749 u119 119),Z4030,(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z128 65),(R u39 Z1752 39),Z3341,Z4160⟩,⟨(R u79 Z539 79),(R u98 Z2154 98),Z3801,(R u79 Z539 79)⟩,⟨Z960,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3938,Z960⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2884 u55 55) u64 64),Z4048,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1839 98),Z3495,(R u65 Z237 65)⟩,⟨Z590,(R (R Z2222 u111 111) u123 123),Z3840,Z590⟩,⟨(R u18 Z1081 18),(R u98 (R u82 Z2587 82) 98),Z3982,(R u18 Z1081 18)⟩,⟨Z1447,(R u125 Z2957 125),Z4082,Z1447⟩⟩,⟨⟨(R u79 Z343 79),(R u98 Z1949 98),Z3680,(R u79 Z343 79)⟩,⟨Z674,Z2267,Z3879,Z674⟩,⟨(R u96 Z1228 96),Z2666,Z4010,(R u96 Z1228 96)⟩,⟨(R u96 Z1542 96),(R (R Z3093 u59 59) u64 64),Z4117,(R u96 Z1542 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u34 (R Z1729 u2 2) 34),(R (R Z3199 u61 61) u64 64),Z4140⟩,⟨(R u65 Z450 65),Z2068,Z3759,(R u65 Z450 65)⟩,⟨Z790,Z2369,Z3921,Z790⟩,⟨(R u82 Z1331 82),Z2757,Z4034,(R u82 Z1331 82)⟩⟩,⟨⟨Z158,Z1780,Z3399,Z4164⟩,⟨(R u79 Z545 79),(R u98 Z2161 98),Z3813,(R u79 Z545 79)⟩,⟨(R Z966 u84 84),Z2511,Z3944,(R Z966 u84 84)⟩,⟨Z1404,(R (R Z2909 u119 119) u128 128),Z4054,Z1404⟩⟩,⟨⟨Z262,Z1860,Z3611,Z262⟩,⟨(R Z616 u80 80),Z2233,Z3860,(R Z616 u80 80)⟩,⟨Z1161,(R (R Z2619 u55 55) u59 59),Z3986,Z1161⟩,⟨(R u125 Z1493 125),Z2968,Z4090,(R u125 Z1493 125)⟩⟩,⟨⟨Z377,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3686,Z377⟩,⟨Z694,Z2273,Z3898,Z694⟩,⟨Z1262,Z2681,Z4016,Z1262⟩,⟨(R u63 (R u31 Z1571 31) 63),Z3113,Z4122,(R u63 (R u31 Z1571 31) 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u98 Z1735 98),(R Z3229 u128 128),Z4146⟩,⟨(R Z483 u2 2),Z2077,Z3763,(R Z483 u2 2)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2435,Z3927,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u31 Z1342 31),Z2776,(R Z4040 u109 109),(R u31 Z1342 31)⟩⟩,⟨⟨Z194,(R u34 Z1802 34),Z3437,Z194⟩,⟨(R u79 Z555 79),(R (R Z2195 u47 47) u59 59),Z3828,(R u79 Z555 79)⟩,⟨(R u18 Z986 18),Z2538,(R Z3951 u109 109),(R u18 Z986 18)⟩,⟨(R u96 Z1421 96),(R (R Z2934 u59 59) u61 61),Z4058,(R u96 Z1421 96)⟩⟩,⟨⟨Z300,(R (R Z1900 u103 103) u109 109),Z3633,Z300⟩,⟨Z628,Z2250,Z3864,Z628⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2641 u119 119) u123 123),(R Z3997 u109 109),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1510,Z2994,Z4095,Z1510⟩⟩,⟨⟨Z385,(R u39 Z2020 39),Z3719,Z385⟩,⟨Z716,(R (R Z2300 u47 47) u61 61),Z3902,Z716⟩,⟨Z1277,(R Z2699 u84 84),Z4021,Z1277⟩,⟨(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R Z3120 u123 123) u128 128),(R Z4126 u109 109),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 Z1742 98),Z3328,Z4153⟩,⟨(R Z510 u66 66),(R u34 Z2125 34),Z3784,(R Z510 u66 66)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2459 u47 47) u64 64),Z3933,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1375,Z2872,Z4044,Z1375⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1828 98),Z3488,(R u65 Z221 65)⟩,⟨Z562,(R (R Z2217 u111 111) u123 123),Z3832,Z562⟩,⟨Z1065,(R u34 (R u18 Z2560 18) 34),Z3957,Z1065⟩,⟨(R u96 Z1432 96),(R u125 Z2944 125),Z4062,(R u96 Z1432 96)⟩⟩,⟨⟨(R u79 Z328 79),(R u98 Z1942 98),Z3644,(R u79 Z328 79)⟩,⟨(R u79 Z656 79),Z2256,Z3874,(R u79 Z656 79)⟩,⟨Z1192,Z2647,Z4005,Z1192⟩,⟨(R u96 Z1529 96),Z3016,Z4100,(R u96 Z1529 96)⟩⟩,⟨⟨(R u1 Z415 1),Z2051,Z3733,(R u1 Z415 1)⟩,⟨(R Z721 u80 80),Z2333,Z3910,(R Z721 u80 80)⟩,⟨(R u18 Z1303 18),(R (R Z2722 u55 55) u61 61),Z4026,(R u18 Z1303 18)⟩,⟨(R u34 (R u1 Z1666 1) 34),(R u127 (R u125 Z3152 125) 127),(R Z4130 u109 109),(R u34 (R u1 Z1666 1) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u98 (R u65 Z1694 65) 98),(R u125 (R Z3175 u109 109) 125),Z4137⟩,⟨(R u65 Z446 65),(R Z2060 u103 103),Z3741,(R u65 Z446 65)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2348,Z3916,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1325 82),Z2753,Z4031,(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u39 Z1763 39),Z3392,Z4161⟩,⟨Z541,(R u98 Z2157 98),Z3803,Z541⟩,⟨Z961,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3939,Z961⟩,⟨(R (R Z1392 u95 95) u123 123),Z2901,Z4049,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1840 98),Z3496,(R u65 Z238 65)⟩,⟨(R Z612 u80 80),Z2223,Z3854,(R Z612 u80 80)⟩,⟨(R u18 Z1095 18),Z2594,Z3983,(R u18 Z1095 18)⟩,⟨Z1481,(R Z2962 u123 123),(R Z4083 u109 109),Z1481⟩⟩,⟨⟨(R Z349 u103 103),(R u39 Z1959 39),Z3682,(R Z349 u103 103)⟩,⟨Z679,Z2268,Z3881,Z679⟩,⟨(R (R Z1231 u84 84) u86 86),Z2670,Z4011,(R (R Z1231 u84 84) u86 86)⟩,⟨(R Z1551 u86 86),(R (R Z3094 u59 59) u64 64),Z4118,(R Z1551 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 Z1730 98),(R (R Z3200 u61 61) u64 64),Z4142⟩,⟨(R u65 Z452 65),Z2070,Z3760,(R u65 Z452 65)⟩,⟨Z792,Z2370,Z3922,Z792⟩,⟨(R u82 Z1332 82),Z2761,Z4036,(R u82 Z1332 82)⟩⟩,⟨⟨Z159,Z1792,Z3417,Z4165⟩,⟨Z546,Z2170,Z3823,Z546⟩,⟨(R Z967 u84 84),Z2512,Z3945,(R Z967 u84 84)⟩,⟨Z1410,(R (R Z2910 u119 119) u128 128),(R Z4055 u109 109),Z1410⟩⟩,⟨⟨Z263,(R u39 Z1866 39),Z3613,Z263⟩,⟨(R Z617 u80 80),Z2239,Z3861,(R Z617 u80 80)⟩,⟨Z1167,(R (R Z2620 u55 55) u59 59),Z3992,Z1167⟩,⟨(R Z1494 u95 95),Z2977,Z4091,(R Z1494 u95 95)⟩⟩,⟨⟨Z378,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3688,Z378⟩,⟨Z695,Z2275,Z3899,Z695⟩,⟨Z1264,(R Z2695 u84 84),Z4017,Z1264⟩,⟨(R (R u31 (R Z1574 u15 15) 31) u32 32),Z3117,Z4123,(R (R u31 (R Z1574 u15 15) 31) u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 Z1736 98),Z3317,Z4148⟩,⟨Z491,(R Z2112 u109 109),Z3764,Z491⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2456 u47 47) u64 64),Z3929,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u31 Z1347 31),(R Z2804 u86 86),Z4041,(R u31 Z1347 31)⟩⟩,⟨⟨(R u1 Z195 1),Z1824,Z3439,(R u1 Z195 1)⟩,⟨(R u79 Z556 79),(R (R Z2196 u47 47) u59 59),Z3829,(R u79 Z556 79)⟩,⟨Z1023,Z2539,Z3952,Z1023⟩,⟨Z1424,(R (R Z2935 u59 59) u61 61),Z4059,Z1424⟩⟩,⟨⟨(R u39 Z304 39),Z1905,Z3637,(R u39 Z304 39)⟩,⟨(R u79 Z645 79),Z2252,Z3866,(R u79 Z645 79)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2642 u119 119) u123 123),(R Z3998 u109 109),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1519,Z2995,Z4096,Z1519⟩⟩,⟨⟨Z389,(R u39 Z2021 39),Z3721,Z389⟩,⟨(R Z718 u80 80),(R (R Z2302 u47 47) u61 61),Z3905,(R Z718 u80 80)⟩,⟨Z1285,Z2700,Z4023,Z1285⟩,⟨(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R Z3122 u123 123) u128 128),(R Z4127 u109 109),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 (R Z1745 u66 66) 98),Z3333,Z4154⟩,⟨Z512,(R u98 Z2145 98),Z3789,Z512⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2460 u47 47) u64 64),Z3934,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1381,(R (R Z2880 u55 55) u64 64),Z4045,Z1381⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1836 98),Z3489,(R u65 Z225 65)⟩,⟨Z565,(R Z2218 u111 111),Z3833,Z565⟩,⟨(R Z1070 u86 86),(R u98 (R u82 Z2577 82) 98),Z3959,(R Z1070 u86 86)⟩,⟨(R u96 Z1433 96),(R u125 Z2945 125),Z4063,(R u96 Z1433 96)⟩⟩,⟨⟨(R u79 Z331 79),(R u98 Z1943 98),Z3658,(R u79 Z331 79)⟩,⟨(R u79 Z658 79),Z2261,Z3875,(R u79 Z658 79)⟩,⟨Z1198,Z2652,Z4006,Z1198⟩,⟨(R u96 Z1530 96),Z3071,Z4102,(R u96 Z1530 96)⟩⟩,⟨⟨(R u65 Z434 65),Z2052,Z3735,(R u65 Z434 65)⟩,⟨(R Z723 u80 80),Z2336,Z3911,(R Z723 u80 80)⟩,⟨(R u82 Z1316 82),(R (R Z2724 u55 55) u61 61),Z4027,(R u82 Z1316 82)⟩,⟨(R u34 (R u1 Z1668 1) 34),(R u127 (R u125 Z3154 125) 127),(R Z4131 u109 109),(R u34 (R u1 Z1668 1) 34)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
