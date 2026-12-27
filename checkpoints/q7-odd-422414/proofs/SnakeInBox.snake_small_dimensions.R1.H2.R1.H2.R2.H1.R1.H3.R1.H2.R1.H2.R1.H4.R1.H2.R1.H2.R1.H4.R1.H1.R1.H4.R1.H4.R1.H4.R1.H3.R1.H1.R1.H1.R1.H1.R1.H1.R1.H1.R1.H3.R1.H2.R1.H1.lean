import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2574520 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 3539327) (lf 141838208024582) (lf 141838208024582)) (lf 4094009387) (lf 15906513101) (lf 13577380161132188991568)) (node (node (lf 96216999387275) (lf 133053390143546) (lf 96216999387275) (lf 96216999387275)) (lf 8855301943827497320616) (lf 119311441748119) (lf 13872528070709319761976)) (node (lf 10330573028832560988180) (lf 66524816023607) (lf 16980353237) (lf 3408159)) (node (lf 56628003282983) (lf 95509714816837451367415836) (lf 136904835915977) (lf 3490135))) (node (node (node (lf 11208351879) (lf 138548129792016) (lf 11208351879) (lf 11208351879)) (lf 25841409253391) (lf 1080978823225868432) (lf 64329148424243)) (node (node (lf 3422773267) (lf 1966192) (lf 3422773267) (lf 3422773267)) (lf 133602945179827) (lf 14564384981) (lf 14020102025498824900668)) (node (lf 6107127819) (lf 106115288719513) (lf 14967087313) (lf 3244331)) (node (lf 127005338427527) (lf 1630279) (lf 1630361895557480490) (lf 3178857))) (node (node (node (lf 1812062219) (lf 105563585773596) (lf 1812062219) (lf 1812062219)) (lf 35737416622125) (lf 133605092909203) (lf 68727597867123)) (node (node (lf 117108525703317) (lf 138553095848026) (lf 117108525703317) (lf 117108525703317)) (lf 4094107701) (lf 51133398278219) (lf 8658034801)) (node (lf 51131384569877) (lf 1531963) (lf 16242262243) (lf 3506487)) (node (lf 15637749927) (lf 15638012103) (lf 62129722712141) (lf 3457393))) (node (node (node (lf 15944059559947) (lf 105565330604086) (lf 15944059559947) (lf 15944059559947)) (lf 91882494582086001678942224) (lf 16443416787) (lf 139104933028053)) (node (lf 47832446984199) (lf 101717107957927) (lf 999920078253801626) (lf 3383707)) (node (lf 12953297041) (lf 102816283967642) (lf 1044962122311188646) (lf 3547567)) (node (lf 10994736881380184383498) (lf 129206375243915) (lf 139104396091565) (lf 3473785)))) (node (node (node (node (lf 9799024774) (lf 95667175669776) (lf 9799024774) (lf 9799024774)) (lf 7315267629) (lf 8707854109071898132620) (lf 132507192107185)) (node (node (lf 95667176464522) (lf 117660629778496) (lf 95667176464522) (lf 95667176464522)) (lf 63225610018867) (lf 999917878962176198) (lf 136904835801273)) (node (lf 7969822186296669536392) (lf 35737953542169) (lf 16980353181) (lf 3522847)) (node (lf 56628003266567) (lf 11806492703664571351088) (lf 132506789159081) (lf 3440987))) (node (node (node (lf 13356032135) (lf 105563317338136) (lf 13356032135) (lf 13356032135)) (lf 1360112928808026126) (lf 63228026216531) (lf 1666395641519685682)) (node (node (lf 10403094675) (lf 119861129461846) (lf 10403094675) (lf 10403094675)) (lf 102816619585683) (lf 16711885015) (lf 139104597410012)) (node (lf 102814874558611) (lf 136901614297241) (lf 1827025) (lf 3408175)) (node (lf 1035923583082487942) (lf 118210990497927) (lf 130307900334283) (lf 3359083))) (node (node (node (lf 5033385995) (lf 126454307012636) (lf 5033385995) (lf 5033385995)) (lf 26941189333009) (lf 1089988771796639890) (lf 68727329415221)) (node (node (lf 1237015) (lf 136354877866086) (lf 1237015) (lf 1237015)) (lf 16443154611) (lf 12765570287955625000986) (lf 3162371)) (node (lf 14832345243) (lf 32439015923739) (lf 1612345848116297798) (lf 3391803)) (node (lf 15637881001) (lf 15638143177) (lf 68727060930637) (lf 3391859))) (node (node (node (lf 95117487743115) (lf 126456051843126) (lf 95117487743115) (lf 95117487743115)) (lf 106114751783081) (lf 16443482325) (lf 1135043461982863540)) (node (lf 118207768879239) (lf 828762948696850582) (lf 68725718605853) (lf 3457297)) (node (lf 1253521) (lf 68723839311931) (lf 66528037642343) (lf 3293509)) (node (lf 102815948431499) (lf 1679437) (lf 1135037413930401964) (lf 3375485)))) (node (node (node (node (lf 4764852231) (lf 1179664) (lf 4764852231) (lf 4764852231)) (lf 11879686285) (lf 1513254010118275088) (lf 132507057856689)) (node (node (lf 10035244958226898321416) (lf 131954281152576) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 63225878470707) (lf 999917878962077846) (lf 1121530463204868280)) (node (lf 3959660571) (lf 66524816023593) (lf 1826911) (lf 3260709)) (node (lf 10847144912192706764806) (lf 12953526449) (lf 1117020816129196200) (lf 3514795))) (node (node (node (lf 92918464454791) (lf 126454038577176) (lf 92918464454791) (lf 92918464454791)) (lf 131403384971431) (lf 120410953392339) (lf 134706483585203)) (node (node (lf 14161207443) (lf 133055269191766) (lf 14161207443) (lf 14161207443)) (lf 837769598330101906) (lf 136903762043033) (lf 139104597410012)) (node (lf 120409073885339) (lf 106115288604825) (lf 122060556402896) (lf 3211569)) (node (lf 3825541159) (lf 126457260597382) (lf 131407411765419) (lf 3539307))) (node (node (node (lf 13624254603) (lf 136349911810076) (lf 13624254603) (lf 13624254603)) (lf 62125695688721) (lf 6241820755) (lf 13724936101522781667380)) (node (node (lf 5838675991) (lf 136355146301546) (lf 5838675991) (lf 5838675991)) (lf 1499191) (lf 121510733439179) (lf 3285391)) (node (lf 157231907782670) (lf 1414163272302936090) (lf 128108608643271) (lf 3244349)) (node (lf 32438747504683) (lf 1663051) (lf 13429788193594314162220) (lf 3539315))) (node (node (node (lf 1171471) (lf 138550679928886) (lf 1171471) (lf 1171471)) (lf 106114751766673) (lf 1761367) (lf 2039929)) (node (lf 819738705199775878) (lf 101167352037526) (lf 14832853197) (lf 3424531)) (node (lf 368681) (lf 68723570860061) (lf 66527500754985) (lf 3342663)) (node (lf 129205167055019) (lf 5167996941) (lf 16175194287) (lf 3473789)))) (node (node (node (node (lf 10134560903) (lf 128652524994576) (lf 10134560903) (lf 10134560903)) (lf 1433647) (lf 16174948553) (lf 1085498367919390896)) (node (node (lf 1204243) (lf 1753174) (lf 1204243) (lf 1204243)) (lf 11289920813158069854226) (lf 66526426882121) (lf 70926889558077)) (node (lf 50031738724379) (lf 106115288719541) (lf 1827035) (lf 3211559)) (node (lf 127005875314855) (lf 1679561) (lf 58830516477995) (lf 3359079))) (node (node (node (lf 900812294652502150) (lf 136349643374616) (lf 900812294652502150) (lf 900812294652502150)) (lf 1071953480082866318) (lf 120410819158163) (lf 134156727763122)) (node (node (lf 7748434236364146507923) (lf 128657491050586) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482805) (lf 16711884953) (lf 1949918)) (node (lf 981870491076804746) (lf 7084382990303170461848) (lf 194621209362531) (lf 3359031)) (node (lf 7046897705) (lf 7047028807) (lf 1062978719843958954) (lf 3285391))) (node (node (node (lf 11476885643) (lf 1425454) (lf 11476885643) (lf 11476885643)) (lf 35737416572945) (lf 7852499029) (lf 136905641320629)) (node (node (lf 47832446984211) (lf 138554572243056) (lf 47832446984211) (lf 47832446984211)) (lf 1396146674501828646) (lf 122610245066907) (lf 3449251)) (node (lf 157236471185422) (lf 12550815914) (lf 131407143526599) (lf 3408193)) (node (lf 58827831894059) (lf 1486237360156401674) (lf 139104127639757) (lf 3252619))) (node (node (node (lf 3154255887) (lf 119859250413626) (lf 3154255887) (lf 3154255887)) (lf 132504104607913) (lf 12617996333166656798742) (lf 66527500640313)) (node (lf 1253401) (lf 31339772813337) (lf 121510733455517) (lf 3375389)) (node (lf 1482925) (lf 68723839311917) (lf 13282196226605859799080) (lf 3293523)) (node (lf 1053937981860438154) (lf 14832738507) (lf 1080995317913796782) (lf 3408255))))) (node (node (node (node (node (lf 1138823) (lf 3277185) (lf 1138823) (lf 1138823)) (lf 3020251149) (lf 15906611405) (lf 13577380161132188991536)) (node (node (lf 96216999387271) (lf 136351925076026) (lf 96216999387271) (lf 96216999387271)) (lf 8855234388183685070992) (lf 122609976631447) (lf 136905641238745)) (node (lf 10330573028832560988168) (lf 31339772715033) (lf 14832803997) (lf 3440927)) (node (lf 56628540153895) (lf 95509714830349899516968988) (lf 136904835915945) (lf 3539287))) (node (node (node (lf 13355835527) (lf 85772107743256) (lf 13355835527) (lf 13355835527)) (lf 1360113478899417126) (lf 1728595) (lf 63228563054643)) (node (node (lf 5570256915) (lf 1982578) (lf 5570256915) (lf 5570256915)) (lf 102816485367955) (lf 136903762043093) (lf 14020102025498824769596)) (node (lf 6107389979) (lf 136902151184567) (lf 1827037) (lf 3309867)) (node (lf 127005875298439) (lf 56630687883271) (lf 131407546245347) (lf 3211625))) (node (node (node (lf 2885804043) (lf 1277980) (lf 2885804043) (lf 2885804043)) (lf 26941189365777) (lf 133605361344659) (lf 66528306159701)) (node (node (lf 954848893111279762) (lf 128658296356966) (lf 954848893111279762) (lf 954848893111279762)) (lf 7852204085) (lf 51133398278171) (lf 8658034753)) (node (lf 10478020865789331144716) (lf 33539064487979) (lf 1892455) (lf 3522871)) (node (lf 12416589993) (lf 13490512009) (lf 62129722712109) (lf 3482023))) (node (node (node (lf 24740957921293) (lf 1490998) (lf 24740957921293) (lf 24740957921293)) (lf 106114751783085) (lf 14295916693) (lf 139104933028021)) (node (lf 100615582834835) (lf 101717107957911) (lf 990912328639266970) (lf 3244301)) (node (lf 1286289) (lf 35738222026805) (lf 1071984270166769830) (lf 3178821)) (node (lf 102816082665643) (lf 129207314768011) (lf 132507057627309) (lf 3539321)))) (node (node (node (node (lf 1105927) (lf 100065222246416) (lf 1105927) (lf 1105927)) (lf 7315365933) (lf 1712209) (lf 132507192074449)) (node (node (lf 95667176464518) (lf 119859653066816) (lf 95667176464518) (lf 95667176464518)) (lf 63225878454323) (lf 8191327264458147414166) (lf 136905574121688)) (node (lf 1269787) (lf 66524816023605) (lf 139103053717661) (lf 3178789)) (node (lf 56628540137479) (lf 1441222253865304120) (lf 136904835670185) (lf 3490139))) (node (node (node (lf 7305658333200028598407) (lf 1245208) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318524510375) (lf 50033618214931) (lf 1666395090623021106)) (node (node (lf 14161191059) (lf 126458199326806) (lf 14161191059) (lf 14161191059)) (lf 133603213631667) (lf 14564384921) (lf 16980541676)) (node (lf 120407060603027) (lf 106115288703129) (lf 1810649) (lf 3457327)) (node (lf 1035927981128999046) (lf 127008023044231) (lf 130307900334251) (lf 3391851))) (node (node (node (lf 5033517067) (lf 128653330300956) (lf 5033517067) (lf 5033517067)) (lf 62125695688745) (lf 1089990970819895442) (lf 68727597867093)) (node (node (lf 1677910035) (lf 138553901154406) (lf 1677910035) (lf 1677910035)) (lf 16443187381) (lf 12765570287955624935450) (lf 3187075)) (node (lf 14832345229) (lf 11584825526706189451290) (lf 1612345848116297766) (lf 3440955)) (node (lf 15637749897) (lf 14564270217) (lf 68727060930605) (lf 3424627))) (node (node (node (lf 95118293049483) (lf 128655075131446) (lf 95118293049483) (lf 95118293049483)) (lf 132503030849705) (lf 14832803989) (lf 1117027414004367540)) (node (lf 118209782161559) (lf 101167352135846) (lf 68725718556701) (lf 3490065)) (node (lf 1581209) (lf 33539064504349) (lf 62129454243913) (lf 3342661)) (node (lf 129205167038635) (lf 5436448843) (lf 1135039063399170220) (lf 3391869)))) (node (node (node (node (lf 2617434119) (lf 117657408552976) (lf 2617434119) (lf 2617434119)) (lf 15906250925) (lf 16174948557) (lf 132506789224625)) (node (node (lf 10035389090457605750792) (lf 133053792796736) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 63225610002451) (lf 999917328870719638) (lf 136904768684216)) (node (lf 6107144219) (lf 66524816023577) (lf 6376087639) (lf 3309861)) (node (lf 100617059377319) (lf 12953518256) (lf 1117024664621220008) (lf 3162467))) (node (node (node (lf 756688309946753158) (lf 128653061865496) (lf 756688309946753158) (lf 756688309946753158)) (lf 131403384971407) (lf 133605092925651) (lf 133605898215603)) (node (node (lf 12013756563) (lf 136353804124246) (lf 12013756563) (lf 12013756563)) (lf 1089973376620331187) (lf 16711885013) (lf 1056863)) (node (lf 120409073868947) (lf 136902151184553) (lf 1859683) (lf 3162419)) (node (lf 7046766631) (lf 1646665) (lf 1071986469458690250) (lf 3178861))) (node (node (node (lf 10403045515) (lf 138548935098396) (lf 10403045515) (lf 10403045515)) (lf 35737416605713) (lf 7852433491) (lf 13724936103172250435636)) (node (node (lf 47832447000599) (lf 138554169589866) (lf 47832447000599) (lf 47832447000599)) (lf 31339772796967) (lf 121510733439131) (lf 3293443)) (node (lf 1288081172219478030) (lf 1414162721943142426) (lf 131407277777095) (lf 3277117)) (node (lf 58827026571307) (lf 58829979623499) (lf 139104396091627) (lf 3178869))) (node (node (node (lf 1140973579) (lf 105565599039546) (lf 1140973579) (lf 1140973579)) (lf 132504104607917) (lf 48934106587159) (lf 66528306077785)) (node (lf 963853893275631750) (lf 100617260679318) (lf 16980353243) (lf 3178773)) (node (lf 160532187676712) (lf 35738221977629) (lf 66528037642313) (lf 3162443)) (node (lf 129204361715851) (lf 7315529805) (lf 16040943847) (lf 3539325)))) (node (node (node (node (lf 11208302727) (lf 131951059927056) (lf 11208302727) (lf 11208302727)) (lf 26941189349415) (lf 14027399313) (lf 1085498367650955440)) (node (node (lf 1812127763) (lf 1785946) (lf 1812127763) (lf 1812127763)) (lf 11289920815357093109778) (lf 66526426882073) (lf 68727329366077)) (node (lf 3959644179) (lf 101717107974297) (lf 1827031) (lf 3309863)) (node (lf 127004935774343) (lf 1745097) (lf 1630362445917470794) (lf 3424615))) (node (node (node (lf 900812294652559497) (lf 138548666662936) (lf 900812294652559497) (lf 900812294652559497)) (lf 1071953480082833550) (lf 133604958691475) (lf 1099011914909499570)) (node (node (lf 15944596496403) (lf 131956025983066) (lf 15944596496403) (lf 15944596496403)) (lf 3825639475) (lf 136903761928345) (lf 8658067577)) (node (lf 981886983751221386) (lf 9150449853405433594024) (lf 133606435250403) (lf 3408183)) (node (lf 11879653543) (lf 7047094345) (lf 1071985919098699946) (lf 3375473))) (node (node (node (lf 13624369291) (lf 131953073193006) (lf 13624369291) (lf 13624369291)) (lf 62126769446953) (lf 6241820693) (lf 139104664576213)) (node (node (lf 3691175943) (lf 136355683172466) (lf 3691175943) (lf 3691175943)) (lf 1396146674501828630) (lf 999920078253867210) (lf 3482023)) (node (lf 10537345169) (lf 12550815898) (lf 131407143526567) (lf 3440961)) (node (lf 58827026554891) (lf 1486246156249423882) (lf 139104127639725) (lf 3375481))) (node (node (node (lf 3154239499) (lf 126456320278586) (lf 3154239499) (lf 3154239499)) (lf 132503030800529) (lf 12617996332616565440534) (lf 13872528070710125199448)) (node (lf 48929945346069) (lf 66524279136309) (lf 139103053766861) (lf 3391773)) (node (lf 12081004712) (lf 68723839311901) (lf 136905372803303) (lf 3342675)) (node (lf 1053944578930204810) (lf 15906480331) (lf 1974385) (lf 3441023))))) (node (node (node (node (node (lf 1204359) (lf 83572547584016) (lf 1204359) (lf 1204359)) (lf 7315234859) (lf 14832738445) (lf 13577380161132188794928)) (node (node (lf 783705509597364358) (lf 138550948364346) (lf 783705509597364358) (lf 783705509597364358)) (lf 1466419) (lf 118211661586583) (lf 136905641238713)) (node (lf 12416393367) (lf 66524279136297) (lf 16980353229) (lf 3473695)) (node (lf 30239724199943) (lf 1581121) (lf 136905372803273) (lf 3359067))) (node (node (node (lf 11208417415) (lf 100065759117336) (lf 11208417415) (lf 11208417415)) (lf 1360113478899417102) (lf 50033618231379) (lf 1666395641519816786)) (node (node (lf 5570453523) (lf 2031736) (lf 5570453523) (lf 5570453523)) (lf 133603213615283) (lf 119311441764505) (lf 14020102025498287898684)) (node (lf 50031738707987) (lf 101717107875993) (lf 14967054545) (lf 3326251)) (node (lf 819750800968704134) (lf 1468220762355195910) (lf 131407546245323) (lf 3309929))) (node (node (node (lf 5033287691) (lf 117658213859356) (lf 5033287691) (lf 5033287691)) (lf 62125695688749) (lf 1089990970954121427) (lf 66528306159669)) (node (node (lf 954862087250813074) (lf 131956831289446) (lf 954862087250813074) (lf 954862087250813074)) (lf 7852236853) (lf 51133398212635) (lf 8657969217)) (node (lf 10478164998020038606868) (lf 33539064487963) (lf 57731273482279) (lf 3211577)) (node (lf 15637815465) (lf 14564335817) (lf 68726792478797) (lf 3539313))) (node (node (node (lf 42333143965709) (lf 117659958689846) (lf 42333143965709) (lf 42333143965709)) (lf 97318524526737) (lf 14832836821) (lf 136905641074869)) (node (lf 118207768879251) (lf 101717107859607) (lf 999919527894007962) (lf 3244303)) (node (lf 1581213) (lf 35738222026797) (lf 1071983720075411622) (lf 3195205)) (node (lf 96218878664843) (lf 119860459298954) (lf 139104127393965) (lf 3187075)))) (node (node (node (node (lf 1543626759) (lf 102264245534736) (lf 1543626759) (lf 1543626759)) (lf 11879686315) (lf 62127843418129) (lf 132507192074417)) (node (node (lf 26939175854093) (lf 126456722931776) (lf 26939175854093) (lf 26939175854093)) (lf 63225475784723) (lf 999917878962176150) (lf 136905574121656)) (node (lf 1946378259) (lf 66524279119897) (lf 139103053652125) (lf 3195173)) (node (lf 10846928735012546469894) (lf 1441222253865304112) (lf 1117024664621465768) (lf 3539291))) (node (node (node (lf 13745036271623) (lf 117657945423896) (lf 13745036271623) (lf 13745036271623)) (lf 131403519221931) (lf 63227757748243) (lf 134706483716307)) (node (node (lf 10403111059) (lf 128657222615126) (lf 10403111059) (lf 10403111059)) (lf 133602945163411) (lf 136903762043081) (lf 16980541660)) (node (lf 102814874558603) (lf 136902151184565) (lf 1810641) (lf 3506479)) (node (lf 1384489) (lf 126458200129735) (lf 130307900137643) (lf 3441003))) (node (node (node (lf 10403029131) (lf 131951865233436) (lf 10403029131) (lf 10403029131)) (lf 35737416622097) (lf 1089990970954113170) (lf 68727597867061)) (node (node (lf 1677910023) (lf 131957099724906) (lf 1677910023) (lf 1677910023)) (lf 16443154581) (lf 12765570287405265141786) (lf 3227907)) (node (lf 990878240020267148) (lf 1414163272303001642) (lf 1612345848116068390) (lf 3506491)) (node (lf 8560118009301034123400) (lf 15638012041) (lf 13429734148749316948012) (lf 3473779))) (node (node (node (lf 918820095555379338) (lf 131953610063926) (lf 918820095555379338) (lf 918820095555379338)) (lf 106114751783057) (lf 16443416725) (lf 1135041812513849524)) (node (lf 118209782145171) (lf 101167352135830) (lf 68725718491165) (lf 3522833)) (node (lf 1581201) (lf 68723570860085) (lf 62129454243881) (lf 3162439)) (node (lf 129204227498123) (lf 6241755211) (lf 16175194347) (lf 3416479)))) (node (node (node (node (lf 4764917767) (lf 119856431841296) (lf 4764917767) (lf 4764917767)) (lf 15906218125) (lf 14027432081) (lf 1085498367919587536)) (node (node (lf 9731956877) (lf 136352327729216) (lf 9731956877) (lf 9731956877)) (lf 63225878437907) (lf 1777753) (lf 1121530463204868280)) (node (lf 50029725442067) (lf 66524279021593) (lf 778331) (lf 3326245)) (node (lf 127005338443943) (lf 696397) (lf 1925227) (lf 3309923))) (node (node (node (lf 900803498022609030) (lf 131951596797976) (lf 900803498022609030) (lf 900803498022609030)) (lf 792729753094504590) (lf 118211795902611) (lf 134156727894226)) (node (node (lf 14161240211) (lf 138552827412566) (lf 14161240211) (lf 14161240211)) (lf 1089971177462849682) (lf 136903762026649) (lf 25636634718)) (node (lf 120409073868939) (lf 136902151184537) (lf 63229100089443) (lf 3277107)) (node (lf 3825606697) (lf 5436416071) (lf 1071986469458690218) (lf 3244397))) (node (node (node (lf 11476787339) (lf 100067235512366) (lf 11476787339) (lf 11476787339)) (lf 62126769446957) (lf 6241853525) (lf 139104933028083)) (node (node (lf 3691175955) (lf 133057014022256) (lf 3691175955) (lf 3691175955)) (lf 31339772796951) (lf 121510733373595) (lf 3326211)) (node (lf 157236471218198) (lf 102816351084699) (lf 131407277777063) (lf 3350935)) (node (lf 58827831877675) (lf 58829040082955) (lf 132507057873101) (lf 3277173))) (node (node (node (lf 1140973575) (lf 1523770) (lf 1140973575) (lf 1140973575)) (lf 132503030833297) (lf 47834326425623) (lf 66528306077753)) (node (lf 963870386017198226) (lf 1515577) (lf 14832853149) (lf 3227925)) (node (lf 1417385) (lf 68723839311925) (lf 66528037642281) (lf 3342667)) (node (lf 129205167022219) (lf 7315628109) (lf 16040943791) (lf 3359103)))) (node (node (node (node (lf 13355786375) (lf 133050571571216) (lf 13355786375) (lf 13355786375)) (lf 26941189349391) (lf 132505178546321) (lf 1085497268139327664)) (node (node (lf 3422740499) (lf 1884262) (lf 3422740499) (lf 3422740499)) (lf 102816619602099) (lf 66526426865689) (lf 68727329235005)) (node (lf 6107127827) (lf 136901614297269) (lf 14967070935) (lf 3326247)) (node (lf 100617059360903) (lf 1745101) (lf 1630362445917470762) (lf 3457383))) (node (node (node (lf 1138699) (lf 100066027552796) (lf 1138699) (lf 1138699)) (lf 1071952929991475342) (lf 133605361377491) (lf 133605831098546)) (node (node (lf 46731190542357) (lf 133055537627226) (lf 46731190542357) (lf 46731190542357)) (lf 4094074931) (lf 9150562459341049888920) (lf 8658067569)) (node (lf 1286173) (lf 9150418326558640242840) (lf 15705358563) (lf 3424567)) (node (lf 12416524455) (lf 14027399367) (lf 1941613) (lf 3408241))) (node (node (node (lf 13624500363) (lf 136351119769646) (lf 13624500363) (lf 13624500363)) (lf 62125695639569) (lf 14564368595) (lf 139104664576181)) (node (node (lf 5838659591) (lf 138554706460786) (lf 5838659591) (lf 5838659591)) (lf 1396146674501730326) (lf 8191345281055680184474) (lf 3514795)) (node (lf 12953297049) (lf 12550750362) (lf 1071984270166999238) (lf 3473729)) (node (lf 10994520702001000833034) (lf 129207314784459) (lf 130307900154029) (lf 3424633))) (node (node (node (lf 3154239495) (lf 128655343566906) (lf 3154239495) (lf 3154239495)) (lf 132504104607889) (lf 122610110882003) (lf 13872528070710125199416)) (node (lf 31337759301641) (lf 35737953558569) (lf 121510733389981) (lf 3522845)) (node (lf 1368103) (lf 68723570810909) (lf 132506789404873) (lf 3408215)) (node (lf 1417261) (lf 13758980237) (lf 62129722695729) (lf 3473791))))) (node (node (node (node (node (lf 1204363) (lf 85771570872336) (lf 1204363) (lf 1204363)) (lf 4094042157) (lf 15906480269) (lf 13577380161131920359472)) (node (node (lf 79174434898054) (lf 1572928) (lf 79174434898054) (lf 79174434898054)) (lf 32439284441139) (lf 122609976533143) (lf 136905641107641)) (node (lf 119307280507017) (lf 66524279136281) (lf 14832738461) (lf 3490079)) (node (lf 56628540203047) (lf 35738222010417) (lf 136905372803241) (lf 3391835))) (node (node (node (lf 13355901063) (lf 102264782405656) (lf 13355901063) (lf 13355901063)) (lf 1360113478899384334) (lf 63227623530515) (lf 1666395641519816754)) (node (node (lf 82814444134824463330082835) (lf 2064508) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 133602810945683) (lf 14564384969) (lf 139104664527069)) (node (lf 50031738707979) (lf 136901614297257) (lf 1827033) (lf 3359023)) (node (lf 1035927981531660455) (lf 127008023060679) (lf 131407546245291) (lf 3342697))) (node (node (node (lf 2885902347) (lf 119857237147676) (lf 2885902347) (lf 2885902347)) (lf 35737416622121) (lf 981902380739747986) (lf 68727329415253)) (node (node (lf 954862087519248530) (lf 133056342933606) (lf 954862087519248530) (lf 954862087519248530)) (lf 12416622771) (lf 12765570287955625001034) (lf 14167680481138641338432)) (node (lf 10478164998020038606860) (lf 33539064422427) (lf 56631493189671) (lf 3359035)) (node (lf 12416524425) (lf 15638077641) (lf 68726792478765) (lf 3359091))) (node (node (node (lf 9887797121270329483274) (lf 119858981978166) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 132503030849709) (lf 16443449557) (lf 139104664330421)) (node (lf 100615582834823) (lf 100617327796375) (lf 1810525) (lf 3375377)) (node (lf 12953264273) (lf 35738222026781) (lf 1908841) (lf 3227973)) (node (lf 129204361732267) (lf 128656552321162) (lf 1080994218401956012) (lf 3219847)))) (node (node (node (node (lf 2617368583) (lf 105562780467216) (lf 2617368583) (lf 2617368583)) (lf 15906218155) (lf 62127843385361) (lf 132507057856721)) (node (node (lf 44533509398543) (lf 128655746220096) (lf 44533509398543) (lf 44533509398543)) (lf 32439284424723) (lf 972895731106496662) (lf 136905573990584)) (node (lf 1946378251) (lf 35737953443865) (lf 9298154428528259072156) (lf 3227941)) (node (lf 10847144907794660253702) (lf 1441222253865271344) (lf 1080992019110232232) (lf 3318163))) (node (node (node (lf 40133852274697) (lf 119856968712216) (lf 40133852274697) (lf 40133852274697)) (lf 131403519221927) (lf 12470404365078758055954) (lf 134706483716275)) (node (node (lf 12013723795) (lf 131955757547606) (lf 12013723795) (lf 12013723795)) (lf 133603213598867) (lf 119311441666201) (lf 16980476124)) (node (lf 120407060603019) (lf 136901614280857) (lf 1777873) (lf 3522863)) (node (lf 3288670247) (lf 117661167575174) (lf 131407411962027) (lf 3457387))) (node (node (node (lf 11476770955) (lf 133051376877596) (lf 11476770955) (lf 11476770955)) (lf 62126769446959) (lf 5973385299) (lf 13724918087124272185396)) (node (node (lf 3691192343) (lf 133056611369066) (lf 3691192343) (lf 3691192343)) (lf 1098979476296319124) (lf 122610379350227) (lf 3260675)) (node (lf 1812127759) (lf 1414163272303001626) (lf 1612345298024710182) (lf 3522875)) (node (lf 1400875) (lf 8560262142083443769480) (lf 13429788191944845393964) (lf 3506547))) (node (node (node (lf 918828892453707914) (lf 136351656640566) (lf 918828892453707914) (lf 918828892453707914)) (lf 132504104607919) (lf 9003002018649834406036) (lf 1135043461982617780)) (node (lf 118209782145159) (lf 828762948696850582) (lf 14832853205) (lf 3391763)) (node (lf 105563586494608) (lf 68723570860077) (lf 66527500755017) (lf 3211591)) (node (lf 102816082649227) (lf 7315497035) (lf 16175194343) (lf 3441021)))) (node (node (node (node (lf 4765048839) (lf 126453501706256) (lf 4765048839) (lf 4765048839)) (lf 1062946280693907596) (lf 132505178579089) (lf 1085498367919587504)) (node (node (lf 7674638247921714299016) (lf 138551351017536) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11289668611578937106450) (lf 66526426882133) (lf 2072701)) (node (lf 50029725442059) (lf 94300641405253634983526424) (lf 778327) (lf 3162407)) (node (lf 100616656707719) (lf 178126521466952) (lf 59930564976683) (lf 3342691))) (node (node (node (lf 900812294115631238) (lf 133051108442136) (lf 900812294115631238) (lf 900812294115631238)) (lf 1071953480082866342) (lf 133605361361107) (lf 134156727894194)) (node (node (lf 14161436819) (lf 126458467762266) (lf 14161436819) (lf 14161436819)) (lf 1089973376486105234) (lf 16711885001) (lf 1958111)) (node (lf 837755303000948874) (lf 136901614182553) (lf 194620672491619) (lf 3309875)) (node (lf 7046832169) (lf 5973286983) (lf 1071986469458493610) (lf 3342701))) (node (node (node (lf 13624270987) (lf 105564793733166) (lf 13624270987) (lf 13624270987)) (lf 62125695672337) (lf 7852466261) (lf 136905641320661)) (node (node (lf 5838659603) (lf 136355548954736) (lf 5838659603) (lf 5838659603)) (lf 31339772698647) (lf 122610245066955) (lf 3350935)) (node (lf 157236471218190) (lf 102816283967642) (lf 128108608413863) (lf 3375425)) (node (lf 32438747488267) (lf 58829979607051) (lf 132507057873069) (lf 3342709))) (node (node (node (lf 25839664226311) (lf 117660227125306) (lf 25839664226311) (lf 25839664226311)) (lf 106114751733905) (lf 12617996333166656897046) (lf 70926620893241)) (node (lf 963870386017198214) (lf 35737953558581) (lf 139103053766869) (lf 3424537)) (node (lf 1482921) (lf 35738221912093) (lf 13282196222757367775272) (lf 3342673)) (node (lf 837765199746654346) (lf 14027432139) (lf 16040911023) (lf 3383707)))) (node (node (node (node (lf 10134610055) (lf 136349106503696) (lf 10134610055) (lf 10134610055)) (lf 26941189316623) (lf 16174948497) (lf 1990771)) (node (node (lf 5570224147) (lf 1917034) (lf 5570224147) (lf 5570224147)) (lf 100617462112403) (lf 66526426767385) (lf 14020102025498824900700)) (node (lf 3959644171) (lf 106115288719529) (lf 14967087321) (lf 3162411)) (node (lf 127005875364007) (lf 14228750536) (lf 1630362445917274154) (lf 3539303))) (node (node (node (lf 1006739467) (lf 102265050841116) (lf 1006739467) (lf 1006739467)) (lf 1450033) (lf 120410953375891) (lf 2007157)) (node (node (lf 10182981059645284720658) (lf 136354072559706) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 7852171315) (lf 1794139) (lf 8658067521)) (node (lf 51131384569883) (lf 9150449853405299277976) (lf 16242229475) (lf 3473719)) (node (lf 11342766217) (lf 14564270279) (lf 68727060930667) (lf 3441009))) (node (node (node (lf 7453250302387237781643) (lf 102266795671606) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62126769446929) (lf 14832804051) (lf 134706483601589)) (node (node (lf 5838921751) (lf 138555109113976) (lf 5838921751) (lf 5838921751)) (lf 1396146124410372118) (lf 999920078253867162) (lf 3547567)) (node (lf 1286297) (lf 102816283967642) (lf 1071984270166999206) (lf 3522881)) (node (lf 10994736874783114616842) (lf 120410282221707) (lf 139104396091597) (lf 3449251))) (node (node (node (lf 9961448974183116652550) (lf 131953878499386) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 7084346957107568115856) (lf 119311441748167) (lf 13872528070710125068344)) (node (lf 48929945346057) (lf 35737953558553) (lf 139103053766813) (lf 3359007)) (node (lf 30239724216359) (lf 95509714830349899919687724) (lf 132506789404841) (lf 3424599)) (node (lf 3288703019) (lf 14832771277) (lf 62129454063665) (lf 3506559))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x215a470c43d0911 0x203a42bc25104be 0x202642b8809049e 0x89242bc3c5073d) (w 0x1fdc3cc48e380f2 0x23963fb86fe8f33 0x23a60aa88e78eae 0x552475c8e70719)) (q (w 0x15404248ed8246 0x23c6056835a91df 0xd6a479c6df0ebd 0x1f7c3ee48f58216) (w 0x1f743ef87be91ef 0x23e629d855c8fbb 0x1c9a257c4af073d 0x23ee3ed87278fee))) (q (q (w 0x1ad247ec5690cf5 0x240636e88ff8ffe 0x24160ac89038e0e 0x1fd637087f50d69) (w 0x1fdc3ed49078fb6 0x242e189867e9213 0x1d1a486c7990fb5 0x1e3c38947478fee)) (q (w 0x243e1cb81730ed2 0x1e72488c9070cfd 0x24562a789138db6 0xbcc48bc1bd05d9) (w 0x246e48388fc9233 0x164a484c9090e71 0x10f426d491d8382 0x215e1fb8856923f)))) (q (q (q (w 0x1c22490c7f70f75 0x1f643da47098dbe 0x173e0b985cf0e1e 0x8f2375c7910dd5) (w 0x61c111492383e2 0x249e0e7835c924b 0x1eea494c2ab05d9 0x42c1ae492b8e4e)) (q (w 0x24be1558358925b 0x1c12498c24f071d 0x2132499c72b0f86 0xd9c423493586ce) (w 0x5f417949378716 0x3a607484909273 0x89249dc12302ad 0x19e4303493d83b2))) (q (q (w 0x24fe15780088cf3 0x1c2c399c7e50e65 0xb6214cc1730532 0xb2c33749418602) (w 0x19341b686a09287 0x15d430149458d76 0x6c01c49478496 0xef41e284908037)) (q (w 0x1a043ee86029293 0x1aec2df85691297 0x8e402b85b6929b 0x25464998156929f) (w 0x1aaa4a9c2c70561 0x1d1c3ab4955841e 0x25662e9861492af 0x256e36d872b044d))))) (q (q (q (q (w 0x1bd24aec1590e0a 0x1a4a371c6e30fb2 0x195431c46f58962 0x25862f686b892bf) (w 0x5624b1c5d30b65 0x5ea4b2c38d11ce 0x1614345432b8656 0x1b8637087e892cf)) (q (w 0xb7436cc6d90e79 0x25a637086fe8e7b 0x1d663f587ed0eb1 0x4ae095812f0011) (w 0x1d223c2c7f70f09 0x25b6380896b8fda 0x224b7c12b10f1 0x25bc4b8c129025a))) (q (q (w 0x25ce3c287e892df 0x1ad24bac6d70ed5 0x14041cf47fb8ff6 0xcc419549778a0a) (w 0x12be25284ae8657 0x1d724bcc6db0e55 0xbd416e495b92b6 0x25f628b889892f7)) (q (w 0x1d0239cc7f70e71 0x25fe38382dd0dba 0x1c0c3bfc7df0efd 0x181c49086fe9303) (w 0x1b6438146ff82a2 0x181c36f87c49307 0x1d5a3afc75f130b 0x26261c689878fea)))) (q (q (q (w 0x1ad439587c30ff9 0x1cba4c6c2271317 0x2646113898f8dbe 0xe7a4c9c19f05e5) (w 0x1fb43f5499589f6 0x1b7636e8706932f 0x1c324ccc1c102f5 0x1d160b987450fce)) (q (w 0x1cd24cdc26302f5 0x1b46388829b0da2 0x1c524cec763072d 0x1ae236bc1730dae) (w 0x14c11e47158a32 0x268632a868e933f 0x266a4d1c51b0d71 0x8341ac499b84d2))) (q (q (w 0x19644cc49a58726 0xd624ccc68f0d26 0x224d3c35b00b2 0x10fc24649a983de) (w 0x26b60f882369357 0xe4a4d7c1f10b6d 0x25ac39d49b184de 0x26d632a86369367)) (q (w 0x16d24dbc28506b5 0x1fb43c349b98a76 0x22524dec77d1377 0x14c24dfc6bf0d76) (w 0x16144bb839f0826 0x270634786930cc2 0x5424e1c5f70d71 0x10644bb49c58e12)))))) (q (q (q (q (q (w 0x272632a868a938f 0x272e36086c51129 0x2736457857b1155 0x1cac36d870502b1) (w 0x145c28a88a88e57 0x67c2fb8562939f 0x274e0cf823c93a3 0x27564638429116d)) (q (w 0x275e1b4836710a5 0x276643d83671091 0xc5a4edc5690a99 0x267c1ae43178e8a) (w 0x186a3a2c6b703de 0xf1c2c8499f8382 0x21224eec6190c2e 0x1ffa4efc87b0222))) (q (q (w 0xd62383c7070f22 0xf2430d47ff853a 0x1b6c3e049e1878a 0x279620085ea93c7) (w 0xd424f3c7f70f51 0xcf24f4c37103b2 0xe3a4f5c17502f2 0x256c1c749ed849a)) (q (w 0x1f2a4adc6b3049a 0x1d2e3a587cb8fbe 0x1f1a3d4c9210f51 0x10042f447f78fee) (w 0x1672490c61b0c2e 0x1b7c3e847a98f52 0x27c60e1827e93df 0xe2a4f9c1bd034d)))) (q (q (q (w 0x22da4fac6a30eb2 0x1cea4fbc867030e 0xd624fcc7c90fda 0x27f60e789fb850a) (w 0xd6a370c6e10f8d 0x1f9436447c7858e 0x5cc000870b13ff 0x280e0e981db1403)) (q (w 0x1f6a3e4c7ed0f91 0x27e416d4a058fee 0x28260ec8228940f 0x282e4688301111d) (w 0x2506c28505d1 0x1ef2364c6cb0d92 0x190431446cb932e 0x1cf6183873c8f7b))) (q (q (w 0x242616e89090d01 0x283e3a487ed0e51 0x284617f83011071 0xe4a4abc95706a1) (w 0x76442e4a1384f2 0xa441a94a159106 0x1b7e36f874e942f 0x153a3a7c6410d45)) (q (w 0xda44434a19830e 0x1d1e3a387e89437 0x16ea50ec6db0e7d 0x18a250fc05900b6) (w 0x15c2dd4a2193f2 0xc041c74a2380aa 0x289e2b48680944b 0x1d72514c5d30b69))))) (q (q (q (q (w 0x18fc35446db8db6 0x1b6e36d87c09457 0x1a02516c63f0d59 0x13dc4ca4a2f91f6) (w 0x19aa4cac4db09ef 0x3942454a3188ce 0xb243564a33895e 0x28de269835c946b)) (q (w 0x1eba51cc13309bd 0x28743ce47af8f86 0x2876148834e8f3b 0x1cec3d5c7ed0f55) (w 0x28f631f86aa9477 0xe4a51fc4610891 0x14d42d04a41863e 0x291636f834c9487))) (q (q (w 0x892523c57d0c29 0x11a4357492b9256 0x1dce3f287729493 0x1a02525c641114d) (w 0x93440d4a4d8ace 0x864127885b90b6 0x216e404885a949f 0x1a92513c6b3144d)) (q (w 0xc1c44a4a518b7e 0x295628886b894a7 0x181252bc43d09c9 0x14ac2464a598b7e) (w 0x1e6e3ef879a94b7 0x138248bc9170351 0x13c41cf4a5d89e2 0x298627784da94bf)))) (q (q (q (w 0x2102531c4f109b5 0xa42494a6586e2 0x11941cf4a67804a 0x1d0c4f7862a94d3) (w 0x29ae014849093df 0x137a536c0ad0919 0xefc2464a5b94b6 0x29c61fc84de94df)) (q (w 0x185430c81c50b21 0x119c1e5839e94e7 0x1284253839e94eb 0xfdc1de839e94ef) (w 0xe7a53cc5310922 0x281433f4a7b896e 0x29fe14282f294fb 0x18a2540c175067d))) (q (q (w 0x2a0e320867f140a 0xe7a486c90d0a95 0xb2c3364a8588be 0x297a543c68b0d26) (w 0x26443f14a8989de 0x2a2e24d867e9323 0x2a364468535111d 0x1a2a4d9c9b305b5)) (q (w 0x180c34f85670c7e 0x2a3e35987bb0fd2 0x2a4617a85670d25 0x163a549c2c70671) (w 0x2a56345868f0392 0x1cba54bc9790449 0xbca397c569130a 0xa444d94985922e))))))) (q (q (q (q (q (q (w 0x27fc3b149b3942e 0xb43b1c3970002 0x40c05e80bb005e 0x17d429e402d8202) (w 0xa3c50040bd8bee 0x10641cf4101850e 0x27fe29986368207 0xd8250bc2ab05e5)) (q (w 0x119c3544a998556 0x2a760e282829537 0x2a7e408824d10b1 0x1232550c3bf075d) (w 0x11a431a4aa3887a 0x2a9e21b84df154b 0x1a3a554c4f30d59 0x124a555c68b0392))) (q (q (w 0x1e44054a6f94de 0x5ca42ac855155b 0x101404b46d18da2 0x17cc4dc440587fe) (w 0x29c653884e49373 0x2abe28b80d102a9 0x1c02558c2ab0c79 0x19044884ab38fda)) (q (w 0x2ade4dd87f8956b 0xd4255cc53b0c69 0x4445578abb92da 0x2afe254848c957b) (w 0x137c26d805b07cd 0xb6c4c181589583 0x1afc1bd838a9587 0xb24318866a958b)))) (q (q (q (w 0x14c40b18420958f 0x17a2564c39d0736 0xd243154acb8806 0x16fc2cd43498b42) (w 0x2b3e2bd861a959b 0x1d8a3c3cab30f0d 0x1ad2559c42b084a 0x2b463e187fd8ffa)) (q (w 0x1a0411f85670c35 0x29ea569c313071e 0x104c0814a7b8966 0x18541098aca8207) (w 0xb241ac4ad58c36 0x2b66088815495af 0x1c1e35a870702ad 0xf6c36a87550ee9))) (q (q (w 0xaac31b4adb8002 0x18fc142863895bb 0x2b86481815495bf 0xb6a571c98305b5) (w 0x7d454c4ae585ea 0x2ba62bf855e95cf 0x1fb4575c7f90d69 0x2b82577c7eb15db)) (q (w 0x1fb43fc4af18246 0x2bbc34f47eb8fd6 0x1dae3b583968ff3 0x5ec2f5819b15d1) (w 0x2406480878a8337 0x1a2a574c40b0a61 0x1e443c0460f8c1e 0x1ad43f586a48f03))))) (q (q (q (q (w 0x2bce00381f68fd7 0x1ad41a986df1001 0x2bde3ee860095eb 0x1d0a57cc8f31589) (w 0xb6c40087438ec2 0x9c2464afb8d6a 0xdc41a74afd8912 0xc6018809695ff)) (q (w 0x1222580c9770d59 0x1222581cafd0762 0x2b443e04b05892a 0x2a52568c6010f83) (w 0x12a42984b078952 0x2c2e01281a89613 0x2c2a586c2eb05da 0x2c2e17582ed02ee))) (q (q (w 0x14c2587c0df02a9 0xe7c588c4030802 0x241e48386809627 0xbaa58ac5690a91) (w 0x2c41764b17863e 0x157c0de86929633 0xa8431b4b1b8b06 0x17cc35c4b1d8cb2)) (q (w 0x1d9e3b38396963f 0xeba590c0df05b5 0x1574591c55f0052 0x157448e8564964b) (w 0x1d265768748923b 0x15ec3454aed86a2 0x2ca6230868a964f 0xd4a595c6550d51)))) (q (q (q (w 0xf745314b2d8246 0x2cbe0e0858e94c7 0xa8431c4b318d26 0x48c2654b338cb2) (w 0x1da63b48396966b 0x18d431e82c90cdd 0xe5c4ba871c966f 0x153c0d985788e3b)) (q (w 0x12a458141b38a92 0x2ce6293868e92eb 0x1e2a59dc4b50d1d 0x4d4272478b8f22) (w 0x2cf62f68a728f23 0xd3a060c0c108dd 0x1284581446f8e92 0x16cc02e83e48e93))) (q (q (w 0x14043544b3f8b6a 0x42c2644b418cb6 0x1ad455b84c89687 0x2d162bd8614956f) (w 0xbaa5a3c2ff071d 0x1a3a5a4c2ed004a 0x6fc00d4b4b8646 0x6fe28e8a568037)) (q (w 0x2c2242dc38510b5 0x1b0447e4a578a36 0x23b628a88ec91fb 0x29824a3c6c1128d) (w 0x140c5644a618a36 0x2c2628e8a5a9593 0x2369c6d30001 0x1b3400046d58daa)))))) (q (q (q (q (q (w 0x636780008d9b 0x29a367c6ef014d 0x1c2c0b940a78de2 0x1bc638681728ddf) (w 0x5ca385c70f02e5 0x1c4c0b9470d8e22 0xe5e3b2839682e7 0x1b1a35ac8010d69)) (q (w 0x1fb437d46c79006 0x1b3e3f686ce8df7 0x29a37bc7df0ded 0x1f0c37440a78fbe) (w 0x1bb63b086ec8dd3 0x1e4a37ec7610df9 0x1f943b6470f8fca 0x1c4e3f287168e23))) (q (q (w 0x1bc238bc7e50e3d 0x1f9c1cb46f18fce 0x1b363ec86cc872f 0x1d9a385c7d90e15) (w 0x1ee4000471f8fb2 0x1c363dc870c8003 0x1b4a3b0c78f0ef1 0x1e3c3b446d38f1e)) (q (w 0x1c963aa87248ecb 0x2b1a36ac7550da9 0x10c4530475588c2 0x1da628b8b0e8ecf) (w 0x1db624c84970ec9 0x186a3bcc60b0d15 0x17a410981750b22 0x2bfa3c9ca730f1f)))) (q (q (q (w 0xb8c4a947b98232 0x1f661c3867c8f87 0x265c3ed86030d42 0x1ff457587f513c6) (w 0x1f961b3838a8fbf 0x1f9e22380b70c6d 0x243a3f6c4030c31 0x7e2400c56f0ae2)) (q (w 0x2c44c2480380b2 0x2d41ad4a61800a 0x2bfe54f838c958f 0x55a3e0c7c10c09) (w 0x1b4c39b4b0f8f0e 0x23fc36e8aae969b 0x2d46088834e969f 0x9e40bd4b5386ce))) (q (q (w 0x5ca5abc27316ab 0x1d0c16d4b598eda 0x2d76089876896b7 0x2a925afc5df14e5) (w 0x118431e4aa588be 0x17bc35c4b618c6e 0x186c10985e896c7 0x35c36a4b658c2a)) (q (w 0x1b5a5b3c15901ba 0x195c5934b6986f2 0x25a64b486a496d7 0x111a5b6c987071d) (w 0x1b2c3504b6f8162 0x2dce29386b896e3 0x158a5bac4230c71 0x44c5574b7782fa))))) (q (q (q (q (w 0x27fe14289fe96f3 0x2b523f5c5bf0fd5 0xbd41c94b7b8af6 0x1f062df87c096fb) (w 0x2dfe07680ef0011 0x2e06085842309bd 0x136a5c1c2ab06b5 0x295c21e8b8587ee)) (q (w 0x124a5c3c4f10a32 0x12cc5b54b898756 0x2e364b984c89717 0x34426489bd08ed) (w 0x5ea5c7c4290936 0xe2a5c8c32d0666 0x2e343514b93930e 0x239e473838a971b))) (q (q (w 0x17aa5cac0c915c1 0x2e662dd8b97841e 0x225cdc0c90921 0x18fc3124b9d8042) (w 0x2e863b287a4973f 0x1c1a5d1c7c90c49 0x2d8c5814ba58226 0x2ea62188b02974f)) (q (w 0x2eae2e585c9121d 0x1ee25d6c2850c4d 0x3444824baf8dbe 0x2ece33086ac9763) (w 0x1da25dac6610d51 0x108c2464bb78216 0x2eee1b489889773 0x13223afc75f071d)))) (q (q (q (w 0x29825dec11309d2 0x42c4db4a61816e 0x2efe3e58788936f 0x1dc25e0c4010d5d) (w 0x14341cf4bc38daa 0x10cc060450d8a16 0x1b5c3db40c18cb6 0x2a6e2328a9a978b)) (q (w 0x112a5e3c5bf0d3d 0x2f2624884890162 0x15722e6c7b50b99 0xef430a4bcb874e) (w 0xf1c30b4bcd8782 0xeac0744bcf8c32 0x23e62f988f881d3 0x16ca5e8c53b166d))) (q (q (w 0x2f562f98bd38a76 0x194634082c30ca1 0x2f5e32d84330c69 0x1242328c6510cf5) (w 0x197431b4bd981d6 0x2f761fd83e697b7 0x2f7e2ea83dd0b65 0x2e224acc5ed12b1)) (q (w 0xfb42cd4be181de 0x1b5c3d34be387ea 0x2f9e1d3848897cb 0x2f1a5f4c51d0d71) (w 0xf8c2704beb8c82 0xf8c2714bed826a 0xf042af44e3826a 0x250c5854bef8aca)))))))) (q (q (q (q (q (q (q (w 0xfe459f4b0b8cde 0x12425f8c53b17a6 0xea41cf4bf38756 0x2f365e6848897eb) (w 0x2fde1e283c912b1 0x2f362f685d3179a 0x2fe632e82a50c6d 0xe3a5fdc62d0d55)) (q (w 0x4b41ae4bfd8eae 0x2cfa600c1f517ff 0x2d42244bfb97f6 0x2dc5634c0389c2) (w 0x200a603c449180b 0xe22604c35b041a 0x192c5d5831104b6 0x302e35286a30c9a))) (q (q (w 0x16ec2d981eb0bd5 0x303e0f5835c981b 0x30461cd83bd1791 0x304e1cd83a71791) (w 0xe642f7857d16c9 0x305e0648bb8982b 0x123414284230c51 0x177c3574c1986b6)) (q (w 0x30761f384e09837 0x2b042248007016a 0x2cfc2be853e983f 0x30862e985ed12b2) (w 0x2442611c2ab05d5 0x13e41cf4c25945a 0x100c5cb44f989fa 0x77a27ec5b30b76)))) (q (q (q (w 0x12425cbc70b0e42 0xc8c1c94c278752 0x30ae01481a49853 0x1572616c5df0d51) (w 0xada615c55f1856 0x30be17982f1058e 0xe7a5bdc5ef16f5 0x128c1cf4c318b0a)) (q (w 0x16045e544a3895a 0x30ce0778bf29797 0x30d62ae83bf1649 0x12d625d84b5073d) (w 0x2a1a61bc469150d 0x2c0a61cc39b0b0a 0x175430a4c3b950a 0x300e60184da987b))) (q (q (w 0x56261fc3350d25 0xe2a07fc09301fe 0xda41c64c4186d2 0x6f417281a49887) (w 0xb962488561004a 0x3116331831d0d19 0x1aba38dc6d30e35 0x198c3564c478bb6)) (q (w 0x312e2ec86ae9893 0xd641ae80b30569 0x14fa627c5a7189b 0xf1c5434c518be6) (w 0x1f2c3124c538736 0xa741ad4c558ff6 0x31660858ae098af 0x160c62dc3270d25))))) (q (q (q (q (w 0x185c0e1869298bb 0x317e2e985ed0b0e 0x295a630c66302f5 0x19b2631c3f707f2) (w 0x2562632c58f02ee 0x146c5e44c678206 0x30f60818c3c98d3 0x31ae15581eb06b1)) (q (w 0x18f2636cb1b1855 0x13dc5954c6f8886 0x178c13a861c98e3 0x31d6067815498e7) (w 0x31de20183fb09b5 0xe2a63cc5f90d71 0x17843554c7b86ea 0xe7c2ef8b2a98fb))) (q (q (w 0x1f9e3f386349657 0x163a63fc2ab1619 0x83c0fb4c81838a 0x1996332868e9907) (w 0x98613086f10e61 0x1cc61cd86611529 0x1dce4ce877307b5 0x189431582bf0ca5)) (q (w 0x32162ed86aa857f 0x31b6349832918d9 0x1a2a5d9cbb3073d 0xb241ad4c87878e) (w 0x322e625839e9913 0x1dba4b7c96f09bd 0x96c36b4397872e 0x60c2a5476f84aa)))) (q (q (q (w 0x37c0ac41838ae2 0x323e1fc8a68991b 0x12325dccbb90991 0x18d2648c44101da) (w 0x32562198c938cae 0x18ea64bc6830fcd 0x2a6c1cf4c9985c6 0x186a54dc5d317ee)) (q (w 0xfec3c74bf78386 0xabc1b0478f94e6 0x2a161fc8a849937 0xa5a587cb0f0991) (w 0xf2448e4c9d8e6a 0x1e043e74c9f8aba 0x328e31f86289943 0x32962c183370d25))) (q (q (w 0x11da653c39d0bcd 0x24fc1ad4ca98852 0x12a42788c029957 0x25dc6454cad94f6) (w 0x32be14282ea9917 0x1a3a658c6a70d15 0x2e443464cb38cc6 0x32de25b8976996b)) (q (w 0x2b0a65cc5d90d51 0x19743564cbb819e 0x32fe32e86aa997b 0x1a4a5d1cba30ef9) (w 0x1a0c3544cc18722 0x1a4a354c5df0c2a 0x84c3554cc38666 0x331e11f8392998b)))))) (q (q (q (q (q (w 0x1a34664c4670cd9 0x33360e7859c9997 0x16e2667c1190991 0x14ec48e4cd18c5e) (w 0x94058800899a7 0x1bbc38b81e099ab 0x33660f7835c99af 0x262266dc4ab0921)) (q (w 0xc4c4374cdd86ce 0x33860f8836099bf 0x16ea671c0590011 0xdec4384ce58a76) (w 0x33a61b886a499cf 0x2eaa675c1cf0471 0x2962676c5730aea 0x47c36a46db8db6))) (q (q (w 0xc2c63d4cef8236 0xe2c16186a298f7 0x91c3774cf186ea 0x255c6214cf38482) (w 0x484369495786d2 0x140c1cf4cf5823a 0x33e62988cf78a0e 0x33ee1b183090715)) (q (w 0x33f6120824702e5 0x20f267fc5010d5d 0x339e283850519ce 0x3406233845d0c69) (w 0x3402681c0830475 0x119452f4d058a76 0x12cc61e8a7a88cb 0x341e0ca855e94bf)))) (q (q (q (w 0xd625b7c45d16dd 0xfec1f24d09854a 0xd6a685c5bb0b6a 0x84c3574d0d855e) (w 0x34460e081aa9a1f 0x2e665e9853b1731 0x18da5e9c3c9073d 0x1242689c2a50cb2)) (q (w 0x2cc1ac4d158046 0x9441124d1786ba 0x44c28a81569a33 0x2d6e0648b5a9a37) (w 0xdc44f4874714a1 0x347627b84de8e8f 0x1a2a68fc17d044d 0x319454a4c37986e))) (q (q (w 0x16f42ce4c65950e 0x348e31f86909a43 0xad268fc98f1a3d 0x16f43024d258592) (w 0x18944fc82dc9a4f 0x1a2c349863f05ea 0x349e3dd8d2693f3 0x1e7616e879d0a9d)) (q (w 0x34a60ba826713b9 0x281647e8a050c49 0x24ae52c81d91255 0xac2695c0af0011) (w 0x34b631e86350592 0x1234697c3bf0761 0x34ce21f8d318926 0x18f269ac43d0c79))))) (q (q (q (q (w 0x34de21e86350592 0x18f269cc2011401 0x34ee21e8d370562 0x1b6e12f86db1885) (w 0x137269ec5f10d71 0x67c1784d3f87ce 0x15940e081a49a83 0x283c1a841a58aba)) (q (w 0x16ec64185b2941f 0x350e1d3839e9907 0x5dc0de82b705d9 0x28026a2cc2f0352) (w 0x18926a3c1890302 0x1d2c3144d498a6a 0x352e128880c8e97 0x180a6a6c2910c51))) (q (q (w 0x1a3c2b3863f16e2 0x1c5c3774b718d26 0xe5e1cb83a49a9f 0x88a6a8c7c90c51) (w 0xa4416c4d53931e 0x355e16486aa9aab 0xe4a5a3c24f168d 0xf042484d5984e6)) (q (w 0x144463c4d5b8792 0x12340118d2e9abb 0x100c2dc4d2f8926 0x15926afc3dd09c2) (w 0x29526b0c0210046 0x195431a4d638bde 0x242e24d890a9acb 0x88c1a6817d195d)))) (q (q (q (w 0x157a657c98f0dbe 0xdb41a64d678af6 0x1794357436d850e 0x29fe0be8a7e9ad3) (w 0x1a826b5c5351171 0x18c5004d6d8b7e 0x14d4313406180c2 0x35be32a8adc80c7)) (q (w 0x1a326b8c5850c29 0x1aaa5e9c95317a6 0x135c35c4d738bb2 0x28dc3564d758b4a) (w 0x1ae426786ac946f 0x254c3558a370b4e 0x128c1e487e70d1a 0x18d405b8d73073e))) (q (q (w 0x133e68086550c6e 0x2aac1638c8502f5 0x195431b84cf0d1e 0x16d41fd85ba899f) (w 0x1ae423e87e6946f 0x340431a85b107ba 0x35ce39582288b63 0x1f9a6bbc0791021)) (q (w 0x1ae46bcc47d0a32 0x1f9a6bdc6351a02 0x12a44be4d7d8952 0x360612788869aff) (w 0xe7c2548a5d0fcd 0xaa6c1cd010792 0x12e425480f5075a 0x262e4c582289b0b))))))) (q (q (q (q (q (q (w 0x16c46bd86b71b05 0xac4680839f06aa 0x2dc1e4858f02ee 0x26322d8c6370c6a) (w 0x357c6be498d830e 0xf241cf8a370d6e 0x34046be4d5f9a02 0x360e06f84769af7)) (q (w 0x20b45a3c6c5168d 0x1dfc3ab8d831112 0x218c0ab870311ca 0x36166c280711142) (w 0x25f400488590972 0x35ec21e84d317da 0x5dc15884950846 0x1adc31b8635016e))) (q (q (w 0x2cbc0858a370bea 0x7146af83930396 0xe7c2d886890b1e 0x29722d8cd010792) (w 0x361252ec51907ba 0x17740bd8333038e 0x42c1aa80090b72 0x11941ee8a5d17da)) (q (w 0x17d44f9885914f6 0x12dc28c84b90d72 0x35fc16384950846 0x2dc2d8868d12a6) (w 0x35f431a843d0c6e 0x44442145b19a02 0x4444264d5f90ea 0x35e458f4d7b90fe)))) (q (q (q (w 0x16c62d88d010c6a 0x162c4f081c30d19 0x344c0f5817b073e 0x2f7c26b8bd30b76) (w 0x25842f6847d0fce 0x18d405b8d010b62 0x175c2da447d8c6e 0x16c1f244d78bda)) (q (w 0x10dc2dd85b186ba 0x5ec0f58a37073e 0x1a3c4a98aab058e 0x18d423e8637016e) (w 0x35e606f8ac297a7 0x35d631a8d750fcd 0xe6c6ba843d0b61 0x28dc2dd85b517a6))) (q (q (w 0xb1c0bd895303d6 0x2dc23e8aab0d1e 0x143a2d8c6370c6a 0xd745e9c5310292) (w 0xe6c1cc84cf12a6 0x17cc54a843d078e 0x5ec4a981eb09ae 0x2dc555868f058e)) (q (w 0x11f434586370c6a 0x14c26bac5b10d6e 0x35d43f3835d09a6 0x17cc54a839b078e) (w 0x7ac26b85b10d6e 0x1a2c4a982c702f6 0x2dc23e868f1556 0x1ad223ec6370c6a))))) (q (q (q (q (w 0x29161b485b1948a 0x7746bac6d30e45 0x8d42fb81aa9afb 0x1adc5604d858472) (w 0x8dc0298b9c9b0f 0x2e761ae8d170472 0x117c2254d8983c6 0x11a43354d8b89a6)) (q (w 0x5ea6c6c6af0d56 0x39c1794d8f83c6 0x17c46944d91833a 0x18dc5b089429a53) (w 0x36562f882369b27 0x15926cbcbef075d 0x117c2234d998a76 0x2926524866a9b37))) (q (q (w 0x7e420185f10bcd 0x36764aa86ad0d56 0x16d2694c5e11a51 0x17d40f38d9f8bb6) (w 0x368e0f1835c9b43 0xd626d2c5f50d71 0x6f411a4da7858e 0x29243344da98386)) (q (w 0x292605e86368cd3 0x36ae52b89c90a1d 0x186a6d6cd5b0b21 0x1a1c31a4daf8206) (w 0x1e5c29c4db1891a 0x11046984db38dae 0x36a66d48d849b6b 0x36de2728a7107cd)))) (q (q (q (w 0x342a6dcc19d05e5 0x17cc2b14dbb8bea 0x1f1c15a835a9b7b 0x370652588a29b7f) (w 0x20726e1c641119d 0x1aaa6e2c8210c82 0x17bc29e4dc78c12 0x19543554dc98bda)) (q (w 0x373629a88689b97 0x7c46e7c4030bcd 0x8ea6e8c6ad0d56 0x7c46dd4dd3837a) (w 0x248e2fa89229b77 0x143a5bac63f16e9 0x1ab26eac3990736 0x111a6e7c6ab1b9e))) (q (q (w 0x3c26ebc5190a36 0xe7a6ecc48d15fa 0x8ea20ac4150836 0x135a6edc01f004a) (w 0xf245974ddd83ce 0x2cc26efc68d0d1e 0x377c33684670736 0x378602c835a9663)) (q (w 0x7ea6f1c2c915ae 0x180a0fdc23b00aa 0x379e1278de58ad2 0x37a6288849312f9) (w 0x30561cd81031829 0x1aba66dc51b19b5 0x17bc5234deb8ba6 0x37b62c2861c948f)))))) (q (q (q (q (q (w 0x185a6f7c9770d5d 0x2b026f8c57b0bde 0x16c09b4df38a32 0x18742f785909beb) (w 0x198c3554df78c32 0x37ee19983929bf3 0x36ba6fec1030a61 0x1aaa6ffcdfd0d6e)) (q (w 0x10741cf4e018ba6 0x25d628d8974883b 0x112c5e480050761 0x1af42df8ad09c07) (w 0x7241e4859295a3 0x7642ce4e058d12 0xf241df88f89c0f 0xebc00284469c13))) (q (q (w 0x383617882b09c17 0x383e2ea857d073d 0x1ff2708c581073d 0x209a48ac535122a) (w 0x2092709c8830936 0x1a4a70ac86f0936 0x2dc15b4e178646 0x386e16486311c33)) (q (w 0x14c41cd839d0841 0x387e61b8a871c3b 0xbb2710c2c905d5 0xf041cf4e239c36) (w 0x1d9c26984f10912 0x274a3b3c5190a62 0x8bc35c49d38bee 0x389e37086a09c4b)))) (q (q (q (w 0x38a624483c11605 0x8da715c2630725 0x2bc15b4e2d80aa 0x253a717c2f105d6) (w 0x38b411d494f83e6 0x38c620f8d769c5b 0x10a46548ca10c55 0x7140e0823a9943)) (q (w 0x38d62c389209c67 0x38de24483c10d25 0xe7a392c7250ee9 0x129c23246678cce) (w 0x2dbe2408b6e9c73 0x23826c5c0b51b15 0x17b45ef48e18a3a 0x26be2fa89ae97bf))) (q (q (w 0x310a5a2c5ef1689 0x105c6394c438d7e 0x2cd628a8b3498e7 0x1d3a52cc6bd14b1) (w 0x1af4528474f8d76 0x360e28b8d8294a3 0x36e2654c5131951 0x12940604db981de)) (q (w 0x2ef628a8bbc8183 0x24ea608c3c51821 0x1aec63d493b8a2a 0x323628b8c8c98f7) (w 0x253a6f3c6c11bcd 0x12b471b494f8bea 0x2e3e2898b8e9c6f 0x1d1a52fc5ed14bd))))) (q (q (q (q (w 0x1b1436d47478d7a 0x361e2fa8d868db7 0x246a71ac1751c69 0x1aec55a491b8d82) (w 0x27d635f89f4956b 0x33c261ec5ed1879 0x145c5b34cf18d7e 0x2d3e28b8b4e96cf)) (q (w 0x1f7a656c4b31959 0x1af45b847df8d76 0x2b4e3618ad296e3 0x22604480030115) (w 0x22e07a800501ed 0x30207ac51914c5 0x1b045f540c18a16 0x255e35f895681ef))) (q (q (w 0x2fc2531c5f31731 0xe646104b998be6 0x2fc62f98cd297d7 0x29125ddc6bf1775) (w 0x13ec6254a458d7e 0x308628c8cac89f7 0x29e2495c6bd1255 0x12a46d54a798a36)) (q (w 0x334e10785e6995b 0x1fe36686e500fd 0x18da372c9eb0725 0x30ba6d5cb610cde) (w 0x1409b4e3b833a 0xdec4fa41378006 0x14ec5914e3d910a 0x14d42a54b2391f2)))) (q (q (q (w 0xa42ab8d109c7f 0x390618c83928aaf 0x29ec5a54e4382f6 0x17a61cc85e89c8b) (w 0xc7c723c31902f5 0xadc00281a89c93 0x39361d884909c97 0x17c40cf819313b9)) (q (w 0x394600f82f09c9f 0x1642729c5290d71 0x2fbc2c945918bd2 0x15a446f45e98abe) (w 0x10842984e559196 0x395e1cd839d08be 0x16d42d9805d03ed 0x396638c818c83ef))) (q (q (w 0x3125f2cbe50aed 0x183435c4e5b88da 0xbb272fc68d1cbb 0x17aa730c68d0592) (w 0x236a731c5b5146e 0x391a732c8c70ad2 0x1592733c1c304c6 0x190445a4d979b2e)) (q (w 0x11842464e699162 0x39b672986189cd7 0x25ce5de89730d45 0x138201cc3cd0071) (w 0x14c1ae4e6f8a32 0x39ce17083589ce3 0xd6a73ac2731851 0x5e43ff8e779006))))))))) (q (q (q (q (q (q (q (q (w 0x2b40d482e89cf3 0x13cc35741a9800a 0x290273ec5d31cf7 0x3ac1764e7f84f2) (w 0x3a0e2f68e529d03 0x364a4cfc529133d 0x17843574e858556 0x36ac0cc853c9d0f)) (q (w 0x3a2e28d8b629d13 0x3a362f0866918f9 0x29da57bcaf70cf9 0x17ac2dc4e8f8a0e) (w 0x2e3a748c3e314ba 0x2eaa5c7c11309d2 0x6ec6114e93881e 0x39cc11a4c7f98fe))) (q (q (w 0x3a560e783589ce7 0x19b274bc29d02f5 0x190446a4e9988c2 0x13a445f4e9b91b2) (w 0x8ac1c94e9d90a2 0x1c343a94e9f8ffe 0x3a8e13483929d43 0x16c09c4ea58666)) (q (w 0x32a2753cd1706ba 0x38544324ea981a2 0x3ab62348c649d57 0x19f2757c6311bb1) (w 0x17d45ce4eb18ad2 0x2d431e4eb383e2 0x3ade21e86349d6b 0x1b5275cc43d15f9)))) (q (q (q (w 0x138275dc10f021a 0x18fc75b4ebd8262 0x1e461f187909d7f 0x16e2365c6cb14b1) (w 0x3a5a628c5b718a2 0xbb2760c27104ee 0x3b0e1558c23004a 0x940cb8e9705d9)) (q (w 0x1d546c586ac9d8b 0x124c1df8a689d8f 0x126c6544ec9891a 0xb2c66986aa9d97) (w 0x7242c9833d0732 0x3b3e26984469d9b 0x373c6c68ca70cd5 0x3a9a768c2cb194f))) (q (q (w 0x847284ed389aa 0xf1c1e286929ca3 0x12a425c80f29dab 0xaac14e866c9daf) (w 0x3b6e0ce823c9db3 0x288a76ec5f50b75 0x363276fc9230bea 0x16d2770cca70426)) (q (w 0x3962731ce630426 0x16444904ee38de2 0x3b9607682ec8b23 0x3a5a773c19f05d5) (w 0x3ba617682f10332 0x1d3e35d8aef0e9d 0x2dd62648b750d45 0x23fc3fa878b0fd2))))) (q (q (q (q (w 0x3bb66658e169dd7 0x33243494eef8b0e 0xccc2c18ef18d1a 0x33b424c867a9de7) (w 0x24225d5c6bb1756 0x2426183849b01a6 0x189a676c29105b5 0xc9c0bd4e279c4e)) (q (w 0x118457e4ef5863a 0x6fa77bccc90cda 0xd4a77cc05900ba 0x136c08584230e96) (w 0x78c68b474b89c2 0x3bf618f817a9df7 0x3bfe44e818710c5 0x3c0635586110d19))) (q (q (w 0x24ec781c111108d 0x3c041c94f0582ae 0xe4c1398a1318c2 0x764088884a98c3) (w 0x1c044b5834d069e 0x19543464f019e0a 0x3c0e0918f029e0f 0x1872784c6850d55)) (q (w 0x3c2435783910a5a 0xe446ff4f0998c2 0x29ec34586610d4e 0x37fe6308f090bbe) (w 0x37fc34285851601 0x17840bd4b0198c2 0x381c51d82d898c3 0x28ee1488535030e)))) (q (q (q (w 0x2e826ffc5ef1855 0x6dc2bc83ef08a6 0x168431586270772 0x28ec111854b0a9e) (w 0x244c4bc853503b2 0x1cec3e4873f0f5e 0x28ee0c3829105b2 0x37fa514c5ed1451)) (q (w 0x17c442c4ba18af6 0x37c067882c9bff 0x217c0ec886a9e13 0x3c36089883e9e17) (w 0x3c3e41380d110ed 0x3c2441280d110c9 0x894499893a9e13 0x3c4e0b588329e23))) (q (q (w 0x33c03c818712b9 0x3c56413880d10f6 0x3c4278bc0791031 0x354c35a4f1180f2) (w 0x21bc0c388c89aa7 0x3c460ec8f109e33 0x296e28e843d14b5 0x3c6e1e083c911c1)) (q (w 0x3c761de83c511c1 0x2a9447085511c51 0x6fc78d839f191e 0x10f428e84df14e2) (w 0x3c7e05e8be8991f 0xb72790c6bd0ff9 0x10c69c4f2381be 0x31d2792c2270446)))))) (q (q (q (q (q (w 0x18fc4ff4f278222 0x1e6c33e89410a96 0x367a4ffc8f70db2 0x93c1c64d9f83d6) (w 0x3cae17f838a9e53 0xb7a796cec505e1 0x101c2f54f2f851e 0x3cce19182ea9e63)) (q (w 0xc197831d01e1 0x23c40044f35800e 0xbac17680251bc6 0x2ef26f1c2c90596) (w 0x1ec3694f378f0e 0x35362148d4c9e73 0x202652788091121 0x24f443581871185))) (q (q (w 0x1b0c46b4f3b844e 0x16fc7034f3d8d8a 0x3d0600382b09e7f 0x24ba5b6c30116d9) (w 0x1afc4b94f4383d2 0x5ea4b9c37b09d2 0x18e27a2c32f066e 0x2bc2464f478556)) (q (w 0x2a060bc8a809e93 0x48c7a5c07902ad 0x2da61ba8b689e9b 0xb0c327876f0fad) (w 0x3d461f185ba9e9f 0x36ac66a81f515ad 0xaac55889291846 0x642494ce8515ba)))) (q (q (q (w 0x6461118225001e 0x5ea7a9c013031d 0x7bc1ac4f558326 0x4a609480089eaf) (w 0x3d6633e869b0c05 0x3d6e37787130321 0x365a7aec7af0b39 0x47c3644f5f9ac2)) (q (w 0x3d8e2bd868c9ec3 0x17327b2c4b90d1d 0x383c30c45cd8e16 0x3d9e08888449c1f) (w 0x5ea7b4c41f0c31 0x14444e14f6b84ce 0x17541ee85b69edb 0x18f45b084469edf))) (q (q (w 0x3dce0be82de9ee3 0x165e35285970995 0x2e36211863f1719 0x2dd27bacb8b0205) (w 0x33aa5bac9971376 0xcb43474ceb80e2 0x36c3644f778cb2 0x1abc5e7850c9ef3)) (q (w 0x148c35c4f7b8bc2 0x34460108d109efb 0x1bba229c4530ca5 0x116c05f46538e26) (w 0x1c4e28c84de88b7 0x1ab27bfc5851b5d 0xa442374f818caa 0x3e163608eb09f07))))) (q (q (q (q (w 0x15e27c3c24f1775 0x3e262a5854f0772 0x3e2e08d828f15e9 0x3e36114814f05bd) (w 0x3e3e0c2817f1401 0xd3408f836f1f1a 0x263c1b68f8b15ea 0xdb635a86df0e86)) (q (w 0x1bbc7b0c11b1ec1 0x3de606a8f789f17 0x75c0c2817f0201 0x7642d84f9183a2) (w 0x25ee064897a8b63 0x14da7c9c25114b1 0x18aa7cac6ef0e1e 0x14dc229c62708a6))) (q (q (w 0x1bbc36b870f0fae 0x3e6629d84ce9f2f 0x3ce27cdc4f70d59 0x7441114f3980fa) (w 0x3e7e05b82b09f3b 0x1e5629c8f390f29 0x181430183bb0aed 0x5ca2bbc2070416)) (q (w 0xcd47b24fa19e72 0x36f42a085609f47 0x3e9e49982249f4b 0x16da7d4c53b1b2d) (w 0x30c27d5c20d0426 0x3eb630c861b0bc6 0x3eb420ec4170839 0x9ec13a817a9f5f)))) (q (q (q (w 0x3ece06488ec9f63 0xbac7168ddb1a55 0x2cc2716c19f1a82 0x1aaa6efcddf0592) (w 0x14d43154fb58596 0x38e07180089f6f 0x268478383c91901 0x3e041e4850c9903)) (q (w 0x1a3a286c9a11e0e 0x3114331858f0792 0x5e43318dce9f73 0x261e4c389309f77) (w 0x17427dec2a117b5 0x3d9c43b4bc5978a 0x3efe12789889ecf 0x1b5c1f787b70ba1))) (q (q (w 0x3e223dbce070b42 0x3f0e36b8fc18f4e 0x33f2017c02f0125 0x16241cf40939e72) (w 0x31be1568c6e9f8b 0x1b0c2b487d91bc9 0x3f1e0c98e2e8fb3 0x1aba7e4c0c905e1)) (q (w 0x16946014fcb8a12 0x3f3655486af0cc2 0x283e0ec8a0f1279 0x2c3202bc0571f55) (w 0x3f3e191857b04de 0x3f46427864110a5 0xa6a7e9c3011079 0x934512429b969a))))))) (q (q (q (q (q (q (w 0x2d362148628944b 0x3c8a7eac1ef17fd 0x1b4c67e49839306 0x3f66107835c9faf) (w 0x21627edc9011779 0x28414d4fdd8476 0x3f7e0c388588537 0x3f8642c8d771209)) (q (w 0x1da27f1c259071d 0xe027f2c0df15c6 0x13c0a643819d42 0x1e44b24ea186ba) (w 0x3f9e1bd884292cb 0x1bba7f4c9a910b1 0x368c42c4feb85ee 0x18c4319847c9b47))) (q (q (w 0x3fbe2c586929fdb 0x24127d7c2751f5d 0x9344b24ff180f2 0x3fce06f886292cb) (w 0xe4c7fac20d06b9 0x3fe64cd88589fef 0x33d27fdc5830ac5 0xc044524cf580fa)) (q (w 0x3ffe2348ed89ffb 0x40063fa875713d9 0x2092801c2ff10c5 0x20a2412ca1119be) (w 0x135a414ca1114a6 0x19543f34a1183d6 0x337e75d876a94a7 0x401632a8aab02f5)))) (q (q (q (w 0x30aa803c0791035 0x1e440f50098376 0xdde1bb86d6a017 0xbb4192831b02f5) (w 0x39de73b83588637 0x403640f83011015 0x2f7602e85ad17b9 0x403e426837b11b1)) (q (w 0x404642681131175 0x892809c6c90f65 0x347c178495192a2 0x40563848d1a9a3f) (w 0x2b8280bc2f50d25 0x357c57050198222 0x1ad40648d1ea037 0xa142374d1f920a))) (q (q (w 0x407e6bb8d1ea03b 0x347a383cd5f0e0d 0x664717502180f2 0x1b7410e893aa047) (w 0xda447f8bbb15da 0xbd417850258246 0xd1e1a38224a04f 0x219a814c57b0d25)) (q (w 0x346a815c8a901be 0x3a5c586502d8dba 0xc0028138a05f 0x3f640f585b4a063) (w 0x3a5c1ad50338d6e 0x40de164817aa06b 0x40e6428837b11bd 0x40ee00180050275))))) (q (q (q (q (w 0x38ba81ec5870d25 0x40fe34989a10382 0xc6a50aca1511a1 0x93c5b6431b8556) (w 0x1afc81250418d86 0x410e2f585b6a04b 0x1a3a7dfc6c51f7d 0x6f42af50459db2)) (q (w 0x2bea823c6b70392 0x3d7a824c2850192 0x1adc6854f5f8d6e 0xcee0e1833a9a17) (w 0x1a3a19bc3372079 0x412e197903d8cb2 0x2282826c2a506b5 0x2142827c89f0b7e))) (q (q (w 0x3ff44314fd39fa6 0x414627f86ae9ffb 0x414e14884290c55 0x18d431b80b712a5) (w 0x49409386d2a0ab 0x49e35b8d9e824b 0x415e1ac828505bd 0x2cb282cc39917e1)) (q (w 0x177c5a24b2d83b2 0x4841eb84cca0b7 0x417e106817aa0bb 0x61c71f5061838a) (w 0x2d565aa8ca6a0c7 0x55a832ce8d02f5 0xbd467650678222 0x405680a878ca0d3)))) (q (q (q (w 0x234c4668b0111a1 0x21f47a68818a0d7 0x3d367a68810a0db 0x230c4668eb111a1) (w 0x21fc7588882a0df 0x5e46e7507190f6 0x263c77f8226a0e7 0x41de316848ea0eb)) (q (w 0x227a83cc11113d1 0x233283dc875127a 0xa0a83ec87f03b2 0x21fa83fc17702f2) (w 0x39e40bd4d4b9a96 0x94440850819d2e 0x346c42150839142 0xbb45a480e2a10b))) (q (q (w 0x2034088880681c7 0x22e2843cd7b04a2 0x1e45d2506da0da 0x2e9642288a91026) (w 0x42261ad89a70271 0x2b625cac10b1729 0x3fc4409508b8192 0x20ac068901aa11b)) (q (w 0x8fc80f508f9132 0x1c2437680fea03f 0x1bb618e8cb281ff 0x42464158d5f155d) (w 0x562849c0d115b1 0x201284ac0d100f2 0x425e0ab8aaf00f2 0x51284ccf4b1025)))))) (q (q (q (q (q (w 0x44c42140fb81f6 0x427682788a6a137 0x22d44598e690d45 0x3cc0568b82a13f) (w 0xaac850cec305da 0x3a360bc8e8ca147 0x7de2f685d303ed 0x2c32494c53b1251)) (q (w 0xa469850a59d82 0x552853c2f10926 0x340459b50a99abe 0x250c23388e0a157) (w 0x10f46c986390ab2 0xe742348ac0a15b 0x12b42c749439286 0x42be1918b4b0d1a))) (q (q (w 0x42c643a88ed1135 0x7b42dc82130725 0x42d6035814ca167 0x3a260bb8e89162d) (w 0x3a1485bc55b0a79 0xaac1768a170646 0x1d1e3a38842a173 0x42be58f8961215d)) (q (w 0x39861918e611dd9 0x3d3643a8f4d1135 0x42ee46c8ab511a9 0x42f67e888fd1091) (w 0x42fe44281d911a5 0x298461780291a89 0x1234861c4912183 0x408e0bb9022a18b)))) (q (q (q (w 0x40be1918e75205d 0x431e5868d591d2d 0x235a73cc29d1cf1 0x5dc77750bba176) (w 0x25246f74eef863e 0x5ec2f082730c3a 0x2c046d68dc91f7a 0x40c2864c6b90bde)) (q (w 0x4192865c14909a6 0x48c44d50659602 0x433e0aa90cd90ea 0x1aba662ccc51b9d) (w 0x240c86745a38b46 0x433e2b489069207 0x2c34868c1bb0725 0x118456050d385d6))) (q (q (w 0x1ab4357866b0bca 0x42bc16482b6a1ab 0x19a464250af961a 0x39ac33546698bb6) (w 0x3b0c0044e6b9462 0x2ac40bd8a61063e 0x17e463585af1f7a 0x24bc155835b00b2)) (q (w 0x1abc8658008a1af 0x39ac76486aca197 0x429613b90a4a1b3 0xbb417881bb1d2d) (w 0x15fc49050db8726 0x432a86ec17504f2 0x2ac41ad820f016a 0x432e1558f43125e))))) (q (q (q (q (w 0x426286fc2130505 0x44c43c50e19ece 0x15ec70b50e3907e 0x2cc65988e2ea1cb) (w 0x38ba833c07920cd 0x3792725cb0d1c96 0x208440c881b0b7e 0x233474d8062a1cf)) (q (w 0x16fc6e150e991aa 0x230c3208d6c9b87 0x231e46288cb118e 0x211a383cd770e0d) (w 0x42026b6cad911da 0x6641558b1f134a 0x16fc3fc49a59846 0x39e42ad8daaa103))) (q (q (w 0x2c7c1558c230d72 0x6640e2855ea1d7 0x43be0b3882aa1db 0x3e4a878ca511175) (w 0x156c6c94f9393c6 0x72c01c4d9385e6 0x85610a8f308073 0x202275cc51d1d71)) (q (w 0x17cc67248098432 0x3cc628a905c99cb 0x19a282ecb011d19 0x17cc591466982f2) (w 0x23c605788f09647 0x24c2779c1771de5 0x17dc71649318d8a 0x3f3e2c38fce9c5b)))) (q (q (q (w 0x3bba6f2c6c11bc9 0x14043564eef9602 0x395e22e8e56a1e7 0x35e20d4c0b30351) (w 0xe6c7bf45178a2e 0x3dfe193903e9af3 0x3bb20b8c1710aed 0x3b4c1ae45778646)) (q (w 0x302e3628c0a9da7 0x314a776c65b21e5 0x5dc7bf43c5878a 0x28963618a2498a7) (w 0x328274fc3191d3d 0x1b0c5b645138a26 0x1f0635e87c096db 0x23f2650c7ff02f5))) (q (q (w 0x3dfe450889d1b82 0x40fe46b90e91189 0x112422f839d1839 0x3a6c5454c1d9b6e) (w 0x2a2e41a88d7115e 0x3902874c20f02f5 0x8340fc50f3a0fe 0x43de77e90daa1eb)) (q (w 0x43dc0ba90c91d19 0x429a87bc9611cf2 0x386677e82ed1c32 0x390417686091aad) (w 0x1ae482e8e190632 0xc547494d57a1ee 0x180c303864d0c96 0x5ea70cc67b0d02)))))))) (q (q (q (q (q (q (q (w 0x43de73c8e939cfe 0x32439b8f3902b1 0xa1415d82ed052e 0xb4462a8627085a) (w 0x1fec3e586b50e12 0xdf414b50f985ea 0x1e45d8883aa1f7 0x206a87ecdc50c82)) (q (w 0x2ec284ac835212a 0x201c4118bb180f2 0x3dc09f86a0a1ff 0x2ec441951018b7e) (w 0x440445351039032 0x425484b90ff2206 0x1ad43f4870921fa 0x2ec441851058fea))) (q (q (w 0x246c58f9107902e 0x1ad487e8709212a 0x2ec441b5105a20a 0x44168829109903a) (w 0xc3418a80610121 0x1b9c07e80cd0196 0x9443fa908d156a 0x22c440988af00f2)) (q (w 0x441441688b5108a 0x20e45d888b28dcf 0x1b9e3738bb1903e 0x44414283611c25) (w 0x425c31481cf0216 0x1c243e58473044a 0x1ad43fd890512f2 0x190403c82510ffa)))) (q (q (q (w 0x20dc41d8835100a 0x4262882c49b1046 0x1c24066840d19be 0x94435a908d01fe) (w 0x22bc24e849f00f2 0x441441688451026 0x441a07fcbb10dce 0x2584881853516c6)) (q (w 0x43fc84b811121f2 0x1ad487e87091222 0x384a07fd10901fe 0xa14085811106b6) (w 0x1b743e58629212e 0x241447f87fb08e6 0x126c40280790c82 0x126c41188371076))) (q (q (w 0x43c50040ff81fe 0x18404890990486 0x32c07e86eb0dba 0x23fc1868315019a) (w 0x204c03c8ab5120a 0x18a487d909e80c3 0x1dac39b842f09da 0x44475d86d30ef6)) (q (w 0x127c84c8d1b021e 0x1b743f487cb093a 0x1fec03080cd0196 0x1e448288ff0fea) (w 0x39a442288b11026 0xb4407f882d116a 0x5940b6816b1762 0x1e45c1880c80c3))))) (q (q (q (q (w 0x24647f86dd02b2 0x4440488b831e1d 0x43fc36e90970216 0x5940b6816b11fe) (w 0x3924851409180c2 0x126c41d40fd98d6 0x1ae407e90b881ff 0x241436e80c921c2)) (q (w 0x244409807911fe 0x5ac0b6816500c2 0x24631185a080c3 0x43a41078b551481) (w 0x426207ecd8d06ba 0x42c47f86dd212e 0x5b410c8e7901fa 0x2032186c06102d6))) (q (q (w 0x43fc0888f0f1fe2 0x23fc36e90e1212e 0x5b40b5830d062b 0x3794805430d82ca) (w 0xc7c1c9823f044a 0x42c1ae81cf21d2 0x263c3dd9095212e 0x1ad43fa91070dba)) (q (w 0x16f410c90f311fe 0x28c470e866a8c47 0x3632335c4f31552 0x2e9410c90f30c46) (w 0x2c7c4b090f30cd6 0x594030830d0432 0x5ac18a816b02da 0xbca186c16502da)))) (q (q (q (w 0x4e405690cb216e 0x7e410786af09e6 0xaac497835b00b2 0x136c1568df48c47) (w 0xc52335c63d09be 0x1b9e35c82190c46 0x258458f90d70629 0x5940b6816b0dce)) (q (w 0x18410c830d0d72 0xc361b88abc80c3 0x439218ac4e715d1 0xe4a373c57b14be) (w 0x1dee0b686eba03e 0x283a030c0610646 0x94440c4a0f86e2 0x2af60ec907d1483))) (q (q (w 0x3142365c6cb01ed 0x13a441f4ae987ca 0x2ad472a4b5590f2 0x3447654ba5920e) (w 0x337e03c8d1a9763 0x387641088c110a6 0x207445e8cdf109d 0x5dc0e285769fe3)) (q (w 0x23fc36e8f048aef 0x6441f5871ca017 0x16fc0ec8a590b3e 0x251c4a28db28323) (w 0x31fa38ec5bf1e7e 0x126c4194945a1d6 0x46445b4947915a 0x9a442c4c7f9092)))))) (q (q (q (q (q (w 0xc7c03083931b67 0x37943ee88fca03f 0x64c2fa89ac8fbb 0x42361548008935b) (w 0x42562df86410fb9 0x17a2502c5351409 0x328284bc19f0bee 0x23dc7bf4ca183e2)) (q (w 0x229a7bfcde50f7e 0x3dfe44e8f7f0b7e 0x228264ec0011939 0x37927bfc89f1efe) (w 0x1ea629a85bf0f52 0x426641888371076 0x22d445887a91155 0x20d23d4d0990936))) (q (q (w 0x3dfa458c8af0936 0x1ffc4cd4f7f847e 0x22c411f87a9039e 0x39923d4cf7f128e) (w 0x20c2458c907174a 0x20ea5d2c8ab0936 0x39a424d88370c82 0x22c45d285690cfa)) (q (w 0xe4c17a88379516 0x21643fa87db0f52 0x1ea6452806102d6 0x21fc43d849b2129) (w 0x209c43b88851102 0x4445574a8b90fa 0x16fc734883b1eff 0x231a734cde51236)))) (q (q (q (w 0x234a463c8cb06e2 0x379448d8e691b86 0x22d2734d0bd118e 0x2e946f285bf01fe) (w 0x2aba07fce69128e 0x3fc45788351af6 0x1eec3ed87e90dba 0x3fe54587f511fe)) (q (w 0xbd43fa87db106d 0x3fe07f823f0726 0x220c42880d12031 0x1ea407f88b31072) (w 0x216207fc16b02ca 0x3fc03087a99b4a 0x150484b885881ff 0x407c03080ff163e))) (q (q (w 0x20d4849884c81ff 0x2a2e7168858906f 0x33a22c8c59113b9 0x34f442c4e69932e) (w 0x126c1b88822a033 0xdc443b4e139c26 0x4062422ce13108a 0x3fe07f887780c2)) (q (w 0x42ea2dac5f50b69 0x3a7c61148b19162 0x216405e8e851b56 0x2942709c6b90556) (w 0x211418acad1062a 0x424c4244845892a 0x22ae455887b1062 0x20de457883710fd))))) (q (q (q (q (w 0x20e4441909310a1 0x103c3b248af9166 0x407e0478ad0a033 0x2b4470c808f02b1) (w 0x209c43e880d1e1e 0x212c80f8e18a12b 0x3448498905100e 0x1b743fa87db0f76)) (q (w 0x23c0ab501f91fe 0x204c7b38ad11c32 0x1f6c3dd901f115a 0x204e47f86dd0fea) (w 0x2b440ab808f1bc9 0x208c41981110b7e 0x1eec84a8813100a 0x23fc36e87f50fb6))) (q (q (w 0x424c44248138ad2 0x22b645a88531076 0x15a44098845128d 0x22ac41b88ad115e) (w 0x1fa436e816502da 0x21646d287f511fe 0x5ac07f80611c26 0x3fe03088591386)) (q (w 0x3a142f88e891619 0x258429e86b90556 0x3fe43b80fe9027 0x16fc41bcf171a3d) (w 0x21163fa87bb0c06 0x205a43bd021103d 0x408487348aba042 0x1fd43dd88771156)))) (q (q (q (w 0x8fc1c8885902da 0x1e4880815690ef 0x19cc46188171092 0x19f2339ce650ad2) (w 0x1eec33986031b86 0x1b743fa87e90fb6 0x5c1cb467391fe 0x181c2068b150a96)) (q (w 0x208429a849f093a 0x234c465883b1caa 0x1fd43dd867311ba 0x2412339c7fb0f36) (w 0x14d403c8c55182e 0x3a6c46688c51036 0x371475848ad91aa 0x22b43398251102e))) (q (q (w 0x1fd445887db092a 0xbd4238816502da 0x3aec3ba83d88ce7 0x2b3420681db0312) (w 0x89411381571a36 0x1eac4bc86dd0f82 0x1ff447f825100f2 0x14d4428881f15d6)) (q (w 0x2324468816502da 0x19cc46d88df11ae 0x216443b80ff0726 0x42c607817a87b3) (w 0x35dc47f86dd02ae 0x1dec18c831f02da 0x36aa1ecc85907b2 0x19ce155853d1cf2))))))) (q (q (q (q (q (q (w 0x1dd64628251102d 0x31ac72489450725 0x389a1ecc3d90ce6 0xd5a339c6410a6a) (w 0xbac064822b18b2 0xe4c4cd829d05da 0x3454043435787b2 0xd741ac805305c6)) (q (w 0x266c739816d03c6 0x78c458849501fe 0xbd418c831f02f6 0x2e6a3bdc3d906ae) (w 0x33436647c18742 0x1c840ab81590136 0x39cc02581dd00e2 0x7f40f18acd0b3a))) (q (q (w 0x399c0bd85350b7e 0x235c464883911a2 0xc7c3bd88db11be 0x1c243d583570632) (w 0x8641a086b515d6 0x1ffc6d541dd87b2 0x1ae41558c230462 0x369429e81dd1d0a)) (q (w 0x21dc1c941dd87b2 0x7760b581dc86af 0xf6671781bb1c95 0x1dee43d88c71091) (w 0x16fc43e8ad91095 0x1c240b2877b1bca 0x1fd43f487bb0d6a 0x190e321839690ef)))) (q (q (q (w 0x152c2e0840f001e 0x181c4828627162a 0x395441085351bca 0x21dc46e88d31196) (w 0x1fd43dd84710192 0x1f2481f87fb0f36 0x395471f48ad95d6 0x22be46e88d31196)) (q (w 0xa7c4568e25185d 0x9b411f80ff050a 0xe9214fc1dd1336 0x33bc2a583b90ee2) (w 0x21fc29a891500ea 0x235446688c51036 0x2b8448287fb0f36 0x22b443b88ae915b))) (q (q (w 0xbb417580c902fa 0xd5c1368471053e 0x3fc11f87fb0f36 0x9b61c988a503ba) (w 0x59418a83711fa1 0x1fa432088cf1102 0x1f6c33e88b1092a 0x422c248429f8fea)) (q (w 0x2c540b283a11fa2 0x237446988850a6a 0x3fc2b4867d053e 0x1fd43ed86b50e12) (w 0x22c424a87fb0f36 0xa7e13682f503ba 0x1fd43f481650ef5 0x171427687f886af))))) (q (q (q (q (w 0xa2c0b28801109a 0x40fc43f867d093a 0x236474d88cd106a 0x7f41ab829f11aa) (w 0x22c43ed87c902f6 0xbd40ee87f515d6 0x9b418f83210632 0x3adc5aa426d914a)) (q (w 0xa7e35086a50c7e 0xd5e2df8cc71bc9 0x5940648ad910a5 0x263c111817d05e2) (w 0x5b4410449d8e12 0x221485f849d04a2 0x29040b68844893b 0x15a424e835702da))) (q (q (w 0x12763fa87bb0d6a 0x34dc1768fb31181 0x221429e899b0542 0x13b635a87090726) (w 0x34dc1768fb31171 0x21f429e899b0542 0x21160b2884a8ef7 0x13b41ab877b0725)) (q (w 0x1c243dd849d10b2 0x77407f86b50fea 0xdbc657435784da 0x22da1b7c1d90e3a) (w 0xa8469b82ed1f66 0x8fc1b788591336 0x21221b7c7090c3e 0xdbc1c9449d82ca)))) (q (q (q (w 0x1fd44f187af0fd2 0x21ec4618f210d6a 0x14f407f83571196 0x22da1abc26d03ba) (w 0x33a427486a11d7e 0x764657436f86e2 0xbb47d988ba89db 0x14f44cd82a11a6e)) (q (w 0x594426471d90fe 0x216427683710ef7 0x233446c823f0e3a 0xe4c43f86b50e12) (w 0x9b40ee80ff06ae 0x108c64c848c86af 0x18fc75b8879177a 0x1efc3c288f70cfa))) (q (q (w 0x25346f284950f76 0x13b62df856905ea 0x13ae32584eb0d3d 0x132a38ec40d2031) (w 0x1dac43c811307a6 0x18fc34e849f1d6e 0x1e1447b867d0d02 0x1c7430087bb0f7e)) (q (w 0x16fc1be81730dae 0x13ac14f84ed04ba 0x5b40b2880d107e 0x209c2df856905ea) (w 0xc640bd81fd0642 0x9b429e80ff063e 0x5ca14fc1dd06ae 0x5b4406825d0e3a)))))) (q (q (q (q (q (w 0x180433e864b0c9a 0x1fbc4f188f70c06 0x5ec0fe829f0fe2 0xc7c18c82f503ba) (w 0x9762df856906ae 0x211c403808f1275 0xc540b6816506e2 0x18fc75b849515a2)) (q (w 0x1f6c3f486030cfa 0x1fd486789e30e12 0x16fc12e8f210d6a 0xbd4136853d01fe) (w 0x3ea047c56906ae 0x48c6b6837109d2 0x3adc45c81651096 0x1bf43ed867d0c7e))) (q (q (w 0x1ad43fa90cf0e12 0x3fc047887d1066 0xbd413681dd0a7a 0x229c2b483570642) (w 0x1fa41b7849c811f 0x21ec46185bf0fea 0x14f407f808f1196 0x250a047c26d03ba)) (q (w 0x2bb207dceb7087a 0x22ec27481190b2e 0x233446c837101f6 0x2bac4dd87f50fd2) (w 0xd5c047887f0ef6 0x9b40ee853d01fe 0x1a8475f8e9c811f 0x594428837119d2)))) (q (q (q (w 0x220c07f87f50fd2 0x237c46b88d10b7e 0x77429e826d011e 0x3ee83f83d8811f) (w 0x421c0ab425d8726 0x1ad43848d771a3e 0x3694136c85902da 0x228a14fc08f03ba)) (q (w 0x3d2c40b43158c82 0xc5433e856913be 0x1f6c35a870902da 0xbd404787a90fea) (w 0x229c450829f03ba 0x10f40858b08853f 0x241478281570192 0x1ad4384816d1aee))) (q (q (w 0x369442c80ff10ea 0x23e0ee808f053e 0x5ea0eec1771f8d 0xa7e07582f10376) (w 0x23e4528165011d 0x20646e29101100d 0x249c1124315903a 0x55c085831504a2)) (q (w 0x1fd44c787090fd2 0x229c0b68d770d6a 0x22840478b1f10b2 0xc7c8768e2c862b) (w 0x150418a90970bee 0x1c1a18ac08f163e 0xc5618a885902da 0xc52190c31f2045))))) (q (q (q (q (w 0x2218ac08f1386 0x3bc076817b1e86 0x17dc85c8e891cf2 0xd5e58f86b90556) (w 0xa1445c84e916e9 0xdc40888f0113d2 0x210c782870112d6 0xdf61b88b5086df)) (q (w 0x23c18a835704d9 0x1e44a8426d81fe 0x4440b6882104a2 0x23644428853217e) (w 0x18d42ac8492893b 0x10f4856894305c6 0x2c7c35c8d7706de 0x2164136816d10ea))) (q (q (w 0x3fc047831506ae 0xd5c58f8859093a 0x270c07f808f062a 0xe7a047c165011e) (w 0x23c452426d97ce 0xc563758858811f 0x190455a84951831 0x43a4081861c86af)) (q (w 0x3fc4584835d0862 0x3240858dad06ae 0xe446bb890502ae 0xc5417a8319063e) (w 0x2bac3e488ff0dba 0xc5604780ff10b2 0x18ac62a8645052d 0x1b4c58487370846)))) (q (q (q (w 0x26c066810b021e 0x1e448281570192 0x20ec4108e1d0a6a 0x234c465885311ba) (w 0x2bac36e87c9062a 0xb440b5885911fe 0x23c07f89610682 0x20da18ac16d02ca)) (q (w 0x1f2432086270a6a 0xdf4440435795d6 0x8fc4558357109e 0x284c58682850726) (w 0xd5e42c86b50dbe 0x125485480c92189 0xdbe47f86dd156a 0x213c4409079119d))) (q (q (w 0xd5c17a836f093b 0x59442c86b50dbe 0x419c410435782da 0x5b41ab888510a6) (w 0x216447f86dd02ca 0xc5404780ff12c2 0x31543248296862b 0x234421185350c56)) (q (w 0x1b4c4b087371612 0x42c088810f117e 0x346c06480cb019a 0x1b743e4890502ae) (w 0x207c47f8aeb00f2 0x5ac0b688511072 0x23c07f82d102ca 0x232442e88db11be)))))))))) (q (q (q (q (q (q (w 0x43e0478b63062a 0x21e441f8cdf1019 0xc546bb8f04862b 0x5b41abc8ff0dba) (w 0x127e5528b3686df 0xdbc275c43d0cd6 0x216407f89610a7a 0x594087808f1026)) (q (w 0x23c69e808f16c6 0x3fe0308858811f 0xd641718ec721b1 0x5d41c985e521d2) (w 0x3f46538d8d1dc2 0x42947f0410f9cf2 0x19a41c890db0192 0x13b604780ff021e))) (q (q (w 0x19361c98e411df9 0x3fc087866909da 0x435c35c44ed811e 0x431a276c08f09da) (w 0x39fc746817b0632 0x16486581f88d3b 0xaac497853d06b6 0x23c276869d12c2)) (q (w 0x3a7c5ca82e889db 0x3a5c770835b0722 0x23c276826904c6 0x4e427990d485d3) (w 0x3bec739805302ca 0x36340bd80fd21d2 0xba41c98e41063e 0x26b207ec4ed011e)))) (q (q (q (w 0x3f43348ca104d2 0x390a07ec08f09da 0xba673f826f1a52 0x8c40f18b1702f5) (w 0xaac497853d17b6 0xba407e8da50d72 0x3ea07ec08f09da 0x406a07dc39102da)) (q (w 0x1932174c0c902ca 0x3f463c866901f6 0x13cc33540fb811e 0x13cc2d184ed887a) (w 0x31e40b2816d06ae 0x1ae407e885900c2 0x8da07dc08f01f6 0x2f0c1d241fb83f6))) (q (q (w 0x5ac0b2908e86af 0x29fc2a745a381fa 0x124421183a10c56 0x38ac0bd454f891a) (w 0x18fc7158dce8c9b 0x2294867891b05ea 0x23c07d8da5113a 0x19ae07e88748cd3)) (q (w 0x112c4ed80b71271 0x12342488e570742 0x1aba34ecd6d0192 0x102c30086eb8b7a) (w 0x278c34e84f30a62 0x1fec3fe86dd0f36 0x5942b4866b11fe 0x168c334849502da))))) (q (q (q (q (w 0x3242a7466b811e 0x1fec57087c90f36 0x214429a811115d6 0x19ac46d88d11106) (w 0x168c6d280fd113a 0x19a424a816501f6 0x8d44aa8dce8a9f 0xbc417983910eaa)) (q (w 0x12441d089db02fa 0x3c140648071091a 0x1fec36e879b1ada 0x369424a887511fe) (w 0x13b444e88a5011e 0x3f40b286690a9e 0x3ec2d18da50a7a 0x355a07dc8a1011e))) (q (q (w 0xba642c806105d2 0x23fc36e8f050629 0x13b40b68d7702ca 0x258429e816505d2) (w 0x216407d808f00c2 0x18607d8d3d01fa 0x1ae4311810f01fd 0x5940478061163e)) (q (w 0x357c841895081f7 0x2dfc24940fd9aee 0x137c26d855900b6 0x3fe21e84f309da) (w 0x5b40b281d901f9 0x3ec42c8875113e 0x1844e18061163e 0xd62030c06116c6)))) (q (q (q (w 0x3ee74b82eb0456 0x26aa07ec2ad1dc9 0x360411142e981da 0x308c1188ad68a9f) (w 0x2f45248e851b56 0x315c6d545a38556 0x188e1558ae70a7a 0x19a61558917142d)) (q (w 0x19ae09a81f506b9 0x1a7615480ed1309 0x1c1e17980b7185d 0x1cde1ae81e92069) (w 0x24c23bdd08d06b5 0x2b400447bf91e6 0x17d40f98f509027 0x217627f84de906f))) (q (q (w 0x393243bc9490761 0x2206225839b08ba 0x4082455c1cf1a41 0x22b6126900105ea) (w 0x3eda457d09b15c1 0x245444748c78852 0x228a46ac88d1126 0x220469849179952)) (q (w 0x249e1888fe29103 0x18f249ccb5f073d 0x7da4a1c2ad14c2 0x64c11b49459d1a) (w 0x223a4a3c5f104d6 0x33643bd494d92c2 0x42fc52188d28ef7 0x2c6246ec8cb11ba)))))) (q (q (q (q (q (w 0x29846a24985816e 0xefc1e181089357 0x188e3118008877f 0x35124d6c1ff0531) (w 0x2cc75a4a418be2 0x14442548c329487 0xfa40164a4992fa 0x31945888dee805b)) (q (w 0x29862888dfd073e 0x124426984310752 0x3bc254848d1d72 0x2b46524851112fa) (w 0x1de458349cf939e 0x112c52b84610d72 0xea481d8a171b16 0x12a424684910052))) (q (q (w 0x292456889cf01de 0x39ba3bcc0050a22 0xea41cf8c6309e2 0x12a424684910862) (w 0x1de4288897d01de 0x145628a889a8ef3 0x14ac1e747798ef2 0x29267428ec2939f)) (q (w 0x1aba568c5bf0fb9 0x11943378ae798ee 0x3adc25084a714ee 0x144421e8eb91a6e) (w 0x1082232c97d0ef2 0x14c421883a9082a 0x144453b8ac10922 0x3b1c6dc8d5c9613)))) (q (q (q (w 0x1abc63b83fb1cde 0x1de428884f31612 0x14f4232897d01de 0x12442188bf49613) (w 0x2c662888a7715fa 0x229c2df824f0fb9 0x125444f88a11b82 0x229c8418ad08fbb)) (q (w 0x5b444f88a11b82 0x1f7624a87dd110e 0x14443ee90c315f9 0x22743bc88a501de) (w 0x145848e3b10b2 0x14f4232897d01de 0x3a6c53e903e8fbb 0x37040314a7d8d66))) (q (q (w 0x1f6c3fb889f1146 0xa1417a8a7d144e 0x35740ce8db905e2 0x1de445280ef092a) (w 0x1d7c4434a7d913a 0xd5411a823f0722 0x29e42988e6f0816 0xbd445085691aba)) (q (w 0xa401182f305e2 0xe742788a7d0922 0x2c24452889d1632 0x1de435985110fba) (w 0x14f4232897d01de 0x23743de849c8ebf 0xa144b587ab0f92 0xe4411382ed0e52))))) (q (q (q (w 0xf441fd861d047e 0x5946bb81371cde 0x306c20988a502da 0x5f43af8b1909e2) (w 0x108c3bc81971b5a 0x14f42328c2f14ce 0x25f4288800501de 0x19040ec88ce893b)) (q (w 0x88c46e867f10ea 0x1d6c39389e711ee 0x187411f838f0eae 0x104c35983d107f6) (w 0x35dc4ad88108fbb 0x1f74737813702c6 0xe742788dfd092a 0x127444383130a22))) (q (w 0x12ac4158c1b114a 0x2c64278839d1bfa 0x65c6d6817d0ebe 0x1429e8465185e) (w 0x25f43bc851101de 0x49d90b2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(13,109962371203209),(22,5679582271037008922094170879959050),(23,82209907541635740163252238),(24,62870636635062723996123271),(28,128103306305670),(43,8781708622316568699019),(48,9150584965792367902814),(49,13651113095330943262770),(63,1697181528371671154694),(68,11678122127),(69,117659959230615),(71,76171477220687430374391902),(72,109412029908191688335450154),(73,2398310943704054120463),(83,127242468005662085500534803),(94,16040878255),(96,9335146994218279608473),(113,828762948696744074),(116,8523395679932774555783),(122,129207314825421),(123,114852565094406983399596124),(125,56524071293059089365827752),(126,1094492919300546707),(127,42041764584036814272331208955467849884),(128,17833685210871661313736710),(129,16174973137),(135,344406966300796463449908116071573580341422),(146,1824007880823758854),(147,9335110971469245931693),(148,842259452384067718),(149,120407060603014),(155,102265051635847),(184,911232676960712175905661231149),(185,222104838832168),(193,13208413748962376736809),(200,275403362341466700853890314268722080336439429663416360),(205,5111756551216299013700069774164103),(210,71939609680754869359984774),(212,69520023853914703256576147),(217,891425031574052344718489616454),(223,1094495120404332698),(238,8929061902373466005673),(251,76473450479738993033724076),(253,71939720181063231424790694),(266,138554573168781),(302,4908937404822917133951513866387600),(304,33851841631294956146851856),(310,69823657410009293121011916),(332,34456378341592113233592338),(333,34456525915544701768908806),(335,64986552030363142990430361),(351,921139219441970303187357958226),(370,4706091024657837519533771406647470),(372,8191340775807120760979),(390,4612077864033380966425),(394,86446239720617425618026543),(395,36269877760486248263516184),(397,8965959893570018287766),(400,8929264569304701395113),(405,106115288629401),(411,1121528812863299737),(413,9150449853405433594033),(419,91276150149420264703877134),(420,7505387856700126030729720984199195),(427,3173164278885084381190),(438,316950432457173936011221524522),(439,65893578449965043096993839),(443,15089729419808786939933),(446,1414199006430904349),(448,37478951172067865624117276),(459,3173218324833016274950),(479,7416487435122425118868),(482,1135044011537080521),(492,599232499111769452597506089134),(514,8154384215269987958920),(522,14228791441),(526,132505379938449),(553,921139219441970303187357696050),(557,10183021592041931055122),(562,8966135553747433087071),(567,4722789854223926706202),(574,9187577560622870315190),(590,579425459700697484262802251871),(591,9298276039463033086162),(593,136903762043084),(599,119311441690777),(602,136903761952921),(615,9335174031210683580598),(619,1085496717980573866),(625,8670960626972128403595),(629,41875712506513727203578876721913847964),(630,5132051336895465461074059339423900),(635,139103053766856),(636,121510733349021),(637,139103993290957),(638,76171182144862937690120394),(646,1139547611231355037),(649,34760233285634986286137366),(650,1785951),(651,391843957598208014),(679,11142698173774585741350),(683,128106460790951),(699,76171514204247570341306537),(712,5111781311226268831380319266767016),(715,517286689427102108695301729244003095109658),(721,76171477315288311585497263),(728,38689574254271261716135983),(730,1062978719843737770),(742,33853944816841031007174696),(743,37480722275684918531293224),(756,74962256325246109491724454),(775,9187577559523492823249),(785,5111781311830436381587432015020166),(801,299616854830424242736373227526),(806,869295895233290408),(808,7627107077052457967525339046019156),(809,162181455118376),(818,1121515068766748853),(819,1139545409590984885),(820,73450729886136376067539078),(821,129207314636939),(825,2596457950851484440261049218203698),(828,911162559004888571988586995760),(846,69521167570066619963170950),(852,626472924403076050965243756749),(858,28992077918),(867,14757976291497346990144),(868,213856219643910),(869,309521584070648513798452412464),(870,218254266155014),(871,126033542186047456325828627),(872,34456525915544702910005266),(873,222652312666118),(874,224851335921670),(875,224853617901608),(876,3449143),(877,37783101309046965024546833),(878,3514655),(879,3547451),(880,3121523),(881,2269453),(882,9150454355355390812312),(883,9187564045425672986807),(884,3481873),(885,16980344941),(886,1139547609419407541),(887,213308745809960),(888,216057524879400),(890,1121523864993988761),(891,3449113),(893,3416349),(894,3547421),(895,316946806048744545340161703950),(899,8929174493463661822102),(900,3547423),(901,218256548134952),(902,220455571390504),(903,3187043),(904,3187015),(905,120960977617050),(906,1949915),(907,3186987),(909,162179173138438),(910,1824019977129828369),(911,218258695880776),(914,2711851),(915,3383599),(917,166582320021518),(919,91580853747288713860874288),(920,9335174029561080512725),(921,3186995),(923,842273746907775115),(924,3383607),(926,15532703475857474396182),(929,3547447),(930,1004405532986228875),(931,386275075358347699330218319898),(932,8486502191235465887944),(933,4503239691824098032424754027577386),(935,4612231017210527318076),(938,136355885244595),(940,3121473),(943,72544183289052569653010527),(944,3318099),(945,3099395317538511470598),(946,222656742391880),(947,70428009639352165182554267),(948,157236001693722),(949,224306009833544),(950,1824024375511933004),(951,1842034374364004401),(953,3911088087781599674378),(954,8855473062466562695215),(956,136901479686239),(957,842273747377537158),(959,3449175),(960,3514711),(962,3383643),(963,2842911),(965,3514715),(967,5111781311226268831380321414504648),(968,8670969634171383144587),(969,5111781311226268831380321414512840),(970,4206317070396749398031),(972,3383655),(973,3449191),(974,31133455732197912253612054),(980,15772401710),(981,3416427),(983,3481963),(987,492749472607348385689250130003689879191592),(988,11585118278274758623261),(990,13651153631026661179442),(991,1950120765420929071),(992,999917878961037335),(993,837771247530205330),(995,102816753819802),(996,3416435),(997,3449203),(1004,7627097171416228316220263823319101),(1007,309521584107542002496432750657),(1010,11806492703664504242205),(1011,9003105606939157643476),(1013,38690238422652149052440636),(1014,8892402621749313249456),(1018,27717009502),(1019,3383667),(1020,4722929496601989464156),(1021,28186771550),(1022,28455207006),(1023,102816619602090),(1024,36573880323514957748928556),(1025,1053937981860438171),(1028,1080969473349263407),(1033,85222285721734),(1042,1116992773347090489),(1044,1116998270905163831),(1051,1058470171944280203),(1058,128655813328924),(1066,819750799357165583),(1067,119311240405195),(1069,1080959577744744497),(1070,9335052420824926757018),(1083,69521425950598736792174726),(1088,599232500440088165882096926854),(1109,1630433368712503394),(1110,6752084843411408281617),(1111,702631916922953750),(1112,41875712504042078660114793304267882552),(1123,111829881547431942942285874),(1130,4908922549542408554641803662852134),(1136,1094495120471548102),(1137,1360113478899417105),(1138,3383583),(1139,1292603466162077752),(1140,176477924704278),(1141,1292603466162077744),(1142,157236270161942),(1143,783720353071489158),(1144,12550594707),(1145,3547457),(1146,12550815771),(1147,3449209),(1148,1094503917638443206),(1149,3088687),(1150,13872496542763753201752),(1151,28723642462),(1152,23287824478),(1153,981886981938855958),(1154,70375052591118),(1155,4722911475605470642232),(1156,38690090808156164995727385),(1157,113643749955257344492838937),(1158,1697914241036337190),(1159,3099395317540793450536),(1160,4722911482202540408888),(1161,3481959),(1162,38689869460746878073749542),(1163,12618662867560842321942),(1164,100617260703894),(1165,4464634545523806421080),(1166,74962256325246109491986630),(1167,8966117539901095993546),(1168,76171219038350535755694252),(1169,1058448728514674830),(1170,11142297321521979711530),(1171,11806492734451232350225),(1172,76171477315286115515064503),(1173,309519165923712734181814820878),(1174,12550750235),(1175,133603213631658),(1176,1441214007528063023),(1177,2482463),(1178,8855139778499468304443),(1179,792347517355773034457530327096),(1180,626472622171621152805172674760),(1181,157236270161934),(1182,11142315338119512449038),(1183,1094477525801844870),(1184,11437526296992653131814),(1185,8966153571994233585811),(1186,626472622208528154501192302766),(1187,1085468127255675049),(1188,999917328803635350),(1189,316949224232551299505336025136),(1190,1085489568872742976),(1191,1062978716488294539),(1192,3468204084480851525646),(1193,837771247731761298),(1194,139104596893867),(1195,4611978784841981575194),(1196,1139543212648366288),(1198,3468204084480583057422),(1199,1139547611231568050),(1200,16175161566),(1201,9335137999664885547210),(1202,38689094508320955268513809),(1203,1121530463808848073),(1204,10589007627788311298108),(1205,3416379),(1206,2580767),(1207,549711876443407393187007512634),(1208,102814874558598),(1209,4612208486017445404701),(1210,1121522765482574024),(1211,16980353224),(1212,3481903),(1213,1396217599444312102),(1214,1753183),(1215,1292563883072208918),(1216,2810143),(1217,1292580925569687590),(1218,116010826260627),(1219,4722875441308947120175),(1220,576512433712496688),(1221,4722789847075960176654),(1222,38689426680315922522431502),(1223,3547439),(1224,1697883450952171534),(1225,1040432131183337622),(1226,9335052420824927125704),(1227,3416445),(1228,9187573042176412975271),(1229,106114953126063),(1230,213310893555784),(1231,8892402622846677098663),(1232,1139547611231617208),(1233,1949911),(1234,601708682750001224707623805102),(1235,12550815883),(1236,842269349062525062),(1237,599232500034115663481835536518),(1238,282266651374322594358569009170),(1239,1062978718233223343),(1240,132504104665263),(1241,34758794281953105021190166),(1242,1139547611231699122),(1243,12549775387),(1244,1094504467595583658),(1245,3416411),(1246,2842967),(1247,136352327803005),(1248,9335174030110299455672),(1249,15503966383),(1250,238046012424206),(1251,139104395960529),(1252,1139547611231748312),(1253,136352327802993),(1254,9187528005075795230806),(1255,8560284660081580621960),(1256,1044962120432017583),(1257,1040432130981970062),(1258,8929260079443331440723),(1259,1134992872366907451),(1260,8486340029205837258813),(1261,13208413754460270542886),(1262,74962293218737005958398120),(1263,1035930179346415643),(1264,1085498366644265136),(1265,3481969),(1266,1135039063399211180),(1267,3383659),(1268,94905289007684416478355482),(1269,1116994424628682904),(1270,11806492703664302841873),(1271,1400682712608161842),(1272,7084382987553988771984),(1273,1035929631336022183),(1274,4612208486566060326968),(1275,8486484158686758821927),(1276,5050894460773731803735194545209366),(1277,12550750259),(1278,12549775403),(1279,69955552220664109067963232467118645286),(1280,1918659564040838266886),(1281,32340684347767820887670790),(1282,299616552599090953313529299026),(1283,1670866251771428886),(1284,11142315338119445266446),(1285,9150639008432972570679),(1286,828762947891413043),(1287,309517350763951759375514943502),(1288,1085496717980688557),(1289,132504104665257),(1290,9150639005139001606187),(1291,1094477526070509718),(1292,13208332681418425950255),(1293,105561505374267),(1294,11585073225236054728730),(1295,1071985919098314891),(1296,1400683263504826418),(1297,1071985919098216587),(1298,11806461178466844139537),(1299,113643491664804369251631160),(1300,1139543212648317098),(1301,139104060407925),(1302,16980344949),(1303,11179303435947725226040),(1304,1117027414004408500),(1305,67103316034431699526033555),(1306,139102986346675),(1307,1071985919098724522),(1308,8191345281055680061587),(1309,2434173912501107104681488659439663),(1310,16980476021),(1311,1103514963975757970),(1312,4908939883424443857905881843908742),(1313,133605830647955),(1314,4612109392530448465962),(1315,1085497268072218825),(1316,76171477315281164759916679),(1317,138546586230899),(1318,13873000952519625211960),(1319,1080943079768596527),(1320,14020088508102268911676),(1321,76473745663672971553325268),(1322,1949791),(1323,136903963369680),(1324,13577366650333239574576),(1325,1094495120403939478),(1326,129207314784410),(1327,1121528814138884313),(1328,616567288062699246550733357151),(1329,76171292834334579537576138),(1330,7084252354570109820987),(1332,121510599164104),(1333,8191327264455261339783),(1334,8191327264458147061907),(1335,999917328870744214),(1336,999919527894032538),(1337,74962293218737005958660296),(1338,134704738697353),(1339,14564384972),(1341,16711885004),(1343,100615380688935),(1344,1116998273120706712),(1345,316950433453550335714759475250),(1346,121510196502728),(1347,9298280542513307254996),(1348,14832853192),(1349,1040432681274703918),(1350,8634112159971199967296),(1351,8356969316130658788217708012601392),(1352,136903694032953),(1353,7084382990303103352984),(1354,9187577558973267247304),(1355,1914056233065988110),(1356,1094477526070542490),(1357,1139543212648243404),(1358,8855486591412219510928),(1359,95667175825457),(1360,119311374540934),(1361,8966117539351138853014),(1362,133605831188693),(1363,8966135555399117086874),(1364,16980541659),(1365,136905573990569),(1366,819734300642893839),(1367,157236001456153),(1368,1094498968359362743),(1369,27506272503542194532073478),(1370,4612231017210527285304),(1371,4722789871818260496410),(1372,1099011915513651410),(1373,1292566082363932698),(1374,594281947880267333963476230187),(1375,1121518367436062870),(1376,8634076146574324023500),(1377,3468240117676453838862),(1378,1441220604597829661),(1379,116011027546259),(1380,1080985970856861853),(1381,1135037413930541228),(1382,13356005721448725102666),(1383,9187564047074940551344),(1385,7626978365444732941555844298317849),(1386,76171219038350535756062928),(1387,134702725243050),(1388,1288081174434127894),(1389,3911052058430999183366),(1390,1099011914909311159),(1391,133604756594739),(1392,70375052623894),(1393,1292563883072307222),(1394,1396217593001820182),(1395,9335052421375286984909),(1396,73148720008353628869181578),(1397,27918336094),(1398,4722789854223926640666),(1399,25569525854),(1400,576512435457318934),(1401,837765199746654355),(1402,4722789853673566847002),(1403,316949224343254284145827381304),(1404,1950127362490695709),(1405,4722789852024635015190),(1406,999917878962176135),(1407,11806699912682703167548),(1408,139104932995265),(1409,8486502191785355919560),(1410,999917328870719577),(1411,9187577558973267239112),(1413,623996742240588306150480822446),(1414,8486331036855090659496),(1415,3468402267056395993102),(1416,130307027828941),(1417,1067475171974742216),(1418,13208413754460270772294),(1419,869295345343209638),(1420,8080642290364921733215),(1421,9187550532427432263849),(1422,1121529913046130869),(1423,15772475614),(1424,1396163716999209010),(1425,8966176093294126874824),(1426,8781695141208057888968),(1427,1121530463808970968),(1428,1121523865061335251),(1429,76473745663681218024734920),(1430,11585037213481465954351),(1431,1080992019110232231),(1432,5111783787408652625982233968566452),(1433,1121529911972389045),(1434,1558296054712582203),(1435,9298276039463033012434),(1436,136905574047928),(1437,1121530461929537689),(1438,74962293209729256948105416),(1439,8781713157805590659276),(1440,139104530301141),(1441,12765845008632473411666),(1442,1121528814205984976),(1443,11806425149669825175577),(1444,101167352135815),(1445,1121530462130938039),(1446,13651113095329869389874),(1447,70374582861849),(1449,1414166021082071069),(1451,132504104632497),(1452,36573289955642605348159528),(1453,1950141655537868850),(1454,1288079527045947421),(1456,133605831123122),(1457,16175128798),(1458,76171219038350535755956428),(1459,1842129483595890698),(1460,1842040971433844776),(1461,9187573055923462799573),(1462,544987236320862256),(1463,119861331779735),(1464,616559428347343398083389521968),(1465,1949913),(1466,69290938346567771454956415572857290778),(1467,1071984270166769703),(1468,1288079527045734425),(1469,76171514199766513923891408),(1470,12953452601),(1471,118209782145162),(1472,999920078252826651),(1473,133603213631642),(1474,8191345281055680241869),(1475,1121529912576630989),(1476,8523395679382683172999),(1477,1121529914053157077),(1478,4969712802281476021418593589100570),(1479,37783396492986990186438681),(1480,136902151184556),(1481,576512433712496696),(1483,32038452888361113923944458),(1484,8966180598543021744346),(1486,1071959527463968938),(1487,1666466560019808338),(1488,75264524642109965081100456),(1489,1544798451580813394),(1490,8486466127797655748697),(1491,8892330561406966055112),(1492,69521425968616984666611912),(1493,62476251402708055010567876863376916520),(1494,1666430276203339874),(1495,15975443367817631907869),(1496,12618117945200271351833),(1497,1139547609688015048),(1498,1139547610761887957),(1499,157240565358647),(1500,7018263433530847710261102024286234),(1501,563001634830377008),(1502,1558314196654506013),(1503,3039579),(1504,139102986576077),(1506,37480832969660159670714408),(1507,114852675792886373922201692),(1508,73148203422957272563351750),(1509,9187550532427432255689),(1510,76473450479736795956920521),(1511,1085498367919333552),(1512,76171477315286115515269330),(1513,623988883226573580687424192667),(1514,1094504467595583690),(1515,1139544311555875029),(1516,8191327264457341984921),(1518,15906463915),(1519,1085496717980950733),(1520,8523395679382683443335),(1521,1630361895557636173),(1522,36271648864101102147436584),(1524,15973703895),(1525,76473487400253688167137481),(1526,8670969634721742938251),(1527,1071983720075436198),(1528,74962367014719950362837190),(1529,8523395679932774531207),(1531,8892402627796627038377),(1532,1139544311555645621),(1533,626471110903657165626373988556),(1534,1855553419583356976),(1535,102815746990219),(1536,129205166907531),(1537,73148203431966121018425546),(1538,14161502355),(1539,1089988771796639931),(1540,8633918497494803005611),(1541,7708107968796173888456230609363004),(1542,623994324130717185556325417147),(1544,8929224050653896777929),(1545,73148535482366097423524041),(1546,1135039612953878729),(1549,139104395952333),(1550,599233709365912283561411625098),(1551,599233709365916789913845137612),(1552,1121529362820833482),(1553,1094477526137757862),(1554,76472675234545006568734776),(1555,8191327264457543041159),(1556,136902151168176),(1557,71939646596776408078729384),(1558,1139544862318362829),(1559,8929061901822569136274),(1560,1121528814004502732),(1561,8523395679932774801543),(1562,8781695141208057913558),(1563,9298280542513307295960),(1564,9298280542513911234761),(1565,69521425977624183921279176),(1566,1085496718383546573),(1567,1121523865061171353),(1568,11806492736650255753272),(1569,1441220604597854256),(1570,1139547610493149365),(1571,139103993299117),(1572,139104932823221),(1573,139103993299149),(1574,1089973926376145066),(1575,73148830697834615089316020),(1576,1090000867967975594),(1577,9335174016363987919017),(1578,4722888963654916227154),(1581,1121523865061089449),(1582,1121523315305275561),(1583,9335174030111171870889),(1584,1139543212782157992),(1585,136903627743435),(1586,623997044361407791259610415304),(1587,1139543212648366292),(1588,8929206035155875692742),(1589,1094503914618151085),(1590,616566079210716153310124294297),(1591,1094498968963309715),(1592,9335174031210750632136),(1593,1085495067303846033),(1594,1288081174165667865),(1595,1067475172176052429),(1597,1441220608355999797),(1598,139104597450925),(1599,8486484144393913065499),(1600,76473745663680668939780273),(1601,71939757254709658328088714),(1602,139104597401773),(1603,1121530462131069129),(1604,134702725243034),(1605,139103993233608),(1606,157236001693710),(1607,1094502817254269082),(1608,8966117537701804040339),(1609,1121529913046376658),(1610,1121529913046393045),(1611,616567590404861637347895853268),(1613,1094477525197996179),(1614,17531416866987303042629638),(1615,74962256325246109492125894),(1617,1666466560019677234),(1618,1121523315305160857),(1619,76473708765688922161709228),(1620,12618090910408166268950),(1621,1094477524124123270),(1622,5050921700294099916831578119569564),(1624,9335174027911947329752),(1625,1139547609419415733),(1626,1121530463204679852),(1627,139104932831449),(1628,1139544861915709645),(1629,3468240117676453863438),(1630,139104530170037),(1631,139104530301109),(1632,1121523865061171377),(1633,1121523865061171369),(1634,1139544862251368625),(1635,12953518129),(1636,1135041812513890484),(1637,76171514204269013099806900),(1638,1630397080600928354),(1639,104575551798932480008347677),(1640,74055672631994578025996458),(1641,1080994218401956011),(1642,116009685147786),(1643,32038674276311596202786826),(1644,102816082509963),(1645,118210788794518),(1646,4722789856972705759261),(1647,1288079524361379857),(1648,1058448728716075162),(1649,94018647244934),(1650,1094503917571096746),(1651,8154384218563153469494),(1652,114852675792881974466011165),(1653,1071953480081825807),(1654,11437499272096421175318),(1656,14020966716625669070901),(1657,1747432393037717551),(1658,1824007880018452495),(1659,14832697501),(1660,999917878492332189),(1661,11806492703664504217625),(1662,1819489987075645487),(1663,16980476117),(1664,133605831155925),(1665,8781442908838572466311),(1666,1094503917571219669),(1667,8781695141208057569449),(1668,133603213615274),(1669,8670987650769452613770),(1670,133603213394067),(1671,139102986313901),(1672,1049465169229701263),(1673,1121529913046163637),(1675,12550750355),(1676,11142342353119804006414),(1677,157236269916174),(1678,9335052420824927109274),(1681,1121523865061097589),(1682,1103514961828012178),(1683,15201184540224685473840),(1684,9335169526511208620205),(1685,98416425255046),(1686,8966135548799832473746),(1687,8486502191235264069775),(1688,8486502191235264069766),(1689,69521425968616430548181126),(1690,1094498968963571890),(1691,1094498968963571893),(1692,18438037404183536125165574),(1693,73450582456316567458594962),(1694,16175055023),(1695,579423041886100376784995565706),(1696,1040432681274695830),(1697,1040449725651321031),(1698,599232499111764944048062873734),(1699,31131758528153741401669642),(1700,13651113095330943262802),(1701,8855274904080005603375),(1702,111829918476942290041921591),(1703,164380478373928),(1704,1878064824006098994),(1705,4722789847626051567654),(1706,11437499272096421175334),(1708,132504104665261),(1709,1049460773398061206),(1710,1080992568865833055),(1711,12483526683),(1712,1071983720074961031),(1713,16175128671),(1714,1139547611231699154),(1715,9187564047074940698790),(1716,139102986543277),(1717,8634058074443668545626),(1718,10552519480648845975574),(1719,9335174031210079281335),(1720,9187564047075276095689),(1721,3468199578132176617486),(1722,164378196393990),(1723,9664061455),(1724,1121528814339956912),(1725,1080966175620202523),(1726,17531121683048928624328710),(1727,16711884895),(1728,105560699969583),(1729,1540279456911474743),(1730,55012618834602977764950150),(1731,8818534579561804955823),(1732,1071959527463968941),(1733,133055739748507),(1734,1139547061408858292),(1735,842272098110234792),(1736,824256600088977543),(1737,5111781311830768621140243849298070),(1738,1085464278964977830),(1739,8781690634858845749382),(1740,8966189605742276296870),(1741,995415378779332754),(1742,9335151511013455913098),(1743,9335124487216131694765),(1744,1139539913509036205),(1745,102815948292142),(1746,15772401839),(1747,102816753819818),(1748,55919534564749182701256838),(1749,9298276039463032750258),(1750,74961998034795331998515350),(1751,1085498367650988208),(1752,616567590146589204267715207318),(1753,106114751733806),(1754,73450730043779953600913542),(1755,8634076146023963771018),(1756,968374537145409671),(1757,8670987648018593210506),(1758,1058473471284658342),(1759,8929066406522781909138),(1760,138554706436213),(1763,1139544862318518449),(1764,16175194339),(1765,139104933011692),(1766,8486321992267675230262),(1767,1139544862251368620),(1768,76473561182699992212930731),(1769,8781483441785578791054),(1770,1135028616763613340),(1771,122609775304850),(1772,67103352950441142543122578),(1773,1071953480082710663),(1774,1085496717980590253),(1775,623997044361407791257462661287),(1776,102816283975819),(1777,134702725259445),(1778,13577348635934797389872),(1779,111225640025577860217970735),(1780,115462009700447),(1781,139104396075228),(1782,9187564045973885362352),(1783,16980476104),(1784,1121528814205984944),(1785,1053963273782313164),(1786,914332989407846546),(1787,74962293209714411527602344),(1788,139104932954293),(1789,136902151110825),(1790,1085489570752692436),(1791,16175194158),(1792,139104597450987),(1793,4908912643605202259445476209877192),(1794,131957033476281),(1795,13355929156955920621615),(1796,1094503917571219657),(1797,8043744303020015943879),(1798,56221839824645732097507474),(1799,596759038692839543301761269936),(1800,1121524415823773900),(1802,9150404799260976144438),(1803,1121523865061171383),(1805,134704335896755),(1807,623997044361407792359524728976),(1808,1103483076057931942),(1809,9039854957905986379926),(1810,122057670385831),(1811,316950433269082905973854011442),(1812,8597218688323234226386),(1813,106115221545133),(1815,8929061902373466046630),(1816,132505177284623),(1817,1071984816164249742),(1818,76171514199768713148104873),(1819,9187478466036227449016),(1820,121510733488343),(1821,73146875099735434166681735),(1822,623977999130502730810137182237),(1823,13208386729564038815782),(1824,106115154485424),(1826,1121530461325631671),(1827,869296445190406312),(1829,599232499111769452597506064552),(1831,74962293209700666021634215),(1832,101167351849095),(1833,1949905),(1834,9298276032309361516649),(1835,1080985970655518864),(1836,14462490573459618586630),(1837,1103480874954039442),(1838,132506789331121),(1839,9187577559522485928113),(1840,76171514204269011489185942),(1841,76171182144862937689759914),(1844,126035239624317294332043293),(1845,74962440810696296556298390),(1846,132507124990128),(1847,120960977551514),(1848,102815746875531),(1850,1121528811319910573),(1851,1053945129088696492),(1852,1053945129424298158),(1853,16980476123),(1854,139104396075227),(1855,132504104657065),(1856,968375087236792473),(1857,16175161553),(1859,139104395952301),(1861,16175128791),(1862,1139547061408899245),(1863,121510599254173),(1864,5111761502371808746430327438917771),(1865,1085473625350766764),(1866,12550815787),(1867,842273747646120104),(1868,1135041812513841332),(1872,8117409651884519751819),(1873,106115221545129),(1874,136902151102633),(1875,981896331747737756),(1876,12618090910408166268953),(1877,9150548930945954291766),(1878,5111783788315420822729688700616904),(1879,4969792058857104899106426718453906),(1880,113643749955257346237980728),(1881,129205167063215),(1883,1099011914909573335),(1884,1094495120471548039),(1885,224852074258438),(1886,8191345281055143190685),(1888,7121285486199533084817),(1889,1094477526137757831),(1890,6899911046515666509959),(1891,9335169527059689398427),(1892,8191349782456284315798),(1893,103367622207080622914215958),(1894,5132063720527541468419681311613080),(1895,8154424767462272884882),(1896,626472622319213125292392915116),(1897,995407130629849244),(1898,136903225057464),(1899,1121515614361501830),(1900,9298262511619103187123),(1901,8781474434036232470663),(1902,1058470170803429546),(1903,8670987630975357599883),(1904,76473708765688922161709233),(1905,16322417233370934451429382),(1906,968375087236792467),(1907,1040432681274720431),(1908,8523238036351483216022),(1909,4929066279031579845472555744329754),(1910,16980533461),(1911,9187568552321285021865),(1912,9298280542513306992820),(1913,9298280542513239957673),(1914,136901614297260),(1915,76171366630310925731004551),(1916,1094495120404078731),(1917,102816082665619),(1919,126456051392551),(1921,119857236893723),(1922,10552519480648845975566),(1923,1139547611231748280),(1924,117659959230487),(1925,8633913996085943459883),(1926,837755298705260571),(1927,963872585039691799),(1928,3948013091778749390865),(1929,128655813328920),(1930,4665414768478992589989521761108015),(1932,9150620988537844391975),(1933,1094502817254269129),(1934,1094495120404390089),(1935,124809268355247),(1936,233104854622302),(1937,1396163716999208998),(1938,6125438744705404038538038238920710),(1939,10551960980966120595481),(1940,11806492730053185994799),(1941,11806492703664571342873),(1942,6899911046515666370695),(1943,11437247068317056942099),(1944,1558304301049856011),(1945,1121502422369714342),(1946,1121498024188764299),(1947,1292601818639646749),(1948,222654258888719),(1949,747786514375139103323181146126),(1950,136355549028417),(1951,109412398870107956040917039),(1952,837769598330101899),(1954,136901614207129),(1955,1099011913835569335),(1956,8191327264458147258515),(1958,10552519497144876122159),(1959,297140974715081595626671513649),(1961,10847144907794660253719),(1962,824257699600760999),(1963,102816284008587),(1964,62481180045575623294736281731837919280),(1965,6125540256393235927987932551790632),(1966,1914089222441812010),(1967,8523413698179507732623),(1968,213858971246598),(1969,1121530463808970936),(1970,136905573728409),(1972,1085498367919128721),(1973,1085466478122492072),(1974,15503581279),(1975,8892402629446632841386),(1976,8966135553199758000274),(1977,1396207697397170198),(1978,1121529914053157073),(1979,1121529912375124149),(1980,213858702778378),(1981,9335137999660925690013),(1982,1949917),(1983,1288077326143430681),(1984,139104933011676),(1985,38689869402176441069002778),(1986,13872496542763753201720),(1987,4612194976866689835055),(1988,891425031574052344718489354278),(1989,2176950012070290743302),(1990,767614100285683728870908674075),(1991,16624648692778191305195530),(1992,2176963526717933445159),(1993,128452980529038364334481425),(1994,3911169165217732329512),(1995,61479310120983581885907971940762877992),(1996,9335174031210683621558),(1997,139104597270728),(1998,11142099159290017587238),(1999,950361788171845811),(2000,1918673077040220094479),(2001,136905573802137),(2002,1089998668676251814),(2003,1292559484488859662),(2004,73451025250240728497700998),(2005,1071985917487882413),(2006,75264524673627467636146349),(2007,9187564047073665196177),(2008,132503232192657),(2010,139104060121269),(2012,626472924366146514227314466984),(2013,1139547611030438069),(2014,1139544311555612853),(2015,508958439301939247),(2016,1010267275345448851108805279782),(2017,7261399777570449922909246547361830),(2018,1085495617529675945),(2020,101167352037399),(2021,16980476061),(2022,5132066197012267425455825563115734),(2023,75264524651099022461124785),(2025,9150404801458388541468),(2026,102816082534539),(2027,19646963250823611354791942),(2028,130304678666394),(2029,4722929484506220609565),(2030,1071953479478657070),(2031,95664424280103),(2034,391843957598208026),(2035,85770296107069),(2036,842267148361449518),(2037,14314966166514163875880),(2038,9187573052623585460403),(2039,1121515067961442473),(2041,12214525975),(2042,102816216883354),(2043,869297544769151130),(2044,106114953125934),(2045,9187550532425552830630),(2046,136351656190009),(2047,9298262516566905512115),(2048,4722789856972504424465),(2049,100059920670745),(2050,9335174031209408135340),(2051,1080943082922696719),(2052,589329584920792334981152489639),(2053,8043483048054287196174),(2054,9150404794861318774800),(2055,9298239962829606625341),(2056,1080983767806246939),(2057,200662080110598),(2058,190771374563342),(2059,136904768684089),(2061,837755301188583446),(2062,6604510890821396422682),(2065,8929264565456276480169),(2066,4612109406824502353967),(2067,100616455241785),(2068,1121528813870317752),(2069,981902378725490711),(2070,235851351302158),(2071,616566985831122729758635704488),(2072,119857237680263),(2073,8670987650767372263578),(2075,134702188298408),(2076,9298275991627162460221),(2078,1121529912375050421),(2080,4464621024277013389359),(2081,623994324130717173461563048106),(2082,623997043402050974995499638963),(2083,1040455773703315625),(2084,6604614492306805293111),(2085,1121529912375025817),(2086,133603213615258),(2087,131957099831405),(2088,139104060399773),(2089,111829881506892948957519927),(2090,9003105606937009922230),(2091,11437823592292419944470),(2092,74962367014719950362878150),(2093,9335174030110903369933),(2094,1139543762806513837),(2095,98967926169768),(2096,128105185681579),(2097,108203104088588605979025455),(2098,9335142504910961410216),(2100,11437814554856864014358),(2101,8633945489401927565418),(2102,708172432675303137889026293807),(2103,7626800101776696917023053826572344),(2104,7626800101776549144912080545464376),(2105,1139544862251368629),(2106,15975916295805546651662),(2107,74055672591451736891768982),(2109,11142887365091176865806),(2110,8855491099955487432747),(2111,1080963428250927248),(2112,38690238436166247341867100),(2113,131951059410991),(2114,157240632500238),(2116,981887535050621074),(2118,842273747645841542),(2120,1288131758479573079),(2123,74962256293718160435437736),(2125,10469728283),(2126,138554573144173),(2128,73450139590326567721910424),(2131,69521425950599285541626006),(2133,9298276039463033053394),(2135,22747317941034843583733247583073621982705322623122),(2136,157244794028054),(2137,71032730740514020681687179),(2138,8117346601489736564875),(2143,9298212957725321977899),(2144,599232500034174211926862971030),(2148,5132051341428937266602425405735062),(2150,14631256091),(2151,38690090848697360352739384),(2152,106115221495975),(2153,8486371569801828384942),(2154,5132063721132004328706643934478509),(2155,5132051341127333068551268915929262),(2157,7121285486749557293206),(2158,76171219038350535688724649),(2159,8855504605810728960144),(2161,981886983817609243),(2164,130304208887976),(2167,12953198616),(2168,940906973449409311594649436220),(2169,8855306450726129352848),(2170,1053939631262097546),(2171,72846414577305448548253868)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574520,get4 s2574520 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574520 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc7c6fb85e302f5 0x3cb23eec3990722 0x3bc73c87dd1ab2 0x210c1bd86728fbb) (w 0x4c444f88a3114e 0x18742de83fb1cde 0xa7419f81c90386 0x1acc17982f1050a)) (q (w 0x221c2788c1b0826 0x4c40a648dd914a 0x31430e816f0422 0x3b1414e85e318e6) (w 0xe74077800505da 0xcfc0fc8da68423 0x65c6d682111502 0xc24e87dd11ba))) (q (q (w 0x227429e84650ef2 0x13c46fe84ab0826 0x25f40778b19073a 0x1d7c69e875f0a22) (w 0x381417842118a22 0x15042b285610bde 0x2f8461983ab087a 0x3bc28882110346)) (q (w 0x3d458c421192fa 0x28bc113433f887a 0x59444388090626 0x15a46bb882b092a) (w 0x21640be8cdb0922 0x58c44e88a1114a 0x3d409b8c2f2182 0x1acc2888b1914ba)))) (q (q (q (w 0x84419f8779000a 0x3142232c97d01de 0xd540bd849d8bba 0xbc41798319063e) (w 0x3b141aa849c8bbb 0x12723afc0ef05da 0x391c3af449d83d6 0x127452e85dd032e)) (q (w 0x25f4077833f07ba 0x12544a545dd8422 0xbd462885bd1622 0x144417982f106aa) (w 0x23ec11147dd8d66 0x369c24a81cf0d02 0x1d7c0bd849105ea 0x1f740be81970052))) (q (q (w 0x12742ee8887049e 0x228445288590ad2 0x2c6452e83dd113a 0x1de4359851108ca) (w 0x25f40778211067e 0x30bc0f88a3688cb 0x11940ce85f51632 0x84419f853f000a)) (q (w 0x2952232c97d01de 0x844232849d8bda 0xbbc77482b688cb 0x164c702817702ea) (w 0xeac6de84a712c2 0xcfc23281a31866 0x14444be80ef0422 0x84628a8779000a))))) (q (q (q (q (w 0xd82177ce3d107d 0x38dc1cf433f83de 0x13cc3498b3688cb 0x29c426f8aa714ee) (w 0x177621e8511191e 0x13c4277846509d5 0x16c09784db09da 0x34c417180090bba)) (q (w 0x1444637863d1562 0x27d2232c43d0422 0x221c177c2ef13ae 0x144471b8e1705ea) (w 0x5e42fa904289d7 0x18fc275866f1616 0x4bc3c88ef90c72 0x229c78d84e7037e))) (q (q (w 0x136c27984ef073e 0x844648800907c6 0x119429e80f514ee 0x13ae4be8511087a) (w 0xd3a276cd7702a1 0x5b443a888713ae 0x13cc0df810b09da 0x177621e851109b6)) (q (w 0x177442c85f50479 0x2c543cf87090dbe 0xb9c1718691114a 0x14cc27582850c5e) (w 0x1e4477c80c90742 0x3c6c0df812f00a6 0x13bc1cf88a1113a 0x324400483e309b6)))) (q (q (q (w 0x29dc24688e10422 0x10f4232853d01ea 0x2cba0dfc97d0a22 0x59470b8f331baa) (w 0x177632b8b0689d7 0x18f2348c0c50299 0x14523afc2ad0882 0x84400441bf837e)) (q (w 0x1f760768d328ef3 0x25f410885110ef2 0x108c58247798a2a 0x2c546a4867b0742) (w 0x1fbc3cc87f711ee 0x14d435985110fd2 0x2b9c53b48dd8ad2 0x23ee27985110902))) (q (q (w 0x1abc2f3817921a9 0x2f044a5c4f30a22 0x144447d895b8a62 0x4bc85a49f589e6) (w 0x316c0b780c502f6 0x28be0038e17188a 0x4bc15b8f3302dd 0xf7c3318e6f026a)) (q (w 0xf1c5d98b07165e 0x1cc452b8415145e 0x1c07589f51afe 0x6fc4be877909e6) (w 0x25c720816e93eb 0x64c117801b02f6 0x84452a89ab0e0e 0x12ac09a8053025e)))))) (q (q (q (q (q (w 0x101c58884011cde 0x1abc1cc83df0bca 0x27d469884f31296 0x6fc3bc82110a22) (w 0x21dc248401b92fa 0x27d400d8d7f14ae 0x25f4108851109e6 0x163401983ce8037)) (q (w 0xf3e1ec8392845f 0x136a1ecc8dd01ed 0x120453b858d87be 0x14d445144818a22) (w 0x18043dd89e7159a 0x352243bc6b30b7e 0x1eec26d87f70846 0x190443b860107a2))) (q (q (w 0x16fc35985110ad2 0x319243bc8a3113e 0x21dc45283c51752 0x227428885310816) (w 0x120446ec8a71142 0x6fc00d877912fa 0x22943208a0493eb 0x2374502c4950952)) (q (w 0x14444fa8d310846 0x229c450897d0422 0x227c0df88a30036 0x19041ec49f5913a) (w 0x1a7c3708d4887b3 0x79402f46e18d66 0x3cd4040817b00d2 0x18fc722868f02de)))) (q (q (q (w 0x13440758d5d0dc2 0x356c2c584231b16 0x16fc2888c371c52 0x13c41cf8a7709ea) (w 0xf6445284ef0ef2 0x6fc45189f509ce 0x228400d88a7113e 0x1f1200dc97d113a)) (q (w 0x22942b48601138a 0x10541e38a2f1aee 0x32407585310816 0x21644d58a77073e) (w 0x314476e85bd0bb2 0x39bc218810b00b2 0x14442798bed09b6 0x6fc29f82110d66))) (q (q (w 0x6c450889d07c6 0x2bda02fc97d0ef2 0x229417a85690c82 0xe7c0b783c52166) (w 0x2c44205841513ca 0x26ac07584810a62 0x1646288edd0b7a 0x136c7378431025e)) (q (w 0x844359851117da 0x228444e83e30a7e 0x17c45381bf1146 0x1a64be87790036) (w 0x221c17a816d04b9 0x278c47b8de70cfa 0x1acc34f87f10fde 0xf3a097c569037e))))) (q (q (q (q (w 0x8bc0b78177063e 0x8be18982ee83cb 0x13940b6848503c9 0x31441178059110e) (w 0x228444e812f0b7a 0xe7c53b84f509ce 0x20ac42c84ef09e2 0x14443358d4501d6)) (q (w 0x1a427e85f5000e 0x1904108853f07c6 0x229c0df88a3114a 0x25f43bc801b00be) (w 0x357c84186fe825f 0x4bc20584151aee 0x227435988a50ad2 0x216427a84ef1142))) (q (q (w 0x1c3358d450192 0xf8c03484fd0bea 0x6fc29f805f0ef2 0x42ba097c2110036) (w 0xa0404b41e58646 0x156027805503da 0x392c3e282f50f7d 0x3a442de81790c06)) (q (w 0x5bc127805518a2 0xf343b381e5110e 0x30dc1e285670b16 0x19ac6a280eb025e) (w 0x29dc1cf85f510b2 0x13c427784f509fa 0xf8c450805f00d2 0x84435985110036)))) (q (q (q (w 0x1c4be81bf0a7e 0x2aa200dc5150ef2 0x300a02ac1791462 0x108202fc39d07f6) (w 0x4d42704069878a 0x29dc6a2812f87be 0x1f7400485310902 0x11942f882110a22)) (q (w 0x25f428a801b1b92 0x27a44b68150837f 0x54642188751abe 0x8bc443816d1aee) (w 0x290406480eb1056 0x216410885110fba 0x19042f6889f0be2 0x372423288a3114e))) (q (q (w 0x7964be85150036 0x9ec4f8829f02dd 0x5ec2c48e7f0c3a 0x7a4565835b053a) (w 0x22940f2813506ba 0x13d453b839f1872 0x139c27984f109de 0x17c46e48465037e)) (q (w 0x1f74004801b0bda 0x844288897d0a2a 0xf041d841bf94aa 0x21d42748ce883cb) (w 0x2ea20f6c89b1086 0x144428a810314ee 0x6fc209841912fa 0x3fc6c9401b8036))))))) (q (q (q (q (q (q (w 0x3b409980b301fa 0x137c26d805b0012 0x6c1088511087a 0xc840bd40fd92fa) (w 0x17dc02a90f3021e 0x25f4298801b0be6 0x14440b280fd02da 0x420c507887481ff)) (q (w 0x35dc44f8d5f1086 0x10fc51c410f914e 0x6fe288812f0012 0x5940b680ff021d) (w 0x6c2fb88590be6 0x14442988a77037e 0x3f207fc21112fa 0x228c0c8843d12de))) (q (q (w 0x2aa445386410c96 0x1a0431f85750ae6 0x279c47b89e30cfe 0x1d5c3ad875d0e4e) (w 0x221c1278313071e 0x1254255882b01fe 0xb4435985110a62 0x12fc4be85430422)) (q (w 0x17dc42c88a51142 0x3f600d85f3113e 0x3fe0b6835b021d 0x3fc44383131261) (w 0x23cc3fb87bd050a 0x20ac07b87f30fd2 0x3ac45184231b16 0xe9c24888e10912)))) (q (q (q (w 0x6c288852b073e 0x139c44f88a112fa 0x229c27a84ef09e2 0x150448e40ff89e6) (w 0x29520c8c43d08fe 0x163456040fd81fa 0x17cc07f8858845f 0x180a07fc01b0bee)) (q (w 0x3fc52a425d849e 0x30da07ec8a501fa 0xe7c1d3858111c2 0x295c27984f109de) (w 0x25f400d80fd0952 0x413c0f640fd8a2a 0x7b66b1801a81ff 0xdf443a40fd81fa))) (q (q (w 0xf8c26d42819086 0xf1c2b0429f9582 0x89c210817d074e 0x1f1443a898f025e) (w 0x35dc12886051256 0x16fc21884151022 0x216444f8541045e 0x1ae44e180090be6)) (q (w 0x1acc288852f05d2 0x25f407e840b0036 0x7b445082110a2a 0x1bac30242ef914e) (w 0x2044128840b0d66 0x241178431082a 0x3f458f852f05d2 0x21640f688a10422))))) (q (q (q (q (w 0x25f428a82ef1386 0x1cda190c01b0a22 0x4bc09a894b18ba 0x1f144c7893d10ea) (w 0x20446bb82510642 0x241178431082a 0x84407e852f05d2 0x2c7c44f81ed1142)) (q (w 0x145417789c310b2 0xbbe00d851112fa 0xba2190cbc114ed 0x16c1fb800914ee) (w 0xbbc21e84df09b6 0x14544be80fd0a22 0x2c7c44f42118422 0x229442c82510d96))) (q (q (w 0xf141e389d11146 0xe7c40883a71e3a 0x13c427788a7082a 0x228410884e709e6) (w 0x6c288897d0a2a 0x6e0f680fd0816 0x2b469f40fd90c6 0xfdc26e41ed800e)) (q (w 0x12346ec80ad03da 0x7b64be801b0a22 0x18ac3e886df0501 0x5940b581ed0846) (w 0x14d443a80fd0522 0x2c1a0f6c52f113e 0x2044452863f0836 0xda436d86731c4e)))) (q (q (q (w 0x25f435981ed110e 0x102c43a80fd0522 0x227429a88a10b7e 0x33c67641ed913e) (w 0x24741d581bf10ea 0x1f8c3a18a77094e 0x12ac41583070cfe 0x1acc24a80fd12fa)) (q (w 0x1582108c8a50c82 0xeac174c56702fa 0x9440df8603044e 0x5b44088d77021e) (w 0x21645a3888702ca 0x263c4f182110bee 0x19fc3f187e111e6 0x1acc45386410b7e))) (q (q (w 0x20ac1838a77092a 0x3f4452897d0956 0x26ca108c8a1113e 0xbbe07e81d9019e) (w 0x4bc0fc8ec706b1 0x17dc42c82ef10ea 0x31dc27081910216 0x84402a86af07f6)) (q (w 0x228c44f85411ac6 0x20ac1838a77094e 0x229428885310956 0x15607e897d14ae) (w 0x18942998bdf193d 0x190433f87db0fee 0x3d4453842308fe 0x1acc02a85f31916)))))) (q (q (q (q (q (w 0x129c25084951146 0x12ac415830714ee 0x295c45285110a62 0x216202ac0fd12fa) (w 0x2c2d085f11406 0x136c0df83d10f1e 0xa44149842310ea 0x60c0318d490512)) (q (w 0x1f6c3cc89e70fee 0x306c45386410cfe 0x29dc25384950d66 0x14c4255882b060e) (w 0x25f452b88a50a22 0x228c44f853501fa 0x11441cb4191913a 0x21dc1ec8a05076a))) (q (q (w 0x5c53b83e908e2 0x1f6c3cc854b162a 0x20ac1838495144e 0x15a407e897d0956) (w 0x846451889f0a6a 0x18046a483b50c85 0x1abc6f485bd0846 0x5c10888a711f6)) (q (w 0x278c58a854b0742 0x1f6c3f087990fee 0x6444508569144e 0x228c359889f0a6a) (w 0x29dc1f4849508e2 0x14c4255882b060e 0x25f452b88a50a22 0x64602a889d01fa)))) (q (q (q (w 0x21640c380cf05b9 0x1f8c3a186b90bea 0x6445ef88a1144e 0xc1c02a889d0a7e) (w 0x12542558a771056 0x229407e85110a62 0x247202ac97d14ae 0x25f41cc81bf0756)) (q (w 0x108c54188a68323 0x100418384db0d5e 0x29dc452882b10ae 0x125425484ab0942) (w 0x228c4be86b30a22 0x2e146f9421181fa 0x270c42c42ef8a22 0x1b6c4438165021e))) (q (q (w 0x102c288869703da 0x204408188a1113e 0x25f41778431082a 0x14444ad410f8682) (w 0x1f246518aa883db 0x35dc128893d0e52 0xe5e07e82911022 0x41a21e6c39914c1)) (q (w 0xe7c4a48ed50192 0x18ac3e88743079a 0x21647b6889d0a6a 0x43c45381ed072e) (w 0x228c28882910422 0x1054211889f01fa 0xbbc21881031142 0x1f82087c05512fa))))) (q (q (q (q (w 0x17dc33f88591f26 0x227464f8641060e 0x281423f88a51056 0x1acc24a84a90956) (w 0x228421180fd12fa 0xe9c1e3855c872f 0x40c4be8191073e 0x8944fe86288323)) (q (w 0x1f143dd898f0fee 0x21646bb825114b2 0x229432081910bee 0x228420a88110816) (w 0x13b442c41918206 0x15943e285f70e12 0x94300810b0192 0x159c2708bf30756))) (q (q (w 0x1a470f83f7037e 0x16fc1cb88dd0322 0x228c35985110d2e 0x108c2a0889f0816) (w 0x105440881031142 0x1544be82ef0862 0x1aba0c8c10f10ea 0x3b520dfc5111622)) (q (w 0xe7c1d383c705ca 0x144452a85f7037e 0xc841e641bf92fa 0xd621cbc97d00aa) (w 0x6fc1cb86af19a6 0xc840f68c49056a 0x43c43a8191114e 0x40c21f85410036)))) (q (q (q (w 0x1544be82ef0862 0x263c6bb8d18821f 0x73c0f887e310b2 0x204462888750cfe) (w 0xa4432083071142 0x20ac08184150802 0x29dc1088857114a 0x125425484ab0942)) (q (w 0x3f4451897d0d66 0x204a0c8c10f00aa 0x12340dfc4df053e 0x104c081843115fa) (w 0x6fa0f6c97d0a22 0x144457e848d01ea 0x73c62841bf92fa 0x14441fb8b110e96))) (q (q (w 0x20ac0b588868423 0xa7e07e83070602 0x25221cbc0c905b5 0x1ef41cf87d116b6) (w 0x190428882910422 0x894397889c879b 0x1ae46bb82510be6 0x31444d781cf10b2)) (q (w 0x1acc28883f71622 0x19f21e7c8110816 0x9442b481871322 0x36f442c889d1aee) (w 0xef466a801f1246 0xf3c1cf8b19078e 0xf3443a8bed0012 0x1acc4528641053e)))))))) (q (q (q (q (q (q (q (w 0x228428880fd1146 0x204421f842303da 0x6440df8431082a 0xf3602a897d021e) (w 0xf341e28b1f18c9 0x6440f681bf0862 0x43c02a897d0a22 0x19147ca41918d2e)) (q (w 0x18ac0db82570ad2 0x1f2430286010c52 0x33b439f873b13c6 0xa7c2de89490192) (w 0x1acc45286af1916 0x14444be85950816 0x3f414884151022 0x28ac10842579146))) (q (q (w 0x2882108c5111622 0x1a2c17a8ced0c7e 0x25241e38ed50192 0xa4412b8211073e) (w 0x228407e88a30a22 0x6fc218842303da 0x1540c888a70642 0x1aba108c97d021e)) (q (w 0x61c11387271a4e 0x216444e8d7704a2 0x335400f89231b7a 0xe7c58c83c7077a) (w 0x21d45f684fb0012 0x10c420a88110422 0x7b40df88a1087e 0x43c0c888a70642)))) (q (q (q (w 0x1acc28880550816 0x376202ac0fd12fa 0x144426f848d015a 0x144458f410f8036) (w 0x15602a85148323 0xb6c00480c91711 0x18fc31c82850166 0x1eb43a188f70cfe)) (q (w 0x125435985110f62 0x3f4255882b060e 0x2b346b188a08167 0x136c02d83d10166) (w 0x144402a843d09be 0x123407280088167 0x14f40598eb9021e 0x2b041ce8b370a66))) (q (q (w 0x16c44f88a5114e 0x15421e84df09b6 0x2b02059c97d0a22 0x15421e80b315ce) (w 0x295a059c97d0a22 0x2cc4be843d05de 0x29dc0df40b380aa 0x2cc02a843d01ea)) (q (w 0x227202ac51512fa 0x18fc2c085bf0dc2 0x1a3c34988a10846 0xa7c4528c391c6e) (w 0x228c02a84e70a22 0x19f2059c2f5114e 0x1d0c47b82dd05d2 0x3dc06487f30fde))))) (q (q (q (q (w 0x30541d388a10922 0x15427386b30a22 0x229c320889f01fa 0x1e742f88fde81ef) (w 0x38a406483a116ca 0x13cc2888ec90912 0x1542788a7701fa 0x5b46bb410f913a)) (q (w 0x61c1138887037f 0x17c411f8859071e 0x19f42b38b650c3a 0x16f4479898f0fb6) (w 0x352437087d10fee 0xf64450810f0846 0x13c407e84e70d66 0x15427988a70c82))) (q (q (w 0x3dc44f889d0a6a 0x29dc277839f09e6 0x33b207bc05509e2 0x36fc43a829113de) (w 0x14d4370863f0d1e 0x108c21f84d30192 0x38a46ad85bf113a 0x30e454388a10b02)) (q (w 0x6c28880f7114a 0x229c07e88a309ce 0xe7c44f80b30a82 0x13cc2788a7709de) (w 0x288416f40b380aa 0x216443a81870522 0x32427e85f506b6 0x356c164889d0a7e)))) (q (q (q (w 0x134c31f866d0b02 0x1a3c349842309a2 0xa7c4528c391c6e 0x3f445184f30a22) (w 0x13bc278839f14ee 0x3de17a80b300aa 0x61c16e87c113b5 0x1e6452a85f510b2)) (q (w 0x19f43f187db0e86 0x227424e88a10ad2 0x3f435985110322 0x3dc05984f114ee) (w 0x15427988a70c82 0x6fc2a7410f9146 0x3f40c382290323 0x20441288a8e83db))) (q (q (w 0x221c2dc816d0b7a 0x1d5c0f68931039e 0xb7439f873912f2 0x13f42fa8859030e) (w 0x227429f84d10192 0x22842c08e291ab6 0x43c4528c39150e 0x229c07e84e70a22)) (q (w 0x13c41cf8a7709e6 0x3dc059805509de 0x38dc0828dd88167 0x6c69a8b37015e) (w 0xe7c2798a771d92 0x15421e84ef09e2 0x37245f4401b8a22 0x19f207bc0b30036)))))) (q (q (q (q (q (w 0x1d0c3ed82db15be 0x15a458a879f0f32 0x43e07e86b3053e 0x1e740c38f1f10b1) (w 0x43c4528e3705ea 0x6c29980f71142 0x3f42888ec90192 0x23841d3889d0742)) (q (w 0x13bc278839f14ee 0x14b4059843d00aa 0x13f200dc97d00aa 0x1565528b37150a) (w 0x3752059cead1529 0x3de0af81051342 0x201a00dc01b0a29 0xdec52840fd944a))) (q (q (w 0x7b66a188e0821f 0x1a3c5558a930c6d 0x95e2bd8c348423 0x12a45b5843312e9) (w 0x117c234863a853f 0xbbe1de848885d3 0x312190c3f707cd 0x18c423e43cd8156)) (q (w 0xf664148860879f 0xfa636086bb11b1 0x1242232d0f11171 0x210a011c023003e) (w 0x1c044b5835106e2 0x120600d8f031ada 0x121635d86bd11ad 0x3fc24ec6bd1141)))) (q (q (q (w 0x3fe00d848515de 0x132225fc01b1205 0x1e1c26ec01b0246 0x26fc25f44e591da) (w 0x33dc6ad85850192 0x13b6296816515aa 0x1224064842309c9 0x33dc1e08d5b1182)) (q (w 0x139c0818ad509da 0x6c47f44ed8a06 0x222c1b4846489f7 0x6c80e8eea89fb) (w 0x100c552850e8a23 0x144228acb990a76 0xc0457c452f8232 0x32424045758d6a))) (q (q (w 0x1e2c6678423091a 0x21644f481d90e9a 0x210c781889f1a7a 0x6c28d88a71136) (w 0x120628d896109ce 0x48c0ec8a9f12ad 0x229c44d889f110e 0x17c40b2816310b2)) (q (w 0x13b628d834109da 0x6c79580cf11d1 0x146c4b084ec8b1b 0x6c5dd44818902) (w 0x18ee32c8b2689db 0x108c321c90109b9 0x19ae00d90248c97 0x19ce00d81871315))))) (q (q (q (q (w 0x19fe34782f51881 0x2cf2340c3ff0fd9 0x1a02359c3ff0806 0x5ea340c3f91f56) (w 0x1b2e1398391207a 0x1442370c58718b5 0x144627381231436 0x13f2375c481090a)) (q (w 0x121427386eb15de 0x3fa27ec01b0902 0x14ba07fc34102ca 0x120407f452f86e2) (w 0x192c58140ff89fa 0x12142738dd50a2a 0x6c28d80ff0902 0x13f622082b081ff))) (q (q (w 0x226c375816501fd 0x141c708868a81ff 0x1d1c44f464b8a06 0x18fc33f46eb9142) (w 0x2bc3e1467f8d46 0x25d45c68a948d47 0x6c2738dd50246 0x1c9e0ad882a8dff)) (q (w 0x2242394c3291d01 0x1444397c6bd0d7e 0x1bac42c45118902 0x48c28d84e71386) (w 0x14440b284810a2a 0x1a2c2a886348dd7 0x18dc19684fc8e7f 0x13f65a5868f0c6a)))) (q (q (q (w 0x2c1c3a3c1651ba9 0x1d9e067883c8e97 0x386c272882309d6 0x2c0c1b8816b0846) (w 0xd042738dd50dfe 0x1444375874b0a36 0x14440b2848101fe 0x13ae00d864281ff)) (q (w 0x226c240849d01fd 0xb942fb8bca81ff 0x58c41044818d26 0x190e1f488de8a23) (w 0x3fe29580ff114d 0x2bac06489bb1771 0xd0444d8f03097e 0x139444d46eb8036))) (q (q (w 0x142427386ea8dff 0x1b0c45246eb81fe 0x22423bcc8870e97 0x1baa3c3c9cb1e7a) (w 0x6c3fa46eb8ef2 0x34b4057863c8f1f 0x8fc6754799891a 0x25fc0aa479d86a2)) (q (w 0x146c375479f8036 0x174c2f68bce8dd7 0x1efe2f689388f5b 0x309a3e0c30b0ddd) (w 0x93c1c447c381de 0x18dc17182108713 0x16046ad853d01ee 0x195434589a112ee))))))) (q (q (q (q (q (q (w 0x1f8607f86eb0f8b 0xd9c36288e715b1 0x139444588471176 0x25dc2c28d5b0192) (w 0xbd432a868b09ce 0x1424211801b1342 0x1a2c3f08b1f1c52 0x1bae07f86eb0caa)) (q (w 0x120e24186a312bd 0x3fa351c51b0dd5 0x7641a946eb92ee 0x1e3438486df20da) (w 0x6c1a081230992 0x3c144b683528fc3 0x1f8445c81d91e06 0xa14211816d1aee))) (q (q (w 0x2d8c29e86370c6a 0x1a8c2738d3d10b2 0x39415847e18036 0x22823f1c48d0c72) (w 0x23323f6c8a50d82 0x22ea3f7c8d10d82 0x3c23f8c8bf0d82 0x2bf431c87e3015e)) (q (w 0x13ac44d47e3891a 0x1f8c275c4230fda 0x14f23f1d0730682 0x1fb403047f384da) (w 0x139c3f087e30fef 0x1f8600d86a301fe 0x1f863f0850901fd 0x6c6bb8123161d)))) (q (q (q (w 0x61c0678d728fc7 0x22dc433882f03b2 0x1e6421187e31172 0x5b40b5853d1aee) (w 0x34f442c84e716c6 0x1f8e00d83410d46 0x187471484230dfd 0x324081817b04e6)) (q (w 0x1f8c5b18e7f2192 0x1a9c32d86a309ce 0x1bfe07f87e10cba 0x1e623f1c01b2035) (w 0xe641a084eb0fe6 0x139c37f86eb0fee 0x3fc3f0865b0d46 0x9cc30e44eb8036))) (q (q (w 0x6c1a0836e8dd7 0x124401281a486df 0x17cc29d83a717de 0x232436088c48dff) (w 0x21643f6836e8f33 0x1a8c27589611b4a 0x2fec5e6839e86df 0xdba275c5d30bda)) (q (w 0x1e7a1b7c0ff0a12 0x146c1b747e1819e 0x1224241848e86df 0x16042a8839f08be) (w 0x32146e5853d0806 0x2aac27e832d02f6 0xdbc32a89a10d16 0xdbe07f83410d46))))) (q (q (q (q (w 0xdbc241c4a712ed 0x24d444840ff81fe 0x129e412838e86df 0x221a27ec01b1311) (w 0x1d9c411455195fe 0x132408988af0d47 0x1d9e00d8aeb1376 0x26fc46f86c3112d)) (q (w 0x2b741558b0a8fe7 0x108c2f887670fef 0x2d8c581853d14e6 0x100c1ff87f309ce) (w 0x375428d850f10ea 0x23cc2a8476781fe 0x21422a8c01b0d6a 0x23cc3848d1b01fa))) (q (q (w 0x221c2a886b519ce 0x17c442c8d770fee 0x21d45b1853d14e6 0xffc201876702d2) (w 0x146c6ea80ff0a1e 0x2e9a07ec01b0fe6 0x146c6ea80fd08be 0x6c5c940fd8a56)) (q (w 0x6c4128b928aa3 0x22443f5888e8ecf 0x6c3f98767112e 0x339c82090388ecf) (w 0x221c3f5c01b201e 0x24ba3b3c4e70ece 0x215e15580091bc2 0x143c3b38c911866)))) (q (q (q (w 0x3fc43a89c310b2 0x1d9e07e852b0a36 0x2bac4dd909b0991 0x168c3fb48778036) (w 0x108c43b45a38d72 0x1d9c29e8b3710ef 0x229a3b3c4e70fe6 0x1fac27e48dd9fce)) (q (w 0x3a0246fc7f3110e 0x1ae415580eb1b26 0x270c42c880911be 0x2c0a46fc1690a36) (w 0x146c6ea88df10ee 0x1d9c255850f0fe6 0x139c07e80ff10ea 0x2c0c2ac89a281fb))) (q (q (w 0x117c55284a10912 0x3f628d8dd501fa 0x146c3598a771875 0x2c0c2118fda8943) (w 0x145428d8dd50a56 0x6c07f883f110a 0x1d2622f87488d67 0x1fcc35947678a36)) (q (w 0x29ac33446b381fa 0x20941c54877942e 0x1fae3f988870fd6 0x73c2dc863306c1) (w 0x5a46bb8809044a 0x263c264810b0fd6 0x2bac35a89bb11e6 0xfe421187f309ce)))))) (q (q (q (q (q (w 0x2ada1b0c01b0806 0x1fdc2d78a990216 0x146c27383610d72 0xfe44d788590fe6) (w 0x6c211850f0806 0x128428d852b1606 0x3f428a87670d66 0x15d443340fd9baa)) (q (w 0x2d8c29e87670b46 0x23043f9851b1baa 0x211c45f80ff10f2 0xd8600d80fd1116) (w 0x265c00d87f315d5 0xdec273836108ca 0x3f444588c1108e 0x119600d8fbe86c3))) (q (q (w 0x100c1fc89af10b2 0x12843b388bb0a1e 0x222c1bd83610a2a 0x3f44608879108e) (w 0x210a07ecdd501fe 0x2bac4dd8361977a 0x40545de45758036 0x35dc2ba86bb10a2)) (q (w 0x2cdc211816d114e 0x2d8c6e488590ece 0x3f435c8dd51a7a 0x156424f46b38a36) (w 0x108c2ba449f8912 0x14ac4538485093e 0x1214321449f8a36 0x146c24f86b8890b)))) (q (q (q (w 0x108c2ba88a6893f 0x14f43b38b370aeb 0x37543598485093e 0x12ac581449f9136) (w 0x132463a8423104e 0x2bac35a89bb0e12 0x23c41f885f0226 0x190e00d851b090a)) (q (w 0x22744318307219d 0x1ace00d88a51056 0x35dc4828d1b0d45 0x1ad4384816d02d6) (w 0x26bc42c801b090a 0x23c28783f90806 0x23e00d851b090a 0x190a3f5c3070fc1))) (q (q (w 0x1d9c07f84e7011e 0x145407e8dd50942 0x25d2047c89b093e 0xbfc41740fd8aea) (w 0x1d5c40a8ac502d2 0xdec4c487f5049a 0x2304423888b10ce 0x146c69e885901fa)) (q (w 0xe430e40fd8036 0x4e40298fb1080a 0xd6c43b80ef02de 0x100c07e82ab0e52) (w 0x21d469e8d130a1e 0x2dec29e89750882 0x3fc254829f0206 0xe66ea851b011e))))) (q (q (q (q (w 0x3f645386bf110d 0x101646086bf1115 0xc5201cc0fd0071 0x21e4442883f1e6e) (w 0x385c2c3902e862b 0x346c3518158893f 0x229c1b0878d0e12 0xbd46ac44a18036)) (q (w 0x1b642c382dd02f6 0x56411f87030c3a 0x20bc0c380cf12ba 0x127c25088b710ce) (w 0x21646bb83151a26 0xe469e816d02d6 0x100c4ba853d0846 0xa7c081850f16f6))) (q (q (w 0x12a428d8dd501fe 0x421201cc01b011e 0x221c82788dd12d2 0x127e4538d770e5e) (w 0x218c46e81130b19 0x1cbc44388431056 0x16449744a1914e 0x32441ad81390aeb)) (q (w 0x127c0b484a10556 0x139c4e1885910ea 0x12a401c851b01fe 0x1d64794449f811e) (w 0x270c1bd810f10b2 0x222c45c88bb080a 0x139c24f88c1108e 0x21d2087c0390a36)))) (q (q (q (w 0x12a454a86312112 0x3fc08789750882 0x43e01c808f1baa 0x180c162840f17c9) (w 0x5fc2cb869f14b2 0x74c4dd899713c6 0x2544380870512ba 0x20448428113019e)) (q (w 0x228441588632106 0x35dc421889f209e 0xb1645086bd0036 0x21d416283231349) (w 0x226c2a18671114e 0x5b428d89c310b2 0x1af434f42c582d6 0x1e143f4904f1142))) (q (q (w 0x1fe2202c8a706c2 0x22e445d85bf0d7a 0x18fc21184051182 0x43c1628a9512ea) (w 0x375407f84e70072 0xe600d808f0952 0x202a087c51b12c2 0xd6a162c817030e)) (q (w 0x2212202c1f50272 0x21e441f887312e6 0xc52207c0ff080a 0x2164207816d080a) (w 0x18b42d985b90bea 0x43c54a863f0c62 0x1104542850f0806 0x14544ba87670846))))))))) (q (q (q (q (q (q (q (q (w 0x375404784a90072 0x30541cf403981fe 0x363a047c5030a0e 0x3d246ec410f854a) (w 0x10167ea8caa862b 0xd6a047c08f0071 0x340a087c35d021e 0x3bc50b440f8342)) (q (w 0x164094449f8346 0x268a02cc92f1706 0x2a7c25344a18be2 0x1fcc3fa8757110e) (w 0x168c0af81630036 0x128443a80390a36 0x3fc047853d154a 0x145607f8874894f))) (q (q (w 0x2e0c6868eaf06b5 0x16145e9868b02be 0x141c2548cf70206 0xe425385150a36) (w 0x594047853d154a 0x26ec5a1408f8072 0x129e00d8aeb06b6 0x218a2c6c51b1385)) (q (w 0x221c45288a12082 0x163442c85978036 0x163424f80588b1b 0x3f5409484048b1b) (w 0x23c2c688748253 0x1202202c0ff0072 0x18b467b8581074e 0x141c254864b04da)))) (q (q (q (w 0x1672240c51b0a06 0x140e453889f209e 0x141e2fb81951ff5 0x59401c84810809) (w 0x412424844058072 0x3a3c67b83a9094e 0x139c4438ffd10c6 0x292400d851b090a)) (q (w 0x2cdc21188750252 0x23c202853d154a 0x2272094c0ff0072 0x229482788a11bce) (w 0x1fd43dd88a7110e 0x1014242812910b2 0xe40b2801b011e 0xe5c6ad41299136))) (q (q (w 0x1a3c345828505ea 0x1fec31f86d90c6e 0xe5e00d88630ff2 0x25c42fc81ef1531) (w 0x1f0c3af86b90012 0x229c827872f072e 0x146c2548cf70a7a 0x101409480ff10ea)) (q (w 0x5942738039011e 0x146c6d2408f8072 0x8fc5ce4129811e 0x146c4b0808e872f) (w 0x15474786fe8753 0x15628d85f30a76 0x302c12785691eb1 0x229c450889d1ffa))))) (q (q (q (q (w 0x1eec3ab8aeb132e 0x6c24287f50fb6 0xc044ff4405914a 0xecc27384048903) (w 0x24c2202c88719ee 0x2162253c4810eb6 0x4a41d48055080a 0xe40b28039011e)) (q (w 0x1f0c4b8862280ab 0x24a47478cf71922 0x23c01c851b00aa 0x6c4c340558a2a) (w 0xea66bb82248253 0x101622f84691e8d 0xd6c2d783cf1bb1 0x5240af835d1a1a))) (q (q (w 0x145428d86b90952 0xf3e01c808f00aa 0x6c0b188ad1019 0x216444288730d7e) (w 0xf3c01c808f1b4a 0x59402c80ff0a36 0x12a467b83cf0f86 0xe602a80390a36)) (q (w 0x156462818710d9 0x1bfa047c5ed0d01 0x33c41540ff9c12 0x1d0c0b482dd079f) (w 0x3bfc80086b51022 0x146c250885916c6 0x21622c6c01b10c6 0x168e00d89c32082)))) (q (q (q (w 0x45c08a83d30ec5 0x18d421184c9098e 0x19f40c5863f08ae 0x227486785690902) (w 0x23dc4dd85a30a7a 0x163445087fb15d6 0x3ff443189770766 0x2294421889f0ef2)) (q (w 0x146c273889b110e 0x1fea08ac01b0072 0x6c5b641178036 0x131e18a863c8903) (w 0x14144e180ff073d 0xe429d8bd70a36 0x141428d84ea81ff 0x129a275c0390a02))) (q (q (w 0x22742b488631dfe 0x221c4528ffd1142 0x146c6d288590f0e 0x45608a80ff09d6) (w 0x4521cbc397071d 0x2208ac0390a12 0xd641ad81ef2062 0x1b92253c4410c62)) (q (w 0xe2275cdcf198a 0x40c41ad458d92ee 0x13ac07886310b47 0x9b4248844102d6) (w 0x29dc1cd83a716c6 0x44c3f545b98732 0x210c4318eff1056 0x5ac311c89b114a)))))) (q (q (q (q (q (w 0x190e2dc84a110b2 0x5ac27584a7098d 0x16e429e86430bf2 0x1ae42c6839914ee) (w 0x129e01c81150a2a 0x21622c6c01b156d 0x3fc0b58da50c46 0xe42848115094e)) (q (w 0x9c40bd41158a36 0x12a43e244a784ee 0x188e0e18c808b73 0x146c01c85b90229) (w 0x16ac818835e8b73 0x3fb407b8dcb01e2 0x1a2c7148d5b0882 0x195428a84a912ee))) (q (q (w 0x4542dc84cf01fe 0x356a07bc51b0072 0x146c4bb903101e2 0xcd4874835d1a2e) (w 0x26843458aab065a 0x3dc35584030946 0xe408a86550a2a 0x338a07bc0390a12)) (q (w 0x120c5c1892f0f86 0x373a07fc75f12ee 0x18b461180eb1502 0xe9c136855b0922) (w 0x14f46e489770906 0x101401c850501fe 0x45628a80f70d72 0x452136c5751705)))) (q (q (q (w 0x16bc49741158a36 0xe407f89a3080b 0x146c07b8515022a 0x15645bf9076822b) (w 0x367407f84830a7a 0x9b435c82ab06b2 0x146c07b85150072 0x258458f90d681ff)) (q (w 0xaac1ac81f10d72 0x45428a80ff0a36 0x215a07fc0f70072 0x19547a38441093e) (w 0x26845b782ec822b 0x45429e8c6b1dea 0x19546b782ab1e8e 0xe407b80ff0a2a))) (q (q (w 0x2c0c3a48e028073 0x370445240f78072 0x36e4076800881ff 0x6c0aa411585e6) (w 0x56600d815882ab 0x54a0abc01b02ad 0x6c26541538036 0x132600d84c8893f)) (q (w 0x11ea23cc01b08f1 0x6c23b447b8036 0x132e00d84cc88ef 0x1caa266c01b1209) (w 0x6c4ae45158036 0x15d600d8ac28ab3 0x2b622d7c01b1569 0x6c57d45b98036))))) (q (q (q (q (w 0x190e00d89108c5b 0x1ad2325c01b0fbd 0x6c57546818036 0x1ad600d87fc8d3f) (w 0x2b8237fc01b15e9 0x6c522472b8036 0x1d6600d8cce8e5f 0x31523afc01b1229)) (q (w 0x6c66e47678036 0x1e1e00d891a8f0b 0x1fe23e2c01b18e9 0x6c78247df8036) (w 0x1fce00d8f148fd7 0x11ba3a7c01b0e9d 0x6c793446f8036 0x1fde00d8f208feb))) (q (q (w 0x3e1a2d8c01b0b61 0x6c5ba47f98036 0xdb600d836c8ff7 0x26323fec01b1aa5) (w 0x6c57648778036 0x237e00d8964915b 0x32ea470c01b2081 0x6c7c148e78036)) (q (w 0x23ee00d906c91d3 0x22c247fc01b12a1 0x6c86748b18036 0x240e00d90809203) (w 0x35ca482c01b1e99 0x6c80549118036 0x246e00d8d6c922b 0x182483c01b120d)))) (q (q (q (w 0x6c80040618036 0x235600d88d49253 0x22ba495c01b15e1 0x6c61248af8036) (w 0x24d600f8eda8037 0x29ea49cd02d09f5 0x61c2ac46a98d52 0x3da4a8c0791297)) (q (w 0x161c66149579512 0x1996196866492b7 0x161c1998ccb12b5 0x30fa4aecb0102ee) (w 0x70c54949658972 0x3d8c30d8cb51dea 0x178c2ea853d0af6 0x2cac07e49699b92))) (q (q (w 0x13c2db496f896e 0xac00483e10812 0xa9c0d380890116 0x9cc01d817b0542) (w 0xeb44b7827d04de 0x2d1430a853d0b0e 0x29ec6e489690c32 0x12a431c86350206)) (q (w 0x1e0a01dc4b9096e 0x2266bb847720ea 0x224432894b1399 0x3f3c42c8d771e12) (w 0x12542fd827d04de 0x22611f84b90952 0x69e45a86bf1111 0x175430c808901f9))))))) (q (q (q (q (q (q (w 0x40c6e4853d14be 0x32d407e408994f6 0x2245a2857b0bc6 0x2cac319810314f6) (w 0x22601d8423096e 0x95e25485ef04ad 0x12a404487150fcd 0x2e442f1861c8813)) (q (w 0x1c240ac48898722 0x11dc015878300e2 0xce40e38f090116 0x4bc0048889034e) (w 0x254c4f9810314f6 0x12e424a8689058e 0x12dc25483ad0a32 0x18341c980fc825f))) (q (q (w 0x4be2f8812f0d1a 0xc8c346860d1851 0x95c204812f01fa 0x22431b87e7016e) (w 0x2cac254803b0846 0x1fcc42f403b896e 0x4be2f186ea8113 0x4bc32c8a1302f5)) (q (w 0x2cac0818a7b01fa 0xec3438683096e 0x35e42c28cc08077 0x17543658618834f) (w 0x17b474181a7073e 0x9cc7d6425792b6 0x1f9c32c817a8813 0x18ee31d817a8bc7)))) (q (q (q (w 0x146420485e30a7a 0x256c0818dfd14ae 0x37f212bc03b04ae 0x95e01d82570d6e) (w 0x102632a89671655 0x1a4c32c81c302f5 0x35c42c282130d16 0x102407e46cb9af2)) (q (w 0x218a01dc03b04ae 0x239c43242579fca 0x21646bb8257105a 0xa141ae8b9d0216) (w 0x175c29e863720aa 0x5b430c90e902f6 0x19947d18b4b0722 0x14c435b8f8101fa))) (q (q (w 0x1a3c17a8aab1716 0xe6c259829f0cae 0x182c72942578076 0x12cc32b82570d16) (w 0x1ae201dc8a30076 0x11ea12bc68b0c16 0x29ec365429f9302 0x1f9c6e4810312ee)) (q (w 0x1954280850509e6 0x1a2c2c289768813 0x195420484a90d97 0x10f46e484c68813) (w 0x146c0b28cad034e 0x30fc20c839b0732 0x218a0d3c5851c2e 0x35dc263c8990a2e))))) (q (q (q (q (w 0x227a375c63d050a 0x18c41ac88a702a2 0x18746bb90e90dd6 0x21642f68dc91e12) (w 0x5b469e86b90722 0x10644ad851909ea 0x1a2c32c8e17187e 0x69c2c2869305ea)) (q (w 0x228c01d840901fa 0xec20480fd0e8e 0x3df401d41519146 0x4bc3428392834f) (w 0x9cc0b2850f07fe 0x2a2401c87e70bc6 0x5440d38dc9154a 0xec20480fd12b6))) (q (q (w 0xee01d852b1146 0x2c042958c391511 0x2b020a8c03b0c3e 0x14c41ce860b1652) (w 0x69e28c85ed1bfa 0x3c2404485151e75 0x33241648ad721a6 0x7e411f83910d1a)) (q (w 0x35dc580812f0c3a 0x18341c9412f90b2 0x104c0b6812f0d12 0x300c60f83fb07be) (w 0x5440d384b30952 0x17b42f785f102d6 0x4be28c803b0c3e 0x1c520a8ceff1221)))) (q (q (q (w 0x840d5412f825e 0x2c341648e4a834f 0x20ac186887487bf 0x3762186c8a71086) (w 0x6840438b25000e 0x14a46ca82390a82 0x5ec87484610bae 0x29ec3328b27187e)) (q (w 0x186c2008daf083e 0x2c042bd8ef31be2 0x83c736450f9af2 0x18365c889b08a2b) (w 0x6ac01082390a2a 0x865808e350a1e 0x14540bd832d1361 0x2c0471a8021046e))) (q (q (w 0x365468882388043 0x18342eb81e70c2e 0xec30f850f0042 0x226c21483608043) (w 0x143e44c81ab914e 0x3c240ac87011376 0x5ac0b68d771346 0x4bc580803b02ca)) (q (w 0x226a28ac02110b2 0x23b478645d7825e 0x26ec0d5460d82aa 0x4bc580860d0e02) (w 0x1e320d5c1650076 0xbb45de8285175e 0x34419188231076 0x6ac0648f091e1e)))))) (q (q (q (q (q (w 0x59423885d70852 0x6ae580803b02d6 0x388c5a545d79132 0x3dc6fe46178646) (w 0x1a3c2bd84610d13 0x2c0461c851b0d26 0x146c34446eb8952 0x295c30585148d13)) (q (w 0x2c9c345868908be 0x1bac19683911d32 0x12a42468c390c2e 0x4bc58085d70a36) (w 0x14522ebc03b0c3e 0x2d2c345860b0c26 0x112c22f846114ae 0x4bc5b780b1089a))) (q (q (w 0x2c62eb803b0c3e 0x122461c8b630761 0x187c580851b15fa 0x11360d588990076) (w 0x6ac22684a91131 0x118412b40b18162 0x25d407b8a571bfa 0x30e428d812f1d16)) (q (w 0x12a4580803b0c3e 0x3b1447880f281ef 0x3bbc74b82ed1e66 0x2b5a0d5c3231cea) (w 0x73c47f425783f2 0x42c42c8d7706b2 0x199416684450172 0x6ac045812f0d1e)))) (q (q (q (w 0xe4c11f80f702d6 0xec30f895d02f6 0x2e60b680b11ab2 0x39743468a5f04ad) (w 0x5ec1c980b90a4e 0x356401d861f12ba 0x2205cc0070162 0x168c05880b9134e)) (q (w 0x2e6058812f02ca 0x5ec1648b391cbd 0x25746ac83930172 0x54205cc03b0c3e) (w 0x43a46f88d771e12 0xcb41c88c4d039e 0x5b442c80b90666 0x187c05880f70356))) (q (q (w 0x8205cc16b0076 0x6ac05c826f0be2 0xec30f80b101ee 0xcb4626402182d6) (w 0x2e441c940b18726 0x3de0be8f888173 0x2c605881e30171 0x163a05cc49d114d)) (q (w 0x4be34684b71386 0x5460f88ea71db9 0xce212bc07902b1 0x70c6d7444d8596) (w 0xb2c58086610672 0x1456209905a893b 0xe2c17a823f1515 0x1a3a2d1c38d1e52))))) (q (q (q (q (w 0x15022ebc31d1c42 0x103c11b8d9703ce 0x1582132c5f704ca 0x103e2c18c5d1542) (w 0x55a2b0cd5b0b1d 0x14743ee460b8222 0x185e7d381588c27 0x1c079466580f2)) (q (w 0x28c3b146eb8006 0x6c4111471588a2 0x4c0d88d388e8f 0x89c112809b008e) (w 0x1c244c7815902ae 0x17bc56740138582 0x1f763308b268ec7 0x1fce5a282130ec5))) (q (q (w 0x3d6a416c1b917c9 0x4c1c647478e8e 0x552009c8f3071e 0x42c0a948658dba) (w 0x22d638486809113 0x3e4416e48ed82a6 0x254e7c882269297 0x1a7a4adc40118a1)) (q (w 0x23cc340495d932e 0x25a60ec86fe92cf 0x3ca200dc6c30035 0x944471496f86f6) (w 0x25c67698c5091c7 0x3a5c11b80570479 0x15e2fa81ef05ce 0x2c424b9c641112d)))) (q (q (q (w 0x664207497d897a 0x1636214858c881f 0x1adc59f85050d5d 0x3f540a8497f8a32) (w 0x54a0a8c5191b76 0x1eb46f7429f853e 0x333462647ad8ba6 0xa440888fe49303)) (q (w 0x26261488fe4930f 0x316c345849d0d25 0x1494354449d8b0e 0x127635b849d0a3e) (w 0x104c61e857f0f7d 0x319a209c399073a 0x149c34945259f8a 0x221c36288a08d53))) (q (q (w 0x127425c83368f7f 0x20e40b4881e866f 0x262e29a88d0893b 0x25da4c6cc4902f5) (w 0x1adc35785211ae2 0x263435386ca8a43 0x177c2f0833714f6 0x2284443874b0a42)) (q (w 0xcde07e88870d8a 0xf92290d0130ba1 0xcbc0bd46cb87f2 0x26366d38c4c8e97) (w 0x26466a68bbf0eb1 0xf624d2ca7b0ef1 0x13cc60f43d9904a 0x26ae2828c1a904b)))))))) (q (q (q (q (q (w 0x26963df80fd134a 0x11124d7ce290d15 0x40c5a244459c06 0x1a9c52389769367) (w 0x14b45f549bf8a62 0x18724e2c4f312ee 0x32c46b849cb9962 0x317c2a049cd8be2)) (q (w 0x161c4e485ef1636 0x27965da8dfc93a3 0x27923eec7dd1365 0x1de44d280fd066e) (w 0x37f4330860f0f7e 0x26943df87790a62 0x2732307c33701fa 0x183c4bb85850a5a))) (q (q (w 0x1efc3bc80fd134a 0x21d41068c4c9367 0x70c3318a3b02f6 0x21644e0868b05ea) (w 0x1b1436188631366 0x161429689cb110e 0x183c4e2889f12ee 0x26943bc803b0c3e)) (q (w 0x227407e87bf066e 0xca413a816e9367 0x1b84622869302f6 0x14b44e585091366) (w 0x1de430789770b0a 0x26ce07e89a50f7e 0x14b44d989bf164d 0x26943bc87bf0c1e)))) (q (q (q (w 0x1f7207ec33701fa 0x198c4e8817b0bc2 0x1e3c5fe4337964e 0x1de603c81568c1f) (w 0x13323dfc4290991 0x183443c47dd81fa 0x174c6f7491b9236 0x16cc1fb8b3e934b)) (q (w 0x1bb463e817a9367 0x24a440849bf8dc2 0x17b46ee8faf10b2 0x91c0c087fc938b) (w 0x381c2d083ef178a 0x60634f87ab03b2 0x99c7bd87e51085 0xa2c0c088590be2))) (q (q (w 0x271444f85350c4e 0x1e3c08b87570f96 0x6060fe85fb0d2e 0x27362f882671b11) (w 0x272c14286851619 0x1f2c13a841d0c4e 0x14d449481171022 0x178435789c5113e)) (q (w 0x60443a89cd10b2 0x198432a853f1146 0x5ec44e89bf0c7e 0x1aba0c0c6e10dda) (w 0x37ba047c5e1011e 0x1b84376817b0bc2 0x60417a86930b0a 0x60607e8337110e))))) (q (q (q (q (w 0x107631387cb022d 0x32423a848f1131 0xbd42a4862d0742 0x1e6c345868f0ace) (w 0x18ac31f8423022e 0x1f2c44e82910c4e 0xcdc0c08863022e 0x16f44c0447581fa)) (q (w 0x21d434f87ab0d5e 0x60407e866308ea 0x128444c45859146 0x1a4c4bd848e8ddb) (w 0x152c3af85670742 0x226437688591dfe 0x45c3cd86d9113a 0x3f431f87670846))) (q (q (w 0x228c0c08863066e 0x10a4279889a891f 0x3f431f8767091e 0x1aaa247c5851146) (w 0x21642f883971156 0x159c17a854b1dfe 0x21d4247868b0d1e 0x1e6c44e88a308ea)) (q (w 0x1d5c34f87ab022e 0xcdc0c088870f1e 0x31f47a2439781fa 0x6044d086550422) (w 0x228c29a83968423 0x22742ca853d0422 0x13cc3654211866e 0x28a42d9805d0d5e)))) (q (q (w 0x84444f85ed0ba6 0xe5c6e5853e872f 0xcdc108889f0ba6 0xcde30788868423) (w 0x210a1cbc9e30d69 0x226c5bc847582c6 0x1b7428d88990a32 0x5a4415448f89f6)) (w 0x247c48f0b0b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(9,15975456864322124636174),(13,9335043359741414219832),(16,136905372475521),(17,999917878961627271),(22,5679582271037008922094170879959050),(23,82209907541635740163252238),(24,62870636635062723996123271),(28,133605495619799),(29,136905371951218),(42,8855473083357954695207),(43,581888342498510284646044065931),(44,1094477526070435974),(47,73148756843296081651089613),(48,1117014766332076160),(49,13651113095330943262770),(52,76171514204273410609610896),(63,1697181528371671154694),(68,569508639837186475852587991087),(69,117659959230615),(71,1139543212648145069),(72,109412029908191688335450154),(73,2398310943704054120463),(83,127242468005662085500534803),(88,75264561364439886183399599),(89,623997044361407791259945992392),(92,16913399937),(94,16040878255),(96,9335146994218279608473),(113,828762948696744074),(116,8523395679932774555783),(122,129207314825421),(123,891425033308082321392344514600),(125,56524071293059089365827752),(126,1572993),(127,138555110080629),(128,17833685210871661313736710),(129,16174973137),(135,1094477525533655194),(138,7932924208295196278922),(139,3440768),(146,1824007880823758854),(147,9335110971469245931693),(148,576522879072927791),(149,120407060603014),(151,616567892894552943086643044520),(155,102265051635847),(168,1058470172212813999),(169,157231907782670),(170,19193348118),(171,19193348110),(172,19193315342),(184,911232676960712175905661231149),(185,222104838832168),(192,9335174030109896605879),(193,13208413748962376736809),(200,11142342353119804178447),(205,5111756551216299013700069774164103),(210,71939609680754869359984774),(211,1035927981128999055),(212,69520023853914703256576147),(213,616567288468500581928517689496),(217,891425031574052344718489616454),(223,12952395791),(238,8929061902373466005673),(242,128108541304966),(246,73450766923757856256327884),(251,76473450479738993033724076),(253,71939720181063231424790694),(264,1139547611097399488),(266,138554573168781),(279,8634076146574324023435),(299,157233317068817),(302,111225898279994892218802223),(304,33851841631294956146851856),(306,73148535446313658018480273),(310,133603213631627),(320,1414232548045725746),(332,34456378341592113233592338),(333,34456525915544701768908806),(335,3210102802479558344718),(351,921139219441970303187357958226),(354,8486322008206566809616),(370,4706091024657837519533771406647470),(372,1094498969097773234),(375,8191327264458147504329),(390,9297996768452413153322),(394,67103352950441142543343768),(395,36269877760486248263516184),(397,8965959893570018287766),(400,128656887865482),(405,106115288629401),(411,105561706659888),(413,9150449853405433594033),(415,842270998598467723),(419,91276150149420264703877134),(420,7505387856700126030729720984199195),(427,3173164278885084381190),(432,1558331241366511698),(438,38690238179429178918953002),(439,8855301932278463569979),(443,15089729419808786939933),(446,1414199006430904349),(448,37478951172067865624117276),(452,96718788444595699669467183),(459,3022976),(468,1360166255524700202),(479,7416487435122425118868),(482,1135044011537080521),(486,954879131560116373),(487,10200997911),(492,1116998272919207993),(495,606663767748263064370077352104),(500,138554572284025),(514,8966194109341635141815),(516,1139547611231822045),(519,75264155684703895750516870),(521,9335169526511544410281),(522,14228791441),(526,576524531696156722),(546,599232500440088166436014022856),(550,9039769388963176186008),(553,921139219441970303187357696050),(557,10183021592041931055122),(562,62126769537071),(567,576493741612089370),(570,1187868),(571,1540279456911474710),(572,1540279456911376406),(573,1540278906820018198),(574,9187577560622870315190),(576,66524816007216),(577,139103053750487),(578,138555110064257),(583,14966464640),(590,136347495104528),(591,1558296054712582170),(592,16174997679),(593,136903762043084),(595,106114953126033),(599,119311441690777),(602,136903761952921),(607,119859250724886),(611,963870379573919758),(612,1558296054712647706),(613,1558295504352788506),(614,8590114830),(615,9335174031210683580598),(619,1085496717980573866),(622,1558296054712647739),(625,8670960626972128403595),(626,414381199000559638),(629,626472622282310626644432699544),(630,68723839295536),(635,139103053766856),(636,121510733349021),(637,3506304),(638,70373106745392),(641,13356577748428912345130),(643,1121523314097250473),(646,1139547611231355037),(647,12766281925974237085811),(648,138549002207248),(649,34760233285634986286137366),(650,1139547611097522381),(651,391843957598208014),(656,307042983687456023622700843014),(658,9335137998014074421417),(663,73446966471072129072193565),(679,11142698173774585741350),(680,70373106745400),(683,128106460790951),(684,216198623187353614),(688,72544146395566073649102998),(698,252231819058135054),(699,76171514204247570341306537),(706,1187864),(710,4722884447410435317786),(712,5111781311226268831380319266767016),(715,1117024661869609007),(721,96722588789161495926153276),(727,563016481593032760),(728,4722848401019082522671),(730,1062978719843737770),(732,157234122432534),(742,33853944816841031007174696),(743,37480722275684918531293224),(747,1121515066753458342),(750,75264598469620857803808968),(753,616567590146571189319584022696),(756,74962256325246109491724454),(773,157234122432526),(774,1288131758479073302),(775,70373106712624),(777,8486488680434569994374),(779,216198623455789070),(785,76473745663680668939722921),(790,576491542320398358),(797,75264598474125007253766312),(801,576527280542253112),(805,37783396497502685851615297),(806,869295895233290408),(808,7627107077052457967525339046019156),(809,162181455118376),(818,216198623455789073),(819,1139545409590984885),(820,73450729886136376067539078),(821,562999985562935343),(825,4722830383870988599310),(828,911162559004888571988586995760),(831,63144820787416098778774548763889860667),(832,3539072),(836,72846267115958794622501064),(840,544757696995541912651406917772),(846,69521167570066619963170950),(847,3408000),(849,819740904289173527),(852,136904768741560),(857,74961887138119618881527896),(858,3473536),(867,14757976291497346990144),(868,213856219643910),(869,121510666264714),(870,218254266155014),(871,126033542186047456325828627),(872,34456525915544702910005266),(873,222652312666118),(874,224851335921670),(875,224853617901608),(876,3449143),(877,37783101309046965024546833),(878,3514655),(879,3547451),(880,1121528812863414441),(881,2269453),(882,9150454355355390812312),(883,9187564045425672986807),(884,3481873),(885,117657945956491),(887,213308745809960),(888,216057524879400),(890,1121523864993988761),(891,3449113),(893,3416349),(894,3547421),(895,576493191252230170),(899,8929174493463661822102),(900,3547423),(901,218256548134952),(902,220455571390504),(903,3187043),(904,3187015),(905,120960977617050),(906,28110587807869520008265734),(907,3186987),(909,162179173138438),(910,1824019977129828369),(911,218258695880776),(914,2711851),(915,10537279512),(916,1121514516997619865),(917,8590147606),(919,562985691509047338),(920,9335174029561080512725),(921,3186995),(923,842273746907775115),(924,3383607),(926,15532703475857474396182),(927,75264635376620353927921863),(929,3547447),(930,1004405532986228875),(931,6125540257300004097690147737665578),(932,8486502194534135013576),(933,1121498023584923801),(935,563016481593065532),(938,136355885244595),(940,12765561280206010277917),(943,4722884455657577693222),(944,3318099),(945,1121528813870252208),(946,222656742391880),(947,576524531696156754),(948,157236001693722),(949,224306009833544),(950,1824024375511933004),(951,1842034374364004401),(953,3911088087781599674378),(954,8855473062466562695215),(956,157233317101585),(957,842273747377537158),(959,3449175),(960,3514711),(962,576496490391142429),(963,544999334170386520),(965,3514715),(967,3383424),(968,8670969634171383144587),(969,5111781311226268831380321414512840),(970,4206317070396749398031),(972,1117024664419311718),(973,3449191),(974,777498282214116557287411892239),(975,252231818252861462),(980,15772401710),(981,3416427),(982,139104396075184),(983,3481963),(987,492749472607348385689250130003689879191592),(988,11585118278274758623261),(990,13651153631026661179442),(991,12765664863547799822362),(992,14315218372491477352488),(993,8191327264457543311495),(994,157233853972505),(995,102816753819802),(996,3416435),(997,3449203),(1004,7627097171416228316220263823319101),(1006,12885082126),(1007,576529479565672540),(1008,252231818252861465),(1009,102265051414550),(1010,11806492703664504242205),(1011,9003105606939157643476),(1013,1288149350664855566),(1014,16644964481),(1015,1117024664687747178),(1016,1117024663614005338),(1017,1121528813870252205),(1018,1288061932712206361),(1019,28455182449),(1020,563012080190840879),(1021,8458366497383761163934009743867930),(1022,576487143736950822),(1023,102816619602090),(1024,36573880323514957748928556),(1025,1053937981860438171),(1028,1080969473349263407),(1033,85222285721734),(1042,626470808524565250188259262668),(1044,1116998270905163831),(1046,36271648864101102483046444),(1051,1058470171944280203),(1058,128655813328924),(1066,819750799357165583),(1067,1094477526070345862),(1069,1080959577744744497),(1070,9335052420824926757018),(1074,28789915670),(1083,4722830383871055749134),(1088,599232500440088165882096926854),(1092,157240564826126),(1110,576493741612023834),(1111,85770497646614),(1112,5111781311528574055189794104475704),(1114,2351232),(1123,111829881547431942942285874),(1130,599233709660938544266187636774),(1134,138548934615101),(1135,4722659249833927426065),(1136,544997681681326127),(1137,1360149213027319825),(1138,3383583),(1139,252231819058159630),(1140,4722884429816101527578),(1141,1292603466162077744),(1142,70370489188366),(1143,783720353071489158),(1144,12550594707),(1145,3547457),(1146,12550815771),(1147,3449209),(1148,1094503917638443206),(1149,86446830160559465074343983),(1150,13872496542763753201752),(1151,216198623455821838),(1152,4722911480553876947000),(1153,4722929496602325114972),(1154,1288149352678817839),(1155,576527279736946744),(1156,38690090808156164995727385),(1157,113643749955257344492838937),(1158,1697914241036337190),(1159,3099395317540793450536),(1160,211692274780913678),(1161,3481959),(1162,981870489264152590),(1163,12618662867560842321942),(1164,100617260703894),(1165,1288149352678916118),(1166,74962256325246109491986630),(1167,8966117539901095993546),(1168,76171219038350535755694252),(1169,1058448728514674830),(1170,11142297321521979711530),(1171,11806492734451232350225),(1172,576496490189807633),(1173,70374851567638),(1174,12550750235),(1175,133603213631658),(1176,1441214007528063023),(1177,2482463),(1178,8781474434036232544391),(1179,792347517355773034457530327096),(1180,70374851321870),(1181,157236270161934),(1182,11142315338119512449038),(1183,1094477525801844870),(1184,11437526296992653131814),(1185,8966153571994233585811),(1186,626472622208528154501192302766),(1187,1085468127255675049),(1188,999917328803635350),(1189,767540658079058148493460070422),(1190,1085489568872742976),(1191,1062978716488294539),(1192,3800277003555106373649),(1193,747733617413580559899878055950),(1194,139104596893867),(1195,8486502194534202138824),(1196,1139543212648366288),(1197,8929282592500579123370),(1198,3121280),(1199,1139547611231568050),(1200,16175161566),(1201,9335137999664885547210),(1202,136904768495769),(1203,2629760),(1204,4722848400468722704410),(1205,3416379),(1206,2580767),(1207,96718788498665283812450333),(1208,73148720008355276995772572),(1209,9298023770806375309376),(1210,1121522765482574024),(1211,16980353224),(1212,3481903),(1214,614089896531679038737856659608),(1215,1139540463869247711),(1217,1292580925569687590),(1218,116010826260627),(1219,4243142982560129671197),(1220,4243142982560129671194),(1221,9150638968851158327395),(1222,1089973926577488042),(1223,3547439),(1224,2353044268041280957057245622231069),(1225,1040432131183337622),(1226,9335052420824927125704),(1227,3416445),(1228,9187573042176412975271),(1229,106114953126063),(1230,213310893555784),(1231,8892402622846677098663),(1232,1139547611231617208),(1233,1949911),(1234,139104396075208),(1235,12550815883),(1236,842269349062525062),(1237,16980517069),(1238,282266651374322594358569009170),(1239,75264635318068610969821394),(1240,132504104665263),(1241,8781713157805590659281),(1242,1139547611231699122),(1243,12549775387),(1244,1094504467595583658),(1245,3416411),(1246,2842967),(1248,9335174030110299455672),(1249,15503966383),(1251,139104395960529),(1252,1139547611231748312),(1255,8560284660081580621960),(1256,9335174030110903435433),(1257,1040432130981970062),(1258,8929260079443331440723),(1259,1134992872366907451),(1260,8486340029205837258813),(1261,13208413754460270542886),(1262,74962293218737005958398120),(1263,1035930179346415643),(1264,1085498366644265136),(1265,3481969),(1268,94905289007684416478355482),(1269,1116994424628682904),(1270,11806492703664302841873),(1275,8486484158686758821927),(1276,5050894460773731803735194545209366),(1277,12550750259),(1278,12549775403),(1280,1918659564040838266886),(1281,32340684347767820887670790),(1283,1670866251771428886),(1284,11142315338119445266446),(1285,9150639008432972570679),(1286,828762947891413043),(1288,1085496717980688557),(1290,9150639005139001606187),(1291,1094477526070509718),(1292,13208332681418425950255),(1294,11585073225236054728730),(1295,1071985919098314891),(1297,1071985919098216587),(1298,11806461178466844139537),(1300,1139543212648317098),(1302,16980344949),(1305,67103316034431699526033555),(1306,139102986346675),(1307,1071985919098724522),(1310,16980476021),(1311,1103514963975757970),(1313,133605830647955),(1315,1085497268072218825),(1316,76171477315281164759916679),(1317,138546586230899),(1318,13873000952519625211960),(1319,1080943079768596527),(1320,14020088508102268911676),(1321,76473745663672971553325268),(1323,136903963369680),(1325,1094495120403939478),(1329,76171292834334579537576138),(1330,7084252354570109820987),(1332,121510599164104),(1334,8191327264458147061907),(1335,999917328870744214),(1336,999919527894032538),(1338,134704738697353),(1339,14564384972),(1341,16711885004),(1343,100615380688935),(1344,1116998273120706712),(1347,9298280542513307254996),(1348,14832853192),(1350,8634112159971199967296),(1352,136903694032953),(1354,9187577558973267247304),(1355,1914056233065988110),(1357,1139543212648243404),(1358,8855486591412219510928),(1361,8966117539351138853014),(1362,133605831188693),(1364,16980541659),(1366,819734300642893839),(1367,157236001456153),(1368,1094498968359362743),(1369,27506272503542194532073478),(1372,1099011915513651410),(1373,1292566082363932698),(1374,594281947880267333963476230187),(1375,1121518367436062870),(1379,116011027546259),(1380,1080985970856861853),(1382,13356005721448725102666),(1385,7626978365444732941555844298317849),(1387,134702725243050),(1389,3911052058430999183366),(1390,1099011914909311159),(1393,1292563883072307222),(1394,1396217593001820182),(1395,9335052421375286984909),(1396,73148720008353628869181578),(1401,837765199746654355),(1406,999917878962176135),(1408,139104932995265),(1409,8486502191785355919560),(1411,9187577558973267239112),(1414,8486331036855090659496),(1416,130307027828941),(1417,1067475171974742216),(1418,13208413754460270772294),(1419,869295345343209638),(1421,9187550532427432263849),(1422,1121529913046130869),(1423,15772475614),(1424,1396163716999209010),(1425,8966176093294126874824),(1430,11585037213481465954351),(1431,1080992019110232231),(1432,5111783787408652625982233968566452),(1433,1121529911972389045),(1434,1558296054712582203),(1435,9298276039463033012434),(1436,136905574047928),(1437,1121530461929537689),(1439,8781713157805590659276),(1440,139104530301141),(1442,1121528814205984976),(1443,11806425149669825175577),(1444,101167352135815),(1446,13651113095329869389874),(1447,70374582861849),(1449,1414166021082071069),(1451,132504104632497),(1452,36573289955642605348159528),(1454,1288079527045947421),(1456,133605831123122),(1457,16175128798),(1459,1842129483595890698),(1460,1842040971433844776),(1464,616559428347343398083389521968),(1465,1949913),(1467,1071984270166769703),(1468,1288079527045734425),(1470,12953452601),(1472,999920078252826651),(1473,133603213631642),(1475,1121529912576630989),(1477,1121529914053157077),(1479,37783396492986990186438681),(1480,136902151184556),(1483,32038452888361113923944458),(1484,8966180598543021744346),(1486,1071959527463968938),(1487,1666466560019808338),(1488,75264524642109965081100456),(1489,1544798451580813394),(1490,8486466127797655748697),(1493,62476251402708055010567876863376916520),(1494,1666430276203339874),(1496,12618117945200271351833),(1497,1139547609688015048),(1499,157240565358647),(1502,1558314196654506013),(1506,37480832969660159670714408),(1507,114852675792886373922201692),(1508,73148203422957272563351750),(1512,76171477315286115515269330),(1514,1094504467595583690),(1515,1139544311555875029),(1516,8191327264457341984921),(1518,15906463915),(1519,1085496717980950733),(1520,8523395679382683443335),(1521,1630361895557636173),(1524,15973703895),(1525,76473487400253688167137481),(1527,1071983720075436198),(1528,74962367014719950362837190),(1531,8892402627796627038377),(1532,1139544311555645621),(1535,102815746990219),(1536,129205166907531),(1538,14161502355),(1539,1089988771796639931),(1540,8633918497494803005611),(1542,623994324130717185556325417147),(1544,8929224050653896777929),(1545,73148535482366097423524041),(1549,139104395952333),(1550,599233709365912283561411625098),(1551,599233709365916789913845137612),(1552,1121529362820833482),(1553,1094477526137757862),(1556,136902151168176),(1557,71939646596776408078729384),(1558,1139544862318362829),(1559,8929061901822569136274),(1560,1121528814004502732),(1562,8781695141208057913558),(1563,9298280542513307295960),(1564,9298280542513911234761),(1567,1121523865061171353),(1568,11806492736650255753272),(1569,1441220604597854256),(1571,139103993299117),(1572,139104932823221),(1573,139103993299149),(1574,1089973926376145066),(1575,73148830697834615089316020),(1576,1090000867967975594),(1577,9335174016363987919017),(1581,1121523865061089449),(1584,1139543212782157992),(1585,136903627743435),(1586,623997044361407791259610415304),(1588,8929206035155875692742),(1589,1094503914618151085),(1590,616566079210716153310124294297),(1592,9335174031210750632136),(1595,1067475172176052429),(1597,1441220608355999797),(1599,8486484144393913065499),(1600,76473745663680668939780273),(1601,71939757254709658328088714),(1602,139104597401773),(1603,1121530462131069129),(1604,134702725243034),(1605,139103993233608),(1606,157236001693710),(1609,1121529913046376658),(1610,1121529913046393045),(1611,616567590404861637347895853268),(1613,1094477525197996179),(1614,17531416866987303042629638),(1617,1666466560019677234),(1618,1121523315305160857),(1619,76473708765688922161709228),(1620,12618090910408166268950),(1625,1139547609419415733),(1627,139104932831449),(1628,1139544861915709645),(1630,139104530170037),(1631,139104530301109),(1634,1139544862251368625),(1635,12953518129),(1636,1135041812513890484),(1640,74055672631994578025996458),(1641,1080994218401956011),(1643,32038674276311596202786826),(1644,102816082509963),(1645,118210788794518),(1647,1288079524361379857),(1648,1058448728716075162),(1650,1094503917571096746),(1653,1071953480081825807),(1654,11437499272096421175318),(1656,14020966716625669070901),(1657,1747432393037717551),(1658,1824007880018452495),(1659,14832697501),(1660,999917878492332189),(1661,11806492703664504217625),(1662,1819489987075645487),(1663,16980476117),(1664,133605831155925),(1666,1094503917571219669),(1667,8781695141208057569449),(1668,133603213615274),(1669,8670987650769452613770),(1670,133603213394067),(1671,139102986313901),(1673,1121529913046163637),(1675,12550750355),(1677,157236269916174),(1678,9335052420824927109274),(1681,1121523865061097589),(1682,1103514961828012178),(1684,9335169526511208620205),(1685,98416425255046),(1686,8966135548799832473746),(1687,8486502191235264069775),(1688,8486502191235264069766),(1690,1094498968963571890),(1691,1094498968963571893),(1693,73450582456316567458594962),(1694,16175055023),(1696,1040432681274695830),(1699,31131758528153741401669642),(1701,8855274904080005603375),(1702,111829918476942290041921591),(1703,164380478373928),(1704,1878064824006098994),(1706,11437499272096421175334),(1708,132504104665261),(1711,12483526683),(1712,1071983720074961031),(1714,1139547611231699154),(1715,9187564047074940698790),(1716,139102986543277),(1717,8634058074443668545626),(1722,164378196393990),(1723,9664061455),(1725,1080966175620202523),(1726,17531121683048928624328710),(1728,105560699969583),(1729,1540279456911474743),(1730,55012618834602977764950150),(1731,8818534579561804955823),(1733,133055739748507),(1734,1139547061408858292),(1736,824256600088977543),(1738,1085464278964977830),(1739,8781690634858845749382),(1740,8966189605742276296870),(1741,995415378779332754),(1743,9335124487216131694765),(1744,1139539913509036205),(1745,102815948292142),(1746,15772401839),(1747,102816753819818),(1748,55919534564749182701256838),(1749,9298276039463032750258),(1751,1085498367650988208),(1752,616567590146589204267715207318),(1753,106114751733806),(1754,73450730043779953600913542),(1755,8634076146023963771018),(1756,968374537145409671),(1757,8670987648018593210506),(1759,8929066406522781909138),(1763,1139544862318518449),(1764,16175194339),(1765,139104933011692),(1766,8486321992267675230262),(1767,1139544862251368620),(1768,76473561182699992212930731),(1769,8781483441785578791054),(1770,1135028616763613340),(1771,122609775304850),(1773,1071953480082710663),(1774,1085496717980590253),(1775,623997044361407791257462661287),(1777,134702725259445),(1778,13577348635934797389872),(1779,111225640025577860217970735),(1781,139104396075228),(1782,9187564045973885362352),(1784,1121528814205984944),(1785,1053963273782313164),(1786,914332989407846546),(1788,139104932954293),(1789,136902151110825),(1790,1085489570752692436),(1791,16175194158),(1792,139104597450987),(1795,13355929156955920621615),(1796,1094503917571219657),(1797,8043744303020015943879),(1798,56221839824645732097507474),(1799,596759038692839543301761269936),(1802,9150404799260976144438),(1810,122057670385831),(1812,8597218688323234226386),(1813,106115221545133),(1815,8929061902373466046630),(1816,132505177284623),(1817,1071984816164249742),(1819,9187478466036227449016),(1820,121510733488343),(1821,73146875099735434166681735),(1823,13208386729564038815782),(1824,106115154485424),(1829,599232499111769452597506064552),(1831,74962293209700666021634215),(1832,101167351849095),(1833,1949905),(1834,9298276032309361516649),(1835,1080985970655518864),(1836,14462490573459618586630),(1837,1103480874954039442),(1840,76171514204269011489185942),(1841,76171182144862937689759914),(1844,126035239624317294332043293),(1845,74962440810696296556298390),(1847,120960977551514),(1848,102815746875531),(1850,1121528811319910573),(1851,1053945129088696492),(1852,1053945129424298158),(1853,16980476123),(1854,139104396075227),(1855,132504104657065),(1856,968375087236792473),(1859,139104395952301),(1861,16175128791),(1862,1139547061408899245),(1865,1085473625350766764),(1866,12550815787),(1867,842273747646120104),(1868,1135041812513841332),(1872,8117409651884519751819),(1873,106115221545129),(1874,136902151102633),(1876,12618090910408166268953),(1877,9150548930945954291766),(1880,113643749955257346237980728),(1881,129205167063215),(1883,1099011914909573335),(1884,1094495120471548039),(1885,224852074258438),(1886,8191345281055143190685),(1888,7121285486199533084817),(1889,1094477526137757831),(1890,6899911046515666509959),(1892,8191349782456284315798),(1893,103367622207080622914215958),(1894,5132063720527541468419681311613080),(1895,8154424767462272884882),(1896,626472622319213125292392915116),(1897,995407130629849244),(1898,136903225057464),(1899,1121515614361501830),(1900,9298262511619103187123),(1903,8670987630975357599883),(1904,76473708765688922161709233),(1905,16322417233370934451429382),(1906,968375087236792467),(1907,1040432681274720431),(1908,8523238036351483216022),(1910,16980533461),(1911,9187568552321285021865),(1912,9298280542513306992820),(1914,136901614297260),(1915,76171366630310925731004551),(1917,102816082665619),(1919,126456051392551),(1921,119857236893723),(1923,1139547611231748280),(1924,117659959230487),(1925,8633913996085943459883),(1928,3948013091778749390865),(1929,128655813328920),(1932,9150620988537844391975),(1937,1396163716999208998),(1938,6125438744705404038538038238920710),(1940,11806492730053185994799),(1941,11806492703664571342873),(1943,11437247068317056942099),(1944,1558304301049856011),(1945,1121502422369714342),(1948,222654258888719),(1951,109412398870107956040917039),(1952,837769598330101899),(1954,136901614207129),(1959,297140974715081595626671513649),(1961,10847144907794660253719),(1962,824257699600760999),(1963,102816284008587),(1966,1914089222441812010),(1967,8523413698179507732623),(1968,213858971246598),(1969,1121530463808970936),(1970,136905573728409),(1972,1085498367919128721),(1973,1085466478122492072),(1975,8892402629446632841386),(1976,8966135553199758000274),(1977,1396207697397170198),(1978,1121529914053157073),(1979,1121529912375124149),(1980,213858702778378),(1982,1949917),(1983,1288077326143430681),(1984,139104933011676),(1986,13872496542763753201720),(1988,891425031574052344718489354278),(1989,2176950012070290743302),(1990,767614100285683728870908674075),(1991,16624648692778191305195530),(1992,2176963526717933445159),(1995,61479310120983581885907971940762877992),(1996,9335174031210683621558),(1997,139104597270728),(1998,11142099159290017587238),(1999,950361788171845811),(2000,1918673077040220094479),(2002,1089998668676251814),(2004,73451025250240728497700998),(2010,139104060121269),(2012,626472924366146514227314466984),(2013,1139547611030438069),(2014,1139544311555612853),(2016,1010267275345448851108805279782),(2017,7261399777570449922909246547361830),(2018,1085495617529675945),(2020,101167352037399),(2021,16980476061),(2022,5132066197012267425455825563115734),(2025,9150404801458388541468),(2026,102816082534539),(2027,19646963250823611354791942),(2028,130304678666394),(2030,1071953479478657070),(2034,391843957598208026),(2036,842267148361449518),(2037,14314966166514163875880),(2038,9187573052623585460403),(2039,1121515067961442473),(2041,12214525975),(2042,102816216883354),(2043,869297544769151130),(2044,106114953125934),(2046,136351656190009),(2047,9298262516566905512115),(2049,100059920670745),(2050,9335174031209408135340),(2051,1080943082922696719),(2052,589329584920792334981152489639),(2054,9150404794861318774800),(2056,1080983767806246939),(2059,136904768684089),(2065,8929264565456276480169),(2067,100616455241785),(2068,1121528813870317752),(2069,981902378725490711),(2071,616566985831122729758635704488),(2072,119857237680263),(2073,8670987650767372263578),(2075,134702188298408),(2082,623997043402050974995499638963),(2083,1040455773703315625),(2085,1121529912375025817),(2086,133603213615258),(2087,131957099831405),(2088,139104060399773),(2089,111829881506892948957519927),(2090,9003105606937009922230),(2091,11437823592292419944470),(2092,74962367014719950362878150),(2094,1139543762806513837),(2095,98967926169768),(2096,128105185681579),(2097,108203104088588605979025455),(2098,9335142504910961410216),(2101,8633945489401927565418),(2103,7626800101776696917023053826572344),(2104,7626800101776549144912080545464376),(2105,1139544862251368629),(2109,11142887365091176865806),(2110,8855491099955487432747),(2111,1080963428250927248),(2113,131951059410991),(2116,981887535050621074),(2118,842273747645841542),(2120,1288131758479573079),(2123,74962256293718160435437736),(2126,138554573144173),(2128,73450139590326567721910424),(2131,69521425950599285541626006),(2133,9298276039463033053394),(2136,157244794028054),(2143,9298212957725321977899),(2150,14631256091),(2152,106115221495975),(2153,8486371569801828384942),(2157,7121285486749557293206),(2158,76171219038350535688724649),(2159,8855504605810728960144),(2161,981886983817609243),(2164,130304208887976),(2167,12953198616),(2169,8855306450726129352848),(2170,1053939631262097546),(2171,72846414577305448548253868)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574520 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5f40cf8f2310c5 0x123e3f6848e8ddb 0x37c415831b10c5 0x221a18dc0c901a2) (w 0x2ddc79148ab9ffa 0x126c43186b3060e 0x11da359c8a51056 0x89a4bdc49b01a2)) (q (w 0xbc442c817d1aee 0x227417a85ff1a82 0x23dc3c386430cf6 0x17fe35a8979022e) (w 0x57c1b086ad114d 0x146444d85ff0c7e 0x3246c18863114a 0x1e2c28d889908ee))) (q (q (w 0x1e0427d45ff89f6 0x221c12f86049303 0x26fe357816b0b7a 0xd824e2c6b513c6) (w 0x1e2c4e288a702be 0x226c4c085ff09f6 0x19e22ffc8110a32 0x229435a860f13c6)) (q (w 0xb041bb467984be 0x1dac30784fd0622 0x126424b8679081a 0x210c452851b1132) (w 0x5ac443825f02be 0xdde29188110bfe 0x14ba24bc15f1055 0x125c421849989d2)))) (q (q (q (w 0xddc21488a3114e 0x22843f6848f1056 0x146444d851b1132 0x10344df452f90ea) (w 0x1f543288573133a 0x1cc23980010d92 0x204468d84bf001a 0x226421584250852)) (q (w 0x13ec36e889b0a36 0x1ad44f1811711ee 0x210a206c6970a32 0x14bc206857382be) (w 0x123c4158377114a 0x103629188a10fda 0x3d5c6c88efb0011 0x218c6bb82ab10b2))) (q (q (w 0x1b7406f831b1a36 0x210c08984fb0e56 0x10a4451840d02be 0x226c450882b06ee) (w 0x1fb428d88990a32 0xc1c526431b891e 0xe845c188630d66 0x42c76584791146)) (q (w 0x1cac3c088f70db2 0x34425f84fb022e 0x1adc18d80f90936 0x226428c889b1142) (w 0xc6e3f6851b114a 0x21920a8c53b02a1 0x3d7c11e43778246 0x18ac0be81cf0a66))))) (q (q (q (q (w 0x1d343e782df06a6 0x10a414883770e82 0x146444d81230d6e 0x103628d889901be) (w 0xfb41ed872503bd 0x137426582010096 0x1b7c3c58353069e 0x48c31587d10f9e)) (q (w 0x8f449a80868097 0xca40f382650dd6 0x1adc1798ee71dea 0xa4443142658a82) (w 0x1654025828504ca 0x228c21485330a82 0x218a025c2191132 0x140138c2f081a))) (q (q (w 0x1adc02585651b2e 0x21d428c831b1136 0x1dca025c51b1146 0x11541db83ed0b32) (w 0x132c1a990530086 0x54c6c1847b09ba 0x1e043c5896b0f92 0xb7c3a0873b0dba)) (q (w 0x67c43180df0522 0x21d4091804b02fa 0x146c44c88a30852 0x1dca025c5191136) (w 0x11541db83ed0a6a 0x132c1a990530086 0x54c6c1847b09ba 0x1e043c5896b0f92)))) (q (q (q (w 0xb7c3a0873b0dba 0x10a409180df0522 0x1bfc61480fc84cb 0x1adc2dd81cf0456) (w 0x18fc1918b3886a7 0x1f2c34f862901fa 0x1aa21edc7891376 0x152c07e85670646)) (q (w 0x1f343e489130d3e 0xd4c44f85350c56 0xc6c1ed84cb07a2 0x99443184290246) (w 0x146c44c887502fa 0x229a1a9c5191136 0x266c3958c490d7a 0x21d409183930a46))) (q (q (w 0x20aa1edc5191136 0xc8c19480fd169e 0x13ec1ed80fc87db 0xfb417680c906ee) (w 0x9944318353050a 0x21d4091831b02fa 0x146c44c85191136 0x163a1a9c89d1142)) (q (w 0x175c1edc68d096e 0xbac0ee8e2f0592 0xf6e1ed868e881b 0x21d46a683770f9d) (w 0x146c44c85191136 0x1c42a3829e86ef 0xf6c24a8e330a26 0xddc31f868f0d1a)))))) (q (q (q (q (q (w 0x10a4091831b0d6e 0x21d444e82650522 0x146444d851b1132 0x2264206886301be) (w 0x14fc1a9831b0a36 0x218a025c8a30096 0xa7e17a83ed1312 0x21d4091831b0096)) (q (w 0x226445185191136 0x3bfc132404b8a36 0xf6a132c89d10c6 0x149c629435387be) (w 0xfb41a981771662 0x21d4091831b04ca 0x226445185191136 0x99602588590a36))) (q (q (w 0x21d428c892b1135 0x148c86f86ae86a7 0x229c614816d07b7 0xc6c45080fd0d7a) (w 0xa146518f6487bf 0x32406882ed1056 0xc6c08b83530f96 0x146c44c88a30852)) (q (w 0x408c1ef85191136 0x2ce2025c2650096 0x218c06f83770c7e 0xc6c28d88990096) (w 0x2264451829f1146 0x21d4091831b0a36 0x3e02025c5191136 0x228435e88a70a46)))) (q (q (q (w 0x13a43fd42658636 0x1c0414288a706e2 0x1da47f28f811086 0xc8c431852302ca) (w 0x48c18d851b1132 0xbd428c889b10ea 0x229a14fc04b04ca 0x20aa1a9cc411f02)) (q (w 0x1da455788630652 0x229c284884286ef 0xe2c620835306ce 0xbd41bb88e50eae) (w 0x146c44c829f110e 0x226c43a81230636 0xa7e02582650a32 0x1fea1a9c6551671))) (q (q (w 0x25ac14082850686 0x210c27488750246 0xddc380909086ef 0xd4c4538165061a) (w 0x146c44c889b01f2 0xa7c02585190636 0x1af41a988a6861b 0x22840b5882b061a)) (q (w 0xc3614f804b0636 0x48c28d8b4f1131 0x3f428c889b10ea 0x12642b94353861a) (w 0x20ac7b28655114e 0x226c43a831b06a6 0x3f414f804b0a32 0x2abc415404b861a))))) (q (q (q (q (w 0x2de40b28842853f 0x146c44c85191136 0xc344b2882a861b 0x78c42c43538636) (w 0xa1477f835906ef 0x218c06f862d1e46 0x1a4c17a83291e8a 0x226434087430972)) (q (w 0xbfc59043df8a36 0x2e0c1ad8863050a 0xf7c4158aaf0216 0x1c243a18353110e) (w 0x2264025831b0d02 0x1aba206c2650a36 0x5ec4c6820f0a46 0x1aa41998323065a))) (q (q (w 0x123e07e86bd114e 0x4741d1825f00fd 0x564498838f0242 0x4760688aaf08f6) (w 0xbd408e83df1055 0x1c2447985191136 0x227427d87810d02 0x20aa08ec51b1132)) (q (w 0x12e465483df81a2 0x4743494499892a 0x1e041a988870932 0x123c34084fb0e12) (w 0x228420688a30852 0x146c44c85191136 0x27e208ec04b0636 0x15747d2853302fa)))) (q (q (q (w 0x14cc2af440d8d6e 0x1f24791862502fa 0x11ec3c1877d0e86 0x18fc06f840d0742) (w 0x12e4194868b10c6 0x228c21482f50d6e 0x146444d851b1132 0xe844c0847a881b)) (q (w 0x12fe44c86b70aba 0x18fc25f85330ecd 0x260424c44bf9146 0x34425f868b0997) (w 0x123c214840d1056 0x146444d88a11146 0x12c18d851b1132 0x1314557440d823a))) (q (q (w 0x240c38487ab159a 0x226c45086810d3e 0x99428d88990a32 0x2724453868b0c7e) (w 0x227c299831b0a4e 0x123e206811d0a76 0x12fe38488f5155d 0x1ec426ece950a05)) (q (w 0x14be3c0847a8a27 0x158c56683a10982 0x13ec481817d0f56 0x218c06f8f230d3e) (w 0x1d0c247882b0652 0x14ec317889f0a26 0x226c45086b70a66 0x12c28d88990a32))))))) (q (q (q (q (q (q (w 0x18fc13282f5023a 0x149c4e488a70d16 0x1a02247c31b081a 0x226463686ed0e86) (w 0x99418d82f50a36 0x123c2af8527081a 0xce2289c11d0d6e 0x99416888b506a6)) (q (w 0x196408e848f208e 0x103418d85270d16 0x30147b842658a26 0x218c19cc2ab1562) (w 0x1464206848f04ca 0x4282132c04b0a36 0x2e8c24c43538c5e 0x13046c1440d8852))) (q (q (w 0x13ec3d58781159a 0x218c35e89030d3e 0x2c8c1a988a7113e 0x14cc20688a31e0e) (w 0x12e425b8c350c7e 0x994349868d092a 0x226c45086b7023a 0xc6c28d88990a32)) (q (w 0x1eac26e411d8096 0x228445386bd0d3e 0x3384038888884cb 0x3bfc06f88591246) (w 0x152c0be8c2310c6 0x1a0408b87090f36 0x1af4132853b113a 0x1a3c4d0862f114e)))) (q (q (q (w 0x159c18d88a10a4e 0x2264025811d0a66 0x12cc64b42658a36 0x6421a9c51b0a32) (w 0x218c77f8673131e 0x160c611889d0d02 0x7c42f1899910b2 0x146c28c81cf03d6)) (q (w 0x229c35e868f0cae 0x342a0c8c3531342 0x644206c35d143e 0x12c45085190d6e) (w 0x64618d811d04ca 0x123e43180df0e55 0x42c5218f710556 0x1af428d88990a32))) (q (q (w 0x13764ae86a08983 0x1eac2cf84c50e55 0x1af406f869f1206 0x2ac44c28dd6898b) (w 0xd740e784c510c6 0x64444f904f0982 0x268431f8657114e 0x228413283530d1e)) (q (w 0x146c44c85191136 0x64608e804b0636 0xd6c0af810b053d 0x1a3c31f8629050a) (w 0x1b743c0850f0932 0x1a7c27d89bb0f92 0xc6c45088a70d7a 0x64445184290096))))) (q (q (q (q (w 0x146444d851b1132 0x2ecc6b4817a84cb 0xa7e2c0858312ee 0xf6a1a9c11d0636) (w 0xe4c0b681c51336 0x227429a876701fa 0xc6c31f866306a6 0x6444518429023a)) (q (w 0x146444d851b1132 0x13ea1edc265113e 0x147c356449981fa 0xc6c13283db0d1e) (w 0x147c65c8a7a87b7 0x162c64544c18d1e 0x1304330866302f6 0x1b745db4127824e))) (q (q (w 0x378c27d835b10c6 0x13161ce866d0592 0x229c35e86b7167e 0x146c44c83db024e) (w 0x228402585190322 0x1312289c31b023a 0xf6c09388a70d7a 0x12c0c8851b1132)) (q (w 0x131618d811d1142 0x17ac1f28a1f2065 0x1adc28984c5181a 0x47428c83db024e) (w 0x1a3a262c31b0096 0x229c35e84c50996 0x12c18d88a1024e 0x228c28c889b023a)))) (q (q (q (w 0xf6c28d88990322 0x198c623817a824f 0x160c13284c112ee 0xf6c093853f0b02) (w 0x49e08e831b0322 0x646443812910b1 0x369c19681f101fa 0xbd44508c8502f6)) (q (w 0xcb40f8819084cb 0x64617a88a11b4e 0xc3619a830d1055 0x42c59083ed10c5) (w 0x1b641ac835d050a 0x5ec0f582f5022e 0x99445386bd0322 0xc6c45088990d0a))) (q (q (w 0x47409381c90a36 0x97442c41918096 0xd6445381e3209e 0x20ac7a2832f06a6) (w 0x146c44c88a1097e 0x4742b3804b0636 0x221a12ec191024e 0x1b743dd825d061a)) (q (w 0x13ec340878f050a 0x49c17a831b0c5a 0x97628d889901be 0x1af41968353114d) (w 0xc6c450825d01fa 0x2554626425d824e 0x1af419688a702f6 0xf4c566426581fa)))))) (q (q (q (q (q (w 0x1b243ea899d057e 0x11ec22b83a30002 0x1f243c08f31122e 0x1d9c14989bb0f56) (w 0x994316869f09f6 0x1f9c45184290a6a 0x14f42c7839b0766 0x218c06f825d113a)) (q (w 0x146c44c889b1142 0x72417a804b0ce2 0x47418d81270d0a 0x60c8889f0a32) (w 0x183c085824f1b45 0x221c07e82f507da 0x418e817b0646 0x12c08e81270392))) (q (q (w 0x146c45088990636 0x12e6a8869e8003 0xc7c751411d8852 0x49c07d8392824f) (w 0x261407940fb9c56 0x2d2428d816b1666 0x2e72093c2a105da 0x1a4a0c8c1e304c6)) (q (w 0x1ad212ec68b089a 0x1af426e42658f5e 0x136422342bf8b7e 0xd6c31e8b61016a) (w 0x84c759430d854a 0x8e40d382368637 0x2de05b82b4834f 0x1aaa094c6c50251)))) (q (q (q (w 0x3a940bd42378b7a 0x18fc2de87d8865f 0xe8e56b86aa86a7 0x36ba1edcfb51b19) (w 0xfb64bb85010afa 0x190a226c2d31f11 0x332481444bf860e 0x174c40144c19ec6)) (q (w 0x13167da8da70f8e 0xd6c31e8a431d9d 0x134c05a84468997 0x17b473b445f88be) (w 0x23fa26cc2a502f2 0x257435244dd8222 0x147e03881568a27 0x151e07e89371115))) (q (q (w 0x10c00681d51401 0x1b74395815706a2 0x157634f896b09f6 0x158e3ab87db15a5) (w 0x417a2b2cca910cd 0x97c27e457d8386 0x14b44e789768b07 0x166612f84ec8a5b)) (q (w 0x1f7a289c3690a25 0x9643e0459f8c82 0x178e1c6838b04a6 0x2aca2ffc0010d71) (w 0x14ec68543d787ae 0x136c6fa84de8ca3 0x176c6688c848cdb 0x1aa683f83928cf3))))) (q (q (q (q (w 0x255a359cfef02f5 0x1bae28d8a570952 0xb9c69580530469 0x3f4395405381ce) (w 0x1c9607e869e8ddb 0x21ca132c2650b41 0x20fa39dc8830602 0x21e23a6c847166a)) (q (w 0x44c24f45478a8e 0x23cc4dd85470e9a 0x17322a3c6810d3e 0x17844ee474d87ea) (w 0xa4437f477382ea 0x88e12782228dff 0x1df64028307103d 0x3ea1bec96d06f9))) (q (q (w 0x2a6c10840fb8632 0x1e264b38c408f07 0x144c35084590c9d 0x144e3c787e906d2) (w 0x24ea327c36302e5 0xd8c37747b1916a 0x1f060a78f79069e 0x1cac3168f611fd5)) (q (w 0x1a0436f81010f82 0x1d323e0c38501fa 0x30146db474d8412 0xad23e6c0070266) (w 0xd741ad90f51852 0x1f66067892a8fa3 0x3af23efc4630299 0x4e41ae480389fe)))) (q (q (q (w 0x222603c88fe90cb 0x11ba47ac0790ab1 0x3ca48bc2ed050a 0xe4a495c4a91eca) (w 0x39c40424935838a 0x38ac1068ec1010b 0x7c14e817b0726 0x23bc042493785c6)) (q (w 0x24aa042cdfb1d82 0x21449b48ef9992 0xb8c49b8ea3003e 0x1c406484cc803f) (w 0x411200fc01f01fa 0x3bc42c7839b0792 0x3652042c29d0556 0x24ae14e89471ed6))) (q (q (w 0x40ba20ec5350839 0x3a1c00049379dde 0xea640483a89277 0x22624a3c1ab0001) (w 0x18fc44d88a3169a 0x146439287c91672 0x2274463889892af 0x231e44d88a3113e)) (q (w 0xaac142894712ad 0xb8c84680ef01ce 0x112422e868e928f 0x266c1c944499d32) (w 0x1abc0e2852c88bb 0xd743e885a720be 0x16942f345a78d72 0x1abc26d83fb0426)))))))) (q (q (q (q (q (q (q (w 0x1f46171839289b7 0x229c45086bd0d01 0x3fdc08581550e12 0x6ac064857702f6) (w 0x423414e80e701de 0x255e3e882e30556 0x2aa42798a3f09b5 0x251c15486b912ae)) (q (w 0x39c07782ab0356 0x5ea0d5c7d1211a 0x4e42d385771fee 0x11743e881650356) (w 0x6414e82a90556 0xb8c4a3908d004e 0x18a405186d28357 0xc3c3e4804102e6))) (q (q (w 0x1cac26683750d36 0x20cc27e860f0e4a 0x16fc2e588cf111e 0x3f41cb44db81fa) (w 0x3f426d86028aef 0x17dc6db88c689b7 0x169c6c088588b4f 0x1c943e4872b0216)) (q (w 0x229c2bb84db01fa 0x2c06482851142 0x11240d5894701ce 0x159c154908d01de) (w 0xa7417182ab1de2 0x3e92005c9470d72 0x14146b440e7853e 0x1cac116892c853f)))) (q (q (q (w 0x1abc5888683039a 0x5ec14f85051b9e 0x2192224c0fd053e 0x14c40bd850903c6) (w 0xe7c4128ed50b16 0x112453d86930e62 0x2c35c80e70bf2 0x32414e82a90556)) (q (w 0x9c00c80ef05ce 0x42340d582e3128e 0x1b2c0f58c508017 0x14c40bd84f30d4e) (w 0x1cc41cf8ed50b16 0x39e53d868f0d26 0x39e07385051895 0x3142224cd7702b1))) (q (q (w 0x112226dc21507fa 0xfdc4ad4449812e 0x13f2224c4db0892 0x93c45044db91ba) (w 0x58c44384db0aef 0x1c2422481cf0752 0x216407e8681131e 0x39c7788085038a)) (q (w 0x2c1738923163e 0x394400c89470356 0xb8c15580c9211a 0x15dc4434019853a) (w 0xb9c49188590753 0x6ac00582e31ca2 0xe5c3034449a11a 0x102c22488a1072f))))) (q (q (q (q (w 0x6453d80b30a62 0x3bc404285670b16 0xaac0058b1f01ce 0x3f41718947053a) (w 0x42c60e400b8356 0x1f2407e872b118e 0xaac14284c10e4a 0x3bc064829d0552)) (q (w 0x258484681ab05c6 0x306a00cc9470016 0x270425b8a7b12ee 0xb8c4a3800b0032) (w 0x42c58086ec8017 0x205a00cc1750e6e 0x1e440c881d083a 0x2c0407e827b0fba))) (q (q (w 0x177c20b861c8167 0xf2c0838a75006a 0x2cc42c4035839a 0x1a3431f803504d6) (w 0x640bd85870dc2 0x32414e82ab050a 0xb8c005800305ce 0xd60f7892a8033)) (q (w 0x150400c85ef1acd 0x40a200cc2e70556 0x314429f83e11536 0x640fa8a290ba6) (w 0x66171800b0556 0xaa4005800311dd 0xa7417182ab0032 0x37cc457889a8167)))) (q (q (q (w 0x135c49b80c901fa 0x3b641ce8bff0a7e 0x2cc3478e991ffe 0x3bc42c3817b03d2) (w 0xaac14e80190982 0xb9c00582e3006a 0x205c1bd88de8033 0x3f444688cb1092)) (q (w 0x22f403188b8806b 0x39e031884a8167 0x41e0598113109e 0x41c4248113116d) (w 0x3f4392872b0f92 0x2ca0d5c63f020f 0x1dea059c6290852 0x7360058003026a))) (q (q (w 0x9ee0e281ab0d19 0x2140d5c1ab1989 0x274c11a8fd504f6 0x32414e828508ba) (w 0x2c0f782e305ce 0x7c00c82ab039a 0x121c283853e839b 0xaac6d280571dbe)) (q (w 0x3cc0e6800b05ce 0x15e154800b0006 0x21620e6c4610895 0x117442c405780ae) (w 0xf2e171829d04f7 0x4d402985f70355 0xaac142877b0d72 0x7bc02b80030192)))))) (q (q (q (q (q (w 0x2c17387451b4a 0x14e00c83cb10b2 0x274c11a81c50109 0xa741558ef1003e) (w 0x7bc00c82e705c6 0x3f54029401f8016 0x7e0058859003e 0x85a029c1f512e1)) (q (w 0x23745b8405783d2 0x21645088a7110e 0x44c82784e31135 0x6ae0aa8843114e) (w 0x210c453896f110d 0x6ac47287571142 0x3a641d480c9010a 0x21600188ef0d1e))) (q (q (w 0x3b04079806914ad 0x3ffc00c816b0726 0x23bc3478ed9073a 0xaa414e800b0006) (w 0x7a034c2e30556 0x1a3c7ff8019010a 0xa74005800311de 0x3f417182ab0552)) (q (w 0x4b4750406980d2 0x3b647ff806908da 0xaa415588ef0d1e 0x2c00182e3053a) (w 0x5340af80c480d3 0x13e096835d009e 0x3cc207816b020d 0x1504737840114ae)))) (q (q (q (w 0x7d402e90e919a6 0x324155828506aa 0x18fc35780190006 0x1a43568661009e) (w 0x13e154829d0016 0x216064816b0dd9 0x12a428d8e371625 0x4d40e6808501e6)) (q (w 0x1984027835d0216 0xaa415586ad0d5e 0x1a4171800b0006 0x14c2fc8f7c809f) (w 0x1a3c34986a70b02 0x13c2848977096e 0x6400582ab00d2 0x2e00f821905c6))) (q (q (w 0x201a00cc0011591 0x161c778401f86f6 0x8fc307404f864e 0x21604b816e80d3) (w 0x13c1788ee91bbd 0xa74155817b064e 0x1914501404f8016 0x3160f885b4812f)) (q (w 0x22079c0fb1ea9 0x39e40fa810791e2 0x6ae079817b0ffe 0x2d2417689a7020d) (w 0xa843dc884e820f 0x182c42943cb850a 0x32448b43e1910a 0x105e6bb8558881f))))) (q (q (q (q (w 0x1fca224c17d0192 0xeec416445d9eea 0x6f43e3817a8777 0x1d8c233810288db) (w 0x1802243cf632052 0x3a5a260c3b50772 0xbc41768e2b0326 0x1841918e2a89b7)) (q (w 0x5ec7128e4089c7 0x4ba271c4e30326 0x9a44cd85d70592 0xe4c0308f330646) (w 0x4be030832309c6 0x138e0bd819303f5 0x16e2283c6551989 0xa04453437d86fa))) (q (q (w 0x5f47178b1f1902 0x25ac4bc889f044e 0x23fc380870503b2 0x210c6af8d770c16) (w 0x21d4030832302ca 0xa1409788592106 0x4bc0308c2920fe 0xbb42248f328aef)) (q (w 0x18419190830aee 0x4be0b6812f10b2 0xc7c17881bb1851 0x15de84184168893) (w 0x5b40be819310b2 0x3c1a224c4490192 0x5dc2248e2f126a 0xc7c8684449863e)))) (q (q (q (w 0x210c1be88a68b4f 0xa14064816510ea 0x11242d382f11e66 0xdf609787ed063e) (w 0x4ba224c42909c9 0x2c7c72545a78fda 0x437c0ec8dcb113e 0x357c6bb8c2911fe)) (q (w 0x43cc43a908302ca 0xc8c1be816d10b2 0x3eec0bd45b58b4e 0x16d46d283231c56) (w 0x4bc05c85a706fa 0xdf60888888825f 0x1abc04c80391ee1 0x187c35c82991b92))) (q (q (w 0x39fc0bd85e120ba 0xd441428e41057a 0x2cb411f82430492 0xb4444f907b03b2) (w 0x25ac6af8811025e 0x182c38289790e02 0x35dc43a81651086 0x90e44d885902da)) (q (w 0x390473f8c610d5d 0x41ec121823f09e6 0x35dc305870512f2 0x25840b681651086) (w 0x90e43a8859025e 0x184124c6bb1149 0x227c3738b0c8533 0x25ac14089e9050a))))))) (q (q (q (q (q (q (w 0x357c6bb860b0e02 0x5b40b288431cfe 0x90c45382990646 0x90e43a8859025e) (w 0x90a140c40f0e55 0x14a4097c12f1a7a 0x1aec73487008487 0x30a40b588a52122)) (q (w 0x13a412186190b7a 0x226c43a86b7114e 0x210c28d88990a32 0x1aba121c12f02ca) (w 0x2c043b985e107da 0x3a4c09786b70486 0x148c6f542439c82 0x49c12487fa881f))) (q (q (w 0xdc427488a30796 0x26ec20788a70a1e 0x3c44380889f12d6 0xc640b288430c16) (w 0x2164408817b1aee 0x9bc139827d04f2 0x226c0918243047e 0x4bc28c851b10ea)) (q (w 0xbaa093c12f0002 0x38ac26d800b01e6 0x1fb403040f38646 0x409380f300c3) (w 0x4be279813881e7 0xf6c3578b831286 0x1820f4c1e9041e 0x2c17840618002)))) (q (q (q (w 0xdc61918f330487 0xc8c6ef85551cc1 0x362c76488988797 0x1abc2bb882b01a2) (w 0xe4c14f82131fee 0x400583cb21b6 0x5ac19180f310b2 0xdc42ff817d02da)) (q (w 0x15da1e5c12700c2 0xf2c1edc2ed0192 0x5b419180f310b2 0x49c030837102fa) (w 0xf2c15583da8797 0xc8c0b6837102fa 0x49c079885900c2 0x17bc4a18ed680c3))) (q (q (w 0xbb476285f11b92 0xdc44cc8b01009e 0xc8c09380611cea 0xdc4191899916e6) (w 0x3ce09380611cea 0xbb40798eef0355 0xdc473a804f1d8a 0x18409383231602)) (q (w 0xd6c0d48138809f 0x174c73f80531d2e 0x3ce6ac8e7d1bd6 0x3cc453804f0531) (w 0x1845b1812702ca 0x1840938d5921ee 0x182079c0611362 0x3cc18f831920ca))))) (q (q (q (q (w 0x3cc14c88a681e7 0x103c73c40f3809e 0x417473f817b01f6 0x3ee079812700c2) (w 0x5ec74b8319020d 0x2e3c4154107824e 0x22640b2816b1086 0x229445186b71346)) (q (w 0x229c28c889b009e 0x2c5a079c0f301f6 0x3ee35b8279133e 0x14a4497820f0c31) (w 0x1adc07d810704e6 0x49c07982ab00c2 0x434c0f48e7681f7 0x39e46d5816506b2))) (q (q (w 0x25845b18d3d1b92 0x3cc15580fb0d72 0x13e0938061009e 0x2a046d5815f03d1) (w 0x83c82f861d0d0a 0x5d45868637125e 0x25840278e770556 0x40c69e8b6309b2)) (q (w 0x1ae41558dc916c2 0x2f42ad866880c3 0x23c41798b831486 0x14f2079c2ab000a) (w 0xbcc35c855b080a 0x31ac2fc40fb8556 0x6f435c81a302f6 0xbb431b82cb05e6)))) (q (q (q (w 0x3cc03088570556 0x24ba030c0fb0d72 0xaac17980610462 0x13c37640618d72) (w 0x2e0c08580fb8192 0x1074449406180c2 0x41e07e888f111a 0x3132093c6b71049)) (q (w 0x3f146d741a982f2 0xe7c4f08dfc8357 0x13cc53b8dfc83d3 0x334c0d485e68533) (w 0xe6c3308f9a8633 0x90e12182ea863f 0xbae1cd84311a39 0x65e0cb83270485))) (q (q (w 0x247a191c24f20f9 0x2c0410843718a3a 0x8601080fc8423 0x1a721e5c5ef21b9) (w 0x1430943db800a 0x103e35f8c40880b 0x3dba20ec6c51e51 0x17dc68344d98bda)) (q (w 0x17e201805e89b7 0x249a2aac3411579 0xc6c062455b8d86 0xc6e1cd85dc818b) (w 0xfb22bbc39b0e91 0x5e426243ed8bde 0x169e5808782898b 0x168a2dac6bd1205)))))) (q (q (q (q (q (w 0xba426545a38d8a 0xa6628d829885d3 0x22c2029cc0100a5 0x3f42a343e987d2) (w 0xe1407e838c8997 0xbae28e82ea8a8f 0x23522ebc6c11201 0x1aec2cf45dd81fa)) (q (w 0x17fe18e8fb88b3f 0x2162309c7ef20dd 0x1464412463784de 0xfa633883e88cd3) (w 0x55a34dc4ab1d71 0x1a7603c824d11d6 0x11ea35fc4b11d71 0x15a448446c38742))) (q (q (w 0x1ab422f86388d8b 0x4d419f46e186b6 0x182c0888aba867f 0x207c360881a8dcf) (w 0x208435d881e8ddb 0x220c35d88848e6f 0x2144360884c8e8b 0x21fc36088828e93)) (q (w 0x64e0c988588ec7 0x12c3e480b313a9 0x1cfe32b873e8167 0x136a3bdca3502f5) (w 0x136e6ee817b0afe 0x36843288f411b55 0x5ec84b81e7018a 0x2cfa062c53b09b6)))) (q (q (q (w 0x418430a44db8bd6 0x28dc2ea89b30c32 0x20bc06788668bab 0x103635b840c8c2b) (w 0x1e0e41383131105 0x16ca328c1e70ca1 0xff635b840707fa 0x55a0cbc19702f5)) (q (w 0x4ea203c7eb21c6 0xabc31e413b943e 0x1fe445047b98882 0x1f6441547d1914e) (w 0x1400380868fb3 0xa6e15d829a8fbb 0x5623f5c2df05ba 0x1cec42f47fb819e))) (q (q (w 0x1f663ec88748e77 0x218a3ffc301081d 0x186a3ecc89b0fb2 0xdec442481d8392) (w 0x1e82412c9d7107e 0x43a42dd47118e22 0x1f0c00445b38b66 0x20b653d86928b77)) (q (w 0x196632c8b1d08f9 0xf8c246881309bd 0x146c1b8843d15fa 0x204e32c85b287c7) (w 0x2e5a427cd8310c5 0xd34023885783fe 0x7e44974865869e 0x3b0c02c488984da))))) (q (q (q (q (w 0x22be4d188989127 0x22c62c089771a1d 0x22f62148a3d0ecd 0x3c240d484e50111) (w 0x5ac0b6826310b2 0x8fc45e80fd009e 0x10a4238820d0426 0x22f629a889c89cb)) (q (w 0x22c468784e709ca 0x21f2272c2131b96 0x233e085811906ba 0x216438481a911f5) (w 0x13c3c6816d04c6 0x233c2c684c901fa 0x83421484e51096 0x13cc1098dcb0a12))) (q (q (w 0x2162272cd0f09ce 0x219c815881512a2 0x3f4027827104c6 0x1e14445478d847e) (w 0x211c7bf882f02d6 0x313434282428f0b 0x5f43c288790d56 0x1ad438489130a96)) (q (w 0x5e411f878d0d02 0x372c2388567041a 0x22dc29a85090426 0x13cc27288b91162) (w 0x372c45144e59a1e 0x139627282130f0b 0xf042728c691131 0x84c6e5850112ee)))) (q (q (q (w 0x2642272cd0f09e6 0x21d442188630852 0x392c44c88a31136 0x25fc5748bc900a6) (w 0x16041e0853f1b42 0x1aac31f868512ee 0x8340ba817909ca 0x1414280850909ce)) (q (w 0x343c27982131b96 0xa445038d4c89cb 0x208c423883d01a6 0x11244c388668a0b) (w 0x26f423d44498a0a 0xe4407e83368a0b 0x8fc272869305ea 0x5e401c8d8c866f))) (q (q (w 0x343c19b84f30426 0x2294240886289cb 0x22c647890888f1b 0x291a45bcf0321c5) (w 0x16044bb48cf8bc2 0x210c1b3888691ab 0x24543ce838c91bb 0x1a0436f88f306ce)) (q (w 0x21640ec889e871b 0x23741c685d306a2 0x21d44218001110e 0x3f435b86810dbe) (w 0x148c3578519116e 0x1e7625c9028871b 0x22b22b1c49b0ac5 0x84c37248df83b2))))))))) (q (q (q (q (q (q (q (q (w 0x148c357804f02d6 0x186e30d80008427 0x1adc1c985290392 0x32f432a821302f6) (w 0x2472c523071a 0x84c0bd88e504f2 0xe3432a8523197a 0x2292109c5230d5a)) (q (w 0x20ac5808987060e 0x443a88a310c6 0x13c28d88991086 0x33b2109c213071a) (w 0x239638186d916fa 0x84e1c6816b0425 0xe363e48a2d1a99 0x84c27d816501f9))) (q (q (w 0x146486648eb8dba 0x22641ef88eb02aa 0x2d0429243df8a36 0x57c1ef45258ba6) (w 0x38cc42c42138426 0x23ae2c3800087bf 0x70c35b85290c35 0x31240bd88eb0d26)) (q (w 0xcf230dc5270a46 0x9bc3ee82cb1ba6 0x39dc844816d1362 0x23ae02785190d6e) (w 0x9e41c985291039 0x1dee29186b70ef6 0x26c4195816511d5 0x4109877b1cee)))) (q (q (q (w 0x1dee29186ad0c36 0x8ec06f807111d9 0xc940de889910c6 0x1adc165817b04d6) (w 0xc963b4886284d7 0x9ac071881d9132 0xd6c73b89a70216 0x1b7429186ad0426)) (q (w 0x43bd80fd09f6 0x47445140e38a36 0xa1408ec8991136 0x148c356863f01c6) (w 0x146c28c877b01fa 0x22fc485882e81c7 0x9ae07e88a91116 0x228c4528bb11055))) (q (q (w 0x1e04071826b1132 0x3f43c784fb0fb6 0x148c356863f0ef6 0x37ac28d861b0a32) (w 0x6aa071c5230002 0x1adc00085df04f2 0x19740bd865b0d5e 0x1dee29180e30d5a)) (q (w 0x22a615588b11231 0x148c35785d30001 0xd64317840c9163 0x6ac11f878c881b) (w 0x196c35780010bbe 0x1ab432e817b110e 0x38c3bd86b70a46 0x70c6ed41ab8c36))))) (q (q (q (q (w 0x2224454889300b2 0x22c40d582ab1232 0x38c356865d02f6 0x84c29185190d6e) (w 0x47202cc5231276 0x13c14280e381fa 0x1ab431f81cd157e 0x83c1ac800b1a2e)) (q (w 0x16ea005c0590d5e 0x4d40938bb314f6 0x16433086b90016 0x345c62386ad053e) (w 0x2e357820f06ba 0x1d54623829f1be5 0x2c357820f06b2 0x13c07141278d5a))) (q (q (w 0x83c1ac82850c7e 0x38e09386ad0d5e 0x2c07180fb1cd5 0x42c356817900b2) (w 0x2e357820f06ba 0x176c0f5805315d1 0x14e00584f3053e 0x13453d833700ad)) (q (w 0x78c1ae8139053e 0x363435c85f91df6 0x13cc284817900b2 0x3b22026c0530016) (w 0x163439588990192 0x112c085889b1146 0x1341078d1706ba 0xa7c02780fd00b2)))) (q (q (q (w 0x2c279850109ce 0x14e53b8c12809b 0x2554142863f0239 0x1634085835d06b6) (w 0x228c4bb80531132 0x139c14f80591136 0x13c07e804d09e6 0x40c6f6404d8016)) (q (w 0x29ec19b850112ee 0x2c0268e8d0bc2 0x1424097400b853e 0x2e0c079820f0d5e) (w 0x2c35c892f04da 0x13c420400b80b2 0x1361838313107a 0x14e002851b1b69))) (q (q (w 0x30e2026c04d1045 0x3e7437740578c3e 0x38e17b82fd19e6 0x18b206cc0d91e5d) (w 0x166a07dc72b136e 0x152a08ec3eb07e6 0x1232093c1b90362 0x4be28d8433094a)) (q (w 0x1a3a0d5cbdf0ba9 0x14d443d4213a0aa 0x3734435426d90fa 0xfae0ec8924853f) (w 0x15e2252c9591121 0x17cc6cc45018f4e 0x15e639181e08a47 0x12922c6c93f19c1)))))) (q (q (q (q (q (w 0x37ea252c5670ad2 0x166e684817b0c46 0xe7a2ddca7b1341 0x8ea2eacd051c12) (w 0x4a30dc5f11c9e 0x2122311c24d00f2 0x1986418862f82be 0x1a7a3aac15f1061)) (q (w 0x3aa441c40b38166 0x1dee45988db117e 0x11da3c6c6230d01 0x1471d48898f02) (w 0x22a68558afc9127 0x1e52458c169100d 0x1e560ec893d124a 0x1c3c79c86730a71))) (q (q (w 0x91412586ef02e6 0x9160ec8f3f0f2a 0x295a125cac72111 0x97c44747958816) (w 0x2fdc34948b39032 0xbbc58145878b0e 0xe7c39f848885df 0x3dc2244c51b0946)) (q (w 0x48c3f0473f8542 0x1dbc3eb851291b7 0x55403a8f608a27 0x33ec7c5407582b2) (w 0x17d47318eb291d7 0xc1c57148ed83e2 0x1992477c0cf0f8a 0x33c47a48f184a2)))) (q (q (q (w 0x25e44a9837c91eb 0x183a47dc60b0e0a 0x173a187c247061e 0x2f7435743f387e6) (w 0x1cac1a282da8b9f 0x24063408743019e 0x1ae2481c0591b49 0x2c0d4490980b2)) (q (w 0xb1c4c9490b83c6 0xafc1618550922b 0x18b248bc76f16d2 0x3f43958551068a) (w 0x13c4434919870a 0x248e2f98fa8923f 0xd22493c1191081 0x109c315434987a2))) (q (q (w 0x1ed4364871f051a 0x17f42e88bc50f66 0x1140088209036e 0x38fc11487fd0772) (w 0x1ad44898681131e 0x9941f7869f0f92 0x58c402428d8a6a 0x190415f44279046)) (q (w 0x37f421982ee8ba3 0x272238fc51b0a62 0x19fa3d9cf8111aa 0x313c18c467f86d2) (w 0x1abc7c08c491622 0x13cc01c47b5809e 0x4de09b80f091ab 0x40141098c850a79))))) (q (q (q (q (w 0x3ddc02787b30caa 0x148e29188a28427 0x9121b6c1d906d9 0x1ebc1488287051e) (w 0x1a0435a836d131e 0xa1e69a88a2848b 0xa4437f8b810095 0x24b67688dce9257)) (q (w 0x196c19e81c91b5d 0x13c4d186e10596 0xd541c981911722 0xe644be492f973a) (w 0xf4c1eb49358bce 0x1fc43cc849f0316 0x11ec755879f01f6 0x25dc1d083b308f2))) (q (q (w 0x1abc73d84e70a5a 0x1644e18613126a 0x18fc5ce8ecd05ea 0xb2c19e81c70cb6) (w 0x2264759892f1b9e 0x26ec1c981911722 0x1c0c3bf88f70e02 0x3c24038810b02a6)) (q (w 0x131a07dc9a3009e 0x3ec1ad818b850a 0x13c1c982f500e2 0x197437040fb9346) (w 0x11b40de835502f6 0xecc07d823a8767 0xe4c0c88b9d1346 0x8cc0c5835881f7)))) (q (q (q (w 0xe641d6418b80e2 0x24357802b0bce 0xece1aa8a4305d2 0x22843608eb11749) (w 0x1e043ed8479114a 0x218c59087410e72 0xe840278f091132 0xd6c142893f0056)) (q (w 0x13c17a808b0766 0x373c32a863f0656 0x2fe40bd81c7037a 0x62c11a81ef0726) (w 0xe4c17a817b037a 0x2f45fc85f11d66 0x35920c5c04f0bee 0x27aa1d9cf8108be))) (q (q (w 0x78c1ae83b302d6 0xe4c02780bd0316 0x64419580fa8317 0x374207dc3930316) (w 0x98c0bd8d090cba 0x3ee07d826f04d2 0x62e13789031b9d 0x1caa0c8c49b1149)) (q (w 0x5ac784832b8fda 0x42c331826f009e 0x5ec0c582c906b6 0x16469e418b84d2) (w 0x2c44c681f1125a 0x3ec027818b0726 0x62c0f181a88317 0x205207dc04f01f6))))))) (q (q (q (q (q (q (w 0x13220c5c8bb11e2 0xcc29683a10a0a 0x13cc273810b2062 0x14b43c086c284d3) (w 0x1431480330f9e 0x9a41ad8dbf050a 0x2164784818b0852 0xcd40b2816d09e6)) (q (w 0x1abc6c683930d0a 0x2554107820d0c7e 0x228c82e81a9039e 0x5e407d804f1132) (w 0x1954372403382ea 0x62e0278955041a 0x6a678486550655 0x13ac6b287b30a79))) (q (q (w 0x42c027852b0352 0xd7468b8eed088e 0x1b920d4c0330316 0x13c3578f8121be) (w 0x5b40d4826982ea 0x19e20d4c0fb0066 0x13cc0a481a91da6 0xd741ac816d04d2)) (q (w 0xce01980fb0316 0xcc58089eb1ab1 0x166a019c04f02d6 0x373c7cc84cf0b56) (w 0xcc02786551b96 0x14ac349418b9602 0x5ec6fd81c50386 0x9a633181a98066)))) (q (q (q (w 0xb1c1c9816d21bd 0x1aac07d81a902ee 0x30a0d4cb0104d2 0xb3a054c46b0152) (w 0x14ac34a40c3865a 0x5ec6fd81c3038a 0xd6c0a480a90186 0x2a601982690352)) (q (w 0x21647848d770c2d 0x37ec0e7823f04ee 0x2a4624817b189a 0xcc07d804f0316) (w 0x185c4fe85748153 0xb1436288168187 0x1e4402881f0dda 0xc1c4184149a00e))) (q (q (w 0x15640618f19030e 0xbd479140c38292 0x1c0c1c981870db2 0x30c0ac823f0eea) (w 0x8da061c04f0292 0x278c33d86030c7e 0x944381870511ee 0x21a40ac85690d82)) (q (w 0x2154437880b10da 0x216478480c31c2a 0x13c05480fb1132 0x52602788628187) (w 0x1c0c0e786d920ad 0x35dc0c381591222 0xa144b08e768317 0x20c403c830711ce))))) (q (q (q (q (w 0x5240c588c9102e 0x30c02c80a90066 0x13c78480fb10b2 0x1645b140c382da) (w 0x8fc30b418b8186 0x73c2ba82f50726 0x21646bb8f090292 0x6a607d816d009e)) (q (w 0xd7408587ed091d 0x62c05488990352 0x39da054c285009e 0x16407d8033163e) (w 0xe8a019c0a90186 0x18240bd8e7706aa 0xca054c2790bda 0x2d8c3f7403382d6))) (q (q (w 0x22641c688a31f02 0x19dc50a40c380b2 0x228c2118f811b06 0x14dc09e86270cda) (w 0x1d4c3cb80990706 0x1c3436b863f0da6 0x1a5c1608aa902e6 0x1c0c3bf87010f92)) (q (w 0x44442240fb80b2 0x30c45c80fb069e 0x1c044b58899070a 0x3c2c0ec81d10202) (w 0xcc42c81d7009e 0x21640ec88c309e6 0xe0c0a087588187 0x1b4c3a9842b0d9e)))) (q (q (q (w 0xd3c16081730e1a 0x61c06188b90246 0xe1408082df1642 0x7640eb81d10d2e) (w 0x26ec4b5847110b2 0x30e38186d90e02 0x5fc79183031e25 0x76438186d90186)) (q (w 0x5b440c40c390b2 0x252c47740fb80f2 0x3e02080c111060e 0x228c44c89a10906) (w 0x19c485f8f970186 0x54c38087c9030e 0x5fc3778f610442 0x7647c8818503a2))) (q (q (w 0x13c42c83411e16 0x189c01d40c381fa 0x30c35e869920fa 0x1c044b587c9069e) (w 0x1e5c7b0853702a6 0x8840e886d70dde 0x3e440c3818502fe 0x21641a08f0b03b2)) (q (w 0x233201dc0fd009e 0x1b6408040c38042 0x212c3fa80cf0e06 0x3f4027886b02ca) (w 0x21f40618a151e26 0x20ca061c21901fa 0xa14085816b11de 0x1a5c1ac835d20d6)))))) (q (q (q (q (q (w 0x40607e804f10d6 0x234c35d802111a1 0x73c46680c30202 0x313446a8f808187) (w 0x40602780331f76 0x239c17a82f90075 0x3ec06788fb0ab2 0x20cc42588190aaa)) (q (w 0x8640b5816502da 0x40443e804f10d6 0x17ec3f786bd11a6 0xee07e81cf0186) (w 0x206a061c249114d 0x280a07dc8210d7a 0x6140a0c2930512 0x54e16e82db02fe))) (q (q (w 0x13c43886bd10d9 0x40407e418b81fa 0x3f419686a88353 0x73c0d480b88387) (w 0x21b4360886e8353 0x1fb20e8c0fd009e 0xbc3b241a98352 0x51403284510e3a)) (q (w 0x434053837f0286 0x1c3450187530176 0xe1447382f902e6 0x1af40e981d901fa) (w 0x15640c2817f0e06 0x1c1437487010df6 0xbe03c80cf02b2 0x84c24a802d14f5)))) (q (q (q (w 0xbc16981531146 0x156438186f70db2 0x42fc067807902b2 0x209c41f880d1a96) (w 0x5ac0b2816d0d7a 0x6a4785907d0ec6 0x76c0ec80fd009e 0x2d8c43d402d8076)) (q (w 0x1c0c36c82dd030e 0x1e4183805902b2 0x209c4068a150e8a 0x3f40b5816d0042) (w 0xb401d81d90432 0x73c4fd88e6805f 0x36aa0a9c079005e 0x14f478c82df050a))) (q (q (w 0x13c684817b0796 0x56438186d9039e 0xb40178d5900f2 0x14d47c441a981fa) (w 0x3f40278f191192 0x29c21688ae846f 0xb4c50180bb021a 0xe4c11f8559030a)) (q (w 0x6a445182370bde 0x1e6c2fd816510a2 0xc1c03c81590e06 0x1e9c07e802d05ea) (w 0xec0e982f90dae 0x1b1a053c1530606 0x17ec1c280a70d2e 0x1c3407e802d060e))))) (q (q (q (q (w 0xc0c01d81d305f2 0x29e016802102a6 0x5ac41d86bb1071 0x5ac41540bb81fa) (w 0x29e07e80a702a7 0xe4c13e816b0ef9 0x1c0c36c82db05ea 0x2c04142810b02aa)) (q (w 0x6a607e835906ba 0x6a40b680210e6d 0x73c07e802f014e 0x2a41c9402f805a) (w 0xe429840a79ab2 0x18742ef829914ee 0x7244c68bd70206 0x29c1c88da7067a))) (q (q (w 0xd7402c89a31b92 0x21bc35d88710066 0x3f4027816b0042 0x29e07e804f10be) (w 0x4241df801d006d 0x33c0a9401d8916 0xb4053802f006f 0x8640e7803b03b2)) (q (w 0x371c35c402d81fa 0x9e4139903700b2 0x1aec437402f81fa 0x1cdc33280cf10e2) (w 0x3f402780210176 0xb407e827d005e 0xf3c332402f847e 0x62c0b5816d01f6)))) (q (q (q (w 0xbc11f802d01fa 0x29e0b6907e8077 0x3f402785070566 0x1d241be86ec8153) (w 0x1d8c07e816502da 0x8fc01682190152 0x1bb2054c03b005e 0x5ac0b683cf0cca)) (q (w 0x2ee11f80fd03a2 0x12a4084c0b70629 0xb2405d850702d6 0x13c0548033198a) (w 0x164017802d01fa 0x404109402f8076 0x3e046e5852b21d2 0x239c431403b8666))) (q (q (w 0x5ac0b68d771056 0x3f4027839305ea 0x185a017c02f050a 0x3f402780791e12) (w 0x2ee089879e8153 0x1b9a080c4f30e25 0x84061415380f2 0x6a606788268317)) (q (w 0x3bfa0e4c63d1145 0x35dc067891116c6 0x218c0b5816d1056 0x16407e802d009e) (w 0x187c6c6418b8316 0x9260b5833c846f 0x9a607e804f0726 0x381c2d083d51789)))))))) (q (q (q (q (q (q (w 0x61c0c285390da6 0x8a438788e5051e 0x5cc37780cf11ce 0x1c1441a87ab12f2) (w 0x81c1b582510e02 0x1bb40a9837d0c16 0x1d8c0b2816d0e92 0xcc473b81d10fde)) (q (w 0x8640ba81ad0666 0x1a5c0c5802f005a 0x54e07e839305ea 0xd6c844824b14d9) (w 0x1a1c125c6b70066 0x83c4aa89eb1cf6 0x59402783591cee 0x420c47f426f81fa))) (q (q (w 0x9de0c5802d116e 0x19a45d983bd05c9 0x15042988b110bf2 0xec18f86870d0a) (w 0x2aa435782cb04d2 0x1adc07e839309e6 0x5b40b2827684d3 0xe4c0b5826f04d2)) (q (w 0x62c0a9802f01fa 0x30241ac41538432 0x5ac3fd882284d3 0x9be07e804f107a) (w 0x13c42f816b0351 0x8fc26e41a981fa 0x9bc0ac81a9005a 0x8fc112872d0dba)))) (q (q (q (w 0xbc0a98269005a 0x2e407e81650432 0x94402a402f8316 0x1561148225058a) (w 0xba0a9c2190bf1 0x157a017c0fd037e 0xbc35c41a9a012 0x32dc109422580b2)) (q (w 0x24cc3bc42139f02 0x2a412888a084d3 0x3ec017802d1346 0x89407e816b02da) (w 0xbe58f802d8316 0x13cc12580390211 0x12a44d181c30f6a 0x5b410c804f0066))) (q (q (w 0x2a601080fd02ca 0x3f40278d4b0111 0x3ee17a88e68113 0xa446bb8b031c6e) (w 0x20ac05c80a90112 0x3f40b68021005e 0x20b2084c4a91146 0x2f241cc83c101f6)) (q (w 0x2241488d77088a 0x42425487311146 0xbc05c80a90426 0x3f40b680211056) (w 0x39bc09b894881f7 0x1abc2ec85a5073e 0x3ec279843f14ae 0x13c25487310212))))) (q (q (q (q (w 0xb4054821302ca 0x3f4010802f0172 0x4262798fcc81f7 0x20b209bc2f50a2d) (w 0x4dc1c98283038a 0x3f435785db0bb2 0x62e0168d770432 0x4de35381370d1d)) (q (w 0xe4c34983371539 0x1aac31f844905ea 0x62c273852b026e 0x3ec44c8f090212) (w 0x13c10988a30522 0x2a404481650432 0x35dc010802f0172 0x1ae407e816d005a))) (q (q (w 0x2260a480fc805f 0x2a61b5828b069d 0x84000802f0111 0x2261638392805f) (w 0x3ee01780590185 0x3f2084c02f0185 0x236c3f841378726 0xb2c7008aa903a2)) (q (w 0x4de016813705ea 0x7420a4c7ad0ec5 0x131417a810b0fc2 0x4dc0a483930f8e) (w 0x4de07e802d0432 0x1eb40a4c6c11069 0xbc01681371072 0x25dc0818bea826f)))) (q (q (q (w 0x37ac65f8cff09e6 0x62e084802d0ba6 0x29a0e1c4231111 0x42409b82190316) (w 0x2e6445140a781fa 0xb407d8960826f 0x1c2c3a8837e8317 0xb407d8b1e8427)) (q (w 0x61c58f8798844b 0xb407d80a703a2 0x1562053c02f0316 0x1bb427280791e12) (w 0x8fc138852b030e 0x1abc58f83930f32 0x3ec0e8817b0bb6 0x13c01780a7067a))) (q (q (w 0x1eb207dc02d01fa 0x3f407d817b04e6 0x1212053c0a7005a 0x29e01780a70316) (w 0x235a07dc1491071 0x56412887030e7a 0x1bb403c88f5019e 0x7443cc818702da)) (q (w 0x526112802f01fa 0x3ea0c5c2790f59 0x29c084818b0292 0x5ac01680fd005e) (w 0x1764534402d81fa 0x1a3435586ad0792 0xbe07e832d0cc6 0x1fb2053c95f1145)))))) (q (q (w 0xb442c89090be2 0x5ec5808fba81f7 0x216407d82631d4a 0xea084c0fd005a) (w 0x3f407d832d1602 0x183447288748077 0x2c44518335079e 0x3ec02783930076)) (q (w 0xb442c810902ca 0x3f4027886301fa 0x20bc47287f48213 0x219c423861510f2) (w 0xa4c0fd009e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1966303),(5,139100771770541),(9,15975456864322124636174),(12,131955892592797),(13,9335043359741414219832),(14,36890458415883496521294012752573137040),(15,5756032738067560767504),(16,16712081537),(17,999917878961627271),(22,1056815),(23,9335174026811428741249),(24,62870636635062723996123271),(25,139102583791803),(26,623991300118711864744724520982),(27,12952461335),(28,133605495619799),(29,1139544312092500097),(37,576524531696025650),(38,702645112874147868),(39,1581239),(41,1094501167717859475),(42,747788327763868571996120236046),(43,9298280541962477576307),(44,2072799),(47,8929291606847599067341),(48,133605562474679),(49,13651113095330943262770),(52,97315369525304),(58,1752057489169498129),(63,1697181528371671154694),(66,515041091276016255618467856520),(68,106115020251312),(69,117659959230615),(71,1139543212648145069),(72,109412029908191688335450154),(73,2398310943704054120463),(75,2454461274771610029127131088437254),(83,1139547609016713330),(84,11585073224685896048666),(88,75264561364439886183399599),(89,4908922549543367785345734207529010),(91,1089987120515678387),(92,16913399937),(93,3357559653233391280150),(94,16040878255),(96,9335146994218279608473),(97,16913465473),(98,5030639291597622262496612872216744),(108,11437373171306787553299),(113,960732746783178471124440047654),(115,916146356987535491015058538524),(116,8523395679932774555783),(121,1094506113641406611),(122,129207314825421),(123,891425033308082321392344514600),(125,16980574337),(126,1572993),(127,138555110080629),(128,139102919475354),(129,16174973137),(131,73148646198845036336513074),(132,139103925444699),(135,1094477525533655194),(138,7932924208295196278922),(139,3440768),(142,1630361895557537869),(146,1824007880823758854),(147,1612345298024603689),(148,62126769504303),(149,120407060603014),(151,1094492921246458006),(155,8707921675711766282354),(157,71939757254718454420955282),(160,284758549830683712087677796358),(164,539798078672994439171815661658),(168,8966176092743833968815),(169,1080995317913796655),(170,19193348118),(171,19193348110),(172,19193315342),(184,911232676960712175905661231149),(185,222104838832168),(192,9335174030109896605879),(193,13208413748962376736809),(200,136345415245849),(201,100616656707630),(203,9187320822455069933703),(205,5111756551216299013700069774164103),(210,71939609680754869359984774),(211,71939572589096243238879400),(212,71939646596776408078753966),(213,8892402629447102603444),(217,891425031574052344718489616454),(223,12952395791),(225,1932160244524965910),(228,124258908258418),(230,1103514964244193426),(238,8929061902373466005673),(242,128108541304966),(244,72846562281880571306672304),(246,73450766923757856256327884),(251,76473450479738993033724076),(253,71939720181063231424790694),(264,139104932995288),(265,37479061866046405835325480),(266,138554573168781),(273,11142342363015744405542),(279,8634076146574324023435),(283,1139547061005746291),(289,1121499123901980838),(290,38690238422652146703327279),(292,9150454357005060964520),(299,157233317068817),(302,75264192533143952200892568),(304,33851841631294956146851856),(306,576519582752784426),(308,166579165937681),(309,931005870987166365753912754266),(310,8634112156672665083962),(317,106115221585966),(320,6789226048229694988314),(323,1017933926738837618),(326,21270163236108662985882585866734747686),(333,34456525938062699905761286),(335,8634112154473641828406),(351,563013732679901244),(354,8486322008206566809616),(372,8966135554849025515698),(373,1139531116678127770),(375,8486502191785355919569),(390,8966135555948537143477),(391,576496489585778713),(394,67103352950441142543343768),(395,36269877760486248263516184),(396,73148867591322213893497014),(397,9187573055373639868629),(399,139104932815061),(400,128656887865482),(401,72544183090809514660061227),(402,157242377297946),(407,1121502422168363180),(412,8966135553199758074039),(413,9150449853405433594033),(415,986391134678147211),(419,91276150149420264703877134),(420,7505387883296789250697935456788507),(425,7627097208897392872371151748735037),(427,3173164278885084381190),(432,1558331241366511698),(438,38690238395604160391561263),(439,8855301932278463569979),(440,1094495670428688586),(443,102815948431406),(448,37478951172067865624117276),(452,96718788444595699669467183),(459,576522881690370096),(468,131954280636463),(477,36271648864106050285371436),(479,7416487435122425118868),(482,1135044011537080521),(486,954879131560116373),(487,10200997911),(492,1116998272919207993),(493,8486470650642897944723),(495,1071984815761375278),(496,10552672619533012271118),(497,8966176086696251818199),(500,76171255940843675956478008),(501,91277847448039477437923375),(502,1139543212379840688),(505,37480722275687667310362664),(510,1058470172212961421),(514,1035948325248360595),(515,1288149352678916110),(516,1139547611231822045),(518,74055672627484382402666666),(519,1441220604597854264),(521,9335169526511544410281),(522,14228791441),(523,648544737774845974),(526,1441214007528095791),(531,83564762955792),(546,599232500440088166436014022856),(550,59822521210098784730594229708680224808),(553,921139219441970303187357696050),(557,10183021592041931055122),(558,1121529914053157037),(562,62126769537071),(567,576493741612089370),(570,1187868),(571,1540279456911474710),(574,9187577560622870315190),(576,66524816007216),(579,1121528813870055600),(580,75264598429080214484648136),(583,100064148774938),(587,1286168),(588,3506368),(590,136347495104528),(591,1558296054712582170),(592,16174997679),(593,136903762043084),(594,626468691945015070882100207680),(595,106114953126033),(599,119311441690777),(602,136903761952921),(607,4722911482202137485337),(608,13577380161132188737607),(613,65893541556476893261807672),(614,8590114830),(619,1085496717980573866),(620,1085496717511073962),(621,623994324130717185557264957612),(625,589330187723301519778324537516),(626,1139529467410391213),(630,68723839295536),(635,139103053766856),(636,121510733349021),(637,3506304),(638,70373106745392),(640,15053083657681976754216),(641,13356577748428912345130),(646,1139547611231355037),(647,12766281925974237085811),(648,138549002207248),(649,21270183530899178409064774434367635505),(650,1139547611097522381),(655,19194306586),(656,307042983687456023622700843014),(657,1058472919313989746),(658,9335147008513407549609),(663,1932092074401251350),(675,175926223011888),(679,11142698173774585741350),(680,70373106745400),(683,128106460790951),(684,216198623187353614),(685,1441218405574451217),(686,316944991036607071517747134482),(688,72544146395566073649102998),(689,1020135438933372122259186524185),(690,846816880043501910492797386774),(697,1253404),(699,1035949974918717653),(700,14905446625006609326090),(702,101716906614955),(705,576522879072960529),(706,1187864),(707,9187564047073933918377),(710,73450914353572713774268550),(712,5111781311226268831380319266767016),(715,1117024661869609007),(716,563012080190840849),(719,563016481593196636),(721,11806956639300933394492),(723,1139547611097555148),(727,563016481593032760),(728,4722848401019082522671),(729,8781708649256550039720),(730,563013732679901276),(732,157234122432534),(733,1139547611231518904),(742,33853944816841031007174696),(743,139102986526891),(744,4612231017211802509372),(746,1094503917571219660),(747,544997684231733304),(750,73148646198845033249505318),(753,117277610995353481179004945),(756,74962256325246109491724454),(767,76473745650164369345388712),(773,157234122432526),(774,1288131758479073302),(775,70373106712624),(778,981884784526180375),(781,74962293209700666021634190),(785,1950129011758063633),(790,576491542320398358),(791,126454105686044),(795,132504104607790),(797,75264598474125007253766312),(801,576527280542253112),(805,37783396497502685851615297),(806,869295895233290408),(807,14905261979072161218600),(808,601709892007997357694217724042),(809,162181455118376),(812,1121529913650462901),(816,126450682527768),(819,1139545409590984885),(820,76473487368719694414119116),(821,562999985562935343),(822,67103500542408130997485714),(825,4722830383870988599310),(831,7708108006276379245455877534654523),(832,3539072),(836,72846267115958794622501064),(840,544757696995541912651406917772),(845,1094495120403931271),(846,4722659249833927458833),(847,3408000),(849,819740904289173527),(857,9187451436740136829100),(858,3473536),(863,9187573043827760636039),(868,213856219643910),(869,121510666264714),(870,218254266155014),(872,34456525915544702910005266),(873,222652312666118),(874,224851335921670),(875,224853617901608),(876,3449143),(877,37783101309046965024546833),(878,3514655),(879,3547451),(881,2269453),(885,1121522765482557640),(887,213308745809960),(888,216057524879400),(890,1121523864993988761),(894,3547421),(895,4722884429266077171738),(899,8929174493463661822102),(900,3547423),(902,220455571390504),(904,2957639),(905,120960977617050),(906,28110587807869520008265734),(907,3186987),(909,162179173138438),(911,8966203113791641288919),(914,3408064),(915,10537279512),(916,1121514516997619865),(917,8590147606),(919,562985691509047338),(920,9335174029561080512725),(921,3186995),(924,3383607),(925,9150449853955188408377),(927,73450582451812417874075794),(929,3547447),(931,6125540257300004097690147737665578),(933,1121498023584923801),(934,33853944816850376856051752),(935,563016481593065532),(938,126454374121496),(943,4722884455657577693222),(944,3318099),(947,576524531696156754),(948,157236001693722),(949,224306009833544),(950,1824024375511933004),(951,1842034374364004401),(953,76473708761184222754242733),(956,157233317101585),(957,846825949201222249091968204888),(959,3449175),(960,3514711),(961,9150422813657874776121),(962,139104932954226),(963,544999334170386520),(964,576529476142719032),(965,3514715),(966,70373106638865),(967,3383424),(968,8670969634171383144587),(969,5111781311226268831380321414512840),(970,136903963369553),(973,3449191),(974,1121528813870055577),(980,15772401710),(981,3416427),(982,139104396075184),(983,3481963),(984,70374851567630),(985,1139547611231740120),(987,492749472607348385689250130003689879191592),(988,1094498968694907027),(990,13651153631026661179442),(991,12765664863547799822362),(992,160950038792278780000107315206),(993,8191327264457543311495),(994,157233853972505),(995,102816753819802),(997,3449203),(998,1053964373293752467),(1000,1135039051855257647),(1004,981886985563209856),(1006,9866182799),(1007,8117526775161846710412),(1009,102265051414550),(1010,11806492703664504242205),(1011,9003105606939157643476),(1013,6287829244992428595538186706436102),(1017,1121528813870252205),(1019,28455182449),(1020,563012080190840879),(1022,576487143736950822),(1023,11806479223652350386231),(1024,36573880323514957748928556),(1025,9335052420824390131869),(1028,1080969473349263407),(1033,75264598460616408066244776),(1038,157244525559834),(1042,1135009371148263485),(1044,1116998270905163831),(1046,136904768585912),(1051,1058470171944280203),(1063,1540331134025130066),(1067,32038452901873012317683722),(1069,1080959577744744497),(1070,9335052420824926757018),(1074,6368939076971017257972522568499240),(1083,4722830383871055749134),(1088,599232500440088165882096926854),(1092,1932092624492707862),(1097,8929061901823173116039),(1108,623996742166783320956839018631),(1109,136352328237113),(1110,576493741612023834),(1112,85772174852112),(1113,8633940996796946661425),(1114,2351232),(1118,126451555590243),(1123,111834567592453645356679218),(1127,9335137995814782705837),(1134,105563585749051),(1135,4722848401019082498074),(1136,544997681681326127),(1137,1360149213027319825),(1140,4722884429816101527578),(1141,6490688005465813075732292052393990),(1142,9298240006267967332527),(1145,3547457),(1147,3449209),(1148,1094503917638443206),(1150,13872496542763753201752),(1152,4722641234886266380313),(1154,1288149352678817839),(1155,576527279736946744),(1156,2072814),(1157,1139543759182487725),(1158,1697914241036337190),(1159,3099395317540793450536),(1160,211692274780913678),(1161,3481959),(1162,8523229028602338467990),(1163,1012673642373863717014589546536),(1164,292766415130648598),(1165,1288149352678916118),(1166,74962256325246109491986630),(1167,1499200),(1168,76171219038350535755694252),(1169,8966176092743229816966),(1170,11142297321521979711530),(1171,7084252335878412132379),(1172,576496490189807633),(1173,4503239691821367914301845013979178),(1174,76473708765688922161750188),(1176,1441214007528063023),(1180,70374851321870),(1183,1094477525801844870),(1184,11437526296992653131814),(1186,626472622208528154501192302766),(1188,999917328803635350),(1190,1085489568872742976),(1191,1062978716488294539),(1200,16175161566),(1201,9335137999664885547210),(1204,4722848400468722704410),(1205,3416379),(1209,9298023770806375309376),(1210,1121522765482574024),(1211,16980353224),(1212,3481903),(1213,1540297598853333017),(1217,1292580925569687590),(1221,9150638968851158327395),(1223,3547439),(1226,9335052420824927125704),(1227,3416445),(1233,1949911),(1234,139104396075208),(1236,842269349062525062),(1237,16980517069),(1238,282266651374322594358569009170),(1239,75264635318068610969821394),(1240,132504104665263),(1241,8781713157805590659281),(1242,1139547611231699122),(1244,1094504467595583658),(1245,3416411),(1248,9335174030110299455672),(1249,15503966383),(1251,139104395960529),(1256,9335174030110903435433),(1260,8486340029205837258813),(1261,13208413754460270542886),(1262,74962293218737005958398120),(1263,1035930179346415643),(1265,3481969),(1270,11806492703664302841873),(1275,8486484158686758821927),(1280,1918659564040838266886),(1281,32340684347767820887670790),(1284,11142315338119445266446),(1285,9150639008432972570679),(1286,828762947891413043),(1288,1085496717980688557),(1290,9150639005139001606187),(1291,1094477526070509718),(1292,13208332681418425950255),(1294,11585073225236054728730),(1295,1071985919098314891),(1297,1071985919098216587),(1298,11806461178466844139537),(1300,1139543212648317098),(1302,16980344949),(1305,67103316034431699526033555),(1306,139102986346675),(1307,1071985919098724522),(1313,133605830647955),(1315,1085497268072218825),(1316,76171477315281164759916679),(1317,138546586230899),(1319,1080943079768596527),(1320,14020088508102268911676),(1321,76473745663672971553325268),(1323,136903963369680),(1325,1094495120403939478),(1329,76171292834334579537576138),(1330,7084252354570109820987),(1335,999917328870744214),(1336,999919527894032538),(1339,14564384972),(1341,16711885004),(1343,100615380688935),(1347,9298280542513307254996),(1348,14832853192),(1350,8634112159971199967296),(1352,136903694032953),(1354,9187577558973267247304),(1355,1914056233065988110),(1361,8966117539351138853014),(1362,133605831188693),(1364,16980541659),(1366,819734300642893839),(1367,157236001456153),(1372,1099011915513651410),(1375,1121518367436062870),(1389,3911052058430999183366),(1390,1099011914909311159),(1394,1396217593001820182),(1395,9335052421375286984909),(1401,837765199746654355),(1406,999917878962176135),(1408,139104932995265),(1411,9187577558973267239112),(1416,130307027828941),(1418,13208413754460270772294),(1421,9187550532427432263849),(1423,15772475614),(1424,1396163716999209010),(1425,8966176093294126874824),(1430,11585037213481465954351),(1431,1080992019110232231),(1435,9298276039463033012434),(1437,1121530461929537689),(1439,8781713157805590659276),(1440,139104530301141),(1442,1121528814205984976),(1443,11806425149669825175577),(1449,1414166021082071069),(1451,132504104632497),(1452,36573289955642605348159528),(1454,1288079527045947421),(1456,133605831123122),(1457,16175128798),(1459,1842129483595890698),(1468,1288079527045734425),(1473,133603213631642),(1475,1121529912576630989),(1477,1121529914053157077),(1480,136902151184556),(1483,32038452888361113923944458),(1487,1666466560019808338),(1488,75264524642109965081100456),(1493,62476251402708055010567876863376916520),(1494,1666430276203339874),(1502,1558314196654506013),(1507,114852675792886373922201692),(1508,73148203422957272563351750),(1512,76171477315286115515269330),(1514,1094504467595583690),(1516,8191327264457341984921),(1518,15906463915),(1519,1085496717980950733),(1520,8523395679382683443335),(1521,1630361895557636173),(1524,15973703895),(1527,1071983720075436198),(1528,74962367014719950362837190),(1539,1089988771796639931),(1544,8929224050653896777929),(1550,599233709365912283561411625098),(1551,599233709365916789913845137612),(1552,1121529362820833482),(1557,71939646596776408078729384),(1558,1139544862318362829),(1560,1121528814004502732),(1563,9298280542513307295960),(1567,1121523865061171353),(1569,1441220604597854256),(1571,139103993299117),(1574,1089973926376145066),(1581,1121523865061089449),(1585,136903627743435),(1586,623997044361407791259610415304),(1592,9335174031210750632136),(1595,1067475172176052429),(1597,1441220608355999797),(1599,8486484144393913065499),(1601,71939757254709658328088714),(1603,1121530462131069129),(1604,134702725243034),(1606,157236001693710),(1609,1121529913046376658),(1610,1121529913046393045),(1613,1094477525197996179),(1614,17531416866987303042629638),(1618,1121523315305160857),(1619,76473708765688922161709228),(1620,12618090910408166268950),(1625,1139547609419415733),(1635,12953518129),(1643,32038674276311596202786826),(1644,102816082509963),(1645,118210788794518),(1647,1288079524361379857),(1650,1094503917571096746),(1653,1071953480081825807),(1654,11437499272096421175318),(1656,14020966716625669070901),(1657,1747432393037717551),(1658,1824007880018452495),(1659,14832697501),(1660,999917878492332189),(1661,11806492703664504217625),(1662,1819489987075645487),(1664,133605831155925),(1669,8670987650769452613770),(1670,133603213394067),(1673,1121529913046163637),(1675,12550750355),(1677,157236269916174),(1678,9335052420824927109274),(1681,1121523865061097589),(1682,1103514961828012178),(1684,9335169526511208620205),(1686,8966135548799832473746),(1687,8486502191235264069775),(1688,8486502191235264069766),(1691,1094498968963571893),(1693,73450582456316567458594962),(1694,16175055023),(1696,1040432681274695830),(1699,31131758528153741401669642),(1703,164380478373928),(1706,11437499272096421175334),(1708,132504104665261),(1711,12483526683),(1712,1071983720074961031),(1714,1139547611231699154),(1717,8634058074443668545626),(1722,164378196393990),(1723,9664061455),(1725,1080966175620202523),(1726,17531121683048928624328710),(1730,55012618834602977764950150),(1731,8818534579561804955823),(1736,824256600088977543),(1741,995415378779332754),(1743,9335124487216131694765),(1746,15772401839),(1748,55919534564749182701256838),(1749,9298276039463032750258),(1751,1085498367650988208),(1752,616567590146589204267715207318),(1753,106114751733806),(1755,8634076146023963771018),(1756,968374537145409671),(1757,8670987648018593210506),(1767,1139544862251368620),(1770,1135028616763613340),(1771,122609775304850),(1775,623997044361407791257462661287),(1778,13577348635934797389872),(1779,111225640025577860217970735),(1781,139104396075228),(1784,1121528814205984944),(1785,1053963273782313164),(1788,139104932954293),(1790,1085489570752692436),(1791,16175194158),(1795,13355929156955920621615),(1797,8043744303020015943879),(1798,56221839824645732097507474),(1799,596759038692839543301761269936),(1812,8597218688323234226386),(1816,132505177284623),(1819,9187478466036227449016),(1820,121510733488343),(1823,13208386729564038815782),(1831,74962293209700666021634215),(1833,1949905),(1834,9298276032309361516649),(1835,1080985970655518864),(1836,14462490573459618586630),(1837,1103480874954039442),(1847,120960977551514),(1851,1053945129088696492),(1853,16980476123),(1856,968375087236792473),(1859,139104395952301),(1861,16175128791),(1862,1139547061408899245),(1867,842273747646120104),(1874,136902151102633),(1883,1099011914909573335),(1884,1094495120471548039),(1885,224852074258438),(1890,6899911046515666509959),(1898,136903225057464),(1904,76473708765688922161709233),(1905,16322417233370934451429382),(1906,968375087236792467),(1910,16980533461),(1915,76171366630310925731004551),(1919,126456051392551),(1921,119857236893723),(1924,117659959230487),(1932,9150620988537844391975),(1937,1396163716999208998),(1938,6125438744705404038538038238920710),(1941,11806492703664571342873),(1948,222654258888719),(1954,136901614207129),(1959,297140974715081595626671513649),(1961,10847144907794660253719),(1966,1914089222441812010),(1968,213858971246598),(1970,136905573728409),(1972,1085498367919128721),(1976,8966135553199758000274),(1977,1396207697397170198),(1980,213858702778378),(1984,139104933011676),(1986,13872496542763753201720),(1988,891425031574052344718489354278),(1990,767614100285683728870908674075),(1991,16624648692778191305195530),(1995,61479310120983581885907971940762877992),(1999,950361788171845811),(2000,1918673077040220094479),(2013,1139547611030438069),(2014,1139544311555612853),(2016,1010267275345448851108805279782),(2017,7261399777570449922909246547361830),(2020,101167352037399),(2021,16980476061),(2025,9150404801458388541468),(2027,19646963250823611354791942),(2028,130304678666394),(2030,1071953479478657070),(2036,842267148361449518),(2038,9187573052623585460403),(2041,12214525975),(2042,102816216883354),(2044,106114953125934),(2049,100059920670745),(2050,9335174031209408135340),(2054,9150404794861318774800),(2056,1080983767806246939),(2059,136904768684089),(2067,100616455241785),(2068,1121528813870317752),(2072,119857237680263),(2075,134702188298408),(2085,1121529912375025817),(2086,133603213615258),(2088,139104060399773),(2092,74962367014719950362878150),(2094,1139543762806513837),(2097,108203104088588605979025455),(2104,7626800101776549144912080545464376),(2105,1139544862251368629),(2110,8855491099955487432747),(2118,842273747645841542),(2120,1288131758479573079),(2126,138554573144173),(2131,69521425950599285541626006),(2136,157244794028054),(2143,9298212957725321977899),(2150,14631256091),(2167,12953198616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574520 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c401180250469 0x307c6c38949087e 0x17941078531073e 0x2aa418f86af0d0e) (w 0x2c4451814909e6 0x42402782630076 0x1ae40b280fb02d6 0x16407e802d10b2)) (q (w 0x2c047dd8ea502f6 0x3f4016885901f6 0x2c047528fbb0c9a 0x3f4016885901f6) (w 0x3f45c880fa8047 0xee1978858804b 0x32ca058c4a31965 0x9401180fb005e))) (q (q (w 0x3f407d8ea502f6 0x1b2012c02d10b2 0x1abc0a5809507f2 0x8e410b894f0b6e) (w 0x9413181e70bb6 0xb442c80230bea 0x36ac451402381fa 0x8401180c2804b)) (q (w 0x22d4010c0230172 0xb601086808047 0x228a017c15f079d 0x14c451406d9936) (w 0x25601084cc80a7 0x21fc448836f09f9 0x1fcc31d40b98042 0x2fc37180668187)))) (q (q (q (w 0x1094104803f011a 0x51c0a286a519e2 0xdec2748bbd09fa 0x1e3c3f486f90eae) (w 0x2de468d869f1376 0x1cac06b84fb0dba 0x127a01fc0210226 0x1be44dd814707e2)) (q (w 0xdec3c7869f007e 0x226401084e90226 0x1464443889b0a36 0xfe02c88a71086) (w 0x247459f86111b09 0xe6c1ce81f31446 0xb2415387e70012 0x65429d86b7018a))) (q (q (w 0x19e28d89230aae 0x14ec35b905909b5 0x28442bf817a811b 0x2fe29d851b061a) (w 0x1032062c0210711 0xe5a078c51903d6 0x2c5443d40fb8042 0x197c55c40fd90fe)) (q (w 0xbdc432410997a2 0x35da0a2c1b50522 0x26e44514149894e 0x5860b088428297) (w 0x2c20c5c53b0cb1 0x3eec6fc80330bb2 0x10f44514033865a 0x65630f82b68163))))) (q (q (q (q (w 0x228a0e8c2a11145 0xa9c45141e7854a 0x7ce31a88a283d7 0x228a10bc6391145) (w 0x24fc45142258a76 0x92e30f85408473 0xe3a131c6331145 0x187c15a426f8042)) (q (w 0x9ce30f844a84e3 0x19ea13bc6551145 0x8433e42798042 0xa6621988a28507) (w 0x228a150c4371145 0x110c45142a58876 0xace22088a2854f 0x181215ac6311145))) (q (q (w 0x8430042b78042 0xb2e0108602858f 0x228a167c0210d41 0x195c45142ab8556) (w 0xabe15788a285cb 0xe2a156c2ad1145 0x8430342f98042 0xc3630f853e8607)) (q (w 0x228a195c61f150d 0x84316432f966e 0xcce50b88a28663 0x228a19acb411145) (w 0x2e1c45143379dda 0xdae5e888a2867b 0x228a1bec61f1791 0x23e4451437f9716)))) (q (q (q (w 0xe26010878e8707 0x228a1c5c0210c85 0x8408b40c18182 0xe36010869e822f) (w 0x1ad21c7c02109f5 0x2a9445143918042 0xe8e5b088a2872f 0x228a1d9c0210e55)) (q (w 0x2f5445143c9992a 0xf1630f83c48797 0x228a1e9c61f1821 0x2fc445143d58fce) (w 0xfc668088a287af 0x33ea206c61f1841 0x34ec45144258042 0x10b669b88a28857))) (q (q (w 0x228a219c47d1145 0x187c632443794c6 0x10f668988a28877 0x228a220c61f186d) (w 0x843af44439b62 0x112e68688a28893 0x228a22fc0210ecd 0x2c8c451446b936a)) (q (w 0x11e675c88a288db 0x3a3223dceb71145 0x2b74451447d8c3e 0x121630f8ef68907) (w 0x3b82245c61f194d 0x34b4451449b8c3e 0x131663888a2894f 0x3caa237c02108dd)))))) (q (q (q (q (q (w 0x296c45144c78042 0x133601085b08993 0x228a267c02109f9 0x143445144db9f02) (w 0x13a67de88a289bb 0x377a275cf711145 0x840b844fb8c3e 0x13f667288a282e3)) (q (w 0x27b2282c0210ff9 0x8443b45078042 0x145e01088ac8a1b 0x41c2295c61f1899) (w 0x84474452d8042 0xfa630f83e88a6f 0x241a29cc61f20b9 0x843f1453b8042))) (q (q (w 0x77630f81dc8a7f 0x17722a0c0211251 0xc6c45145558c3e 0x155e30f89448637) (w 0x1c1a02fc61f00bd 0x187c44045758c3e 0x166e52488a28aff 0x228a2d0ca431145)) (q (w 0x8433940398072 0xdc61b888a28b4b 0x228a087c10f1145 0x3fb445141ed83da) (w 0x3fe30f80fe8b57 0x4a2d8c61f180d 0x187c60e40138042 0x177630f86688b6f)))) (q (q (q (w 0x11122f2c0210c1d 0x294c45144458c3e 0x18066b288a28bf3 0x3492204c4091145) (w 0x843f246038c3e 0x5460a888a28c0b 0x1572303c0210dfd 0x842f1455d8042)) (q (w 0x182601089388bc7 0x228a132c02104c9 0x2e0c45142e985d2 0xc6630f83188c1f) (w 0xa02030c0611145 0x187c46342818042 0x41e30f81068c27 0x130222ec45d1145))) (q (q (w 0x1afc45144c18042 0x3ce07988a28c2f 0x1a72025c0210095 0x187c0e646298042) (w 0x18b664988a2839b 0x123a318c6511145 0x4014451448f8042 0xf8e1f188a28c67)) (q (w 0x228a292c5251145 0x842c146358cb2 0x154601085508b07 0x2f1a31cc02112d1) (w 0x8425f463b8042 0x18f601087b0897f 0x228a321c0210fb1 0x204c451464d8f72))))) (q (q (q (q (w 0x1a601080688ca3 0x1e32187c021061d 0x16ec45146558042 0x195e82688a28b77) (w 0x237a32cc73f1145 0x1754451465b8042 0x122624488a28bab 0x2ce30f80210165)) (q (w 0x224a32ec61f0ef5 0x1a6c451465f8c3e 0x16362c688a28cc7 0x228a332caa31145) (w 0x84311412f825e 0x19a601088ea8c47 0x228a05bc61f016d 0x8428946739152))) (q (q (w 0xce619c88a28a27 0x242a33bc0211201 0x8448b46798c3e 0xa36010828c8cf7) (w 0x228a33ec0210f11 0x1ecc45146818e3e 0x19fe010867e8d0f 0x9121b6c02106d9)) (q (w 0x8449542458042 0x187e30f892c8043 0x228a061c0c31145 0x19c451468da096) (w 0x23604688a280cf 0x228a05fc0bf1145 0x42445140f181e2 0x62e0c588a28213)))) (q (q (q (w 0x151a34ad00d101d 0x1bbc1b2834b03fe 0x23cc17e82f705aa 0xdbc43f434b8dbe) (w 0x21cc596888e86df 0x97c2f246999116 0x1a7672b82728d37 0x112e22589a906b9)) (q (w 0x154234fc3890fd1 0xa4419846a18602 0x1ab42ef86668d4b 0x14d47ae46678d5e) (w 0x227444f86a98722 0x21f4224887a8d6b 0x1af62b48e3e8d77 0xade15b83bb0595))) (q (q (w 0x217a1ddc1770bfd 0x17fe43e887b20c6 0x1afe4308291020d 0x114a360d06310c1) (w 0x1b0444746c38faa 0xa4431c46c1911a 0x1b1e3bf81168d8b 0x12e434646cf9952)) (q (w 0x85e14282168dc3 0x30aa371c3dd06e1 0x195440546e591da 0x1ba648983908dcf) (w 0x39ea376c301110d 0x1cec2a846f78bc2 0xc0417c46fb90e6 0x1c062f08fca8dff))))))) (q (q (q (q (q (q (w 0x5d46f882671741 0x12041f5888c8e07 0x1c1e03c850c8e0b 0x8fc4528481110d) (w 0x5e41248d588e17 0x9261688b0102ea 0x1f543d3844d08a5 0xbdc17e870d0dae)) (q (w 0x1c3e1238fc2889b 0x78c0d3471d830e 0x21620d3c1750be2 0x179403481a70e3a) (w 0x1e6c0fe82d10bf6 0x189c144844d022e 0x17ec43a86ab0c7e 0x1e6c2f081fd0d2e))) (q (q (w 0x169a0f1c1170f96 0x14d444f408f811e 0x221c047867103c6 0x78e23e889d0492) (w 0x212444683670a6d 0x35ac226453798fe 0xc0408c81cf1452 0xd9c3028a1d069a)) (q (w 0xc340fe86970bf6 0xb436f88f30522 0x14dc08b87cb0f36 0x1bdc380824903c6) (w 0x1aac31f86be8e3b 0x46430381cf1452 0x1784168871d1116 0x78c18686f70492)))) (q (q (q (w 0x18fc04780e68233 0x4642f086ab08fa 0xa4408b87cb0a6e 0x1bdc124870103c6) (w 0x39e493888a811f 0x2d1412584191349 0x23c23e85e10e06 0x282c2a8408f85a2)) (q (w 0x1adc2f6865b129a 0x924694877310b2 0x78e20484da8233 0x1bdc1f68f030231) (w 0x46604781e30e02 0x194147807715b5 0xd3c24f850d03ae 0x203c3828925028e))) (q (q (w 0x210444a80e7111a 0x1bf436f89bb1116 0xb41c684cf131e 0x23c0f187010dee) (w 0x216413a823f09ce 0x196124811904ce 0x271c03288cf12ed 0xa0a032c5e10d5e)) (q (w 0x367c2528533121a 0x139417440778bda 0xa0c14285670c3a 0x1d0c47b849505b2) (w 0x14f401681170716 0x1a84446818700ee 0x216437d86ab0c7e 0x3a1c4bb8a471a52))))) (q (q (q (q (w 0x178419a810300ca 0x924168808f03c6 0x44c011877880cb 0x1944148169101e) (w 0x1bdc350888b1082 0x291c69488590e02 0xcd40818e8712ee 0x1784124808f03c6)) (q (w 0x5a432a86948047 0x22542a882d11052 0x291c69488590046 0x178419a89770206) (w 0x9240478e8703c6 0x187403488868047 0x23dc45282830ace 0x11a4081863f022e))) (q (q (w 0x17843c286af0d56 0x9a2032c249011e 0x22fc78c82270226 0xb4418083871fa6) (w 0xc14109406980f2 0x1a444588950c7a 0x20a40b4869500f2 0x34a442c80650582)) (q (w 0x1a5c4bb8103148e 0x1c0437b81fd05a2 0x11a404787850492 0x178401186af0d56) (w 0xb6c7a982d88047 0x1a605581c880cb 0xa1c2d080af0991 0x3241d940778856)))) (q (q (q (w 0x2ae31f8216811f 0x972057c1691015 0x14bc1c740e793a2 0x209453288968207) (w 0x46634f8a508227 0xb1a0ebc20503c1 0xbd414041e38816 0x85e24a82788427)) (q (w 0x197a124c2f50aa1 0xf340a6425d81de 0x946128870684d3 0x21ca13ac0790129) (w 0x151a140c87f0252 0x209443942e990b6 0xc0448c41138226 0x236485f88e2860b))) (q (q (w 0xf362688d9a866b 0x6aa1f6c2730071 0x11647a741ab8bda 0xafc08c8551099e) (w 0x11dc21180a68833 0xe3c1988781050a 0x3b1412140a781a6 0x179218ec179063a)) (q (w 0x514621442b85ae 0x1eb20a2c369081e 0x1166180826f047e 0x65a234c20119ad) (w 0x3c41584197863a 0x320a158c2c9206e 0xe741eb83e5017e 0x13ac15883d50736)))))) (q (q (q (q (q (w 0x8942f986b90a36 0x6840d183830382 0x68600180050a46 0xfe429882b109d5) (w 0x1a0c1cf83f718c6 0x10cc2c0865105ca 0x70411285f30342 0x148c0d180050706)) (q (w 0x68e02c8b1e8343 0x17cc11289c30349 0xf5e28d82b18342 0x129c27585ab00cd) (w 0x383c0464067844a 0x8ac0f5818b0746 0x1c3188d0b02f6 0x14a402c815100ce))) (q (q (w 0x17cc0d283d70562 0x148c1c181c1044a 0x1a40a640678342 0x241fe82ad0b42) (w 0xce464183e50d96 0xf343ef40698a36 0x57c72d408d9bae 0x16043374151829a)) (q (w 0x7cc0a8839719ee 0x19642d98051011a 0xfc0348007143e 0x8942f9851b00b2) (w 0x13c0d083830382 0x2c7c2918067033e 0x20b42ed836a80a3 0x52c0cc82e1206e)))) (q (q (q (w 0x17cc51b839f17de 0x1a9c2984067844a 0x30c372406980b2 0x129c034836b1636) (w 0x1c275844700ce 0xf041d383e507aa 0x13f40a5839f077a 0x8942f98a370baa)) (q (w 0x53401f406780a2 0x854027813b0d72 0xa942d584630906 0xdfc31682e50d0e) (w 0x17cc51b85d50296 0x89403383970746 0x5d42c9846c80d3 0xc1d7408d8bd6))) (q (q (w 0x28dc27e829907ca 0x19c1cd80510be6 0x3a2c1d740c3844a 0x28dc0a584d70336) (w 0x19c1cd80510be6 0x1a40618109044a 0xb9c37284a68213 0x146c24685e90b26)) (q (w 0x4242f5808d02ea 0x17cc51b85d50296 0x89403383a30736 0xf92033c0c300d2) (w 0x28dc27e8067000e 0x19e0d182250be6 0x11b2034c47f1c15 0x7cc1b58a570d06))))) (q (q (q (q (w 0x68c028822500d2 0x9c3428e0c80d3 0x3c40e480050052 0xf5470583af08da) (w 0x2c6c52b853102f6 0x14411285f30c6a 0xacc004402780d2 0x9c1b58e0b0756)) (q (w 0x26cc59f81370732 0x68c02882250be6 0x17603383cb00ba 0x17cc02e839d167d) (w 0x8ec641405d844a 0x35840148611017e 0x146c1d7846d0006 0xe6c02885f30a62))) (q (q (w 0x16b40d1839d086e 0xfc41cb806700ba 0x2362f98e53044a 0xdac705851b0a61) (w 0x100c2008069004e 0x1740d18051073e 0xce45794027811a 0x8ac81b8c2b09d6)) (q (w 0x10dc6d783d50376 0xe645f783c1074e 0x68c02882250be6 0x19c02e820f0b5a) (w 0x295a013c027011a 0x142c3584051882a 0x2abc44c405d88ce 0x15dc26f40679056)))) (q (q (q (w 0x28d413840698862 0x2fe8778810811b 0xb7c79180410535 0x1c243a18769191a) (w 0xfe0af803e8187 0x2078c1fb10b1 0x14a435b85270b0e 0x4de17f867c8213)) (q (w 0x4ee12d82fd04dd 0x2c41f180f514ed 0x2284455812881eb 0x30a0a6c3850297) (w 0xb42f2807d043e 0x5520a8c0df012a 0x9e20bac15919ea 0x62e2b78549076e))) (q (q (w 0x15420cdc1f51451 0x87430541a18426 0x2e428b86dd034b 0xdbc426887f071e) (w 0x14e05680528173 0x25e450480930a09 0x14d446640938722 0x3ce07986b8815b)) (q (w 0xcc20ddc0e50919 0x2afa055c38b0156 0x147433241eb8a36 0x606027818083e7) (w 0x270210ac3ed1b35 0x146c221422580b2 0x1a628e80688457 0x201a14cc2f504dd)))))))) (q (q (q (q (q (q (q (w 0xd1c2a3429b8caa 0x1b74479898f02ae 0x145a152c499005a 0x1ffc46842ad8222) (w 0x234c435888f10fa 0xb9e14982de8563 0x137a1a3c55d11a5 0x193403b436b8162)) (q (w 0x14f41318be086ff 0x1ba471f42638a36 0xe16009802c8707 0xcc41c786211111) (w 0xe2e18380d3097e 0x1bba1d1c1631aed 0x133c2f283790622 0xe9e1c4875718f6))) (q (q (w 0x210a1d5cd770129 0x35ec05c43af8c16 0xf2e0648a7e8173 0x133404d83631a8d) (w 0xd3a1e5c3cb0c72 0xeca1a7c34d008e 0x2e5a1e6c46f05aa 0xa3435443d78086)) (q (w 0xf9648a8d4087c7 0x1fa1f6c15d1085 0x48c43943f1808a 0x18fc16743f99116) (w 0x100627c86e287fb 0x8ee11d857d0479 0x8f628d8a6f073d 0x2f62201c0b504e5)))) (q (q (q (w 0x8d442c44338a36 0x10de138835e846b 0x110e17a86f51055 0x7b2223c24f0709) (w 0x118e25184890736 0x119e00780110891 0x126023804904c9 0xb7a236c5731055)) (q (w 0x146c44c44778522 0x1b748668aae88ff 0x120e23f8519071e 0x12263e38c890d1d) (w 0x18620c8c19108fd 0x12240bd8fd91fea 0x1adc1d9810b0002 0x42423f80d10a52))) (q (q (w 0x12540c884830213 0xe2c2b241919056 0xe3c3c0865d1e12 0x12261b287468717) (w 0xc1c1c781c30155 0x1f6c320826a8157 0x1b3c1c4804f1182 0x11fc45280590716)) (q (w 0x34428d81910a32 0x158c000405988fe 0x221c29486b70712 0x11fc4528863009e) (w 0x16405588a48003 0x64423f800101a6 0xa8431640019056 0x120c293810880b3))))) (q (q (q (q (w 0xbfc05340018002 0x6000882a814f 0x11da055c71b031d 0x3fcc04a40d381be) (w 0x63e13381a68213 0x2ce31f82850165 0x25ac1c487570289 0x5ac0004145871a)) (q (w 0x69e11d8d408323 0x13120e1c3690831 0x99e25d84b50bb2 0x3232032c65300c9) (w 0xfc000426b9306 0xc8c11340018322 0x125429d403f8452 0x67c1f281a68323))) (q (q (w 0x69e0008b62833f 0x55c0648071033d 0x67e1c786dd0766 0x34f2183c0011b49) (w 0x5a440643238002 0xf9619188588717 0x258223bc15f1081 0x458f447f8002)) (q (w 0x127e1c588268907 0x178c2ad83650c9d 0x67a252c6c90da6 0xc2c244419f8bee) (w 0x67c1d18858894f 0x58c306419f91ba 0x228225dc169079e 0xc1c42c44c5834e)))) (q (q (q (w 0x168c0cf863c860f 0xb44798875219a 0x20420cfc89b098a 0x190c34d84d182d2) (w 0x221c262819f1156 0x131645585e4833f 0x77a26bcd770549 0x435c41df9aea)) (q (w 0xd8c12d806489bf 0x37c18244e586ca 0x139627286fe860b 0x42c1e880910c71) (w 0x108c0ec8d1d132a 0x44e140918002 0xd9c1e6860487a3 0x13e61c487570222))) (q (q (w 0x93c23284a70251 0x227c450898f03b2 0x150c1e88859005a 0x21d416888a50906) (w 0xf4442c44a7834e 0x38c430d885887a3 0xe8c29f44fd80e2 0x142e1c786dd02b2)) (q (w 0x7b228ccf6119e5 0x7b627784f11c72 0x218a253c4a7110d 0x154439d8fd309f2) (w 0x1a9443a451b894e 0x218c0af83d9079e 0x146c46e88748a3b 0x157228dc4a70a3a)))))) (q (q (q (q (q (w 0x2d4c2dc82bb013a 0x133c7e981b50222 0xe3c36e81130aa2 0x7ca28ec02d0dbe) (w 0x226406483cf0956 0x229418083051232 0x67c28d887510c6 0x155a0cfc887094e)) (q (w 0x40cf830d1b4a 0xab61b382ac860b 0x13921a4c4230691 0xa44240830111c2) (w 0xe243ab88c510d2 0x2262253c1170db2 0x171c2ce44e59d02 0x351c049451b83aa))) (q (q (w 0x47c08d828b0a47 0x216450a865b099a 0x1144487452791a2 0x754104859c8a53) (w 0x14ce0d783828a5f 0x99400680450da5 0xd141a183b302ae 0x5cc3eb8453052a)) (q (w 0x1b741b183650dae 0x14de08b87cb071e 0x19a4369807302ad 0x98403a80cd0196) (w 0x144203ac1730dde 0x1954288426184b2 0xc4c2f2826100ea 0xd8c1b2815f1076)))) (q (q (q (w 0x1d5c44285fb0226 0x9861c786dd0712 0xab410e804310ad 0x20ec0af885307c2) (w 0x133c18583130622 0xe3c36e82610aa2 0xf3c67643e1910a 0x165418283e08a77)) (q (w 0x57c4584305914a 0x11b21f0c079084e 0x11b61b384278626 0x208c03a85710a65) (w 0x199a299c84b1092 0x14242f881e90736 0x7ec72780010bbe 0x14ec299886309c6))) (q (q (w 0x1b741c487570bf6 0x8fc08b86d9071e 0x34a42f882190bca 0x7643db41e98ae6) (w 0x212c42481fb8a6a 0x20640fd881689c7 0x93412384e302c6 0x11b42f281e910b2)) (q (w 0x22941b3836306ca 0x1c943d583050bf6 0x15720f4c875033e 0x33ac30541fb852a) (w 0x1b742f88843055a 0xab2236c23f071e 0x216412084e3034a 0xe3c36e85fb08da))))) (q (q (q (q (w 0x1544188830b099e 0x69409e8426834b 0x1eac43a81e90aa2 0xc14452819f0e4a) (w 0x2d4c14a8346827b 0x20ec0af88530222 0x154418583130622 0x221401686df04c2)) (q (w 0x4f64528305027a 0xc0c0d2c20b07e5 0xc2c18883871bca 0xfc426541e98ad2) (w 0x139c41380cd0196 0x5a40b1891b080e 0x18fc4068aa90d5a 0x7a4140852d0d36))) (q (q (w 0x1b741c487db0f76 0x229409e887f071e 0x32e2ca819f10f6 0x133c3c1825f0715) (w 0x195477140cd8aa2 0x5a46f2880d0b86 0xc041858311070e 0x3341c487bb0f06)) (q (w 0x21e425d818c84c3 0x20343788aa90e32 0x95412d863f0c8a 0xa042f2852d0d36) (w 0x1af407e801704c2 0x334065887d04da 0x4f4452887b10fe 0xe3c36e83890fb6)))) (q (q (q (w 0x32e0cf81170f36 0xc4c41a81e91061 0x57c0f4836e819b 0x3362ca80cd0c5e) (w 0x1a6c07ec163102d 0x1ea2130c8c51092 0xc16000836f1262 0x20d42b88a4f00e9)) (q (w 0x18fc7c2828302c6 0x98418285090d5a 0x1b741c487db0eae 0xd941b18367071e) (w 0x1a6c45842618bca 0x984182c15f06de 0xe243dd8367019a 0xab41eb860a819b))) (q (q (w 0x78a130c38f0dba 0x58c02641e38b7a 0x93c12a880504c2 0xc4c185883504be) (w 0x97c458404d8622 0xa540ef4347909a 0x8740ff8043001a 0xab42dc860b16a6)) (q (w 0xb436f838f0dba 0x77c0af834683bf 0x3342a884cf009a 0x67c09e88a50b2a) (w 0x19540c6404d8196 0x2c5400b88070e32 0x14d435e81690de2 0x1e6c1b789d91096))))))) (q (q (q (q (q (q (w 0xc444158301022e 0xc4c415815f0626 0x3361b2836306ce 0x152414ac0171cb1) (w 0x96c35e85350de2 0x276442585691262 0x96403a436f86de 0x20d40b18a4f1036)) (q (w 0x14c40f186b084b3 0x175c7c284950c7e 0x1a6c07e856903c7 0x14ec1b7850904b2) (w 0xe243ed87bb0eae 0x1e6c36c838f0dba 0xd941b18367022e 0xc1400080cd0bca))) (q (q (w 0x2c52066c367019a 0x14bc12786f1052a 0x20d441885350d7a 0x7ec0ef40fd9066) (w 0x1b7c1a3811116a6 0x1544188830b005a 0xc4407e815f099e 0x133c37f830b0626)) (q (w 0x32c02680cd0aa2 0xe243ab813d114a 0x1c943d581170f36 0x1a6c288404d833e) (w 0xe243dd811303d2 0x32e2ca88d91196 0x20ec410815b1085 0x133c189825f03be)))) (q (q (q (w 0x22942ca80cb0aa2 0x13446c8885033e 0xcd420840cb827a 0x1c642e083b5031a) (w 0x1bc46f283030eee 0xc0418883870dae 0xb44c783890f76 0xd8c00b88d311b2)) (q (w 0xb1a066c88506ca 0x1daa07ec11d0b82 0x3e143b78457076e 0xd8c06685e507d2) (w 0x1af444283890fb6 0x232c4698535162a 0x33646c81170f36 0xc2c18882551dc5))) (q (q (w 0x154426786ff08ca 0x2c5400b80fd019a 0x32c46985350d7a 0x13446588d91caa) (w 0x1d5c3dd879b0f56 0x67c1c481170e4a 0x78a00bc13d114a 0x1d6c3ae88f713c6)) (q (w 0x136000856905f2 0x19ac1a881ff00e9 0x1b7c1c786dd0246 0x13b40da8369005a) (w 0xe243ab8425081e 0x195412980748197 0x20e42128163103e 0x6d40ef885102be))))) (q (q (q (q (w 0x17ec44184ed081e 0xe3c36e83890eae 0xb3c0da874c819b 0xda4276840f0e9e) (w 0x3343208c7b10ea 0x5c1c487570fd2 0x1d2066c5950bf6 0xc5a03ac1b50612)) (q (w 0x214416881110152 0x1d441c815f0a3a 0x1eac29785270432 0x6d436e87570dbe) (w 0x14d401687250aa2 0xda4276838f0712 0x67c464888311a2 0x3342fd80170d2e))) (q (q (w 0xb3c2e3870c80eb 0x57c14b81130e6a 0x1a5c3c183010622 0x17145f1859e8153) (w 0xa0c1bc844f1002 0x29405485510b5e 0x1f2c3d58c7b0c4e 0x117c3ab87db0fd2)) (q (w 0x9b41c481170e4a 0x2a6320887b10fa 0x18742988567042d 0x13f41d740fd8002) (w 0x4761c786dd0a3a 0x472091c4ab1131 0x20ac2e680fd02be 0xb3c2de83f50412)))) (q (q (q (w 0x6d4185831309ce 0x1d3c3ed87e9047e 0x1a5c1c484ed0aa2 0x2a41b486410bf6) (w 0x5c0cf80cd00ea 0x16540ef847480eb 0x220c2768599103e 0x13042a440a991ae)) (q (w 0x2f8c323876b0ad6 0x14d408c82bf0cf6 0x6d405488d10b7e 0x15444f189130f5e) (w 0x235c1b487f709da 0x2832054c8c91106 0x108c4ed87bd02fa 0x3ac219848d0742))) (q (q (w 0x172c0b9876d1132 0x1cec3c183110b92 0xa0c3258c7b05ea 0x1d5c3ed879b0f96) (w 0xe2408b8569092a 0x190443d887f0f0e 0x1db427240cd8002 0x5cc4328279050a)) (q (w 0xda446287f90bfa 0x2eac27240eb8412 0x23f44328455050a 0x218c07585cd0ff2) (w 0x6d401686df0fb6 0x1544185830105ea 0xb3c104874f07ea 0x19041b483890fd2)))))) (q (q (q (q (q (w 0x14a2075c4ed0152 0x231429a845f0316 0x82441580eb0b7e 0xc2c18982cf07ea) (w 0x1f6c3f4879b036a 0x45c27685510e9e 0x3341b486410712 0x5c0cf80750152)) (q (w 0x13841fc4017910e 0x21741a480010216 0xfe4088884109fe 0x45c3e588730216) (w 0x1d600087250f56 0x1ab2054c4130a49 0x14f2066c6af06a6 0x3ae431807708b2))) (q (q (w 0x3f641181690535 0x58c0af86551009 0x22644bd83e501fa 0x5c08084230162) (w 0xe3c3c081110216 0x108c4bd889881fb 0x13d441d871306d6 0x3f4453411982be)) (q (w 0x3f68668875114a 0x208c1a388dd099d 0x22644bd84970222 0x40421180170162) (w 0x22941c787810216 0x3f607e90cd10ea 0x1e0407e811910a5 0x21d408888a5071e)))) (q (q (q (w 0x40858017219a 0xbc40e8823a81fb 0x3bc2fa819d1b72 0x1cc7bc834a81df) (w 0x4661d9802d0d36 0x148a08ec0391bd5 0x1ec1b18365013a 0x55c0ec865b0c72)) (q (w 0xecc36e889d113e 0x5a4033413d871e 0xe3c36e890502b7 0x34f442c813d023a) (w 0x5a440b411d8002 0x123c44c413d9062 0x67c00b811c831b 0x1ce03984a4823b))) (q (q (w 0x107449881e91139 0xe243dd87571142 0x334109804c83a3 0x1eec3ed88a1113a) (w 0x4740cf80390712 0x5c07e8875114a 0x19c03984d0809b 0x37406b81df82ae)) (q (w 0xe3c1d987570dba 0x229402688990712 0x2272026c0fd10ea 0x218c37f88a1019a) (w 0x1f6c3dd87570072 0xe3c36e881d0712 0x47400b819f009a 0x13607e8875114a))))) (q (q (q (q (w 0x21a406781190279 0xe3c36e81570766 0x13602688a6819b 0x13dc01490270035) (w 0x29bc6988493092a 0x56c00080b103e6 0x32445281571aee 0x21641c783b30dba)) (q (w 0x3d200dc0011a7a 0x74442c402989e6 0x1c42ca80ef114a 0x34c41c786dd02ae) (w 0x41d980c90162 0x37457383e681bb 0x29bc4ca805b09ee 0xecc06484c90162))) (q (q (w 0x77c452405b8002 0x55c00683890eae 0x226406b838f0dba 0x229c1d9801b00b6) (w 0x3f400b819f10ea 0x12542eb401b809a 0x226407581f310fe 0x21ec42f873b01be)) (q (w 0x32400b819f1106 0x8f41ee853c80b7 0x304058807706e2 0x214444c883909fe) (w 0x21bc27c80df019e 0x1cc05740c18192 0x2264784876901ae 0x16a402e823c80e7)))) (q (q (q (w 0x13dc4ca866d07ba 0x7cc53780530a7a 0x405880770992 0x13402d80c100e6) (w 0x3241c48757002e 0xe3c36e8157001a 0x3f40cf801b0766 0x14f420084ae80a7)) (q (w 0x2c403b81f314de 0x33c42988991076 0x221443884f901be 0x6c1d980c900a6) (w 0x13407e8017033e 0x20c42c401b8002 0x1b2467e83a6809b 0x1d5c63d807b1e72))) (q (q (w 0x109c45240538712 0x21d41b481110aa2 0x2744d6405b8036 0x11bc28b81b50616) (w 0x229427685510766 0x21d402d836905a2 0x218a00bc01b002e 0xe243ab88a50ffe)) (q (w 0x221c00d801710ea 0xc0c12f8810802f 0x136a00dc3890f76 0x46c6a3405b8072) (w 0x70c453405d823e 0x128c02b839e80e7 0x15e1868bdf00d2 0x28a40fb820d0f59))))))))) (q (q (q (q (q (q (q (q (w 0x1de19381dc80d3 0x1a444f83cb1411 0x2164016898f10ea 0x2824145805c8107) (w 0x15c1b4889f099a 0x42c08f8083114e 0x25415281570482 0xe3c36e8875061a)) (q (w 0xc8c42c802d131e 0x2e7a02bc017113a 0x13dc61685350122 0x1a425684a3113e) (w 0x17642c88750422 0x1cbc28b828b0a31 0x229c1b484ed043a 0x216402b807d00ba))) (q (q (w 0x21d444e830d0646 0x1c943d581170f96 0x3dc1784057802e 0x2545b380c90f4e) (w 0x45c3cd838f0dba 0x3443938d5e80bb 0xe3c36e809502ae 0xbb2034c6551022)) (q (w 0x18ac14283450492 0x55c0648d310846 0x1f2c1c786dd012a 0x9a2041c001022e) (w 0x217417584ff00d6 0x40bd810b1abe 0x13fc03586908123 0x68446e831f0256)))) (q (q (q (w 0x6540bd87290122 0x5c03b88750776 0x1ae202825d0012 0x16640d0811b00fd) (w 0x119c03588a706d2 0x20dc44f85350106 0x86412e8009007a 0x228443a889d061a)) (q (w 0x137446e403d880a 0x1ae094846505ea 0x232a041c14511a5 0xd943e040918e5e) (w 0x111c232811f00fa 0xe243ab813b0d8a 0x37651686268183 0x118a055c1b10155))) (q (q (w 0xb7a075c0b1067a 0xa44676811b0156 0x3d61728b3a8157 0x37c06d80d506ad) (w 0xb7c03e814081fb 0x46608b86d9012a 0x1040c3807d0fd5 0x7fc36985788083)) (q (w 0x53c2d2850d008e 0x56208ec0d501b6 0x1c243a181550082 0x4ae01b88628083) (w 0x14fa0a0c9b110b1 0x4ae0b2804f0256 0x48e1e780df0245 0x6ea0adc28d1431))))) (q (q (q (q (w 0x3a20cac001087e 0x292c03140e98002 0x26ba031c89d114a 0x56c70341bb8002) (w 0x11ac7cf860082b7 0x776000849083a3 0x25220efc0010a61 0x424641e38002)) (q (w 0x7ee0008a3283ef 0x2bf2106c00114e1 0x41be42118002 0x85e00083d28427) (w 0x31da11dc0011621 0x467c423d8002 0x94e0008d2e8493 0x38a212ac0011a61))) (q (q (w 0x46fe42598002 0xa0e0008db684d3 0x38da145c0010f21 0x4242428d8002) (w 0xa6e00090a6852b 0x15fa02fc00100bd 0x411742a58002 0xafe0008314845f)) (q (w 0x16da163c0010f85 0x42b042eb8002 0xbc6000844485db 0x182181c0010f99) (w 0x417740618002 0xc16000867285df 0x72010c0010041 0x434e401d8002)))) (q (q (q (w 0xc5600088028613 0xdaa079c00101e5 0x17d442c40018002 0x7c60f88858862f) (w 0x7e20cec19d10b1 0x86413f41f98432 0x7be0f7885884ff 0x2162119c23310b1)) (q (w 0x8c442c40818102 0x8b611688588463 0x216205ec0bd10b1 0x36a442c431f99b2) (w 0xcd66dd88588647 0x21621a2cd9110b1 0x8645d043479b72 0xd2e10c83da8693))) (q (q (w 0x2162087c10f10b1 0x45442c43518942 0xd4e10c8e76822b 0x216219fc33f10b1) (w 0x19e442c43578b1a 0x6a610c81a886d7 0x216210cc21905d1 0x112c42c418f831e)) (q (w 0x1de03b885885d3 0x216212ec25d10b1 0x3bc42c403d807a 0x5e095801681df) (w 0xb7c06c80e11e49 0xdf61a1836f830e 0x1434492804308d1 0xdbc7cb438b90f6)))))) (q (q (q (q (q (w 0xb041c5829106ca 0x93c232813b0252 0x1d0c4c783890eae 0xdbe08b87cb005a) (w 0xe7e09482f50b75 0xb2a1d3c12b110d 0x110c2b380fb034a 0x93c1c487bb0d2e)) (q (w 0xdbc44c41a58582 0x119409d8129034a 0x1d5c34b8671168e 0x69645083a70712) (w 0x22841cf85d90f09 0xc1c2ca81a5074e 0x2746ba41a5802e 0x10c006820103c2))) (q (q (w 0x24946aa82d905ba 0x3e5a165c1870a1a 0xd946aa836302fe 0x314165887b0522) (w 0xbdc1c540c5849e 0xa0412784650276 0x1d5c095887310fe 0x5fe016898f0712)) (q (w 0x153402585671a45 0x7740fb83a10846 0xb43a182df0192 0x1f02165c1170f36) (w 0xb2a1c5c07b00fa 0xe7e44c82cb8962 0x232c1b7883b030e 0x4a43fc8b4705ea)))) (q (q (q (w 0xa441c487570ce2 0x21d40a288a6875f 0x5161d381a50b2a 0x6941d383af1141) (w 0x165400b814502fe 0x2274008854c828b 0x1664289807f0bfa 0xbdc27681170f36)) (q (w 0x103c1e6811f012a 0x22841b483890eae 0x219414782d505a6 0x6d401686df05ee) (w 0xe243ab840f09da 0x19c42ca88a706d2 0xe9c0a28017034a 0x7cc44c401190ea))) (q (q (w 0x142c06480df0246 0x221c089821880ff 0x42c41e7816902be 0xe243ab812b00fe) (w 0x694008802d0e12 0xdf2008c47f028a 0x179449282c105fa 0xb43a1898f099e)) (q (w 0x3d4618869280ff 0x19dc26340f5896a 0xe243ab883b05fe 0x462418010828b) (w 0xd941b181af00c9 0x1d0c2a885e51aaa 0x40a032c291005a 0x32943a541038742))))) (q (q (q (q (w 0x7220bfc4b52052 0x1d43b441a5854e 0x1c24095888f151a 0x65203ac011005a) (w 0x146c22941af8962 0xbdc3e987c10a6a 0x2c847b0811f0156 0x1c2406f8c8d0ed2)) (q (w 0xe343d5802d0e86 0x2ae08b87cb0522 0x3344ef82ff0ea9 0xb4444f853500ca) (w 0x196008812b151a 0x37403280ad1189 0x4408b87cb09e6 0x20aa032c8750522))) (q (q (w 0x2aa056c145026e 0x226464680d3001e 0x4ec05684b90376 0x1d0c38483890eae) (w 0x18fc3158423005a 0x221c04188bd0c4e 0x19c414881170f96 0x4409580171142)) (q (w 0x6ea007c06510ea 0xa4430940658952 0x5c03281170f96 0x18ac31384230c7e) (w 0x1f2c148889f117a 0x440078875022e 0x1c3414986c2801f 0x88c10084671406)))) (q (q (q (w 0x15b420e82f7007e 0x21fc14081870ad2 0x9b42ff887d10e6 0x1d5c168812b10f6) (w 0x1e6c016898f0712 0x3c00881170f96 0xfac2fe8e06807f 0x22444478a8d0d82)) (q (w 0xe7a032c2d1111a 0x20cc1b7818705ea 0x1d5c46688c3018a 0x1f2c14887430712) (w 0x1eac007803f00ca 0x263c08b879b071a 0x19c40958011005a 0x23344708b4711a2))) (q (q (w 0xfc03283890eae 0x1e6c1c687ab001e 0x44016898f022e 0xe1c6aa40838256) (w 0xa44266818707d6 0x49482889f68157 0xadc0b981850b7a 0x93c094813b0446)) (q (w 0x2ac46284a713b2 0x1b14266836306ca 0xa44032808303b2 0x1d5c168812b007e) (w 0x1d0c4c783890f76 0x1eac08b879b005a 0x1a5c0078011071a 0x4ac0328872807f))))))) (q (q (q (q (q (q (w 0x45c3cd802d131e 0x3c008838d0f56 0x23341d782b080cb 0xe243ab82d10256) (w 0xfc032800f0022 0x2ac048408390ea 0x21d4041829103b2 0x1d0c0078065007e)) (q (w 0xf44007c02d131e 0x3d9408983fc807f 0xbd417f882702be 0x196442812b10e6) (w 0x13fc356863f0041 0x44434c88971082 0xa4412281d90d8a 0x4ac4398891111e))) (q (q (w 0x4401f802d0dbe 0x20e095819e8043 0x2463fc80c111a5 0x24446c836d1199) (w 0x2d1c24f40918522 0x1d5c016887f0c46 0x2b6010803f0712 0xbdc1b280c11f2d)) (q (w 0x1d5c09d893108ca 0xa4434b86710712 0x3e3a060c1170f96 0x47c08d836306ca) (w 0x41f436284cd1f1a 0x2b414880c1119a 0x3c04187430a86 0x44016898f0042)))) (q (q (q (w 0x244056400f807e 0x4401f8021001e 0x16fc1bc82b6801f 0xb447dd81d08043) (w 0x137a01fc00f0022 0x20e00b803f017a 0x12e444c80a7104d 0x14f434384950952)) (q (w 0x440078017007e 0x1a6a01fc12b10e6 0x21cc0b1880d00ca 0x21f443f85bf0256) (w 0x441c487e9110a 0x5c33884190226 0x21fc442812b10e6 0x20c007801110fa))) (q (q (w 0x1f406a8f2480cb 0x10417b82fd131e 0x11940168447030e 0x21cc127887b0252) (w 0x1eec15b40918256 0x11941c482f706f2 0x29e470824f0252 0x22142df80910a86)) (q (w 0x21f40078065007e 0x21fc09588730022 0xe9c03588a0807f 0x5c007803f0256) (w 0xb4c04940658106 0x70c426406b851e 0x57c048c8531096 0xe9c01f800f09f2))))) (q (q (q (q (w 0x4404180170ce2 0x20cc0e188348127 0x24c056c145026e 0xe9c04180170ce2) (w 0x20e008800f007e 0x22444478245112d 0x2440af80ac8127 0x4ac032809309f2)) (q (w 0x44041803f001e 0x3c2007c0170ce2 0x3a01fc17d047e 0xa241c0406587ca) (w 0x179416c8207048e 0x20e01687430aa2 0x2460e982411249 0x179404183730e1d))) (q (q (w 0x17ec136844d0aa2 0x61c3388697001e 0x24408b87cb0f36 0x21ec00b802d131e) (w 0x4443e812b10e6 0x6a40de84868107 0x15ec2f7855f0692 0x355401f85e48127)) (q (w 0xb43a180230022 0x56a01fc00f1bfe 0x223454681d9030e 0xe343d5879b111e) (w 0xe1c1a740ad822e 0x38406c807f0d92 0x20cc07182cb1132 0x263c0c380ab05be)))) (q (q (q (w 0xa4401686df0e86 0x19203fc2ff05ea 0x48c0fb40838106 0x1d431588990846) (w 0x1f2c008812b151a 0x33b40648291022e 0xfc041802d0e86 0x58c4ec403f8106)) (q (w 0x141c0c38551102e 0x4ac6aa803f015a 0xe243ab86970022 0xfe041802d0e86) (w 0x754354820b0699 0x114c09387d50e1a 0x41c4468a8d0586 0x1e6c01686df111e))) (q (q (w 0x133203ac1170f96 0x1fc461866106ce 0xfc03a82ff00ca 0x4409580830522) (w 0xfe00b86710d2e 0x10242358a3503a1 0x44168853d007e 0x39a01fc017001e)) (q (w 0x15ec28a8a7b02fe 0x8c168812b007e 0x41a01fc017001e 0xe2a03ac89512e6) (w 0x24942d28091048e 0x263c46990bf1196 0x21d4008803f005a 0x133201fc3a700ca)))))) (q (q (q (q (q (w 0x19444f81d900d6 0xfc20782f706d2 0x21d400883890eae 0x69c0074011874e) (w 0x49c29b400f8022 0x234c45984ec8023 0x96c15d8260807f 0x133c237855103fe)) (q (w 0x1960888367055a 0x4a44c783630911 0x1ae127802d08ca 0x136a010c2c10041) (w 0x3c431407f9b36 0x4a454880fa8107 0x98c1a340ab849e 0x954129822b01de))) (q (q (w 0x137a056c0b10536 0x4ac01e40c182a6 0x196032884a807b 0xf6041803d074d) (w 0x1aec224850900c9 0x5f41838a570aaa 0xbc419583a1077a 0xa940ee8575086a)) (q (w 0x1dc09581eb05da 0x5c041825d0952 0x9641954065807a 0x246c0b180190612) (w 0x142448d40198952 0x1cc413982ef14ae 0x19406480ed0032 0x12a4041802d0e12)))) (q (q (q (w 0x6644e803d002e 0xf60b181692121 0x133a032c02d0e12 0x97c34d85350022) (w 0x244c408889f0b32 0xe9c43a80650722 0xc1c00c88990ce2 0x208a008c89d002e)) (q (w 0x3440d0836702d2 0x1c240b1891b1e06 0x444504019805a 0x204446e85828023) (w 0xb8c41640658256 0x2c419e828704b2 0x137c05e84a9015a 0x1c2401e889880ef))) (q (q (w 0x136c453403d805a 0x19444f81c309ea 0xe9c01e88750ce2 0x20c00b830700ee) (w 0x14201ec8a10022 0x227a028c31b0072 0xe9c43a88110db6 0x14426d8795114e)) (q (w 0xf400883070072 0x20c01e801880cb 0x1de19b85f88033 0x22641d3801910e9) (w 0xfa00cc01700ca 0x1dc00c887500e6 0xf40958065074e 0x5c183853d0ce2))))) (q (q (q (q (w 0x1192008c8a10022 0x202426b401991ba 0x4443a812b02c6 0xf400c80b8807b) (w 0x4409583a710ea 0x2c41778a568023 0xf4400840198952 0x6c41f08226807b)) (q (w 0x93c1c88979061e 0x1e143e8403f8252 0xadc2de803f1f2e 0xd9c1b281d90686) (w 0x4a4276806b06c6 0xe9c127887508ca 0x19c40088543001e 0x45c3e5839113c6))) (q (q (w 0x46450803d002e 0xf94008403d834e 0x19601c8680807f 0xd9c0888629015d) (w 0x57c007885f107a 0x133c12684d0801f 0x3c19482250226 0xfc0af84b9074e)) (q (w 0x3e0958011002e 0x139c44d80570d01 0x604453867f0196 0x442fd812b10ea) (w 0xe243f487570952 0x3c41583a70106 0xe8c0344011802e 0x126436e83a72122)))) (q (q (q (w 0x226401f800f0256 0x1802007c03d0022 0xd04007401180fe 0xf63018dce802f) (w 0xe443d785350a05 0x73c01fc89f113a 0x3c019803a80af 0x1a61ae800e8067)) (q (w 0x3a035c29d001d 0x79c00740738546 0x20e0fa800e80ff 0x3a056c1f1001d) (w 0x4d400740b98472 0x32e099800e818b 0x3a066c131001d 0x4b400740d386aa))) (q (q (w 0x3761ac800e81b3 0x3a070c35f001d 0x5c0f040e386b6 0x3b600b829681cf) (w 0x3a077c2ab001d 0x7bc00740f186ee 0x446157800e81f7 0x3a089c2a9001d)) (q (w 0xccc007411b8f8e 0x1b6036800e823f 0x3a091cd17001d 0xc7c0074125887a) (w 0x4b600b8d7c8257 0x3a098c335001d 0xa2c00741339d2e 0x4de1a5800e826b)))))))) (q (q (q (q (q (q (q (w 0x3a0a2c59b001d 0x16c4007410f821e 0x56e295800e82a7 0x3a0bfc353001d) (w 0xc0c00741858c1e 0x68618c800e833f 0x3a030c061001d 0x90c00741a9867e)) (q (w 0x6d600b86d08363 0x3a005c00b001d 0x195c00741bb8c9a 0x70e1ab800e837b) (w 0x3a0e8c0171939 0xdac00741d58672 0x7867f4800e83b3 0x3a0ebc01703ad))) (q (q (w 0xba4007418f831e 0x7ae18e800e83cf 0x3a0f7d08d001d 0xc540074197832e) (w 0x30e00b80c283e3 0x3a0a8c01702a1 0x3cc007419b8336 0x3e21b800e81e7)) (q (w 0x10208ec0170239 0x13fc2e74017802e 0xa7c315404183e2 0x7c606a809d013e) (w 0x6960f080b90349 0x220fac2771b9d 0x7fe058837f060a 0x3e1417a827b1155)))) (q (q (q (w 0xe243ed889d114a 0xe5c11742078c7e 0x11ec05881ff0cde 0x42c0c641ff885a) (w 0x86624d82348417 0x89601687090a3d 0x86411f826f00e9 0xe243ab8225046a)) (q (w 0xc9c0c981b080eb 0x89627d81b08433 0x8ae6ff86370b21 0x8be11f84811149) (w 0x122a11cc98b1191 0x22ac137407380e6 0x81c4504243847e 0x3c405681bd1b9e))) (q (q (w 0xc5c50f8130840f 0x48c01e80dc848b 0x914095813084a7 0x7dc39884028263) (w 0x956258882a848b 0x3de407e87a10365 0x4c618681308367 0x1e9a0a0cb910281)) (q (w 0x32412242599d76 0x65c0f042458766 0x3c40fa419781e2 0x10fc14141f587ca) (w 0x4ac03480ad03c2 0x177411d86ae84b7 0xf9401f425d89e6 0x1e04427849504ba))))) (q (q (q (q (w 0xa0c1c784230872 0x4ac0e780ad03c2 0x96e034825b1132 0x97627985cf1cdd) (w 0xbac12e8351007d 0x1403481cf015a 0x1c4a12dc12b04b6 0x70a12ec4ef0542)) (q (w 0x844197853d026a 0x2c400081011c72 0x3ec0d241c384ba 0x84612d81e6834b) (w 0x976737832103bd 0x3c240e381030055 0x22640b583930116 0x218c3768b208207))) (q (q (w 0x229444c802d0e86 0x38c1428103038f 0x8cc1168231021e 0xa0c21181c309be) (w 0x96c18382110006 0x1cc071410380d2 0x3c409881e107ca 0xf9401e80e280e7)) (q (w 0x40c0988073000a 0x182430a403d81e2 0x1ce1c786dd02b2 0x40c098803d00ad) (w 0x248404383de8387 0x37fc31b822b02da 0x16440e08fdc810f 0x8ea0e0cdff1242)))) (q (q (q (w 0x5a43c983d90322 0x22943ee841f1ed2 0x16440e085670b12 0x221c1218dff1242) (w 0x3c40f081c3010e 0xe243ab803d01f6 0x9c2043c1030262 0x4c402b40898112)) (q (w 0x56403986a280af 0x704038838f0dba 0x1ce31b816b02ca 0x38a0acc4c5110d) (w 0x8fc2c8817704e2 0x15c6ff807302b2 0x3c401e8087000a 0xf603481030262))) (q (q (w 0xbd443180370661 0x81c01282850726 0xf40de817b1b66 0x96056853d01e2) (w 0x71a02bc1091131 0x38a039c4eb050a 0x15a400d4087850a 0x22942058887113a)) (q (w 0x6e255816903be 0x6c1ec83cf0661 0x2284071828510c6 0x40c01e80250072) (w 0x2b429e80728037 0xf40f3801b000a 0x1a41f28103004a 0x20ac25f8238800b)))))) (q (q (q (q (q (w 0x125443184ab0c4a 0x17c11e823b0846 0x373c357863f0342 0xfc08b87cb09e6) (w 0x18dc38588628037 0x1b740ab80710382 0xf9400d4025871e 0xf605680f1039e)) (q (w 0x7202fc0b50399 0x5a4166805f02ee 0x12ac6e7861f0916 0x1b741928899007e) (w 0x218c1e780c9071e 0x36ba00ec10b0766 0xec4443839b045e 0x2d40fd803703ca))) (q (q (w 0x9481881391356 0xf3c00e815f1bfe 0xc941d9889910c6 0x3ec1c786dd007a) (w 0x42c0e780ad01e2 0x23406e401d800a 0x1400e80cb09e6 0x21c42e8886c807b)) (q (w 0x116a02fc86f10d6 0x17c0a381430f8a 0x4b437982010406 0xae400d80430d92) (w 0x7c4006815b02f2 0x1be408581570766 0x1f2c1c786dd0712 0x210c00e8307022e)))) (q (q (q (w 0x6e00280cd007a 0xf400d818f0049 0x6e002810b060e 0x7da012c1d904a5) (w 0x12ac0b481230612 0xecc44c80c9079e 0x14085832510c6 0x6c1c786dd003a)) (q (w 0xfec6f9401b87ca 0x7fc27986af06e2 0xc1c29e820b0162 0xeca00ec0050036) (w 0x6ec09c8863005e 0x6c0c680fb0216 0x14085801d0a7a 0xcec191402f860e))) (q (q (w 0x40c406383b1077e 0x4bc06e807f02be 0x218c01b83cf19b6 0xecc0ab80c900e2) (w 0x14085838f0dba 0x14f40dd801d005e 0x42c0c6801b060e 0x2c040194005800a)) (q (w 0x6c0a0803e8037 0xc1c00281cf01e2 0x3c401d401b80d2 0x3dcc11a401d837a) (w 0x1d0c04a807110c6 0xa344ba402f805a 0xf3c01740338162 0xa147fc802f90c6))))) (q (q (q (q (w 0x6f40b5801d01c2 0x218a00dc0050036 0x5ac00ec3b3079e 0x11e200dc01b0216) (w 0x213c44c40378952 0x8ea01dc4950952 0xf60d08bdd081a 0x73c01e8e7b007d)) (q (w 0x9201ec005060e 0x10ea012c03d060e 0x134c2188a57078a 0xecc25480c903ee) (w 0x14012810b031a 0x2fa40c6402584b6 0x96c08580251bfe 0x85c17882ee804b))) (q (q (w 0x1bc7a28084807b 0xf041e185090d26 0xf43758a570732 0x1cc4119822d0426) (w 0x17e0ec84a909be 0x226407180b31b9d 0x6c183800500be 0x1a409581d9004a)) (q (w 0xf42308b0680bf 0xf6254821705de 0xe6c22083c10425 0x12a401e86eb14ae) (w 0x1ce0e78068807b 0x17e183805f007e 0x63408584a90489 0x17c0858025000a)))) (q (q (q (w 0x1fc01e818c80ff 0x94002805f0216 0x41415f402587ca 0x2c426482870066) (w 0xad464340338952 0x9741fb81a90842 0xc5c1f287131cde 0xc0f3405f89be)) (q (w 0xf1c34582b50506 0x105402f8a8901c6 0x137c05e8059062e 0x5ec03780308007) (w 0x3c407d81a5045a 0x2e2018c069017a 0x38c0188081009a 0x3c47a286b28063))) (q (q (w 0x2a24018816f00d2 0xc0ef84f509e2 0x137c05e81250036 0xea001c005004a) (w 0x29ec10684230d8e 0x632001c0050006 0xdc0c640198032 0x6426981c90172)) (q (w 0x31426f80bd0216 0xe00280250006 0xcdc26d806d0429 0x2f418b81f50c02) (w 0x321c583401989be 0xc415a80e28063 0xc601c8a5705de 0x105420d82e51529))))))) (q (q (q (w 0xbc01581e0806f 0x57c1d681c50116 0x210c76a858f0396 0xb6c0be82f50d26) (w 0x38c142811105be 0xb43a1807103be 0xe3c36e889b16ba 0x15c0c6814f10c6)) (q (w 0xf9400180311132 0x3b52015c005004a 0x38c210828515ca 0xb43a1803707fe) (w 0x214c31d884a805f 0x405c16d4037a022 0x38c08782850b16 0x18fc01780370492))) (q (q (w 0xac273839707aa 0x1d0c431889b16ba 0xb40a789970dba 0x15c0c68725071e) (w 0xf9400d80311132 0x6426f8317017a 0x6600280250006 0xb6c2da82ff1065)) (q (w 0x218c44d82850986 0x228445381c9031a 0x1e043a1803b0846 0xe3c016863f110e) (w 0x12e403b83d51e12 0x15c4a90966 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,990912328974418034),(1,126458535526446),(2,136354878373934),(5,16980041901),(7,6715425584232027799667),(8,76473745587107379572523122),(9,1950094376000937998),(11,15975393834818532139030),(12,1035946673766088750),(13,126456790695982),(14,12215058458),(15,5756032738067560767504),(16,61147023404446352143336132103339712560),(17,139104395567159),(18,126456051949614),(19,129208120197234),(20,1139539913039601778),(21,5050914273258622275775969252262002),(22,432),(25,616563661137661945922135998578),(26,623991300118711864744724520982),(28,121510666362994),(30,76171514195260714400800883),(31,9298240005718479364138),(32,139102919155869),(36,58830448975883),(37,63779392602162),(39,1581239),(40,75264487744113822202470514),(41,37783396267782814931476486),(42,747788327763868571996120236046),(43,14362787854),(45,1139547609553887346),(46,30575955881149996484386300105205071882),(48,1499250),(49,111834936590385507417808946),(50,8892366591303563796594),(51,157244525314074),(52,1392794),(53,12282405043),(57,1261611),(58,22655951786595333544479671027095350512960034684954),(65,15771984011),(67,1261619),(68,7121262966002171396211),(71,1237018),(72,91277847448042775972798509),(73,9187564043226314096687),(74,180238),(75,2454461274771610029127131088437254),(83,37783101313562659279790127),(84,9335169526511544115314),(85,9187451388354644942895),(87,100065826226192),(88,120410953375858),(91,950359589014364275),(92,98415552807026),(93,3357559653233391280150),(94,16040878126),(95,12952207376),(96,131957100691503),(97,130870426222775820641026054),(98,14698111115),(101,14698111123),(105,12013887643),(108,10537361547),(110,1458346),(112,11946770586),(113,1458330),(115,1342130966025822218),(116,1040450275608043655),(117,1121523315506864242),(118,1378131176279400466),(119,12282388594),(120,11611234350),(121,12282126450),(122,9187564028380088311922),(123,891425033308082321392344514600),(125,11476754478),(126,324298209524637706),(127,138555109056627),(128,139102919475354),(131,70730646814484620961644594),(136,12013690994),(137,12282388627),(138,7932924208294592069678),(139,420),(140,284758549830665695489943715862),(141,12416622746),(142,3911173644627768205335),(143,100616455241842),(147,1612345298024603689),(148,62126769504303),(151,968391028141899890),(153,100617327837352),(154,129207314825355),(155,1035946124077326383),(157,1441214007528054825),(158,126450682494992),(162,9298276030114297864306),(164,869293696007659535),(165,9150666030035837132847),(166,1117024661197561903),(168,4206249497711245451311),(169,117661972979827),(170,19193348118),(171,19193348110),(173,100067639115891),(176,12953198620),(184,111234457600773039487164461),(185,222104838832168),(186,1824115085355114518),(191,128654807236655),(192,1139547611097399479),(193,13208413748962376736809),(194,12282183794),(197,113652235457531251960594505),(198,14362787866),(201,100616656707630),(202,986407080079597715),(203,1121496924006006830),(205,1139543212648317067),(206,100616522227758),(207,15705268371),(209,16980467943),(211,1974503),(213,1085496717980836020),(215,1121516718168154259),(216,136901547188390),(217,7261399777570449922920242401697802),(218,4206091864026900660242),(223,12952395791),(232,1992482575180009390086),(234,1017933376915955826),(235,1342132619454013450),(238,118761685827734),(239,14765719760),(240,94018043166766),(241,118211527385238),(244,7464233779847732975262144062267449),(245,136901480063111),(246,1040453024656056434),(247,100617327558790),(248,111834272426507672301527059),(249,986407080079573106),(251,118761685926038),(252,1053936882281431087),(255,623996741834741925980799418482),(268,136901479964718),(273,11142342363015744405542),(274,623997044287575753677516202099),(280,131403116503086),(282,792727004046802990),(283,1139547061005746291),(284,9150639029324633497699),(285,15906570445),(293,15705333875),(296,508963386433069073),(298,136903762042904),(299,157233317068817),(300,198463795191814),(306,58830449360938),(307,76473745627640326176055410),(308,132505916866772),(309,391843957598109710),(312,819754100241612915),(314,3154296849),(316,1693419988130267224),(319,7084346956007787855919),(323,1017933926738837618),(330,9298262513267900473459),(332,175934276116528),(338,69521278376613707965841523),(345,118211661160562),(354,8486322008206566809616),(355,972895730502393991),(359,1711436585663037500),(371,11437499269896189689875),(375,1035946675981140177),(380,175926223011896),(387,1925166),(390,15436898419),(395,16040943662),(418,824256598612434990),(419,968374537145081902),(432,1558331241366511698),(449,517972787999858726),(450,35737349513230),(452,413),(455,428),(456,424),(465,10536476687),(468,131954280636463),(469,9664061462),(473,213014),(477,9335174029561080242357),(484,1121520566459342962),(487,10200997911),(488,1892398),(497,307043890308155370335036063782),(498,1974318),(502,12953264156),(523,648544737774845974),(526,1441214007528095791),(533,292764215570391063),(547,62126769430542),(548,517972787932479526),(550,4126125166683064173642484422395012804478689324),(558,1121528813869965426),(559,63779392733266),(562,62126769537071),(563,517972787932028935),(565,1139547610090455154),(571,105563384447004),(574,1139547061341233267),(575,1974507),(576,66524816007216),(577,1925351),(581,76473708756678420748140659),(583,12214525978),(588,3506368),(590,136347495104528),(615,4362567728),(620,1085496717511073962),(621,139104932823154),(623,238),(628,1139534962821079154),(640,15053083657681976754216),(642,26391433527334),(646,463901001410535438),(647,12766281925974237085811),(656,307042983687456023622700843014),(668,1139543209829310579),(672,35737886384145),(675,175926223011888),(679,11142698173774585741350),(680,4362567736),(684,216198623187353614),(706,1187864),(715,1117024661869609007),(719,563016481593196636),(720,124255217016946),(722,463901001343385614),(723,1139547611097555148),(742,33853944816841031007174696),(754,4362534960),(779,9187464955233519591538),(783,76473708756678421083684979),(785,238048629874705),(793,9335174016363585175666),(810,4362461201),(817,986406526162886770),(832,8892366592403075424370),(835,1139547610426310770),(836,72846267115958794622501064),(838,1121515066619011186),(842,9150449851753615007760),(852,517973337956999210),(858,1053968764360294442),(864,7261682063566002567025611843829807),(869,121510666264714),(870,218254266155014),(873,222652312666118),(874,224851335921670),(876,3449143),(878,3514655),(880,136901345615986),(883,819734301381148719),(888,216057524879400),(900,3547423),(904,2957639),(906,28110587807869520008265734),(907,3186987),(914,3408064),(921,3186995),(924,3383607),(929,3547447),(935,563016481593065532),(944,3318099),(956,157233317101585),(962,139104932954226),(965,3514715),(973,3449191),(974,1121528813870055577),(982,139104396075184),(990,13651153631026661179442),(991,12765664863547799822362),(997,3449203),(1028,1080969473349263407),(1109,136352328237113),(1136,544997681681326127),(1137,1360149213027319825),(1145,3547457),(1150,13872496542763753201752),(1156,2072814),(1160,211692274780913678),(1161,3481959),(1167,1499200),(1170,11142297321521979711530),(1176,1441214007528063023),(1184,11437526296992653131814),(1201,9335137999664885547210),(1211,16980353224),(1212,3481903),(1223,3547439),(1233,1949911),(1245,3416411),(1262,74962293218737005958398120),(1280,1918659564040838266886),(1281,32340684347767820887670790),(1292,13208332681418425950255),(1298,11806461178466844139537),(1323,136903963369680),(1341,16711885004),(1350,8634112159971199967296),(1355,1914056233065988110),(1366,819734300642893839),(1411,9187577558973267239112),(1431,1080992019110232231),(1451,132504104632497),(1452,36573289955642605348159528),(1494,1666430276203339874),(1502,1558314196654506013),(1558,1139544862318362829),(1567,1121523865061171353),(1571,139103993299117),(1581,1121523865061089449),(1597,1441220608355999797),(1606,157236001693710),(1618,1121523315305160857),(1635,12953518129),(1647,1288079524361379857),(1657,1747432393037717551),(1662,1819489987075645487),(1699,31131758528153741401669642),(1703,164380478373928),(1723,9664061455),(1770,1135028616763613340),(1779,111225640025577860217970735),(1788,139104932954293),(1823,13208386729564038815782),(1853,16980476123),(1861,16175128791),(1906,968375087236792467),(1919,126456051392551),(1932,9150620988537844391975),(1937,1396163716999208998),(1938,6125438744705404038538038238920710),(1948,222654258888719),(1980,213858702778378),(1988,891425031574052344718489354278),(2000,1918673077040220094479),(2013,1139547611030438069),(2016,1010267275345448851108805279782),(2020,101167352037399),(2027,19646963250823611354791942),(2049,100059920670745),(2072,119857237680263),(2097,108203104088588605979025455),(2105,1139544862251368629),(2126,138554573144173),(2167,12953198616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574520 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x78c0af90310761 0xe40648a5703ba 0x42c0c6801d0766 0x2f4001802b0032) (w 0x941f284df062e 0x117a001c0050036 0x226c44f85350852 0xd1425e4005913a)) (q (w 0x1ac24580ee8033 0x3c4183800301c6 0x73c183803e8037 0xc0c2801b003b) (w 0xeec01f401b80d2 0x3c40cb817b01e6 0xc10c8307039e 0xf9400d8069004b))) (q (q (w 0xe7400c823a8037 0x7842f383470732 0xc1c00180cb1cf6 0x6600d80d301e2) (w 0xae1a38ee50011 0x1e2c27387bf1131 0x16f435a402f871e 0x55c00683b28063)) (q (w 0x1aba006c38f0dba 0xac44d8031005e 0x3ec0e7810b0c3e 0x3c4183800301a6) (w 0x452015c0190036 0xac0ea89090462 0xc1c29e80030032 0x6600d80d301f6)))) (q (q (q (w 0x72015c23f0531 0x1684004401d8032 0xc00c801d028a 0x6c07d83070a7a) (w 0x1ac245401987ca 0x2c183801901ba 0x23c08f401d8006 0xbc0c9817a805f)) (q (w 0x14f4005801d09d2 0xc1c001801b0216 0xbe00c80dc803b 0xbd4018cfc90765) (w 0xde027819d00ea 0x23cc018802b0469 0x1b740ab8071005a 0xa94287402b871e))) (q (q (w 0xdc0f780c501b2 0x6408583b30192 0x44c035838f0f16 0x7401782850036) (w 0x37200ec003060e 0x64001801d01de 0x76012801987ca 0xac443402581ba)) (q (w 0x4cc005822505c2 0x13c00e802501de 0x6410c801b0216 0xe1e883e50006) (w 0xe4a00cc30104d5 0x35dc02a401b865a 0x73c0b6839112f2 0xa00ec15b0006))))) (q (q (q (q (w 0x83c24540258b2e 0x3bfc111402b846e 0x25408e8156805f 0x7600e88868063) (w 0x3c9201bc02f0005 0x73c110800f0132 0xb043ab813b006e 0x4c03e84650252)) (q (w 0x93c1c88979005a 0x218c001801d0712 0x8146a781d6803b 0x7600e88a0806f) (w 0xbe1c88979005d 0xee14482f705b1 0x9c43d6800703f1 0x1a4071853916ae))) (q (q (w 0xfe23f801c800f 0x280c1448645020d 0xf8c08c81f101b6 0x1b040c385710892) (w 0x223444a8861111e 0x45c3e583911226 0x254067813c809b 0x61c5128481043e)) (q (w 0xc1c487571e32 0x25041498f3880ab 0x112202cc8d119fa 0x249402c805f87c6) (w 0xec1c889790b4a 0x280a02cc1170db2 0xc40f880db048e 0xe3c36e80950a1a)))) (q (q (q (w 0x45c36c803b0f96 0x80411c844c80db 0x8742f284cf0902 0x244c2fd805900da) (w 0x16608b87cb0722 0x36c5018f390451 0x6b416e829319fa 0x5ec18089410902)) (q (w 0xec02c88c91186 0x25e434b802300aa 0xc08b86d90722 0x1aa42de823680ab) (w 0x88410d801280df 0x13402a886280e3 0x740038697007e 0x6ac2d340558006))) (q (q (w 0x3e247bc87a080eb 0xf8c0d6811903b6 0x61c0118a1902f6 0x2234430888f151a) (w 0xe4448986970bf6 0x61c02f889e8047 0x14d4048844c80ef 0x1b410e889f0bca)) (q (w 0x19c42fd818700ee 0x1f2c1c8891312f2 0x1b634b889d022e 0x9940c483ef0a41) (w 0xe444bc82290d52 0x8c036886280ef 0x1c02a867100ea 0x1e00e830d0006)))))) (q (q (q (q (q (w 0x8e1c786dd0061 0x12046798f7905b9 0x1b6444388ab0076 0xb62018c07b022e) (w 0x5ca02ac28905f6 0x74c29a86d30306 0x8c0f880db03b6 0xe4448980950b4a)) (q (w 0x1b640c380550f96 0x8247d0406d822e 0x60c50186a90a0a 0x227c03185350526) (w 0x244c02a806d00fa 0x45c3e586d90722 0x3f0202ac003030e 0x36c0db81db0daa))) (q (q (w 0x25428685a503e2 0x61c2a581170f96 0x2292031c3911226 0x280202ac89d00aa) (w 0x99423385c7008a 0x1c52022c5a50d52 0xaf43a782cf07ea 0x1122036c0a503a2)) (q (w 0x1240368189002a 0xe3c36e809502ae 0x45c3e586270fd2 0x1f6c1c889130316) (w 0x154431406d8712 0xb7a01fc007007e 0x268c44c80df010e 0x1d608b86d9030e)))) (q (q (q (w 0xee41d281b91e45 0x61c50c854b1f12 0xc2f6807480ff 0x18a03ac01d113a) (w 0x112011c0230a6a 0x28415d81271406 0x6cc1d982dd05be 0x14d483184490772)) (q (w 0x1f403d889f114e 0x19c42fd81870046 0x45c36c83911226 0x1c03a889d0006) (w 0x1402003c01d007e 0x541dc81b70daa 0x762248383044e 0x2492003c00710c5))) (q (q (w 0xfe1c88979198e 0x2314471816d102d 0x73c1c88979007e 0xc00380690236) (w 0x22840178886807f 0xfc0018069039e 0xb24839403f90c6 0x3f2022c17902fe)) (q (w 0x61c28240638772 0x20654b839080eb 0xb9a042c47f007d 0x46c1c9408781aa) (w 0x23613e801a8117 0x2341008547111d 0x1fc29a881901ce 0x1b5439087710f4e))))) (q (q (q (q (w 0x21c03e80790d9a 0x10c33881870bf6 0x1d5c00380750a1a 0x1b641c889130712) (w 0x154001889d022e 0x221a021c03f010a 0x8c03e807b1fae 0x1b642fd82b9010e)) (q (w 0x8fc00d8187022e 0x1c02a86710086 0xc44e8085007e 0x10e02c804c8037) (w 0x1ad2026c07300e9 0x37e401185bd043a 0x10c2fd80030ce2 0x1a5c026823f0116))) (q (q (w 0x1c44e81870036 0x218c0018085007e 0xecc06780be800f 0x42c1c786dd0ef2) (w 0x6e4318003000e 0xbc09d8375006d 0x22344628465014e 0xe243ab85951196)) (q (w 0x93c09d8f248047 0x221c450803b083a 0x35403d8023030e 0x42c1d9800d02ae) (w 0x6c24c86dd000e 0xe444bc83890eae 0xc23f81170db2 0x1354365400d90c6)))) (q (q (q (w 0x174c0cd89630d5e 0x3c9200dc30d0bda 0x8e09d82f705ae 0x153c20e820101cd) (w 0x3ce43918167110e 0x3bfc45088111056 0x3543bc815700f6 0x1b743ab8979019e)) (q (w 0xe3c1c483910766 0x1c08580030036 0x36431800d0b2a 0x227c83180630891) (w 0x55c03d889d030e 0xb4384810b0766 0x1c00181170f36 0x1192003c863001a))) (q (q (w 0x22841d489310046 0x1f41d980d5110e 0xb44c783890eae 0x1e940b88172801b) (w 0x3c02088428037 0x5d404c810d1136 0xbdc7dd801b1e72 0x24c447084650276)) (q (w 0x1d5c44388a10296 0xb438483890f76 0x150c006814f0216 0x1202006c003000e) (w 0x221c4528031043e 0xc0068093001f 0x38a006c24b000e 0xb6c0aa82850216))))))) (q (q (q (q (q (q (w 0xe4c41582f5019e 0x1c243a1814902ce 0x17bc01680451aee 0x1c001800d09be) (w 0x2dc12a81f6801b 0x11403480e30056 0x37c0ab88990216 0x25438480c9019e)) (q (w 0x6e0d38003005a 0x6a011c42b044d 0x120c4318007001a 0x120c003400d800e) (w 0x7742a989a28037 0x111c2588897187e 0x38a015c8d91076 0x73c040823f0112))) (q (q (w 0x226a017c19f00d2 0x574017842306c2 0x111c258888703ee 0x42c01588a11056) (w 0x55c06480cf1132 0x1b740068095191a 0x6c001838f0f16 0x5b4443402b800e)) (q (w 0x2284453909d014e 0x1c2a1802b1aee 0xae00d8003001a 0x167c167813f07d9) (w 0x3fc45288871056 0x55c06788a7213a 0x1fa41c786dd012a 0xbe001814d0712)))) (q (q (q (w 0xc6bb813f02c1 0xecc06790ee8063 0xb3c0078d770062 0x167c1c487e901fe) (w 0xbc45388a5213a 0xc00d800d0056 0x1e4318007034e 0x36062808300d1)) (q (w 0x3e19381990361 0x1eec44e81e91149 0x6e1c4812908ca 0x316c0d8858b165d) (w 0x2c0bd402b864e 0xae254802b0776 0x7ac1638295160d 0xf400680090952))) (q (q (w 0x3600181370056 0x2282015c91f000d 0xe8c421402f8036 0x93c00d837b070a) (w 0xb44798003083a 0x3448f85951142 0xeca006c0070906 0x1c8408586cd01ae)) (q (w 0x73c10080e700d2 0x5f403d807d0a0a 0xbd40d88899088e 0x16540948465049e) (w 0xc02788871142 0xbe200dc00d000e 0x221a018c30b06e6 0x1c0278697005e))))) (q (q (q (q (w 0x6c24185950006 0x172c1888b58805f 0x31ec2f288fd0b92 0x229444c80ff1bce) (w 0x227445383a91142 0x23cc3dd87db110e 0x6c017802d0712 0xc003804f001a)) (q (w 0x1eec010400d8906 0x227c1c4812908ca 0x6e45388870752 0x6c005813302fd) (w 0xc0278543001e 0x3040038671001a 0x1612005c00d0006 0x195409488110626))) (q (q (w 0x2c001802b114a 0x36036845e8017 0x69c005c00b1141 0x40431f8004801f) (w 0x54c4bb8c2d0216 0x12cc53d889900ce 0x60425484b70972 0x1c23f838f0dba)) (q (w 0xe92002c00f0016 0x38fc7c483b90e22 0x14d403e821f0892 0xbcc3248bac8037) (w 0x12400e817d1a8e 0x2540ab80c90136 0x14d412082470036 0xb44c7838f0dba)))) (q (q (q (w 0x6e08b87cb0f36 0x1bc40d887a301ed 0xde41ba82f5024e 0x1e6c33884cf0bca) (w 0xca402e401d822e 0x55c06880491056 0xe3c36e8671012a 0x3e2412c80668043)) (q (w 0x8403e821f02d2 0x91c00d884308e2 0x1e6c408801d02c6 0x45c32a85350dba) (w 0x221c44f88a7071e 0x11fc0078005113a 0x1c02780030ce2 0x8a2002c00b0bf6))) (q (q (w 0x11fc005401b81ce 0x28c05087bc803b 0xecc04a807d00a6 0x12a010c1170f96) (w 0x14a017c09d013e 0x25c313403780fa 0x3842248285002a 0x91c03b81cf0436)) (q (w 0x42c04d80490482 0xb404a81570026 0x45c3e5838f0dba 0x87c02f40158a6a) (w 0x1c471f403b843a 0x1ac313806f0cea 0x179423e817f050a 0x227c29a80150076)))))) (q (q (q (q (q (w 0x1f2c44e88a5114e 0x7401681170f36 0xc00585fb000e 0x560158005001e) (w 0xe5422885cd0b3d 0x1ccc07687bd085e 0x91c67e8cf30ec2 0x23cc63d80130482)) (q (w 0x351c38b801a803b 0x263c009824119e6 0x11cc2a282788037 0x8a407687bd0c4e) (w 0x4840238733003a 0x55c009801b19e6 0x1f6c4c7838f0dba 0x31ec08b87cb0712))) (q (q (w 0x84017802d11e6 0x4c29a800c8027 0xbc01b400d8c82 0x229407f800d0042) (w 0xac00a8697113a 0xb440018005001e 0x1600585fb000e 0x15042a8801f1041)) (q (w 0x2e0028060800f 0xb2006d0031055 0x544431400f802e 0x4e0068003000a) (w 0x3a2c00ac00f1139 0x341e781291142 0x221c001800510c6 0x22640098886801b)))) (q (q (q (w 0x2006c00b001a 0x192000c00503da 0x52009c0050952 0x25200ac003000a) (w 0x3400180cf037e 0x3402788631056 0x140078002801b 0x18cc2ed8784801f)) (q (w 0x5e00680050d1a 0x6e006800504ce 0x6bc00ec1350011 0x1400686170162) (w 0x226406f8014803f 0x86311880a802b 0x218444680df001d 0x1ce477f82dc8057))) (q (q (w 0x229418089310eae 0xc0af8034805f 0x105a01bc00d02d2 0x340b480031012) (w 0x73c26c80f48077 0x35dc135891105ea 0x37c01b81870076 0x5a424180050006)) (q (w 0x226400d8863001a 0x35dc1c2401b803e 0x14450824f00a2 0x4c241801f8006) (w 0x5a401a403b8906 0x226406f800f02be 0x5c24180030076 0x221c00d800d0972))))) (q (q (q (q (w 0x9fc4ee401790c6 0xc2f685d30152 0x68c0068169000a 0xc01788a08037) (w 0xac00d886301be 0x13cc44c8c470346 0x6e00b80050052 0x960d380170049)) (q (w 0x12ac05881950039 0x7600680050cc6 0x642ac824d0939 0x5a46bb8035030e) (w 0x3407c80df02be 0x7444c88630006 0x5c00d8025110e 0xe4340814c8033))) (q (q (w 0x3400280030956 0x1400c8027002a 0x564318887002e 0xb1434a80bb100d) (w 0x3940fb4017902a 0x66002800d0566 0x5200dc1690019 0x31400440158016)) (q (w 0x44402d80108013 0x1a1a008c00508d6 0x7600680050972 0x77a012c15f0019) (w 0x1425580b105de 0x1426d4027801a 0xbe06280328053 0x218440780df04e9)))) (q (q (q (w 0x3a2c0a540339132 0xd6443801d0006 0x25403c869502a1 0xc01a889901be) (w 0x740068169000a 0xc44386e7110e 0x4200ec00d02d2 0x1a52008c02909e6)) (q (w 0x1406f815104ae 0x8400184990dba 0xb400188990066 0x9e27980268053) (w 0x203c4208cdf1115 0x250412381b4806b 0x1204018809101aa 0x5c1628819100e))) (q (q (w 0x1d5c002881f102e 0x25e408b86d90712 0x126436e80350722 0x8c12b40178006) (w 0x25e400b8079049a 0x126436e80350722 0xd401080178006 0xb436e8029004e)) (q (w 0x7429e80110932 0x340b480150006 0xeac0014011804a 0x218c06f800d02d2) (w 0x7600280eb1132 0x2ac17a879d1141 0x3425c8003000e 0xe452b840b02be)))))))) (q (q (q (q (w 0x6c0068011000a 0x5ca003c01d110e 0xbf417b881502ea 0x123c36e8079029e) (w 0x126402b88630bca 0x5ec0fe845d1012 0x221c00d80071132 0x12e43708ca5003a)) (q (w 0x1e002800d0006 0x3a400c80090001 0xa2000c00d0956 0x1c00080098036) (w 0x32409782688003 0x221c00380950296 0x35dc00280010072 0x3425580030036))) (q (q (w 0x1a22000c0070012 0x9a40f9815f1baa 0x9441e480c91122 0x2234019880f001e) (w 0x429e801110c2 0x3425c80150006 0x2e2003c01b000a 0x3430b8287005e)) (q (w 0x3c01b4019800a 0x6444c86e701be 0xc000853d0022 0x66003801b002a) (w 0x640038013003d 0x37c06140078002 0x1e4556807d058a 0xb4003889900ae)))) (q (q (w 0xc00080050036 0x140ff8008800f 0x1c00a853d0022 0x2ef423b40058002) (w 0x32425581f70846 0xac445800f1132 0x34430888d112e 0x57c0b480168013)) (q (w 0x1c00a8005001a 0x195405740078002 0x14004800d000e 0x400187251376) (w 0x340b5800b0022 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h31 h39 h55 h59 h61 h79 h80 h94 h95 h103 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u97 := (R (R Z4080 u39 39) u103 103)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have good : Claims4 f s2574520 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3886,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u18 Z1081 18),(R u98 Z1943 98),(R Z2880 u55 55)⟩,⟨⟨Z329,Z4062,Z329,Z329⟩,Z1230,Z2200,(R Z3096 u59 59)⟩,⟨(R Z588 u16 16),Z1401,(R u112 Z2367 112),Z3462⟩,⟨Z924,Z1525,Z2681,Z3722⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3917,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1141,(R Z2060 u103 103),Z2922⟩,⟨⟨(R u1 Z423 1),(R (R Z4110 u39 39) u103 103),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1265,(R u112 Z2250 112),(R Z3199 u61 61)⟩,⟨(R u15 Z633 15),Z1426,(R u112 Z2463 112),Z3521⟩,⟨Z962,Z1746,(R (R Z2726 u55 55) u61 61),Z3793⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3946,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1184,Z2106,Z2966⟩,⟨⟨Z498,Z4132,Z498,Z498⟩,(R u18 Z1299 18),Z2281,(R u63 Z3269 63)⟩,⟨Z690,Z1447,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3578⟩,⟨(R u82 Z1000 82),(R u98 Z1828 98),Z2756,Z3829⟩⟩,⟨⟨⟨Z249,Z4035,Z249,Z249⟩,Z1205,(R u98 Z2151 98),Z3003⟩,⟨Z532,Z1369,(R Z2326 u125 125),Z3341⟩,⟨(R u80 Z817 80),(R (R Z1499 u95 95) u125 125),(R Z2644 u123 123),Z3620⟩,⟨(R Z1048 u17 17),Z1888,Z2794,Z3862⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3900,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 Z1089 18),Z1955,Z2889⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4068,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1239,(R Z2217 u123 123),Z3117⟩,⟨Z615,Z1406,(R u112 Z2371 112),Z3467⟩,⟨Z936,(R Z1628 u31 31),Z2692,Z3737⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3925,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1155 u31 31) u55 55),Z2076,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z437 65),Z4114,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1273,(R u112 Z2255 112),(R (R Z3224 u125 125) u128 128)⟩,⟨Z650,Z1430,(R u112 (R u80 Z2470 80) 112),Z3538⟩,⟨(R Z966 u81 81),Z1781,Z2732,Z3801⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3955,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1188,(R Z2114 u97 97),Z2972⟩,⟨⟨Z512,Z4156,Z512,Z512⟩,(R u82 Z1323 82),(R Z2299 u61 61),Z3317⟩,⟨(R u80 Z701 80),Z1464,(R (R Z2615 u55 55) u59 59),Z3591⟩,⟨(R u82 Z1011 82),(R u98 Z1839 98),Z2767,Z3835⟩⟩,⟨⟨⟨Z276,Z4044,Z276,Z276⟩,Z1213,(R u98 Z2160 98),(R Z3013 u114 114)⟩,⟨Z547,(R Z1388 u95 95),Z2339,Z3395⟩,⟨(R u112 (R u80 Z821 80) 112),Z1504,Z2652,Z3639⟩,⟨Z1057,Z1905,(R Z2804 u114 114),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z3906 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1114 82),(R (R Z2033 u39 39) u48 48),Z2898⟩,⟨⟨(R Z374 u16 16),Z4075,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1248,(R Z2221 u123 123),(R Z3121 u123 123)⟩,⟨(R u15 Z621 15),Z1412,Z2382,Z3493⟩,⟨(R Z941 u17 17),(R u80 Z1649 80),(R Z2697 u114 114),Z3763⟩⟩,⟨⟨⟨Z173,Z3934,Z173,Z173⟩,Z1168,Z2091,Z2948⟩,⟨⟨(R u65 Z447 65),Z4121,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1282 u81 81),Z2259,(R (R Z3228 u94 94) u125 125)⟩,⟨Z654,Z1437,(R (R u112 Z2482 112) u128 128),Z3546⟩,⟨(R u18 Z972 18),(R (R Z1795 u97 97) u103 103),Z2742,Z3809⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3959,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1192,(R u34 Z2122 34),(R Z2990 u50 50)⟩,⟨⟨(R u15 Z519 15),Z4160,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1341,Z2307,Z3324⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R (R Z1471 u31 31) u61 61),Z2623,Z3601⟩,⟨Z1025,Z1852,(R Z2779 u50 50),Z3841⟩⟩,⟨⟨⟨Z300,Z4049,Z300,Z300⟩,Z1222,Z2170,Z3071⟩,⟨(R Z559 u79 79),(R (R Z1392 u95 95) u123 123),(R u112 Z2357 112),Z3405⟩,⟨(R u18 Z890 18),Z1510,Z2656,Z3651⟩,⟨Z1064,(R u34 Z1912 34),(R u127 Z2841 127),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3913,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1129,(R u112 Z2054 112),(R Z2909 u128 128)⟩,⟨⟨Z406,(R (R Z4103 u39 39) u103 103),Z406,Z406⟩,(R Z1259 u17 17),Z2231,Z3190⟩,⟨Z628,Z1421,(R u127 (R u112 Z2411 112) 127),Z3500⟩,⟨Z952,(R u98 Z1735 98),Z2719,Z3784⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3938,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1179 u95 95),Z2097,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z455,Z4128,Z455,Z455⟩,Z1288,(R u112 Z2268 112),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R Z666 u79 79),Z1441,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3572⟩,⟨(R u18 Z985 18),(R u34 Z1802 34),(R Z2751 u125 125),Z3823⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4022 u39 39) u103 103),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1199,(R u34 Z2134 34),Z2995⟩,⟨⟨Z528,Z4164,Z528,Z528⟩,(R (R Z1363 u31 31) u59 59),Z2315,Z3333⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2632,Z3615⟩,⟨Z1038,(R (R Z1874 u33 33) u39 39),Z2787,Z3854⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4055,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1226,(R Z2195 u59 59),Z3091⟩,⟨Z565,Z1397,Z2362,Z3451⟩,⟨(R u82 Z910 82),Z1515,(R Z2673 u50 50),Z3704⟩,⟨(R Z1072 u81 81),(R u98 Z1936 98),(R Z2855 u103 103),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3890,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1082 18),(R u98 Z1948 98),(R Z2881 u55 55)⟩,⟨⟨Z332,Z4063,Z332,Z332⟩,Z1231,Z2209,Z3111⟩,⟨(R Z590 u16 16),Z1402,(R u112 Z2368 112),Z3463⟩,⟨Z926,Z1526,Z2682,Z3724⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3918,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1151 u31 31) u55 55),Z2064,Z2932⟩,⟨⟨(R u1 Z424 1),(R (R Z4111 u39 39) u103 103),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1267,Z2252,(R Z3200 u61 61)⟩,⟨(R u15 Z634 15),Z1427,(R u112 (R u80 Z2465 80) 112),Z3524⟩,⟨Z963,Z1766,Z2727,Z3794⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z3949 u39 39) u103 103),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1185,Z2109,Z2968⟩,⟨⟨(R Z507 u66 66),Z4153,(R Z507 u66 66),(R Z507 u66 66)⟩,(R u18 Z1303 18),Z2283,(R u63 Z3271 63)⟩,⟨(R Z692 u16 16),Z1452,Z2594,Z3579⟩,⟨(R u82 Z1007 82),(R u98 Z1829 98),Z2757,Z3830⟩⟩,⟨⟨⟨Z261,(R (R Z4038 u39 39) u103 103),Z261,Z261⟩,Z1210,(R u98 Z2152 98),Z3004⟩,⟨Z541,Z1370,(R Z2327 u125 125),Z3375⟩,⟨(R u112 (R u80 Z818 80) 112),Z1501,(R Z2645 u123 123),Z3632⟩,⟨Z1051,Z1898,Z2795,Z3864⟩⟩⟩,⟨⟨⟨⟨Z88,Z3901,Z88,Z88⟩,(R u18 Z1094 18),Z2011,Z2891⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4069,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1242,Z2218,(R (R Z3118 u123 123) u128 128)⟩,⟨Z618,Z1407,Z2374,Z3488⟩,⟨Z937,(R (R Z1629 u16 16) u31 31),Z2693,Z3739⟩⟩,⟨⟨⟨Z139,(R (R Z3928 u39 39) u103 103),Z139,Z139⟩,Z1156,Z2077,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z441 65),Z4118,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1274,(R u112 Z2256 112),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨Z651,Z1432,(R u112 (R u80 Z2474 80) 112),Z3540⟩,⟨(R Z967 u81 81),Z1792,Z2733,Z3803⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3956,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1189,(R Z2115 u97 97),Z2977⟩,⟨⟨(R u15 Z513 15),Z4157,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u82 Z1329 82),(R Z2300 u61 61),Z3318⟩,⟨(R u80 Z712 80),(R Z1468 u31 31),(R (R Z2616 u55 55) u59 59),Z3593⟩,⟨(R u82 Z1012 82),(R u98 Z1840 98),Z2768,Z3837⟩⟩,⟨⟨⟨Z281,Z4045,Z281,Z281⟩,Z1215,(R u98 Z2161 98),(R Z3015 u114 114)⟩,⟨Z548,(R (R Z1389 u95 95) u123 123),Z2348,Z3397⟩,⟨(R u112 (R u80 Z822 80) 112),Z1506,Z2653,Z3641⟩,⟨Z1058,(R u34 Z1906 34),(R Z2805 u114 114),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3907,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1115 82),(R u112 Z2051 112),Z2904⟩,⟨⟨(R Z378 u16 16),Z4076,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1251,(R Z2222 u123 123),(R (R Z3122 u123 123) u128 128)⟩,⟨(R u15 Z622 15),Z1413,(R u63 Z2394 63),Z3495⟩,⟨Z948,(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z2699 u114 114),Z3765⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3935,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1171,Z2093,Z2958⟩,⟨⟨(R u65 Z449 65),Z4122,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1283 u81 81),(R u112 Z2261 112),(R u63 Z3235 63)⟩,⟨Z663,Z1438,Z2488,Z3553⟩,⟨(R u18 Z974 18),Z1799,(R Z2747 u125 125),Z3810⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3960,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1196,(R u34 Z2125 34),(R Z2991 u50 50)⟩,⟨⟨Z522,Z4161,Z522,Z522⟩,Z1343,Z2309,Z3325⟩,⟨(R (R u15 Z746 15) u16 16),(R (R Z1473 u31 31) u61 61),Z2626,Z3602⟩,⟨Z1027,Z1860,Z2781,Z3842⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4050,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1223,Z2174,Z3085⟩,⟨(R Z560 u79 79),(R (R Z1393 u95 95) u123 123),(R u112 Z2358 112),Z3412⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1512,Z2664,Z3661⟩,⟨Z1065,(R u34 Z1917 34),(R u127 Z2843 127),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3914,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1130,(R u112 Z2055 112),(R Z2910 u128 128)⟩,⟨⟨(R u1 Z417 1),(R (R Z4104 u39 39) u103 103),(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1260 u17 17),Z2233,Z3195⟩,⟨(R u15 Z630 15),Z1423,(R u127 (R u112 Z2414 112) 127),Z3505⟩,⟨Z953,(R u98 Z1736 98),(R (R Z2721 u55 55) u61 61),Z3787⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3939,(R Z193 u66 66),(R Z193 u66 66)⟩,(R Z1180 u95 95),Z2100,(R Z2962 u123 123)⟩,⟨⟨Z460,Z4129,Z460,Z460⟩,(R u18 Z1290 18),Z2269,(R u63 Z3265 63)⟩,⟨(R Z670 u79 79),Z1442,Z2525,Z3574⟩,⟨(R u82 Z997 82),(R u34 Z1811 34),(R Z2752 u125 125),Z3826⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4030,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1200,(R u34 Z2135 34),Z2997⟩,⟨⟨(R u15 Z529 15),Z4165,(R u15 Z529 15),(R u15 Z529 15)⟩,(R (R Z1364 u31 31) u59 59),(R Z2323 u125 125),Z3335⟩,⟨(R u80 Z814 80),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2633,Z3616⟩,⟨Z1039,(R (R Z1875 u33 33) u39 39),Z2788,Z3858⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4059,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1227,(R Z2196 u59 59),(R Z3092 u59 59)⟩,⟨Z569,Z1398,Z2363,Z3452⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1516,Z2678,Z3706⟩,⟨(R Z1074 u81 81),(R u98 Z1937 98),Z2859,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3895,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1083 18),(R u98 Z1949 98),(R Z2883 u55 55)⟩,⟨⟨(R Z347 u79 79),Z4064,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1235,Z2211,Z3112⟩,⟨(R u80 Z597 80),Z1403,(R u112 Z2369 112),Z3464⟩,⟨Z934,Z1606,Z2690,Z3733⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3923,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1153 u31 31) u55 55),Z2065,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u1 Z426 1),(R (R Z4112 u39 39) u103 103),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1268,Z2253,(R Z3201 u61 61)⟩,⟨Z637,Z1428,(R u112 Z2466 112),Z3525⟩,⟨(R Z964 u81 81),(R (R Z1768 u33 33) u39 39),Z2729,Z3799⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3950,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1186,(R Z2111 u97 97),Z2969⟩,⟨⟨(R Z509 u66 66),Z4154,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1306 18),Z2285,(R u63 Z3273 63)⟩,⟨(R Z694 u16 16),Z1453,Z2598,Z3582⟩,⟨(R u82 Z1009 82),(R u98 Z1836 98),Z2761,Z3832⟩⟩,⟨⟨⟨Z262,Z4039,Z262,Z262⟩,Z1211,(R u98 Z2154 98),Z3007⟩,⟨Z542,Z1375,(R Z2328 u125 125),Z3385⟩,⟨(R u112 (R u80 Z819 80) 112),Z1502,(R Z2646 u123 123),Z3633⟩,⟨Z1052,(R (R Z1900 u97 97) u103 103),Z2799,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3902,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1103 82),Z2027,Z2892⟩,⟨⟨Z356,Z4073,Z356,Z356⟩,Z1245,(R Z2219 u123 123),(R (R Z3119 u123 123) u128 128)⟩,⟨(R u15 Z619 15),Z1410,Z2375,Z3489⟩,⟨(R Z938 u17 17),(R (R Z1630 u16 16) u31 31),(R Z2695 u114 114),Z3741⟩⟩,⟨⟨⟨Z146,Z3929,Z146,Z146⟩,Z1159,Z2080,Z2946⟩,⟨⟨(R u65 Z443 65),Z4119,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1277,Z2257,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨Z652,Z1433,(R u112 (R u80 Z2476 80) 112),Z3542⟩,⟨Z970,(R (R Z1793 u97 97) u103 103),Z2736,Z3805⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3957,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1190,(R Z2116 u97 97),Z2978⟩,⟨⟨(R u15 Z517 15),Z4158,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u82 Z1334 82),(R Z2302 u61 61),Z3321⟩,⟨(R Z722 u94 94),(R (R Z1469 u31 31) u61 61),(R (R Z2619 u55 55) u59 59),Z3595⟩,⟨Z1021,(R u98 Z1841 98),(R Z2776 u50 50),Z3839⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4046,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1216,(R u98 Z2163 98),(R Z3016 u114 114)⟩,⟨Z554,(R (R Z1390 u95 95) u123 123),Z2349,Z3399⟩,⟨(R u112 (R u80 Z823 80) 112),Z1507,Z2654,Z3642⟩,⟨Z1059,(R u34 Z1910 34),(R u127 Z2834 127),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3908,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1121 82),(R u112 Z2052 112),(R Z2906 u128 128)⟩,⟨⟨(R u80 Z381 80),Z4077,(R u80 Z381 80),(R u80 Z381 80)⟩,Z1254,Z2223,(R Z3123 u128 128)⟩,⟨Z625,Z1414,(R u63 (R u15 Z2398 15) 63),Z3496⟩,⟨Z950,(R u34 Z1723 34),Z2700,Z3773⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3936,(R Z189 u66 66),(R Z189 u66 66)⟩,(R Z1176 u95 95),Z2094,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z450 65),Z4123,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1285 u81 81),Z2265,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z664,Z1439,Z2499,Z3559⟩,⟨(R u18 Z981 18),(R u34 Z1800 34),(R Z2748 u125 125),Z3813⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4017,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1197,(R u34 Z2128 34),Z2992⟩,⟨⟨(R u15 Z524 15),Z4162,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1344,Z2311,Z3327⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),Z1490,Z2627,Z3613⟩,⟨Z1032,Z1862,Z2782,Z3847⟩⟩,⟨⟨⟨(R u15 Z305 15),(R (R Z4053 u39 39) u103 103),(R u15 Z305 15),(R u15 Z305 15)⟩,Z1224,Z2185,Z3086⟩,⟨(R Z561 u79 79),Z1394,(R u112 Z2359 112),Z3415⟩,⟨(R u82 Z906 82),Z1513,Z2665,Z3670⟩,⟨Z1069,(R u34 Z1922 34),(R u127 Z2847 127),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3915,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1132,Z2056,(R Z2911 u128 128)⟩,⟨⟨(R u1 Z420 1),(R (R Z4108 u39 39) u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1262,Z2239,Z3196⟩,⟨(R u15 Z631 15),Z1424,(R u127 Z2420 127),Z3506⟩,⟨Z960,(R u98 Z1739 98),(R (R Z2722 u55 55) u61 61),Z3789⟩⟩,⟨⟨⟨Z194,Z3944,Z194,Z194⟩,(R Z1181 u95 95),Z2102,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z472,Z4130,Z472,Z472⟩,(R u18 Z1293 18),Z2273,(R u63 Z3266 63)⟩,⟨Z671,Z1444,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3575⟩,⟨(R u82 Z998 82),(R u98 Z1826 98),Z2753,Z3827⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4032,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1201,(R u98 Z2145 98),Z2998⟩,⟨⟨(R u15 Z530 15),Z4166,(R u15 Z530 15),(R u15 Z530 15)⟩,(R (R Z1366 u31 31) u59 59),Z2324,Z3337⟩,⟨(R u80 Z815 80),(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z2641 u123 123),Z3617⟩,⟨(R Z1044 u17 17),Z1886,Z2789,Z3860⟩⟩,⟨⟨⟨(R u15 Z317 15),Z4060,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1228,Z2197,(R Z3093 u59 59)⟩,⟨Z573,Z1399,Z2364,Z3458⟩,⟨Z917,Z1519,Z2679,Z3718⟩,⟨Z1076,(R u98 Z1938 98),Z2872,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3896,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1087 18),(R u98 Z1950 98),(R Z2884 u55 55)⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z4067 u39 39) u103 103),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1236,Z2214,Z3113⟩,⟨Z600,Z1404,(R u112 Z2370 112),Z3465⟩,⟨Z935,Z1617,Z2691,Z3735⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3924,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1154 u31 31) u55 55),Z2074,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z429,(R (R Z4113 u39 39) u103 103),Z429,Z429⟩,Z1271,(R u112 Z2254 112),Z3220⟩,⟨Z638,Z1429,(R u112 (R u80 Z2468 80) 112),Z3536⟩,⟨(R Z965 u81 81),Z1780,Z2730,Z3800⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3951,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1187,(R Z2112 u97 97),Z2971⟩,⟨⟨(R Z510 u66 66),Z4155,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1316 82),(R Z2297 u61 61),(R Z3290 u48 48)⟩,⟨(R Z695 u16 16),Z1455,Z2610,Z3589⟩,⟨(R u82 Z1010 82),(R u98 Z1837 98),Z2762,Z3833⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4040,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1212,(R u98 Z2157 98),Z3010⟩,⟨Z546,Z1381,Z2329,Z3392⟩,⟨(R u80 Z820 80),Z1503,Z2647,Z3635⟩,⟨Z1053,(R (R Z1901 u97 97) u103 103),(R Z2802 u114 114),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3903,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1109 82),Z2030,Z2897⟩,⟨⟨Z363,Z4074,Z363,Z363⟩,Z1247,(R Z2220 u123 123),(R (R Z3120 u123 123) u128 128)⟩,⟨(R u15 Z620 15),Z1411,Z2380,Z3491⟩,⟨(R Z940 u17 17),(R (R Z1631 u16 16) u31 31),(R Z2696 u114 114),Z3756⟩⟩,⟨⟨⟨Z159,Z3930,Z159,Z159⟩,Z1162,(R Z2086 u33 33),Z2947⟩,⟨⟨(R u65 Z446 65),Z4120,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1280,Z2258,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨Z653,Z1436,(R u112 (R u80 Z2479 80) 112),Z3543⟩,⟨(R u18 Z971 18),(R (R Z1794 u97 97) u103 103),Z2739,Z3806⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3958,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1191,(R u34 Z2119 34),(R Z2989 u50 50)⟩,⟨⟨(R u15 Z518 15),Z4159,(R u15 Z518 15),(R u15 Z518 15)⟩,(R Z1337 u94 94),Z2303,Z3323⟩,⟨(R u15 Z735 15),(R (R Z1470 u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3596⟩,⟨Z1023,Z1850,(R Z2778 u50 50),Z3840⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4048,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1217,Z2166,(R Z3017 u114 114)⟩,⟨Z558,(R Z1391 u123 123),(R u112 Z2356 112),Z3403⟩,⟨(R u80 (R Z824 u79 79) 80),Z1509,Z2655,Z3644⟩,⟨Z1063,(R u34 Z1911 34),(R u127 Z2837 127),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3912,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1126 u94 94),Z2053,(R Z2907 u128 128)⟩,⟨⟨Z402,Z4078,Z402,Z402⟩,(R Z1256 u17 17),Z2226,Z3177⟩,⟨Z627,Z1418,(R u63 (R u15 Z2401 15) 63),Z3498⟩,⟨Z951,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2710,Z3774⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3937,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1177 u95 95),Z2096,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z452 65),Z4127,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1286 u81 81),(R u112 Z2266 112),(R u127 Z3260 127)⟩,⟨(R Z665 u79 79),Z1440,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3560⟩,⟨(R u18 Z983 18),(R u34 Z1801 34),(R Z2750 u125 125),Z3817⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4019,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1198,(R u34 Z2131 34),Z2994⟩,⟨⟨(R u15 Z525 15),Z4163,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1349,Z2313,Z3328⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R (R Z1494 u94 94) u95 95),Z2630,Z3614⟩,⟨Z1037,Z1872,Z2783,Z3849⟩⟩,⟨⟨⟨Z306,Z4054,Z306,Z306⟩,Z1225,(R Z2193 u59 59),Z3090⟩,⟨(R Z563 u79 79),Z1395,Z2361,Z3434⟩,⟨(R u82 Z907 82),Z1514,(R Z2671 u50 50),Z3696⟩,⟨(R Z1070 u81 81),(R u98 Z1932 98),(R u127 Z2850 127),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3916,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1135,(R u112 Z2057 112),Z2912⟩,⟨⟨(R u1 Z421 1),(R (R Z4109 u39 39) u103 103),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1264,Z2243,(R Z3198 u61 61)⟩,⟨(R u15 Z632 15),Z1425,(R u112 Z2462 112),Z3517⟩,⟨Z961,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2724 u55 55) u61 61),Z3792⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3945,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1182,Z2103,Z2965⟩,⟨⟨(R Z483 u2 2),Z4131,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u18 Z1297 18),Z2276,(R u63 Z3268 63)⟩,⟨Z681,Z1446,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3577⟩,⟨(R u82 Z999 82),(R u98 Z1827 98),Z2755,Z3828⟩⟩,⟨⟨⟨Z244,Z4034,Z244,Z244⟩,Z1202,(R u98 Z2148 98),Z3001⟩,⟨⟨(R u15 Z531 15),Z4167,(R u15 Z531 15),(R u15 Z531 15)⟩,(R (R Z1367 u31 31) u59 59),(R Z2325 u125 125),Z3339⟩,⟨(R u112 (R u80 Z816 80) 112),(R (R Z1498 u94 94) u125 125),(R Z2642 u123 123),Z3619⟩,⟨(R Z1046 u17 17),Z1887,Z2793,Z3861⟩⟩,⟨⟨⟨(R Z323 u39 39),Z4061,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1229,Z2198,(R Z3094 u59 59)⟩,⟨Z574,Z1400,Z2365,Z3460⟩,⟨Z922,Z1522,Z2680,Z3719⟩,⟨(R u18 Z1077 18),(R u98 Z1942 98),Z2878,Z3885⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
