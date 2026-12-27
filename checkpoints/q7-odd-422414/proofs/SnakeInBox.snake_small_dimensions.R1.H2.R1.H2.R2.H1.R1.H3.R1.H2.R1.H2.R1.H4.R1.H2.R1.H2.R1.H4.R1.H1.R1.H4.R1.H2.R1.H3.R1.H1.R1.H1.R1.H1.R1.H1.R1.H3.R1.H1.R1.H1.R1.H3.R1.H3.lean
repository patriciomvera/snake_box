import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s1872003 : Store4 := (node (node (node (node (node (lf 548871) (lf 15906480331) (lf 3375485) (lf 548871)) (node (lf 84628054252200188107210760) (lf 68725987057755) (lf 16644333688) (lf 84628054252200188107210760)) (node (lf 12416524455) (lf 139104127393965) (lf 14630559834) (lf 12416524455)) (node (lf 136901614297241) (lf 3309861) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 7305658333200028598407) (lf 132506252353737) (lf 138548129792016) (lf 7305658333200028598407)) (node (lf 120409073868939) (lf 123709890863261) (lf 16912859260) (lf 120409073868939)) (node (lf 11879686315) (lf 16443662547) (lf 16644874360) (lf 11879686315)) (node (lf 103916399665309) (lf 3457359) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 9731956875) (lf 1761367) (lf 10469269532) (lf 9731956875)) (node (lf 6509830173) (lf 1876195) (lf 14362820694) (lf 6509830173)) (node (lf 7583703057) (lf 1990839) (lf 7583703057) (lf 7583703057)) (node (lf 1745101) (lf 3375457) (lf 1745101) (lf 1745101))) (node (node (lf 46731190542357) (lf 136904298930377) (lf 1425571) (lf 46731190542357)) (node (lf 1482921) (lf 136905372803273) (lf 15435874382) (lf 1482921)) (node (lf 16443220149) (lf 139104597409980) (lf 16443220149) (lf 16443220149)) (node (lf 1663051) (lf 3285391) (lf 1663051) (lf 1663051)))) (node (node (node (lf 1335431) (lf 1504246261309063238) (lf 3383707) (lf 1335431)) (node (lf 1269787) (lf 68725718605901) (lf 1425475) (lf 1269787)) (node (lf 8560118009301034123400) (lf 1657386792527921232) (lf 131956025983066) (lf 8560118009301034123400)) (node (lf 103916399648923) (lf 3195187) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 2885804043) (lf 1728595) (lf 12215058456) (lf 2885804043)) (node (lf 990895282651873428) (lf 1585320401054597152) (lf 14362787926) (lf 990895282651873428)) (node (lf 15906250925) (lf 66528306159701) (lf 136354877866086) (lf 15906250925)) (node (lf 139100906021021) (lf 3408215) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 11745222795) (lf 1540278906820018198) (lf 12483526684) (lf 11745222795)) (node (lf 6509830161) (lf 1892455) (lf 15436562534) (lf 6509830161)) (node (lf 1466419) (lf 2039929) (lf 1466419) (lf 1466419)) (node (lf 56630687948871) (lf 3514795) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 47830433718291) (lf 9150562459341049888920) (lf 1335374) (lf 47830433718291)) (node (lf 1876149) (lf 1630361895557480490) (lf 16912449614) (lf 1876149)) (node (lf 12416639127) (lf 3195139) (lf 12416639127) (lf 12416639127)) (node (lf 50033081278475) (lf 3482023) (lf 50033081278475) (lf 50033081278475)))) (node (node (node (lf 89070240874630) (lf 1712209) (lf 11678122000) (lf 89070240874630)) (node (lf 12550643867) (lf 123709890978005) (lf 15033811040) (lf 12550643867)) (node (lf 102815948431499) (lf 132506990739632) (lf 15369764960) (lf 102815948431499)) (node (lf 103366643826858) (lf 3547567) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 13624270987) (lf 1089988771796639890) (lf 117657945423896) (lf 13624270987)) (node (lf 1261718) (lf 1859683) (lf 15436529766) (lf 1261718)) (node (lf 96218744414351) (lf 9298276040563618513076) (lf 136355548954736) (lf 96218744414351)) (node (lf 581699) (lf 3539287) (lf 581699) (lf 581699))) (node (node (lf 10403094675) (lf 53332287348761) (lf 119857237147676) (lf 10403094675)) (node (lf 417827) (lf 1044962122311188646) (lf 16644522104) (lf 417827)) (node (lf 8929043885775664726162) (lf 1693419987324829752) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1646665) (lf 3457383) (lf 1646665) (lf 1646665))) (node (node (lf 12282159251) (lf 1558296054712582170) (lf 15033720928) (lf 12282159251)) (node (lf 100617059360903) (lf 1941613) (lf 15369683030) (lf 100617059360903)) (node (lf 12282290327) (lf 3482023) (lf 12282290327) (lf 12282290327)) (node (lf 128656552321162) (lf 3424627) (lf 128656552321162) (lf 128656552321162)))) (node (node (node (lf 10134610055) (lf 62127843434513) (lf 119856431841296) (lf 10134610055)) (node (lf 14698111123) (lf 139103053766861) (lf 15704899690) (lf 14698111123)) (node (lf 129205167022219) (lf 1990771) (lf 15705350250) (lf 129205167022219)) (node (lf 1548349) (lf 3440973) (lf 1548349) (lf 1548349))) (node (node (lf 24740957888523) (lf 16443416787) (lf 131951596797976) (lf 24740957888523)) (node (lf 18143888220177) (lf 1089999767986790562) (lf 16644489336) (lf 18143888220177)) (node (lf 96768768655502) (lf 2040039) (lf 96768768655502) (lf 96768768655502)) (node (lf 11953940565911115726914) (lf 3473755) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 12013756563) (lf 66526963769369) (lf 131951865233436) (lf 12013756563)) (node (lf 1466531) (lf 66527500754985) (lf 16643981379) (lf 1466531)) (node (lf 12685090997) (lf 1711436585662906428) (lf 12685090997) (lf 12685090997)) (node (lf 14564335817) (lf 3391851) (lf 14564335817) (lf 14564335817))) (node (node (lf 14429905047) (lf 120960977551514) (lf 15704342563) (lf 14429905047)) (node (lf 7046766631) (lf 139104127639757) (lf 133055269191766) (lf 7046766631)) (node (lf 101717107974297) (lf 3522841) (lf 101717107974297) (lf 101717107974297)) (node (lf 6241787981) (lf 3449251) (lf 6241787981) (lf 6241787981))))) (node (node (node (node (lf 548883) (lf 15906513101) (lf 3391869) (lf 548883)) (node (lf 972861642219094152) (lf 53332555816989) (lf 16912769148) (lf 972861642219094152)) (node (lf 12416589993) (lf 8855504637150434525356) (lf 15369715802) (lf 12416589993)) (node (lf 1116994424628740248) (lf 3211559) (lf 1116994424628740248) (lf 1116994424628740248))) (node (node (lf 13745036271623) (lf 123709085524113) (lf 85772107743256) (lf 13745036271623)) (node (lf 8043618171440365453450) (lf 1843297) (lf 1523894) (lf 8043618171440365453450)) (node (lf 12684992683) (lf 1099011914909499570) (lf 16913309820) (lf 12684992683)) (node (lf 139100906021045) (lf 3490127) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 96216999387275) (lf 1540279456911474758) (lf 10940022812) (lf 96216999387275)) (node (lf 2214797329) (lf 1908965) (lf 14631256154) (lf 2214797329)) (node (lf 132503030849709) (lf 1892535) (lf 132503030849709) (lf 132503030849709)) (node (lf 1876173) (lf 3408225) (lf 1876173) (lf 1876173))) (node (node (lf 954862087250813074) (lf 123709622395033) (lf 1491107) (lf 954862087250813074)) (node (lf 1876137) (lf 1630362445917470794) (lf 15704342606) (lf 1876137)) (node (lf 101717107957927) (lf 139104597278908) (lf 101717107957927) (lf 101717107957927)) (node (lf 50033081294923) (lf 3375473) (lf 50033081294923) (lf 50033081294923)))) (node (node (node (lf 1204363) (lf 1504246261309063182) (lf 83572547584016) (lf 1204363)) (node (lf 50029725442067) (lf 51133398229021) (lf 1425486) (lf 50029725442067)) (node (lf 1400875) (lf 1657386792527724592) (lf 133055537627226) (lf 1400875)) (node (lf 103916399583387) (lf 3277107) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 9597722763) (lf 63228026216531) (lf 12483493912) (lf 9597722763)) (node (lf 990895282651873420) (lf 15101296856) (lf 14631223386) (lf 990895282651873420)) (node (lf 12684992653) (lf 66528306159669) (lf 133056611369066) (lf 12684992653)) (node (lf 1135011022027194524) (lf 3424599) (lf 1135011022027194524) (lf 1135011022027194524))) (node (node (lf 11745222791) (lf 14564384919) (lf 10469531676) (lf 11745222791)) (node (lf 1335331) (lf 1612345848116297798) (lf 15704997994) (lf 1335331)) (node (lf 1378130076700524562) (lf 66528306077785) (lf 1378130076700524562) (lf 1378130076700524562)) (node (lf 56630151012359) (lf 3539297) (lf 56630151012359) (lf 56630151012359))) (node (node (lf 10268893331) (lf 1794139) (lf 14362632278) (lf 10268893331)) (node (lf 1026919682631073954) (lf 129758144512202) (lf 119861129461846) (lf 1026919682631073954)) (node (lf 100617327796375) (lf 3260675) (lf 100617327796375) (lf 100617327796375)) (node (lf 58829174300683) (lf 3506545) (lf 58829174300683) (lf 58829174300683)))) (node (node (node (lf 1105927) (lf 44535523155985) (lf 12214992912) (lf 1105927)) (node (lf 120407060603027) (lf 139103322218715) (lf 1425509) (lf 120407060603027)) (node (lf 129205167038635) (lf 132506990543024) (lf 136354475212896) (lf 129205167038635)) (node (lf 103366643826842) (lf 3178821) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 11476885643) (lf 1744981) (lf 119856968712216) (lf 11476885643)) (node (lf 1261710) (lf 63229100089443) (lf 15704965226) (lf 1261710)) (node (lf 792729753094504590) (lf 9150688575524852891828) (lf 138554572243056) (lf 792729753094504590)) (node (lf 614467) (lf 3359067) (lf 614467) (lf 614467))) (node (node (lf 10403111059) (lf 66526426882121) (lf 10469810204) (lf 10403111059)) (node (lf 811043) (lf 1908841) (lf 16912957564) (lf 811043)) (node (lf 7852171315) (lf 16712114393) (lf 7852171315) (lf 7852171315)) (node (lf 7047028745) (lf 3506535) (lf 7047028745) (lf 7047028745))) (node (node (lf 14429642899) (lf 1558295504352788506) (lf 1335397) (lf 14429642899)) (node (lf 127005875364007) (lf 68727060930667) (lf 126458199326806) (lf 127005875364007)) (node (lf 828762948696850582) (lf 3514795) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 128657491845258) (lf 3506547) (lf 128657491845258) (lf 128657491845258)))) (node (node (node (lf 11208351879) (lf 62128917192721) (lf 128652524994576) (lf 11208351879)) (node (lf 12550627467) (lf 139103322218709) (lf 16107552880) (lf 12550627467)) (node (lf 8633913991695816810658) (lf 64329148555347) (lf 16108003440) (lf 8633913991695816810658)) (node (lf 4094074909) (lf 3359055) (lf 4094074909) (lf 4094074909))) (node (node (lf 918828891648401546) (lf 14832836821) (lf 133051108442136) (lf 918828891648401546)) (node (lf 2214830105) (lf 827491) (lf 16912924796) (lf 2214830105)) (node (lf 96218677297294) (lf 2040023) (lf 96218677297294) (lf 96218677297294)) (node (lf 1679561) (lf 3490139) (lf 1679561) (lf 1679561))) (node (node (lf 14161240211) (lf 123709622509781) (lf 133051376877596) (lf 14161240211)) (node (lf 1859747) (lf 108807751488355205353373736) (lf 14362001486) (lf 1859747)) (node (lf 12416622741) (lf 1711436585126035516) (lf 12416622741) (lf 12416622741)) (node (lf 15638077641) (lf 3441003) (lf 15638077641) (lf 15638077641))) (node (node (lf 1253401) (lf 990912328639266970) (lf 15704809578) (lf 1253401)) (node (lf 7046897705) (lf 139104127639725) (lf 136353804124246) (lf 7046897705)) (node (lf 136901614297269) (lf 3522845) (lf 136901614297269) (lf 136901614297269)) (node (lf 7315529805) (lf 3506553) (lf 7315529805) (lf 7315529805))))) (node (node (node (node (lf 9518817198302440800262) (lf 14027432077) (lf 3416479) (lf 9518817198302440800262)) (node (lf 972878684850667668) (lf 68725718605909) (lf 1491118) (lf 972878684850667668)) (node (lf 12416524425) (lf 9298226494919463764140) (lf 126458467762266) (lf 12416524425)) (node (lf 1116994424628641944) (lf 3309863) (lf 1116994424628641944) (lf 1116994424628641944))) (node (node (lf 40133852274697) (lf 132506252353681) (lf 10939990040) (lf 40133852274697)) (node (lf 85837127663781805736280084) (lf 1585320401323098144) (lf 1491011) (lf 85837127663781805736280084)) (node (lf 15906218155) (lf 2007157) (lf 128658296356966) (lf 15906218155)) (node (lf 103916399599773) (lf 3539279) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 9731956871) (lf 1540279456911474710) (lf 11678220316) (lf 9731956871)) (node (lf 53328528744465) (lf 1941733) (lf 15033909344) (lf 53328528744465)) (node (lf 132503030849705) (lf 1761463) (lf 132503030849705) (lf 132503030849705)) (node (lf 1876181) (lf 3440993) (lf 1876181) (lf 1876181))) (node (node (lf 954862087519248530) (lf 136904298930329) (lf 1523875) (lf 954862087519248530)) (node (lf 1482925) (lf 1630362445917470762) (lf 16241279054) (lf 1482925)) (node (lf 12416639155) (lf 139104060407996) (lf 12416639155) (lf 12416639155)) (node (lf 58829174317131) (lf 3408241) (lf 58829174317131) (lf 58829174317131)))) (node (node (node (lf 1335435) (lf 1504246261309030414) (lf 85771570872336) (lf 1335435)) (node (lf 10537361555) (lf 68725718605853) (lf 14362722390) (lf 10537361555)) (node (lf 102816082665643) (lf 1657386792259289136) (lf 136354072559706) (lf 102816082665643)) (node (lf 102816351084699) (lf 3375425) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 10403045515) (lf 120410819158163) (lf 10201096216) (lf 10403045515)) (node (lf 10403111055) (lf 15101296848) (lf 15033876576) (lf 10403111055)) (node (lf 15906349229) (lf 68727329415221) (lf 136355146301546) (lf 15906349229)) (node (lf 499769) (lf 3473751) (lf 499769) (lf 499769))) (node (node (lf 3422740499) (lf 1777753) (lf 10469621788) (lf 3422740499)) (node (lf 319523) (lf 1612345848116297766) (lf 16107651184) (lf 319523)) (node (lf 102816619602099) (lf 1693419988130267224) (lf 102816619602099) (lf 102816619602099)) (node (lf 126458200129735) (lf 3359079) (lf 126458200129735) (lf 126458200129735))) (node (node (lf 10268893319) (lf 1558296054712647754) (lf 14630469667) (lf 10268893319)) (node (lf 1324080283297005574) (lf 129758144512170) (lf 123159664394326) (lf 1324080283297005574)) (node (lf 12282388647) (lf 3293443) (lf 12282388647) (lf 12282388647)) (node (lf 129207314768011) (lf 3359091) (lf 129207314768011) (lf 129207314768011)))) (node (node (node (lf 1543626759) (lf 62128917192783) (lf 12483428368) (lf 1543626759)) (node (lf 102814874558603) (lf 123709890977949) (lf 1876142) (lf 102814874558603)) (node (lf 102816082649227) (lf 132506722107568) (lf 15436914790) (lf 102816082649227)) (node (lf 103366643761306) (lf 3195205) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 13624369291) (lf 14564368595) (lf 123155503644696) (lf 13624369291)) (node (lf 1228942) (lf 1053968771944571042) (lf 16107618416) (lf 1228942)) (node (lf 96768768688294) (lf 9298276040562678857908) (lf 136355683172466) (lf 96768768688294)) (node (lf 680003) (lf 3391835) (lf 680003) (lf 680003))) (node (node (lf 12013723795) (lf 48934106505241) (lf 126454307012636) (lf 12013723795)) (node (lf 1368227) (lf 66528037642343) (lf 14362001475) (lf 1368227)) (node (lf 12416622771) (lf 2072701) (lf 12416622771) (lf 12416622771)) (node (lf 14027399367) (lf 3309929) (lf 14027399367) (lf 14027399367))) (node (node (lf 12282159239) (lf 120960977617098) (lf 1876131) (lf 12282159239)) (node (lf 8486285992611741450374) (lf 59930564993069) (lf 128657222615126) (lf 8486285992611741450374)) (node (lf 1515577) (lf 3547567) (lf 1515577) (lf 1515577)) (node (lf 5436448843) (lf 3375481) (lf 5436448843) (lf 5436448843)))) (node (node (node (lf 11208417415) (lf 132506252353741) (lf 133050571571216) (lf 11208417415)) (node (lf 14698111115) (lf 123709890928797) (lf 16241770610) (lf 14698111115)) (node (lf 8633859947400709554314) (lf 1666395641519816786) (lf 16241279077) (lf 8633859947400709554314)) (node (lf 4094009373) (lf 3408207) (lf 4094009373) (lf 4094009373))) (node (node (lf 1171471) (lf 16443449557) (lf 136349643374616) (lf 1171471)) (node (lf 2214830097) (lf 860261) (lf 1523779) (lf 2214830097)) (node (lf 1450033) (lf 2039991) (lf 1450033) (lf 1450033)) (node (lf 1745097) (lf 3539291) (lf 1745097) (lf 1745097))) (node (node (lf 15944596496403) (lf 136904298930389) (lf 136349911810076) (lf 15944596496403)) (node (lf 10773348927599370633250) (lf 136905372803303) (lf 14630469710) (lf 10773348927599370633250)) (node (lf 16443187381) (lf 139104664395965) (lf 16443187381) (lf 16443187381)) (node (lf 15638143177) (lf 3457387) (lf 15638143177) (lf 15638143177))) (node (node (lf 48929945346069) (lf 120410617757850) (lf 16107462768) (lf 48929945346069)) (node (lf 7046766601) (lf 139104396091597) (lf 138552827412566) (lf 7046766601)) (node (lf 101717107875993) (lf 3178789) (lf 101717107875993) (lf 101717107875993)) (node (lf 100344827939109294114947084) (lf 3187075) (lf 100344827939109294114947084) (lf 100344827939109294114947084))))) (node (node (node (node (lf 1204359) (lf 15906611405) (lf 3441021) (lf 1204359)) (node (lf 972878684850667656) (lf 51133398294557) (lf 1523886) (lf 972878684850667656)) (node (lf 15637881001) (lf 1974385) (lf 128657491050586) (lf 15637881001)) (node (lf 103916399648939) (lf 3162419) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 900812294652559497) (lf 1008921229187940496) (lf 11678187544) (lf 900812294652559497)) (node (lf 990878240020267148) (lf 1585320401323032608) (lf 1491022) (lf 990878240020267148)) (node (lf 12685025453) (lf 68727597867123) (lf 133056342933606) (lf 12685025453)) (node (lf 139100906021037) (lf 3359063) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 11745239183) (lf 1540279456911376406) (lf 12215091228) (lf 11745239183)) (node (lf 6509830169) (lf 2007269) (lf 1876154) (lf 6509830169)) (node (lf 132503030849681) (lf 1117025763931635894) (lf 132503030849681) (lf 132503030849681)) (node (lf 125358554317000) (lf 3490145) (lf 125358554317000) (lf 125358554317000))) (node (node (lf 1237015) (lf 9150593986187843240088) (lf 1335363) (lf 1237015)) (node (lf 1876141) (lf 1630362445917274154) (lf 16643981390) (lf 1876141)) (node (lf 101717107859607) (lf 3162371) (lf 101717107859607) (lf 101717107859607)) (node (lf 58829979639883) (lf 3457393) (lf 58829979639883) (lf 58829979639883)))) (node (node (node (lf 1335443) (lf 1504245711217672206) (lf 10939924496) (lf 1335443)) (node (lf 10537361547) (lf 68725987057693) (lf 14631157850) (lf 10537361547)) (node (lf 129204361732267) (lf 132506990739664) (lf 138553095848026) (lf 129204361732267)) (node (lf 846779546229620890) (lf 3522881) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 11476787339) (lf 981902380739747986) (lf 10201186328) (lf 11476787339)) (node (lf 10335993998) (lf 15101264080) (lf 1876150) (lf 10335993998)) (node (lf 97318524510351) (lf 139104933028083) (lf 133057014022256) (lf 97318524510351)) (node (lf 1441184869865881632) (lf 3490135) (lf 1441184869865881632) (lf 1441184869865881632))) (node (node (lf 10134659219) (lf 66526963769431) (lf 117658213859356) (lf 10134659219)) (node (lf 352291) (lf 1612345298024710182) (lf 16241868914) (lf 352291)) (node (lf 102816619585683) (lf 1693419988130136120) (lf 102816619585683) (lf 102816619585683)) (node (lf 117661167575174) (lf 3424615) (lf 117661167575174) (lf 117661167575174))) (node (node (lf 12282175639) (lf 1558296054712647706) (lf 14631067738) (lf 12282175639)) (node (lf 100617059377319) (lf 129207784521898) (lf 14362124374) (lf 100617059377319)) (node (lf 12282388631) (lf 3449251) (lf 12282388631) (lf 12282388631)) (node (lf 119860459298954) (lf 3391859) (lf 119860459298954) (lf 119860459298954)))) (node (node (node (lf 9597689991) (lf 53331750412305) (lf 117657408552976) (lf 9597689991)) (node (lf 12550627475) (lf 139103053766869) (lf 15436464230) (lf 12550627475)) (node (lf 129205167055019) (lf 1085497268139327664) (lf 15704342629) (lf 129205167055019)) (node (lf 102816283967642) (lf 3293509) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 13624500363) (lf 14832804051) (lf 128653061865496) (lf 13624500363)) (node (lf 10335993998) (lf 1089997568963535010) (lf 16241836146) (lf 10335993998)) (node (lf 96768768688270) (lf 2040051) (lf 138554706460786) (lf 96768768688270)) (node (lf 811075) (lf 3440987) (lf 811075) (lf 811075))) (node (node (lf 14161207443) (lf 66526426882073) (lf 128653330300956) (lf 14161207443)) (node (lf 1400995) (lf 66527500755017) (lf 15435874371) (lf 1400995)) (node (lf 12685058227) (lf 1711436585663037532) (lf 12685058227) (lf 12685058227)) (node (lf 14564270279) (lf 3359083) (lf 14564270279) (lf 14564270279))) (node (node (lf 14429642887) (lf 120960977617050) (lf 15436374118) (lf 14429642887)) (node (lf 3825541159) (lf 139104396091627) (lf 131955757547606) (lf 3825541159)) (node (lf 8120639513) (lf 3383707) (lf 8120639513) (lf 8120639513)) (node (lf 6241755211) (lf 3424633) (lf 6241755211) (lf 6241755211)))) (node (node (node (lf 13355901063) (lf 123709085556881) (lf 136349106503696) (lf 13355901063)) (node (lf 14698373275) (lf 139103322218701) (lf 16644423800) (lf 14698373275)) (node (lf 7315234859) (lf 1666395090623021106) (lf 16242221170) (lf 7315234859)) (node (lf 8389107741) (lf 3440975) (lf 8389107741) (lf 8389107741))) (node (node (lf 43431850270727) (lf 16443482325) (lf 138548666662936) (lf 43431850270727)) (node (lf 53328528777233) (lf 958565) (lf 1523790) (lf 53328528777233)) (node (lf 3288670225) (lf 1990887) (lf 3288670225) (lf 3288670225)) (node (lf 1876169) (lf 3318163) (lf 1876169) (lf 1876169))) (node (node (lf 29139004497941) (lf 123709622493337) (lf 1425443) (lf 29139004497941)) (node (lf 1417379) (lf 132506789404873) (lf 1876046) (lf 1417379)) (node (lf 12685058197) (lf 139104597410012) (lf 12685058197) (lf 12685058197)) (node (lf 14564270217) (lf 3506539) (lf 14564270217) (lf 14564270217))) (node (node (lf 84628054252200188107210772) (lf 1810525) (lf 16241680498) (lf 84628054252200188107210772)) (node (lf 11879653543) (lf 139104396091565) (lf 123159932829786) (lf 11879653543)) (node (lf 136901614297257) (lf 3195173) (lf 136901614297257) (lf 136901614297257)) (node (lf 14832738507) (lf 3219847) (lf 14832738507) (lf 14832738507))))))
set_option maxRecDepth 65536 in
private def p1872003 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14e60d881b70595 0xe3a1e6c4090799 0xfe41fb437586ea 0x14ee1fc83c4871f) (w 0x14fe154853d87ee 0xe021a6c2d50699 0x6e406e8397077e 0xf461b883d08703)) (q (w 0x10241f14541859e 0xdce1b983fa87c7 0xe1a1fdc1170275 0x4941b0438787fa) (w 0xbdc18745438246 0x100c20283c28a8b 0x15260d481928a8f 0x422a5c46b0021))) (q (q (w 0x153624284630092 0xaba1d0c3e90741 0xf241d1454f8442 0x154620483b28747) (w 0x11bc00845538782 0x15562a8840088df 0x422abc4830021 0x1194008447188e2)) (q (w 0xa7c14d81c688cb 0x11d623a80108ab3 0xd7a1b9c373069d 0xeaa2adc2c5058e) (w 0x10241d3455d87f2 0x422afc3f5074f 0xdcc1d7456188c6 0x158e2ae839e86e7)))) (q (q (q (w 0xf0214cc299038d 0x10142014565874e 0x13c423580ea8807 0x148c24180ea88d7) (w 0x13c602480b28907 0x148e04b806b0161 0x118e25184630022 0x11ba2b3c09f016d)) (q (w 0x15a604f809b012e 0x26c2b5c049016d 0x26c04b85608adb 0x15c6204839a8adf) (w 0x15d610685738782 0xea41dac4050769 0x4ea2bcc26f0aef 0x67c25040f381e6))) (q (q (w 0x1184008457b888a 0x11a6234801088c3 0xf9a07ac0d501e9 0x93c24f437186e2) (w 0x10241eb43e7891a 0x614070818287af 0x6161fc83f08307 0xc121f6c40907d9)) (q (w 0x41c18a83110406 0x7fc0f8420381c6 0x2c21f8c27704fa 0xfd41a8440980e6) (w 0xd641b784068afb 0xb14182436f87ee 0x5540ac819287ef 0xd9e1fe836682ab))))) (q (q (q (q (w 0xfba194c329069d 0xfb41fa43ef880a 0xff619384e887db 0xd621f2c40307c9) (w 0x15c0584407864e 0x160603380b68aff 0x160e06d82c1056d 0x1616019803505dd)) (q (w 0x161e017803105dd 0xe6a2c4c2f705d9 0xbdc1af439b87c6 0xd041a182b687c7) (w 0xa5e14b8298856f 0x4da14cc3e907b9 0x4da2c5c123024e 0x10141ec40ff81fe))) (q (q (w 0x10160ef810887b3 0x4e22c6c23f06c9 0x264232458f827a 0xc2e179830a8b23) (w 0xd3a1e7c3f9079d 0x95c1a743ed87da 0x1096212801087f3 0xd6e1bb840106b5)) (q (w 0x6e400283670725 0x174012802306cf 0x2e403f808100c2 0xd740b083348047) (w 0x2e611081c6804b 0xaaa020c0410165 0xd7a110c2ad03b2 0x5840d54335847a)))) (q (q (q (w 0xb0415a435d86ba 0x73e0eb81ce856b 0xfaa0ebc21b0551 0x7fc13b43778792) (w 0x7a41b3439384fa 0xd40f843eb83c6 0xc1201ac27704ea 0x27c0c94275840e)) (q (w 0x9b41ad83b2860b 0xece17982e286b7 0x164e12385650551 0x1656131825f038d) (w 0x9d205cc21d0171 0x87618a830f0252 0x9d61ee83e90771 0xd421eec2e904da))) (q (q (w 0xfa616a82590a7e 0xa9207fc0ff0275 0xfca29fc26f0aa6 0x165e1dd831d0792) (w 0x8221bbc377078d 0x11121e3c2a90ae6 0xbdc25045998506 0xeac29d82a48b37)) (q (w 0xdb41df83848757 0xb2c00280f901da 0x6a4222436d859e 0xe1614082830942) (w 0x12121d7c3c9075d 0x154058453b8682 0x167e2ac82aa8b3b 0xa9a2d0c2150915)))))) (q (q (q (q (q (w 0xb5416545a38aa6 0xc241f283568b4b 0xf9610882ac86af 0xb6a1cbc3970371) (w 0xb6e16582cf01f2 0xa9e1058573054d 0xeea2b9c5750551 0x28413e43bb8792)) (q (w 0xbac01b81ee8793 0x27c243457585da 0xab411d82ae8b4f 0x16ae0e482088b53) (w 0xad22afc55f0485 0xb1c19942b581b6 0xae606d82b88667 0x46a0a8c0d902a1))) (q (q (w 0x35c08e411b81ae 0xcc61638330823b 0xada181c2c50605 0x8fc01242b781b6) (w 0x346068814a804b 0xfaa076c0cd01d9 0xda4002414b8366 0x161b580048367)) (q (w 0x3721b4c37d01b9 0xe540dc40dd86fe 0x7f61cc81fc8373 0xdea1b5c39106f1) (w 0xffc1c443798722 0x6ce1ff81b286f7 0x6e206ec3ff01b9 0xf8400241b987fe)))) (q (q (q (w 0xdf61df8396800b 0x4206ac0d50021 0x32c00840db81b6 0x35e06b80108197) (w 0x4206cc0d90021 0x119c00840df81be 0xe26239801086ff 0x421c8c4770021)) (q (w 0x11f4008439588fe 0xe662218010872f 0x421dfc4810021 0x103c00843e188f6) (w 0x2600480ea8023 0x3aa006c00d01d5 0xb0415c400f801e 0x96163802481d7))) (q (q (w 0x16aa15cc55f0699 0xed41ce42c783ce 0x844163848a869b 0x3400480d887d7) (w 0xb5c16c838087ff 0xb662b1820e85af 0xfda1c0c57704e5 0xfde18783150252)) (q (w 0x4b61b1812d0605 0x103e03a807101b5 0x18a117c057045d 0x29c055804f02be) (w 0xd3413940638162 0x3c00484608157 0xb7410e415f801a 0x12641788574843b))))) (q (q (q (q (w 0x126c16a835705e6 0x1274193829104fe 0x12540e3829b0942 0x84429d8583092e) (w 0xfc0e5820c85bb 0x72e1a6826c807f 0x78c045825306cd 0x9b4137824303d2)) (q (w 0xd14246822b0392 0xe9c2a8803f090a 0x15ec1ac84010ae2 0xb74112848b0822) (w 0x117c24484930422 0xa74222827f0466 0x127c1938291091e 0xa6c250853b093a))) (q (q (w 0xfe24b8495038e 0x89624a85a9038d 0x892119c55504dd 0xd0c242403f807e) (w 0x25c0a8403f807e 0x12120a8c1950322 0xd6a01fc03f067a 0xf4a112c2f303ce)) (q (w 0x724165826d0776 0x1c4230425383ce 0xfc155429180ea 0xd7c178830885bb) (w 0xc9c1d684a106e2 0xb540e482b90486 0x6e00d80d48573 0xd0c24b82b90915)))) (q (q (q (w 0x844115849b090a 0x93424f803f0b52 0xb7412d848d047a 0x14ec24e8495038e) (w 0xbce1b7834e8573 0xc26193828d033e 0x1264193859b0ae9 0xe841fa83eb069e)) (q (w 0x72412183ad074e 0xd0c15b848b092e 0xfc0bb8485055a 0x97c213824d04d6) (w 0x71c12d848d0456 0xb7429d849d092a 0xeb212dc2b9093e 0x11405a42b98532))) (q (q (w 0x8d42d3827686af 0xfc24a81c70556 0x2d201fc25b091e 0x97416e425b80ea) (w 0xfe24a81c7007e 0xd92096c12d06bd 0x584199425d82c2 0xd9e2cb826c85bb)) (q (w 0xb761af82dd06c9 0x2ba0afc49502bd 0xcd2057c089007a 0x31c21343358476) (w 0xdc60f3849886df 0xfae18981db0621 0x7de0fc81f70411 0x2c20fcc5470549))))))) (q (q (q (q (q (q (w 0x7742a24443813e 0x2540ca446783b2 0x72412144738232 0x6ec16f83f688ef) (w 0xfde0f8827885bf 0xd4118800b00b6 0x16e0d3815e806b 0x11ee17d81a706c9)) (q (w 0x11f60de81c1007d 0x2c223fc22b08ed 0x76416f44818112 0xb7e17f836083b3) (w 0xb7202dc15900b5 0x90a17cc1c705f2 0x14f41524495874e 0xe2e1c580d08a77))) (q (q (w 0xb7229ec0710161 0xc0a16ec1c105fa 0xddc18642fd8382 0x9120ebc21b03ae) (w 0x8ac12143778456 0x9b42bb82488a8b 0x157e2ac82ac8aab 0x157a17cc55905f1)) (q (w 0xf7a2afc2af04c2 0x1bc05a45978746 0x16a608a81948b37 0x65a2d5c117032d) (w 0x51c25a45ad8232 0x15822d7c2150826 0x16c6257800f001a 0x16c22d9c2830a7d)))) (q (q (q (w 0x24c13d45b18012 0xa0414784ab088e 0x51e0a381368127 0x9ee2a2822b0af1) (w 0x7c2147c0910165 0x65c1c9827d022e 0x12c2a6805500ae 0x110c059809f0092)) (q (w 0x15e624284a3013e 0xdca117c235045d 0xd1a11ac247064a 0x15f215ac2b50646) (w 0x9141698347874e 0x12dc075822b05a2 0xae417440eb867e 0x12dc25882b308fe))) (q (q (w 0x79c12683370672 0xad40e48234848b 0x12e40bb80eb0962 0x45c25984a7048a) (w 0x10a409d810b031a 0x1584036801d003e 0x934059809b00a6 0x12a425584850946)) (q (w 0x7e2bc822f00ce 0x94133822104d1 0x5dc07582b5047a 0x45c25982450972) (w 0x64c0cb810b0262 0x73c23180550852 0x124025854d015a 0x19c117801f094e))))) (q (q (q (q (w 0x12ac24284a3049a 0xf1a00fc4a90af2 0x154c1364025842e 0xb6423f40eb854a) (w 0x25c05841cf8392 0x8d6025854d045f 0x8f600f84850946 0x916115838108fd)) (q (w 0x7e00f823d0169 0xbbc176820103dd 0x8d412580b48403 0x7c25184850496) (w 0x8d625785b0803f 0x8f60ca80590321 0x29c054812b0075 0x76410e82688077))) (q (q (w 0x86420940a98476 0xab40548047096a 0x72410884b1055e 0x1ac107820b0952) (w 0x129c2a681e700e6 0x1214257803d0032 0x8e419940738966 0x41401340a98642)) (q (w 0x41614b8276804f 0x15602a801901b1 0x4ae09381570355 0x76609d816b032d) (w 0x87601880370275 0x8e606b80d50275 0x2da11dc3130999 0x152a125c09900ae)))) (q (q (q (w 0x9e2133c07500e2 0xa5e1e48231046e 0xad6193825905e5 0x29215cc30106c9) (w 0x832045c08b00ba 0x86418642d38392 0xbbe04880b085b3 0xbce14185a304e1)) (q (w 0xc3624283410939 0x147c00680090729 0x2406b81348627 0x3400480d5001a) (w 0x3400484648643 0x12c05a4337898e 0x82a1c0c06d06e7 0x8ea1a6c271069a))) (q (q (w 0x4da11dc2110432 0x14fa1e4c1150092 0xb400d4463849e 0x14fa00dc137026a) (w 0x79c265453f8456 0x158608a80d68aa7 0xc8200dc23d0035 0x6c0ca423d801e)) (q (w 0xe6c105401b821a 0xc2e10c81e70616 0x8fe1b0823f0665 0xbca190c097016d) (w 0x2c22bcc1e7042e 0x14ec1a7457d80de 0x85c0f382a68a77 0x168e15b8200854f)))))) (q (q (q (q (q (w 0x40608181010269 0x69c17d823f08f5 0xbee1158462847f 0x129a231c5410771) (w 0x5422a0c03d054e 0x16341994151834e 0xc2e0a0830a8b1b 0x65224ac1c90929)) (q (w 0x15ca2c5c10d0b16 0xd1424683e70392 0x16c601e8343092e 0x1b4035854d0165) (w 0x15ba035c0b100de 0x1ac24284a30702 0xcc62c683308b6b 0x130a2c6c0f10275))) (q (q (w 0x12fc20a84490af2 0x26c04e85b78996 0x2642db45b98112 0x15a22dbc089012e) (w 0x11a41cc84650af2 0x16e42db801107c2 0x166c2da45b78112 0x16ee07385a28b73)) (q (w 0x72411580ab041d 0xd0c26084cf0992 0x132c0f383450682 0x26425f84c30b76) (w 0x12401e8089012e 0x37c03585b90b6a 0x2ae2dc804b0092 0x128402d830106c1)))) (q (q (q (w 0x20c12685950612 0x5d423e80650666 0x1274222849f01ce 0x124410b85b080b7) (w 0x10441a080bd00b6 0x5e400b80450916 0x16d40c0806f02fa 0x26c23085a7091e)) (q (w 0x121c0488445012e 0x2ae2dc80ab00d6 0x37e04b84c7001d 0xc060af806f06e5) (w 0x79c1c6855104e5 0x80405e83e1035e 0x11c09e801108d2 0x4ec11e822b0332))) (q (q (w 0xe641a083950322 0x36406d80d50ad2 0xd14235830108ea 0xcdc04d809f0122) (w 0x5d4055815f01be 0x5f40bc806b0112 0xc0406b40ab8b6a 0x124206dc03301be)) (q (w 0xd0405e857900b6 0x5c022848b0822 0x123c22284990b72 0x27c0488113021a) (w 0x2ac06d806f0112 0x16d40bc818102fa 0x4e2003c00700d6 0x1c24380f10096))))) (q (q (q (q (w 0x5e40be80db0242 0x1e055806b0b6a 0x150c1a6828d09a5 0x79c1a083310476) (w 0xf40238415097e 0x132c22484c30b72 0x1194087808d0132 0x48c0198089090e)) (q (w 0x5f406d81250242 0x1ac2da81790302 0x1182022c0070156 0x1c0228097021a) (w 0x16d40be817901b6 0x1e03580ab0066 0x15ca022c0b90629 0x86c1f4405b842e))) (q (q (w 0x25c204406b818a 0x11c02480108133 0x12c05b40ab8096 0xd1419d818281b7) (w 0x43e18584b481bf 0x15ba089c04b0a99 0x44c05a80b300ee 0x26c05840778132)) (q (w 0x5f603c80b082f3 0x83a06fc00701bd 0xff427241818396 0x1084193841c8397) (w 0x2cc01781948437 0x1540c9423b8136 0xcbc1b040558166 0xc061d58376847b)))) (q (q (q (w 0xc0a02ac23b00a9 0x16bc1794207840e 0x10a211dc1e70af2 0x1532179c4850702) (w 0x15bc21480b30a46 0x26c05942f385e6 0x2fe05f82a68607 0x16a153c0970165)) (q (w 0x44c059430b8392 0xcde048832f890a 0xdda100c1170401 0xcfc25c84b704ae) (w 0x157416384b10672 0xee41db82110742 0x79c2568271055e 0x4e400f84a70476))) (q (q (w 0xfec25980670176 0x27c25580b5003a 0xbcc04480770952 0xaaa00ec4850ade) (w 0x9fc14184ad003e 0x111c04f84ab003a 0xcbc19b84850226 0x7e025813a803b)) (q (w 0x7203bc27f0125 0x8141564093854e 0x1dc053803b095a 0x42203bc00b04fe) (w 0x9840ee81df0306 0xa7415081c7055e 0x426071807b055a 0xa7405c810f0955)))))))) (q (q (q (q (q (q (q (w 0x81401d410f81c6 0x104c084810f014e 0x3142a084aa8077 0x7cc03b803b095a) (w 0x2c402b804f07e2 0x4bc09882350966 0x65c0d281a1022e 0x25c00582f30326)) (q (w 0x104c253803d003a 0xee2428093008e 0x25c01d85490975 0xd4c134403b803a) (w 0xbc4027c35f066a 0x82c1ce83d905ce 0xab415582210422 0x111c14181e7095a))) (q (q (w 0x15fc1f8407784fe 0x88402740a78016 0xacc25b404f8556 0x7540ed82d10962) (w 0x13c1ae85590646 0xb9c17482f10562 0x844105839d07b2 0x1012027c4ab03ce)) (q (w 0xabc0c1855903ba 0x15c027855f055a 0x1dc05f84ad0162 0x12cc07180a70956) (w 0x45c0978131046a 0x65c0d381a30216 0x25c179807b0326 0x129c01e801d0132)))) (q (q (q (w 0x121404980470826 0x12da027c03b088e 0xd64158831b0646 0xf64201826d05d2) (w 0xe740394077876a 0xa3405f84ad00ee 0x12ac0b0805703ce 0x12cc05381ab0162)) (q (w 0x6640858117021a 0x7404b8193032e 0x11c20984a7007a 0xec22384850126) (w 0x25c2ce804f0976 0x81c1b1401d803a 0x13e0ae803b86c2 0x1ce10f8223038d))) (q (q (w 0x1de17b825d07c5 0x9c203dc2e1062d 0xe1c1b4409383ce 0x29e11585548133) (w 0x21205fc3e70921 0x95c2154085800e 0x95c24640c589a2 0x109c19e8345093e)) (q (w 0x95c1df4109890a 0x3c4010410f884a 0x10d2010c04b00ea 0x144a089c24f04ae) (w 0x44e089843d04a2 0x13ec27682590861 0xd142a541138226 0x2dc098819682c3))))) (q (q (q (q (w 0x2da0c1c071029e 0x69619080d50136 0x3520e3c1c90b25 0x9ca06ac09b012e) (w 0x7560f382b308c6 0x99a0edc2c1056d 0x3c1ff407980f2 0x1b6036835683bb)) (q (w 0xb5a0efc0e5047d 0x8ac2d941f3857a 0x81e01e8580840b 0xbea10fc1e7039d) (w 0xd0c07a42218502 0x23429e40f581c2 0x8ee03880d68447 0x91a11fc30b083d))) (q (q (w 0x9460e482d5068e 0xf920e3c215038d 0x11c05a425984fe 0x1c403a823884bb) (w 0x3c403a817284c3 0x3400783be84cf 0x2da138c5210012 0xc9c27e429d80e2)) (q (w 0x79c17442a189f2 0xe541108556854f 0xaae115831c8443 0xabe17f833105bd) (w 0x772158c11705d9 0x86427242b7829a 0x5340c742bd883a 0x39402741a18342)))) (q (q (q (w 0xb1e1988360809f 0xec16382fd0665 0x25604a81a08077 0x8ac1468233080d) (w 0xec09482c68343 0x8ce11582528077 0x94e1528547080d 0x1092168c1a30325)) (q (w 0x35a16bc07100ea 0x8ca16fc00f0012 0x87c26042338566 0x132c26784c90986) (w 0x11c4141846e843f 0x2423842e18732 0xbb6288800d001e 0x3400780090721))) (q (q (w 0x3c18942f38a2a 0x7240f3852485f7 0x51a105c20d0416 0x15405842fd808e) (w 0x26406840558122 0xc2e04780408133 0xc4e0ae815906c1 0x6aa18bc2b3063d)) (q (w 0xc6e0c981970246 0xb7a190c28106b1 0x147c17d42df801a 0x127423f849685f7) (w 0xe9c191c48f0916 0x324206432f8782 0x3c1cb43318182 0xd8219bc00d0012)))))) (q (q (q (q (q (w 0x11ba19cc3250332 0xcee007800d0012 0xcea19bc51b066d 0xc04237433b8a06) (w 0x1c4033839500f2 0xb5e03782d68603 0xaba027c159009d 0x25c0c142af81ca)) (q (w 0xc601882968307 0xfda11dc0750475 0xfc411882370382 0x8c606c81968383) (w 0x14f400c80310476 0x8de04f80b30162 0xb842a5853f0729 0x26c04482a30ad2))) (q (q (w 0xd1e16a81d6867f 0x642018c00b0061 0x314260434d82ca 0x130c1468448818b) (w 0x55c07a817286a7 0xddc0e4850481eb 0x95c21b4157848e 0xd1c262435789ea)) (q (w 0xd1e26684c9082a 0xd66260824f0989 0xbb2002c0050715 0x9c62358271049e) (w 0xb7a176c35909a1 0x5dc2124359821a 0xd7e04b853c86bb 0x10ea181c0490605)))) (q (q (q (w 0x5dc0d6843f080e 0xcfe048833e86c3 0x53c038818302e5 0xda606480aa8307) (w 0x26c1bbc0c70849 0xe1e1af83690166 0x11821c5c0c70855 0x5e603781790a46)) (q (w 0xeae0c1856d072d 0xda603783690169 0xf961518345017d 0xc821f3c52306d1) (w 0x13020fcc28103f2 0xfde1278321868a 0xd1e20a8141068d 0x31c0bb85a107d1))) (q (q (w 0x5e60bc8497084e 0x15b404d804903b1 0x2ac11c41d9822a 0x10941ae839100d6) (w 0x75a035c1d906be 0xe4400882d50282 0x1bc0c1856d04ba 0x152a008c06b000e)) (q (w 0x1c03781830ada 0xd14151824f0226 0x441f3838680d7 0x12fa008c17900d6) (w 0x10ac0bb83e9042a 0x9741a340ab8992 0x121c15180ab00de 0xd1417640ab8022))))) (q (q (q (q (w 0x23422441798546 0xe2c060857d06d2 0x4424381790156 0x1c418183968023) (w 0x15b411783968157 0x44266849b0156 0x64c0a780d68023 0x2441cc40ab832a)) (q (w 0x15f42124179812e 0x23c0378422832b 0x45c0a7819683af 0x656063819483b3) (w 0xdda10ac1a90155 0x4424f422f86d2 0x44c0e384e685db 0x15b427d806700de))) (q (q (w 0x14c429482a3068a 0x8fa0e3c2ed0022 0x44c273803d008e 0x1c427d8007016e) (w 0xefc15183450306 0xbb40088529038e 0x1342089c01109a2 0xefa0e3c011038e)) (q (w 0x44c00881c7012e 0xefa089c01109a2 0xefa0e3c0970136 0x117420f82230616) (w 0x4408980c10192 0x123419782a48023 0x123a089c2a3017e 0x13c41a081130b32)))) (q (q (q (w 0x7240f380248227 0x1264246848b0822 0x961518497017e 0xb0c1628227061d) (w 0x50c00681bf0386 0x1241e4809501fe 0x44c1858025022a 0x2da012c2a30022)) (q (w 0x4642c3819702de 0xd042c18025017f 0x2540a1833a804b 0x45402483c901fe) (w 0x440898025091e 0x10c0a34025868a 0x2560aa80f48087 0x12341c2822b01d5))) (q (q (w 0xbdc17581e1093a 0xad425040eb8356 0x109c0bb849d070a 0x25407582150afa) (w 0x65c0cc8123023a 0x1c41a283e50156 0x160c0088461029e 0x3ae1158316812b)) (q (w 0x2c204ac0250129 0x85c10540f58602 0x14ec15081cb0436 0x100c01e804706c2) (w 0xf041e180b70ae2 0x155a089c2a50602 0x15f408982810a7a 0x14f4170411380d6))))))) (q (q (q (q (q (q (w 0x44c10a82a301ea 0x2540358095004a 0x45c11840f5868a 0x9404a80f503b2) (w 0x16c20c40958682 0x2dc0e4803d008e 0x1ac03884eb09ba 0x11bc282848f068a)) (q (w 0x121a012c095004a 0x14ea02dc02509e2 0xa040fc806b835a 0x25626784d3064e) (w 0x2dc25f803d043d 0x1304127846500e2 0x73a07ac02500b6 0x1c405b84bf007a))) (q (q (w 0x133c17b82eb03c2 0x160c04a84c908ca 0x16c26080f5049e 0x7ba02dc011004a) (w 0x3d617b82eb05ba 0xbac07a81ff03dd 0xd041a2805a81eb 0x514077813480b7)) (q (w 0x9402d84c28227 0x16e2d480aa804b 0x8da055c17707d9 0x121c0a3c02502fa) (w 0xc9c035825282fb 0xc74055842a80d7 0x9fc13b82290afa 0x132c19382b300d6)))) (q (q (q (w 0x2ae26484cf09a6 0x9e40f6853d08c9 0x133c269806b04fe 0x1ae01281470156) (w 0x1ae035814707ed 0x5dc1fc8339035d 0xf141c783cb06ea 0x6b62b581f08157)) (q (w 0x4f4055842b00de 0xacc17182f107d6 0xf041eb81e10996 0x8ec09780b68157) (w 0xbdc2c481ed07d6 0x41413f82a50156 0x93c13b839304fa 0x87423240ab898e))) (q (q (w 0xb740d6805702e2 0x125425f405784f2 0x132413f82a50782 0x1dc05441058452) (w 0x2ac082805707c6 0x93c2c184c9099e 0x5f403583450982 0xd040a380250022)) (q (w 0x152a02bc09b004b 0x22404b846f0442 0x15e0128057068a 0xfdc02b80950985) (w 0x2742c8405780ae 0x9402b809f00d7 0x941a2833e80af 0x58203bc025012e))))) (q (q (q (q (w 0x1dc12780250136 0x9404f8025012e 0x121c02185b680ef 0x4401280a30066) (w 0x23c232404380ee 0x10e03b80250086 0x133c26182050891 0x90419040958982)) (q (w 0xfdc044808d012a 0x10e03b80250086 0x10c17b858501e9 0x4402b8583004a) (w 0x4403580248023 0xdba008c34100ee 0x102a012c0b100de 0x1bc02080c9018e))) (q (q (w 0x10629e80b1032a 0x5e2012c0250021 0x75a021c09b0182 0xb405a80c1018e) (w 0x440218486805b 0x1040084025804a 0x2d402383308083 0xb41178053011a)) (q (w 0x4601280110082 0x4e409d810306b1 0xb608a8196804b 0x2e00580a1052d) (w 0x65a020c1770611 0x26c1cb404382de 0x56c0324053812e 0x15e00b8083010e)))) (q (q (q (w 0x19621580bb0891 0x1de21980bb08a1 0x4ea041c1e70765 0x53c0b580d90032) (w 0x2560a0841c8033 0x15b40b7809b0b59 0x6aa04ec1db0402 0x5940cb40a3852a)) (q (w 0x2ae09581328153 0x45407f858b0019 0xea41da826c8183 0xc740a98098818f) (w 0x158c23f4099863e 0x3c40d240c985a6 0x3d6115827281b3 0x24e1ef83bb0125))) (q (q (w 0x2e08e80370015 0xde0e780af0489 0x152039c0730559 0x153c2cf40558352) (w 0xb942cb82d2815f 0x2e005811a81ff 0x40e172827504dd 0xae2082c22b0491)) (q (w 0x74251411b834e 0xcdc0ac83aa823b 0x14a095c0f101de 0x5b40cb413381e2) (w 0x4ae09581230266 0x4340c781630755 0x2da099c12b01e2 0xadc0c781318262)))))) (q (q (q (q (q (w 0x4ac077851b0266 0xcda095c0f100a6 0x56409a8101024e 0x79c01b41018256) (w 0x4040c580b0806f 0x7e00f83968203 0x4040b9814f030e 0x5ca080c56d0256)) (q (w 0x53c00f4133869a 0x4042b6812b0266 0x63406d8396803f 0x14ca06dc56d029e) (w 0x14240128309009e 0x27c12b804b08b2 0x64c29880530122 0x5d4003833d0872))) (q (q (w 0x7c08b80db02e6 0x14bc28d834509ee 0x7e080812b0682 0x1d41cb80530059) (w 0x62029c01f00e2 0x14c0b5813b0092 0x45411d4019803e 0x31a00cc019003e)) (q (w 0xbe200fc5450456 0x772029c25f04c6 0x44c09a80c78286 0x72408240db829a) (w 0x41614f811a8203 0x2c2089c2190419 0x3641fd411b8522 0x9fc17881028257)))) (q (q (q (w 0xc2427483630626 0x57415984e704ae 0x94270833d085e 0xd0c1158175000e) (w 0x6340c584e504ce 0x3c409d83410216 0x24426e8239089a 0x137c044809f012e)) (q (w 0x4ac271834509b6 0x2dc24584a7097e 0x12c1af84688207 0x129c24584bf0206) (w 0x40e25f848b0ada 0x11a404d81150085 0x12fc081807500e2 0x542081c48b094e))) (q (q (w 0x93c152413981ca 0x50e03a80b6827b 0x5e20a3c09f0096 0x60408141518136) (w 0x56e128810282b3 0x40a029c26500a5 0x26c060416183aa 0x461a480108183)) (q (w 0x302018c0a10061 0x28401640c18092 0x10ac0bb84d0805b 0xa9c2cb820e8143) (w 0x11240cf84d282c7 0x31e0a280c682cb 0x2d20a2c03d041d 0x48409c4017802e))))) (q (q (q (q (w 0x128c0938129047a 0xacc2d24121867a 0xccc09641278392 0xfa096c1bb037a) (w 0x4b409481050036 0x69c1b282ff08f6 0xb1a00dc0e5067a 0xcf40ef403f867a)) (q (w 0x69c072803e820b 0x127c16a8232807f 0x125c24c848d091e 0x40c24d8345061a) (w 0x9fc19e816d026a 0xfc09481250322 0x69c00d8293020a 0x2e403d403f8686))) (q (q (w 0xbfc090829b0ab2 0x39c00d803f055e 0x107a00dc341034e 0x15442008407067a) (w 0xd0420e822b04da 0x104c1a2841703ce 0xb8a01fc19f051a 0xb3203dc1f503f6)) (q (w 0xe4205cc0fb01ee 0x2d404b80e58096 0x132424b856d0162 0x147415584ee81ef) (w 0x3ee15f82bb0a02 0x54c026c04d0009 0x1c403a8398820b 0x109c020849e8243)))) (q (q (q (w 0x101c24f4041888a 0x4a61a1811c824b 0xa42096c2ef090d 0x15f405880630056) (w 0x1244048847d051e 0x12c232402b890e 0x96a031c0b309e2 0x23c23280b38096)) (q (w 0x50c232408d811a 0x1192047c08d053a 0x128c047804b0446 0x236251808d09e2) (w 0x232047c09109e1 0x514147413985de 0x8ac12483ad0742 0x7241f0839503ce))) (q (q (w 0x103c03c82010682 0x4e4033807100ea 0x9ac046808f0206 0x51600e808c8273) (w 0x4e4147822301c9 0x4a40468145011e 0x5641038554811b 0x2e409f81ae811f)) (q (w 0x61401f808b0132 0xbf41ba837907a2 0x47c1de83b9076e 0x9b41ad80190216) (w 0x67c146822507ba 0x40c0f382b30176 0xf3c04182da807f 0xe741cf83d507b2))))))))) (q (q (q (q (q (q (q (w 0x95412b820f06fa 0xacc05b8037007a 0x8ac04782850512 0x20e08181e70392) (w 0xfa045c1c9014d 0xd041f083950456 0xb5c06583890402 0x9ac1c8840f00f2)) (q (w 0xfe03a80710252 0x16c0cb816b0155 0x1d402481150136 0x23c01f8120811f) (w 0x9b201fc08d06aa 0x8ac0f383f30776 0x152c1ca83e101d6 0x23e0a4814f0722))) (q (q (w 0xc6c0aa813102e5 0x160c100808f032e 0xd14081826b0682 0x68419e83be811f) (w 0x25c2a58341072a 0x234094808f0112 0xa3401f8355068a 0x23e01f8373033e)) (q (w 0x114c041857d0845 0x116c10084570896 0x15b413583410b06 0x20e22a8345089e) (w 0xc7c014832d0099 0x83c1538249063a 0xe8414c855d030a 0xacc13983b9076e)))) (q (q (q (w 0x116c22b822b03ce 0x4c02583410256 0x724041808902a2 0x1154220844b089e) (w 0xd1401f856d011e 0x7404681290206 0xfe29e8062803b 0x1574052807d0491)) (q (w 0x9bc1de83b706f2 0x133a026c22b04f6 0xfc044804d0682 0xd4c22480650856) (w 0x724046816504d6 0x128c1aa83450982 0x40c094801d0992 0x18e1a084a2809b))) (q (q (w 0x13040d0833d09a1 0x18c24084cf068a 0x11240b2804d00de 0xd54046801d0946) (w 0x13619e849e803b 0x15f424680890342 0x12742bd8445068a 0x7424283550682)) (q (w 0xcf4084804080c7 0xc3400e8063090a 0xd142464041803a 0xa040154063890a) (w 0x10400e848504fe 0x66419e81248057 0x79c201849908e6 0xa44124808b0752))))) (q (q (q (q (w 0x125c0e4848500ce 0xc34031822b0206 0x4a400e84870082 0x74020812d0056) (w 0xae1cd82d8803b 0x33c06982a708f1 0x6bc0cc805a8083 0x10ec1d280c306ea)) (q (w 0x13e40ba800705a6 0xd0c1a281830a4e 0x107415e8097096e 0x12402384e5072a) (w 0x16a031c03d0096 0x56a032c4b70286 0x18a03ec17704ae 0x2dc031c047012a))) (q (q (w 0x127401684b70476 0x7428584cf032e 0x18c01240838a6e 0x454077823b02e6) (w 0xb4416f849d096e 0x64c0cb81230106 0x192031c4cf0a3e 0x127425b805b0096)) (q (w 0x1241ca4083899e 0x1f421d408b8096 0x1bc19e85270a6a 0x22c05b80f300ce) (w 0x12dc1a2814f09f2 0x133c041849d030e 0x22c2c6406380c6 0x26c24e84b7072a)))) (q (q (q (w 0x1662678059031a 0x13c012407d80c6 0x3c413385370256 0xe54045801d00ea) (w 0x25c24e84b70a16 0x133c28f809f0136 0x13e03e8063060e 0x554097820305f5)) (q (w 0x65c0c1824b0246 0xc1401683f10382 0xd1429b801d0a16 0x16ac027852f096e) (w 0x2c2016c4cf093a 0xb440cb80c10476 0x133c25b851f005a 0x9fc049402d893a))) (q (q (w 0xd8c17882e700c7 0x62c0ae831303ce 0x4ec012852b0216 0x3c413385370256) (w 0x22c1ca801d04c2 0x27c04d80970a16 0x127425b802d0112 0xb626781030a3e)) (q (w 0x61c09b405980b2 0x53404580c700ca 0xb4267851f029e 0x12dc027852f00b2) (w 0xac089402d893a 0x119c19a82688057 0x12c0e3404f85ee 0xefc29e84b880b3)))))) (q (q (q (q (q (w 0x166025804900b2 0x134a032c0310381 0xd04016407d803a 0x20e18c8582805b) (w 0xbe201ac3190069 0xc6401d408b8632 0x23618c83228077 0x2a018c3190061)) (q (w 0xc64029400b8632 0x23e18c80fa80a7 0x11c2032c31900c9 0x24e025804906be) (w 0x256250801d091d 0x151203ec07d0985 0xa0c127813d0aca 0x296192834e8133))) (q (q (w 0x11a2002c1530009 0x15a407a83e103ce 0x156a053c089012e 0xcf425740ab8526) (w 0xd4051805a8173 0xd140af82b1028e 0x131c281809f005a 0x3a4241801d095e)) (q (w 0x70c07380e30582 0xd9a01ac2c5038a 0xacc0f3801f0696 0x14640e482330456) (w 0xd142ba82f308d6 0x40c257802d0686 0x39c07182c101d2 0x2e429082c50386)))) (q (q (q (w 0x2ac281855b04fe 0x9c401b401f806a 0x4403a81470a06 0xbcc290846b0a32) (w 0xd0c19e83450562 0x131c11a815f005a 0x3a400f85110206 0xb1407380e30582)) (q (w 0x32007c00f003f 0x7c004400d803e 0xd600f808a8013 0x11202dc01f0b45) (w 0x7c15b4045803e 0x9600f80248117 0x2ba039c01f00e5 0x7c06d40a3803e))) (q (q (w 0x7e00f80528157 0xdfa029c02d0949 0x1bc29183810ada 0x2be25284bd0912) (w 0xcac1c1837b01a1 0xc7418f80f901da 0xf441f782cf0a72 0x95c12183ad0752)) (q (w 0xd1426a80af085a 0x40db81b109ae 0x136425281b50006 0xcf4252834300a6) (w 0x642664001894a 0xcf425140038936 0xfc059806a8033 0x912029c4870946))))) (q (q (q (q (w 0x28c016804f0aa6 0x440ad84c5099a 0x119401980f30992 0x314033807100ea) (w 0x40c2cd80b50142 0x1f426183450982 0xfc04484d100a6 0x312019c4870946)) (q (w 0x2b41a2824d010a 0x12c024846500a2 0x121c251803f0066 0x9ec12c80c8809f) (w 0x1314027802d0392 0x12c1a184c90022 0xfc0448033007a 0xd1426084870206))) (q (q (w 0x134402984c30946 0xc42b340198032 0x159c00c40318032 0x123c14c82a68067) (w 0x444005803f875a 0x19c02182470216 0x6404d848d0206 0xdc247400b8932)) (q (w 0x1264159800b0062 0x2fc081848d0392 0x6404d857d0212 0xd0c0418497068a) (w 0xc608d800b805a 0x9fc1fa80a506c5 0x23413d818b074e 0x27c04a848f00b6)))) (q (q (q (w 0x4240bb80310112 0x12340e48019084e 0x40c1a18497068a 0x2c016833d093e) (w 0x7c02b80b48063 0x2f404c849108fa 0x1542478095088a 0x10442218019012a)) (q (w 0x72400c803100da 0xd0c24b8345091a 0xb419e849f0206 0x7e00584610522) (w 0x6404f80650acd 0x42400b80868063 0xc42478037049a 0xa44230801f0932))) (q (q (w 0x1234081802d0016 0xd7c1a18497068a 0x2ac01d400b8032 0x5340c68189026a) (w 0x27400e81730aae 0x2c404f856901aa 0x2c2b681830096 0x5e19e802d0032)) (q (w 0x6409d818d02e5 0x36400b80b70016 0x5e0058019002e 0x2c0c185610085) (w 0x7e00b80750032 0x27412281e707c1 0x15a403c8391021e 0x7c044809b013e))))))) (q (q (q (q (q (q (w 0x1d4037802d067a 0xd0c0058183002e 0x29a005c0190206 0xfec01681010aee) (w 0x1d40b380ad0ad2 0x26c005810300ce 0x1a400240178032 0x3ac18e80150052)) (q (w 0x61410782a70492 0xedc1d082990aba 0x8ac0f382b30772 0x32c21283e1014e) (w 0x6404b809b0ad2 0x1600081030392 0x83c18e80290209 0x79c15982a701d6))) (q (q (w 0x411581030392 0xd5c19e852c802b 0x7e005800701be 0xe8414c81850029) (w 0x3d406683b9076e 0x40c0e481e702c2 0x9c01040158456 0x52c0e8825d039a)) (q (w 0x1a413d8245050e 0x11e421b8457003e 0x22406f80150a2e 0x4c00b81c90122) (w 0xb240418201000a 0x40c00c809f0136 0x106a00ac00b000e 0x115c00f802304ba)))) (q (q (q (w 0x78c0f381e9086e 0xfbc0208273011e 0xea41b58299076a 0x5408083b1075a) (w 0x22406f81750456 0x20c10080170122 0x6404f809b0592 0x400580070206)) (q (w 0x1ec17a81fc802b 0x37401c81eb03ee 0x3b41c181b30372 0x17c030805d03a6) (w 0x1fc16782cb01fa 0xe841e882990102 0xec41d6855d06d6 0x40c0e482c902ae))) (q (q (w 0x143200fc0010566 0x1c2198257067a 0x8600c809f0016 0x9e078804b0b1d) (w 0xca410481e503e5 0xf7c1c783a306a2 0x143417882e507b6 0x4cc19e83130216)) (q (w 0x5d4081808b0012 0x64159846d0016 0x38401240098002 0x674287801b0012) (w 0x6bc0cc819b033e 0x12c0058175004e 0x26283801901e2 0xf040f583cd06d9))))) (q (q (q (q (w 0x2427f82a9078e 0xacc23680130206 0x7ca004c0010a0e 0xf6c1c783510652) (w 0x42c28682f105ca 0x9409d833d0626 0x66c0cf819d0a1e 0x10640138213035e)) (q (w 0x5d4081800904ba 0x64078804b0016 0x428382b308da 0x83c01482e88013) (w 0x3b41c181b303d6 0xf5c16782cb01f2 0x241c68571079a 0xacc010801f00d2))) (q (q (w 0x114421980770a0e 0x4c00a846d0a02 0x5d40418201000a 0x27c04d800b000e) (w 0x72416480190122 0xb400080170206 0x74419e8034800b 0x104401180690296)) (q (w 0xec423e836b00e6 0xa2c14381e90922 0x914102847f04fe 0x40c0e4817504f6) (w 0x2ec009845f0926 0x40058007084e 0x109c12b804c8003 0xdc2004c00b000e)))) (q (q (q (w 0xb400482450002 0x118404a848f088a 0x26c0448103000a 0x640488097013e) (w 0x1d41a180f68003 0x26c1a18390800b 0x40028019012e 0xd8c03182a68003)) (q (w 0x4ec0d1815d0216 0xacc00c8103004a 0xb427e84f509e6 0x3c400e812b0686) (w 0x152c03c84eb0096 0x27c04b8001091a 0x37c00c80890136 0x1605b80018016))) (q (q (w 0x1c40b385610275 0x12340598019000a 0x152a002c00b01be 0x400280490a7a) (w 0x2c06f848d0166 0x40c0f38162800b 0x86418a80028013 0x106c1ab80c90422)) (q (w 0x2c00380df0206 0xacc0044013800a 0x40c00281c90026 0x50416a802a8013) (w 0x84407f40138206 0xc188831505e2 0x141c20c82b30026 0x2408180050392)))))) (q (q (q (w 0x6402280928013 0xf4c1d78476802b 0x106c205812704ae 0x8b400a80030026) (w 0x72400483f10452 0xf400280070206 0xcf402c8011008e 0x3c08380b30252)) (q (w 0x2c000801902aa 0x4a406b807101ee 0x434059810b025e 0xb400c8117022a) (w 0x2c0aa80188007 0x6400180250002 0xacc01f40038016 0x40c0168033011a))) (q (q (w 0xd0c0b48497000a 0x109c085800504ae 0x46424c800b000e 0x32002c0030032) (w 0x1424f817f02f6 0xc00580190222 0x1414880b6800b 0x2c2002c0030002)) (w 0x1401782910002 0x2c00c80a90006 0x59c05840038002 0x474000800b0006))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1872003 : (runProg 5 (evenMask 217) (s1872003,get4 s1872003 0) p1872003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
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
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h23 h31 h32 h55 h59 h61 h79 h80 h95 h96 h97 h103 h111 h119 h123 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have good : Claims4 f s1872003 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u98 Z1937 98),Z3873,(R u1 Z11 1)⟩,⟨Z590,Z2332,Z4014,Z590⟩,⟨(R u82 Z998 82),Z2799,Z4125,(R u82 Z998 82)⟩,⟨Z1430,Z3495,Z1430,Z1430⟩⟩,⟨⟨Z139,Z2054,Z3917,Z139⟩,⟨Z664,Z2370,(R Z4033 u23 23),Z664⟩,⟨(R u82 Z1103 82),(R u123 Z2941 123),Z4150,(R u82 Z1103 82)⟩,⟨Z1532,Z3684,Z1532,Z1532⟩⟩,⟨⟨(R u79 Z328 79),Z2170,Z3941,(R u79 Z328 79)⟩,⟨(R u32 Z793 32),(R u98 (R u82 Z2577 82) 98),(R Z4054 u29 29),(R u32 Z793 32)⟩,⟨(R u32 Z1202 32),(R u127 (R u123 Z3057 123) 127),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u98 Z1739 98),Z3758,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z472,Z2266,(R Z3982 u23 23),Z472⟩,⟨(R u82 Z907 82),Z2690,(R Z4108 u103 103),(R u82 Z907 82)⟩,⟨(R u82 Z1332 82),(R (R Z3225 u125 125) u128 128),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z1852,Z3823,Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1979 u47 47) u55 55),Z3881,(R u65 Z26 65)⟩,⟨Z618,Z2337,(R Z4020 u23 23),Z618⟩,⟨Z1021,(R (R Z2880 u55 55) u64 64),Z4129,Z1021⟩,⟨Z1479,Z3555,Z1479,Z1479⟩⟩,⟨⟨(R u1 Z206 1),Z2064,(R Z3923 u27 27),(R u1 Z206 1)⟩,⟨(R Z720 u80 80),(R (R Z2460 u47 47) u64 64),(R Z4039 u27 27),(R Z720 u80 80)⟩,⟨(R u82 Z1115 82),Z2968,Z4156,(R u82 Z1115 82)⟩,⟨Z1536,Z3718,Z1536,Z1536⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z2196 u47 47) u59 59),(R Z3945 u29 29),(R u79 Z340 79)⟩,⟨(R u32 Z797 32),Z2594,(R Z4059 u29 29),(R u32 Z797 32)⟩,⟨Z1235,Z3071,Z1235,Z1235⟩,⟨Z1763,Z3763,Z1763,Z1763⟩⟩,⟨⟨Z516,Z2273,(R Z3994 u103 103),Z516⟩,⟨(R u82 Z914 82),(R (R Z2726 u55 55) u61 61),(R Z4113 u103 103),(R u82 Z914 82)⟩,⟨(R u123 Z1377 123),Z3319,(R u123 Z1377 123),(R u123 Z1377 123)⟩,⟨Z1867,Z3830,Z1867,Z1867⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z2011,(R Z3900 u23 23),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u79 Z647 79),Z2356,(R Z4025 u23 23),(R u79 Z647 79)⟩,⟨Z1057,(R (R Z2907 u119 119) u128 128),Z4134,Z1057⟩,⟨(R (R Z1495 u95 95) u125 125),Z3620,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z233 65),(R Z2114 u97 97),Z3929,(R u65 Z233 65)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2488,(R Z4044 u27 27),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨Z1167,Z3013,Z4163,Z1167⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3724,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R u65 Z437 65),Z2230,Z3951,(R u65 Z437 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2643 u119 119),(R Z4063 u29 29),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1285,(R (R Z3096 u59 59) u64 64),Z1285,Z1285⟩,⟨Z1799,Z3789,Z1799,Z1799⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z2300 u47 47) u61 61),Z4000,(R u79 Z550 79)⟩,⟨Z960,Z2753,Z4117,Z960⟩,⟨(R u123 Z1387 123),Z3335,(R u123 Z1387 123),(R u123 Z1387 123)⟩,⟨(R (R Z1901 u97 97) u103 103),Z3837,(R (R Z1901 u97 97) u103 103),(R (R Z1901 u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2021,Z3908,(R u65 Z125 65)⟩,⟨(R u79 Z657 79),Z2363,(R Z4029 u23 23),(R u79 Z657 79)⟩,⟨Z1069,Z2912,Z4144,Z1069⟩,⟨Z1500,Z3674,Z1500,Z1500⟩⟩,⟨⟨Z255,(R u98 Z2151 98),Z3936,Z255⟩,⟨Z788,(R Z2539 u97 97),(R Z4048 u27 27),Z788⟩,⟨(R (R Z1180 u95 95) u119 119),(R u127 (R u123 Z3049 123) 127),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3738,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u65 Z449 65),Z2242,Z3957,(R u65 Z449 65)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2656,Z4099,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1325 82),(R (R Z3200 u61 61) u64 64),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1836 98),Z3803,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z2326 u111 111) u125 125),Z4007,(R u79 Z557 79)⟩,⟨(R u18 Z974 18),Z2787,Z4121,(R u18 Z974 18)⟩,⟨Z1423,Z3439,Z1423,Z1423⟩,⟨(R u34 Z1916 34),Z3861,(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u98 Z1943 98),Z3874,(R u1 Z16 1)⟩,⟨(R Z613 u80 80),Z2333,Z4016,(R Z613 u80 80)⟩,⟨(R u82 Z1007 82),Z2802,Z4126,(R u82 Z1007 82)⟩,⟨(R Z1443 u96 96),Z3500,(R Z1443 u96 96),(R Z1443 u96 96)⟩⟩,⟨⟨Z146,Z2055,Z3918,Z146⟩,⟨Z669,Z2435,(R (R Z4034 u27 27) u29 29),Z669⟩,⟨(R u82 Z1107 82),(R Z2963 u125 125),Z4152,(R u82 Z1107 82)⟩,⟨Z1533,Z3686,Z1533,Z1533⟩⟩,⟨⟨Z329,(R (R Z2191 u47 47) u59 59),Z3942,Z329⟩,⟨(R u32 Z794 32),(R u98 (R u82 Z2583 82) 98),(R Z4055 u29 29),(R u32 Z794 32)⟩,⟨Z1212,(R u127 (R u123 Z3062 123) 127),Z1212,Z1212⟩,⟨(R u98 Z1740 98),Z3759,(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩,⟨⟨(R Z509 u66 66),Z2267,(R Z3984 u27 27),(R Z509 u66 66)⟩,⟨(R u82 Z909 82),(R (R Z2721 u55 55) u61 61),(R Z4109 u103 103),(R u82 Z909 82)⟩,⟨Z1369,(R (R Z3226 u125 125) u128 128),Z1369,Z1369⟩,⟨Z1854,Z3826,Z1854,Z1854⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1982 u47 47) u55 55),Z3895,(R u65 Z28 65)⟩,⟨Z625,Z2338,(R (R Z4022 u23 23) u103 103),Z625⟩,⟨Z1023,(R (R Z2883 u55 55) u64 64),Z4130,Z1023⟩,⟨Z1481,Z3559,Z1481,Z1481⟩⟩,⟨⟨(R u65 Z221 65),Z2076,(R Z3924 u29 29),(R u65 Z221 65)⟩,⟨(R Z721 u80 80),(R (R (R Z2484 u80 80) u111 111) u128 128),(R Z4040 u27 27),(R Z721 u80 80)⟩,⟨(R u82 Z1119 82),Z2969,Z4159,(R u82 Z1119 82)⟩,⟨(R Z1552 u96 96),Z3719,(R Z1552 u96 96),(R Z1552 u96 96)⟩⟩,⟨⟨(R u79 Z343 79),(R u123 Z2206 123),Z3947,(R u79 Z343 79)⟩,⟨Z830,(R (R Z2615 u55 55) u59 59),(R Z4060 u29 29),Z830⟩,⟨(R (R Z1256 u27 27) u29 29),Z3085,(R (R Z1256 u27 27) u29 29),(R (R Z1256 u27 27) u29 29)⟩,⟨Z1765,Z3764,Z1765,Z1765⟩⟩,⟨⟨(R u79 Z539 79),Z2276,Z3996,(R u79 Z539 79)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2747 u119 119) u125 125),Z4114,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1381,Z3323,Z1381,Z1381⟩,⟨Z1868,Z3831,Z1868,Z1868⟩⟩⟩,⟨⟨⟨Z88,Z2015,(R Z3901 u27 27),Z88⟩,⟨Z651,Z2358,(R Z4026 u23 23),Z651⟩,⟨Z1058,(R (R Z2909 u119 119) u128 128),Z4139,Z1058⟩,⟨(R (R Z1496 u95 95) u125 125),Z3632,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z237 65),Z2117,Z3930,(R u65 Z237 65)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2499,(R Z4045 u27 27),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R Z1176 u95 95),Z3015,Z4164,(R Z1176 u95 95)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3733,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u65 Z443 65),Z2231,Z3953,(R u65 Z443 65)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2647,(R Z4064 u29 29),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u18 Z1297 18),(R u123 Z3100 123),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u34 Z1815 34),Z3791,(R u34 Z1815 34),(R u34 Z1815 34)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z2302 u47 47) u61 61),Z4003,(R u79 Z551 79)⟩,⟨Z961,Z2755,Z4118,Z961⟩,⟨(R Z1388 u95 95),Z3337,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R Z1904 u97 97) u103 103),Z3840,(R (R Z1904 u97 97) u103 103),(R (R Z1904 u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2031,Z3913,(R u65 Z126 65)⟩,⟨(R u79 Z658 79),Z2367,(R Z4030 u23 23),(R u79 Z658 79)⟩,⟨Z1071,Z2920,Z4146,Z1071⟩,⟨(R u32 Z1512 32),Z3680,(R u32 Z1512 32),(R u32 Z1512 32)⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z2154 98),Z3937,(R Z296 u66 66)⟩,⟨(R u32 Z789 32),(R u34 (R u18 Z2551 18) 34),(R Z4049 u27 27),(R u32 Z789 32)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u127 (R u123 Z3050 123) 127),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u98 Z1735 98),Z3739,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u65 Z450 65),Z2250,Z3958,(R u65 Z450 65)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2673,(R Z4103 u103 103),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1328 82),(R (R Z3201 u61 61) u64 64),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u98 Z1837 98),Z3805,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨Z565,(R Z2327 u125 125),Z4008,Z565⟩,⟨(R u18 Z985 18),Z2788,Z4122,(R u18 Z985 18)⟩,⟨Z1424,Z3458,Z1424,Z1424⟩,⟨(R u34 Z1917 34),Z3863,(R u34 Z1917 34),(R u34 Z1917 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 Z1944 98),Z3875,(R (R u1 Z18 1) u2 2)⟩,⟨(R Z614 u80 80),Z2335,(R (R Z4017 u23 23) u27 27),(R Z614 u80 80)⟩,⟨(R u82 Z1010 82),Z2804,Z4127,(R u82 Z1010 82)⟩,⟨(R Z1445 u96 96),Z3505,(R Z1445 u96 96),(R Z1445 u96 96)⟩⟩,⟨⟨Z159,Z2057,Z3921,Z159⟩,⟨Z694,(R (R Z2458 u47 47) u64 64),(R Z4036 u27 27),Z694⟩,⟨(R u82 Z1109 82),Z2965,Z4153,(R u82 Z1109 82)⟩,⟨Z1534,Z3688,Z1534,Z1534⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z2193 u47 47) u59 59),(R Z3943 u23 23),(R u79 Z331 79)⟩,⟨Z795,(R u98 (R u82 Z2586 82) 98),(R Z4056 u29 29),Z795⟩,⟨Z1215,(R u127 (R u123 Z3063 123) 127),Z1215,Z1215⟩,⟨(R u98 Z1742 98),Z3760,(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩,⟨⟨(R Z510 u66 66),Z2268,(R Z3986 u29 29),(R Z510 u66 66)⟩,⟨(R u82 Z910 82),(R (R Z2722 u55 55) u61 61),(R Z4111 u103 103),(R u82 Z910 82)⟩,⟨(R u123 Z1371 123),(R (R Z3227 u125 125) u128 128),(R u123 Z1371 123),(R u123 Z1371 123)⟩,⟨Z1855,Z3827,Z1855,Z1855⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1983 u47 47) u55 55),Z3896,(R u65 Z29 65)⟩,⟨(R u79 Z645 79),Z2339,(R Z4023 u23 23),(R u79 Z645 79)⟩,⟨Z1051,(R (R Z2884 u55 55) u64 64),Z4131,Z1051⟩,⟨Z1490,Z3614,Z1490,Z1490⟩⟩,⟨⟨(R u65 Z231 65),Z2097,Z3926,(R u65 Z231 65)⟩,⟨(R u79 Z761 79),(R (R (R Z2485 u80 80) u111 111) u128 128),(R Z4041 u27 27),(R u79 Z761 79)⟩,⟨(R u82 Z1120 82),Z2972,Z4160,(R u82 Z1120 82)⟩,⟨(R u32 (R u31 Z1607 31) 32),Z3721,(R u32 (R u31 Z1607 31) 32),(R u32 (R u31 Z1607 31) 32)⟩⟩,⟨⟨(R u1 Z420 1),Z2223,(R Z3949 u103 103),(R u1 Z420 1)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2616 u55 55) u59 59),(R Z4061 u29 29),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1262,(R (R Z3092 u59 59) u64 64),Z1262,Z1262⟩,⟨(R (R Z1793 u97 97) u103 103),Z3784,(R (R Z1793 u97 97) u103 103),(R (R Z1793 u97 97) u103 103)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z2297 u47 47) u61 61),Z3997,(R u79 Z543 79)⟩,⟨(R (R Z938 u23 23) u27 27),(R (R Z2748 u119 119) u125 125),Z4115,(R (R Z938 u23 23) u27 27)⟩,⟨(R u123 Z1382 123),Z3325,(R u123 Z1382 123),(R u123 Z1382 123)⟩,⟨Z1898,Z3833,Z1898,Z1898⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2019,(R Z3902 u29 29),(R u1 Z99 1)⟩,⟨Z652,Z2359,(R Z4027 u23 23),Z652⟩,⟨Z1063,(R (R Z2910 u119 119) u128 128),Z4142,Z1063⟩,⟨(R (R Z1497 u95 95) u125 125),Z3633,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z2145 98),Z3931,(R u65 Z238 65)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R Z2537 u97 97),(R Z4046 u27 27),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R (R Z1177 u95 95) u119 119),Z3017,Z4165,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3735,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u65 Z446 65),Z2232,Z3955,(R u65 Z446 65)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2652,Z4081,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1316 82),Z3177,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u98 Z1826 98),Z3799,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z2323 u111 111) u125 125),Z4004,(R u79 Z555 79)⟩,⟨Z966,Z2763,Z4119,Z966⟩,⟨Z1394,Z3339,Z1394,Z1394⟩,⟨(R u34 Z1906 34),Z3858,(R u34 Z1906 34),(R u34 Z1906 34)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2051,Z3915,(R u65 Z128 65)⟩,⟨(R u79 Z659 79),Z2368,(R Z4031 u23 23),(R u79 Z659 79)⟩,⟨Z1072,(R (R Z2933 u59 59) u61 61),Z4147,Z1072⟩,⟨(R u32 Z1514 32),Z3682,(R u32 Z1514 32),(R u32 Z1514 32)⟩⟩,⟨⟨Z300,(R u98 Z2157 98),Z3938,Z300⟩,⟨(R u32 Z791 32),(R u34 (R u18 Z2557 18) 34),(R Z4051 u29 29),(R u32 Z791 32)⟩,⟨Z1182,(R u127 (R u123 Z3051 123) 127),Z1182,Z1182⟩,⟨(R u98 Z1736 98),Z3741,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z460,Z2261,Z3959,Z460⟩,⟨(R u18 (R Z900 u2 2) 18),Z2678,(R Z4104 u103 103),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1329 82),Z3222,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u98 Z1839 98),Z3806,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨Z569,(R (R Z2328 u111 111) u125 125),Z4010,Z569⟩,⟨(R u18 Z986 18),Z2793,Z4123,(R u18 Z986 18)⟩,⟨Z1428,Z3488,Z1428,Z1428⟩,⟨Z1929,Z3866,Z1929,Z1929⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1948 98),Z3876,(R u65 Z25 65)⟩,⟨(R Z616 u80 80),Z2336,(R (R Z4018 u23 23) u29 29),(R Z616 u80 80)⟩,⟨(R u82 Z1011 82),Z2859,Z4128,(R u82 Z1011 82)⟩,⟨Z1478,Z3553,Z1478,Z1478⟩⟩,⟨⟨(R Z193 u66 66),(R Z2059 u103 103),(R Z3922 u23 23),(R Z193 u66 66)⟩,⟨(R Z719 u80 80),(R (R Z2459 u47 47) u64 64),(R (R Z4038 u27 27) u103 103),(R Z719 u80 80)⟩,⟨(R u82 Z1113 82),Z2966,Z4155,(R u82 Z1113 82)⟩,⟨Z1535,Z3716,Z1535,Z1535⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z2195 u47 47) u59 59),(R Z3944 u27 27),(R u79 Z334 79)⟩,⟨(R u32 Z796 32),(R u98 (R u82 Z2587 82) 98),(R Z4058 u29 29),(R u32 Z796 32)⟩,⟨Z1218,(R u123 Z3068 123),Z1218,Z1218⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3762,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨Z512,Z2272,Z3991,Z512⟩,⟨(R u82 Z912 82),(R (R Z2724 u55 55) u61 61),(R Z4112 u103 103),(R u82 Z912 82)⟩,⟨Z1375,Z3317,Z1375,Z1375⟩,⟨Z1866,Z3829,Z1866,Z1866⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1984 u47 47) u55 55),Z3899,(R u65 Z31 65)⟩,⟨(R u79 Z646 79),Z2345,(R Z4024 u23 23),(R u79 Z646 79)⟩,⟨Z1053,(R (R Z2906 u119 119) u128 128),Z4132,Z1053⟩,⟨(R Z1494 u95 95),Z3619,(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R u65 Z232 65),(R Z2112 u97 97),(R Z3928 u103 103),(R u65 Z232 65)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R (R (R Z2486 u80 80) u111 111) u128 128),(R Z4043 u27 27),(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨Z1158,Z2992,Z4162,Z1158⟩,⟨(R (R u32 Z1632 32) u64 64),Z3722,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z2229,Z3950,(R u65 Z434 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2620 u55 55) u59 59),(R Z4062 u29 29),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1273,(R (R Z3094 u59 59) u64 64),Z1273,Z1273⟩,⟨(R (R Z1794 u97 97) u103 103),Z3787,(R (R Z1794 u97 97) u103 103),(R (R Z1794 u97 97) u103 103)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z2299 u47 47) u61 61),Z3998,(R u79 Z544 79)⟩,⟨Z948,(R (R Z2752 u119 119) u125 125),Z4116,Z948⟩,⟨(R u123 Z1383 123),Z3333,(R u123 Z1383 123),(R u123 Z1383 123)⟩,⟨(R (R Z1900 u97 97) u103 103),Z3835,(R (R Z1900 u97 97) u103 103),(R (R Z1900 u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2020,Z3907,(R u65 Z115 65)⟩,⟨(R u79 Z656 79),Z2361,(R Z4028 u23 23),(R u79 Z656 79)⟩,⟨Z1064,(R Z2911 u128 128),Z4143,Z1064⟩,⟨(R (R Z1499 u95 95) u125 125),Z3639,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z2148 98),Z3935,(R u65 Z239 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z2538 u97 97),(R Z4047 u27 27),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u127 (R u123 Z3045 123) 127),Z4166,(R (R Z1179 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3737,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u65 Z447 65),Z2233,Z3956,(R u65 Z447 65)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2655,Z4091,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1319 82),(R (R Z3198 u61 61) u64 64),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u98 Z1827 98),Z3801,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z2325 u111 111) u125 125),Z4006,(R u79 Z556 79)⟩,⟨(R u18 Z972 18),Z2781,Z4120,(R u18 Z972 18)⟩,⟨(R u32 Z1413 32),Z3341,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u34 Z1910 34),Z3860,(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2052,Z3916,(R u65 Z129 65)⟩,⟨(R u79 Z660 79),Z2369,(R Z4032 u23 23),(R u79 Z660 79)⟩,⟨(R u18 Z1083 18),(R (R Z2938 u59 59) u61 61),Z4148,(R u18 Z1083 18)⟩,⟨(R u32 Z1516 32),Z3683,(R u32 Z1516 32),(R u32 Z1516 32)⟩⟩,⟨⟨Z307,(R u98 Z2160 98),Z3939,Z307⟩,⟨Z792,(R u34 (R u18 Z2561 18) 34),(R (R Z4053 u29 29) u103 103),Z792⟩,⟨(R u32 Z1199 32),(R u127 (R u123 Z3055 123) 127),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u98 Z1737 98),Z3756,(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨Z471,Z2262,(R Z3981 u23 23),Z471⟩,⟨(R u82 Z902 82),Z2679,(R Z4107 u103 103),(R u82 Z902 82)⟩,⟨(R u82 Z1331 82),(R (R Z3224 u125 125) u128 128),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u98 Z1840 98),Z3808,(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩,⟨⟨Z588,Z2329,Z4012,Z588⟩,⟨(R u82 Z997 82),Z2794,Z4124,(R u82 Z997 82)⟩,⟨Z1429,Z3489,Z1429,Z1429⟩,⟨(R u98 Z1936 98),Z3868,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1872003 ok1872003)
