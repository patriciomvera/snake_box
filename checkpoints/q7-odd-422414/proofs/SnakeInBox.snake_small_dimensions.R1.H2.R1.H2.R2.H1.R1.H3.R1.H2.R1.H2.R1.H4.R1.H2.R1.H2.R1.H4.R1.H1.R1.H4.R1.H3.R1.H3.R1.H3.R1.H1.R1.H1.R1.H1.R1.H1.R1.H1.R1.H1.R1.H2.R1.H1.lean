import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2404182 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 117661569302606) (lf 141838208024582) (lf 141838208024582)) (lf 129205167038635) (lf 62128917192783) (lf 132506990543024)) (node (lf 43433863536647) (lf 797232803100295312) (lf 12617996333166656897094) (lf 3293443)) (node (lf 47832446984199) (lf 103916399648923) (lf 12839366271999003951132) (lf 3440975)) (node (lf 88521223381137) (lf 15638012103) (lf 66528037642313) (lf 3383707))) (node (node (node (lf 10134610055) (lf 131957099724906) (lf 10134610055) (lf 10134610055)) (lf 7315267629) (lf 132505178595473) (lf 136355885252788)) (node (lf 82209907429036952849072140) (lf 102266662445202) (lf 53332287348821) (lf 3375385)) (node (lf 48932092846103) (lf 12685107381) (lf 15101321423) (lf 3539291)) (node (lf 56628003282983) (lf 12175328513094859710474) (lf 1117020816129196200) (lf 136349106503696))) (node (node (lf 900812294652502150) (lf 1360113478899417102) (lf 5704933395) (lf 2056379)) (node (lf 1204243) (lf 31339772796967) (lf 123709622509781) (lf 3522863)) (node (lf 3959660571) (lf 696393) (lf 123709890961617) (lf 3342697)) (node (lf 127005338427527) (lf 14832738507) (lf 1062978719843958954) (lf 117658213859356))) (node (node (lf 13624369291) (lf 3288719377) (lf 6241820693) (lf 134156258083004)) (node (lf 10182981059645284720658) (lf 3825655833) (lf 9150593986187843240136) (lf 3375425)) (node (lf 121508719763613) (lf 113812943986823) (lf 1612345848116297798) (lf 3424627)) (node (lf 15637815465) (lf 122609573945547) (lf 15906480301) (lf 131953073193006)))) (node (node (node (node (lf 9799024774) (lf 136353267253326) (lf 9799024774) (lf 9799024774)) (lf 129205167022219) (lf 62128917192777) (lf 203417436569682)) (node (lf 96216999387271) (lf 1080961228892078224) (lf 119311441748119) (lf 3449251)) (node (lf 118207768879251) (lf 1126003273486450858) (lf 123709890863261) (lf 3359063)) (node (lf 88521156264080) (lf 14027399305) (lf 136905372803303) (lf 3506559))) (node (node (lf 13355901063) (lf 11611234445) (lf 132506252353737) (lf 13872528070710125199448)) (node (lf 97316510998665) (lf 3825639445) (lf 66526963769431) (lf 3178789)) (node (lf 119307280507029) (lf 12685058205) (lf 53332555800609) (lf 3440993)) (node (lf 56628003266567) (lf 129206509461643) (lf 59930565173291) (lf 102264782405656))) (node (node (lf 5033287691) (lf 97318524510351) (lf 118211795902611) (lf 16846332093)) (node (lf 5570256915) (lf 1396146674501828630) (lf 136904298930391) (lf 3408183)) (node (lf 102814874558611) (lf 1745101) (lf 1013431976714764448) (lf 3457387)) (node (lf 1035927981128999046) (lf 15906513101) (lf 62129722712141) (lf 131951865233436))) (node (node (lf 112709673787531) (lf 7583703085) (lf 14295916693) (lf 2048222)) (node (lf 99516339658901) (lf 8120639541) (lf 6241804315) (lf 3522881)) (node (lf 8117288054694580748428) (lf 127007486173319) (lf 128108608643239) (lf 3277173)) (node (lf 32438747504683) (lf 122609439694991) (lf 62129722695729) (lf 123157516910646)))) (node (node (node (node (lf 2617368583) (lf 136353804124246) (lf 2617368583) (lf 2617368583)) (lf 1053944578930204810) (lf 123709085573325) (lf 2007157)) (node (lf 113811198697607) (lf 3557187603) (lf 122609976533143) (lf 3383707)) (node (lf 118209782145171) (lf 1126002723126591642) (lf 1008927826794610844) (lf 3490135)) (node (lf 1008894837687255184) (lf 8560262142083443769480) (lf 136904835915945) (lf 1179664))) (node (node (lf 84122371432583) (lf 15906250925) (lf 8855446076609906966728) (lf 136905641238745)) (node (lf 114910844559497) (lf 12685058227) (lf 66526426882073) (lf 3309861)) (node (lf 119307280490633) (lf 4094107681) (lf 106390194929471084095537184) (lf 3162467)) (node (lf 100617059377319) (lf 1679437) (lf 1630362445917274154) (lf 126454038577176))) (node (node (lf 9597722763) (lf 96768768688294) (lf 14363025554) (lf 16443613373)) (node (lf 10403111059) (lf 100617260679318) (lf 136903762043033) (lf 3522871)) (node (lf 102265051635850) (lf 56630151028807) (lf 1859683) (lf 3244397)) (node (lf 7046766631) (lf 15906480269) (lf 16175177963) (lf 1523770))) (node (node (lf 112711552868493) (lf 91882494582086001678942224) (lf 16443482325) (lf 8657969249)) (node (lf 810733705035423890) (lf 1531963) (lf 1558297154291318810) (lf 3227973)) (node (lf 8117414157133615890572) (lf 1035945575462789254) (lf 127558852591782) (lf 3375481)) (node (lf 58827831894059) (lf 999913480378728590) (lf 13577380161132188794928) (lf 136351656640566)))) (node (node (node (node (lf 4765048839) (lf 136354475212896) (lf 4765048839) (lf 4765048839)) (lf 3020251149) (lf 132505178595529) (lf 16712114389)) (node (lf 927837190414786694) (lf 100617462112403) (lf 972895731106496662) (lf 3490065)) (node (lf 963870385950048390) (lf 4094124061) (lf 778327) (lf 3391835)) (node (lf 1482925) (lf 7181295691) (lf 132506789159081) (lf 123154966773776))) (node (node (lf 110511187435657) (lf 1433647) (lf 1728595) (lf 136905574121688)) (node (lf 7674638247921714299016) (lf 16443220149) (lf 53332287234073) (lf 3244331)) (node (lf 972861642219094152) (lf 1441222253529727024) (lf 123710025212113) (lf 3424615)) (node (lf 127005875314855) (lf 6241787981) (lf 130307900137643) (lf 1277980))) (node (node (lf 10403045515) (lf 1450033) (lf 6241853525) (lf 137455329968316)) (node (lf 14161240211) (lf 12282282134) (lf 136904298930377) (lf 3473723)) (node (lf 85837127663781805736280076) (lf 12027664488512367419398) (lf 1917155) (lf 3457393)) (node (lf 11879653543) (lf 12322848423588720623686) (lf 15906726061) (lf 1884262))) (node (node (lf 918828892453707914) (lf 132503030849705) (lf 1761367) (lf 3187075)) (node (lf 47830433718291) (lf 1414163272303001626) (lf 6510321741) (lf 3211591)) (node (lf 6509830173) (lf 7047159881) (lf 62129454243913) (lf 3187075)) (node (lf 102816082665643) (lf 53331750412365) (lf 132507057660081) (lf 126456320278586))))) (node (node (node (node (node (lf 1138823) (lf 126457662455886) (lf 1138823) (lf 1138823)) (lf 102816082649227) (lf 53331750412305) (lf 132506722107568)) (node (lf 9961593089371192508422) (lf 1080961229026328744) (lf 12617996333166656897046) (lf 3326211)) (node (lf 10256632912558071889926) (lf 138001394393267) (lf 15101305045) (lf 3457359)) (node (lf 123705863938201) (lf 13490512009) (lf 66528037642281) (lf 3408255))) (node (node (node (lf 11208351879) (lf 136355146301546) (lf 11208351879) (lf 11208351879)) (lf 7315365933) (lf 132506252353741) (lf 2039929)) (node (lf 82209907429036952849072136) (lf 1482805) (lf 66526426882133) (lf 3244315)) (node (lf 48932092846101) (lf 103916399599773) (lf 14967038159) (lf 3178845)) (node (lf 56628540153895) (lf 129206509478091) (lf 1117024664621220008) (lf 85772107743256))) (node (node (lf 1138699) (lf 1360113478899384334) (lf 712787) (lf 16846250171)) (node (lf 5570207763) (lf 31339772796951) (lf 136903762043093) (lf 3211569)) (node (lf 3959644179) (lf 178126521466952) (lf 123709890896033) (lf 3359083)) (node (lf 127005875298439) (lf 15906480331) (lf 1126029664986939562) (lf 123155772080156))) (node (node (lf 13624500363) (lf 7583703087) (lf 14564368595) (lf 1056863)) (node (lf 86321931657363) (lf 8120639543) (lf 8265118743802991411352) (lf 3440961)) (node (lf 121506572181645) (lf 127008023060679) (lf 1612345848116297766) (lf 3473779)) (node (lf 15637749897) (lf 122609573945543) (lf 1080994218401956012) (lf 102266795671606)))) (node (node (node (node (lf 1105927) (lf 123159664394326) (lf 1105927) (lf 1105927)) (lf 837765199746654346) (lf 53331750363153) (lf 203417436569650)) (node (lf 113809185431687) (lf 1466419) (lf 122610110881943) (lf 3482023)) (node (lf 100615582834823) (lf 1126003273486450842) (lf 15101304989) (lf 3408215)) (node (lf 123156108116120) (lf 15638143177) (lf 132506789404873) (lf 3539327))) (node (node (lf 13356032135) (lf 15906218155) (lf 123709085524113) (lf 13872528070710125199416)) (node (lf 97317584773261) (lf 7852204085) (lf 53332287348761) (lf 3195173)) (node (lf 119307817394327) (lf 12684992669) (lf 53332555735073) (lf 3490145)) (node (lf 10846928735012546469894) (lf 113263389532298) (lf 58830516477995) (lf 113259898847256))) (node (node (lf 2885902347) (lf 97318524477583) (lf 14363033811) (lf 16846266589)) (node (lf 10134659219) (lf 1396146674501730326) (lf 123709622509721) (lf 3424567)) (node (lf 102814874558603) (lf 14228750536) (lf 1013431976714698912) (lf 3506539)) (node (lf 1384489) (lf 14027432077) (lf 62129722712109) (lf 136349911810076))) (node (node (lf 112710479093899) (lf 3288670225) (lf 14832836821) (lf 8658034801)) (node (lf 117108525703317) (lf 3825541145) (lf 6241738779) (lf 3547567)) (node (lf 8117414157133615939732) (lf 127008023044231) (lf 128108608413863) (lf 3309941)) (node (lf 58827026571307) (lf 999913480378728646) (lf 62129454063665) (lf 126456051843126)))) (node (node (node (node (lf 4764852231) (lf 126458870415456) (lf 4764852231) (lf 4764852231)) (lf 1417261) (lf 132505178595533) (lf 8121131093)) (node (lf 783705509597364358) (lf 3959873587) (lf 999917878962176198) (lf 3211529)) (node (lf 118209782145159) (lf 1548349) (lf 1826911) (lf 3539287)) (node (lf 160532187676712) (lf 1663051) (lf 128108608430249) (lf 95667175669776))) (node (node (lf 92919001325703) (lf 15906349229) (lf 8265082710607389065360) (lf 136905574121688)) (node (lf 114910844690577) (lf 12148170901) (lf 66526963769429) (lf 3326245)) (node (lf 720660063086346376) (lf 4094042145) (lf 106390194929471084095471648) (lf 3309923)) (node (lf 96218610196615) (lf 5436448843) (lf 1630361895557480490) (lf 128653061865496))) (node (node (lf 10403029131) (lf 96768768688270) (lf 1744981) (lf 16443482301)) (node (lf 12013723795) (lf 12282380454) (lf 136904298930389) (lf 3359035)) (node (lf 102264984453258) (lf 56630687899719) (lf 7181492323) (lf 3342701)) (node (lf 3825606697) (lf 8707854109071898132620) (lf 132507057873101) (lf 1687630))) (node (node (lf 112711552966797) (lf 97318524526737) (lf 14832803989) (lf 1056881)) (node (lf 954862087250813074) (lf 33539064487979) (lf 1558297153620230170) (lf 3293509)) (node (lf 1318945) (lf 1646665) (lf 127008761233574) (lf 3424633)) (node (lf 58827026554891) (lf 999913480378695822) (lf 13577380161131920359472) (lf 113262180548666)))) (node (node (node (node (lf 10134560903) (lf 128658296356966) (lf 10134560903) (lf 10134560903)) (lf 7315234859) (lf 114912858284177) (lf 16712114357)) (node (lf 927837190347636870) (lf 102816485367955) (lf 999917878962077846) (lf 3277077)) (node (lf 1253401) (lf 4094074909) (lf 778319) (lf 3440987)) (node (lf 12081004712) (lf 5302214667) (lf 136904835670185) (lf 126453501706256))) (node (node (lf 110512261177481) (lf 26941189349415) (lf 5839167571) (lf 16712007896)) (node (lf 7674638256168252850316) (lf 16443154581) (lf 66526963769369) (lf 3359023)) (node (lf 972865490711134344) (lf 1441222253529727008) (lf 123710025212065) (lf 3457383)) (node (lf 127004935774343) (lf 7315529805) (lf 138004481532075) (lf 100066027552796))) (node (node (lf 11476787339) (lf 3288719405) (lf 7852466261) (lf 137455329837244)) (node (lf 14161436819) (lf 100617260679318) (lf 123709622395033) (lf 3522875)) (node (lf 121506840682651) (lf 12027736546106405347334) (lf 1892455) (lf 3482023)) (node (lf 11342766217) (lf 12322848423588720623630) (lf 16175177933) (lf 1917034))) (node (node (lf 1171471) (lf 132503030849681) (lf 48934106587207) (lf 3195139)) (node (lf 47830433718279) (lf 1414163272302936090) (lf 6510321693) (lf 3293511)) (node (lf 2214797329) (lf 5973286921) (lf 62129454243881) (lf 3219847)) (node (lf 96218878664843) (lf 62127843434573) (lf 132506789224625) (lf 128655343566906))))) (node (node (node (node (node (lf 1204359) (lf 128656685744206) (lf 1204359) (lf 1204359)) (lf 129205167055019) (lf 62127843434513) (lf 1085497268139327664)) (node (lf 96216999387275) (lf 1080961229026328720) (lf 12617996333166656798742) (lf 3350935)) (node (lf 10256777027746147745798) (lf 102816351084699) (lf 123709890928797) (lf 3490127)) (node (lf 123705863938193) (lf 14564335817) (lf 13282196222757367775272) (lf 3441023))) (node (node (node (lf 13355835527) (lf 136355548954736) (lf 13355835527) (lf 13355835527)) (lf 11879686315) (lf 123709085556881) (lf 66528306077753)) (node (lf 97316511015053) (lf 3825639475) (lf 48934106603545) (lf 3375389)) (node (lf 84628054252200188107210772) (lf 12685107373) (lf 123160269340878) (lf 3318163)) (node (lf 30239724199943) (lf 113813212455051) (lf 1925227) (lf 1245208))) (node (node (lf 1812062219) (lf 1360112928808026126) (lf 5839151123) (lf 16846332141)) (node (lf 1812127763) (lf 30239992635415) (lf 119311441764505) (lf 3244337)) (node (lf 3959644171) (lf 1679561) (lf 123709622460577) (lf 3391851)) (node (lf 819750800968704134) (lf 13758980237) (lf 1126029114627145898) (lf 126454307012636))) (node (node (lf 7453250302387237781643) (lf 62125695688721) (lf 14832804051) (lf 25636634718)) (node (lf 99516071190675) (lf 66524279136281) (lf 9150562459341049888920) (lf 3473729)) (node (lf 121508719730829) (lf 127008023109831) (lf 1612345848116068390) (lf 3506547)) (node (lf 1044931881915957384) (lf 114912858267791) (lf 1974385) (lf 113261912113206)))) (node (node (node (node (lf 2617319431) (lf 128657222615126) (lf 2617319431) (lf 2617319431)) (lf 1053944579064430763) (lf 62128917192721) (lf 203417436438578)) (node (lf 113811198713999) (lf 3691421747) (lf 119311441649815) (lf 3514795)) (node (lf 118207768879239) (lf 1126003273486385306) (lf 14832803997) (lf 3424599)) (node (lf 123156108116112) (lf 14564270217) (lf 132506789404841) (lf 83572547584016))) (node (node (lf 7305658333200028598407) (lf 12685025453) (lf 132505178546321) (lf 13872528070710125068344)) (node (lf 114910844559501) (lf 4094074901) (lf 66526426882121) (lf 3227941)) (node (lf 119307280507017) (lf 851282596235411612) (lf 53332287299617) (lf 3514795)) (node (lf 10847144907794660253702) (lf 128656552321162) (lf 1630362445917470794) (lf 117657945423896))) (node (node (lf 5033385995) (lf 96218744414351) (lf 117661972979858) (lf 16846266557)) (node (lf 10403094675) (lf 1396146124410372118) (lf 136903762043081) (lf 3473719)) (node (lf 85772310036618) (lf 1630279) (lf 1013431976446263456) (lf 3539307)) (node (lf 3288670247) (lf 15906611405) (lf 1639370194860736556) (lf 1425454))) (node (node (lf 95118293082253) (lf 7583703081) (lf 16443449557) (lf 8658034785)) (node (lf 117110136316053) (lf 8120639529) (lf 1558297154291384394) (lf 3178821)) (node (lf 8117414157133615939724) (lf 963883583378350214) (lf 127558852821190) (lf 3342709)) (node (lf 58827831877675) (lf 8191291231262545068174) (lf 13577380161132188991568) (lf 128655075131446)))) (node (node (node (node (lf 2617434119) (lf 128657893703776) (lf 2617434119) (lf 2617434119)) (lf 3288703019) (lf 114912858316945) (lf 8121131061)) (node (lf 927820697673220230) (lf 3959840787) (lf 8191327264458147414166) (lf 3293449)) (node (lf 819738705199775878) (lf 4094124085) (lf 794719) (lf 3211609)) (node (lf 1417385) (lf 5302231115) (lf 136905372803273) (lf 100065222246416))) (node (node (lf 110511187370119) (lf 15906218125) (lf 8855378520966094717072) (lf 16712106216)) (node (lf 6493974569610265067656) (lf 16443154611) (lf 53332287332377) (lf 3162407)) (node (lf 7969714099905612644488) (lf 3825606689) (lf 106390194929471083827036192) (lf 3342691)) (node (lf 127005338443943) (lf 6241755211) (lf 130307900334251) (lf 131951596797976))) (node (node (lf 11476770955) (lf 96768768655502) (lf 5973385299) (lf 15906611389)) (node (lf 14161207443) (lf 12282380438) (lf 123709622493337) (lf 3391803)) (node (lf 1286173) (lf 56630687948871) (lf 194620672491619) (lf 3285391)) (node (lf 7046832169) (lf 1695823) (lf 132507057873069) (lf 1753174))) (node (node (lf 918820095555379338) (lf 132503030849709) (lf 16443416725) (lf 1056865)) (node (lf 954862087519248530) (lf 32439015923739) (lf 1810525) (lf 3342661)) (node (lf 2214830105) (lf 5436416071) (lf 1908841) (lf 3449251)) (node (lf 58827831861259) (lf 999912930287337614) (lf 132507057856721) (lf 117660227125306)))) (node (node (node (node (lf 11208302727) (lf 131956831289446) (lf 11208302727) (lf 11208302727)) (lf 4094042157) (lf 132506252353743) (lf 136905641074869)) (node (lf 1187857) (lf 102816619585683) (lf 999917328870719638) (lf 3162391)) (node (lf 31337759301653) (lf 11658617006051033448476) (lf 6376054863) (lf 3473755)) (node (lf 1368103) (lf 58829174300683) (lf 1117024664621465800) (lf 128652524994576))) (node (node (lf 110512261243017) (lf 26941189316623) (lf 5839167571) (lf 136905574121688)) (node (lf 7674638256168252850312) (lf 1098981675319574676) (lf 103971162662587912732344344) (lf 3457327)) (node (lf 972865490711117960) (lf 1441222253529661472) (lf 123710025179345) (lf 3506535)) (node (lf 100617059360903) (lf 7315628109) (lf 1126029664987136202) (lf 102265050841116))) (node (node (lf 13624270987) (lf 3288719401) (lf 5973385237) (lf 137454792966332)) (node (lf 7748434236364146507923) (lf 3825655861) (lf 136904298930329) (lf 3277117)) (node (lf 86322065875085) (lf 118211393167559) (lf 57731273482279) (lf 3506545)) (node (lf 15637749927) (lf 12322848423588720590862) (lf 16175177901) (lf 1966192))) (node (node (lf 43433863553039) (lf 132503030833297) (lf 48934106587159) (lf 3227907)) (node (lf 47832447000599) (lf 1414162721943142426) (lf 53332555767837) (lf 3162443)) (node (lf 6509830169) (lf 14027399367) (lf 66527500755017) (lf 3416479)) (node (lf 129204361732267) (lf 53331750412361) (lf 132506990739664) (lf 131953878499386))))) (node (node (node (node (node (lf 1204363) (lf 131955220676686) (lf 1204363) (lf 1204363)) (lf 129204361715851) (lf 62128917192781) (lf 7852548147)) (node (lf 113809185431691) (lf 1080961229026295952) (lf 12617996332616565440534) (lf 3416479)) (node (lf 100615582834835) (lf 846779546229620890) (lf 15101305037) (lf 3244369)) (node (lf 123705863905425) (lf 15638077641) (lf 13282196226605859799080) (lf 3473791))) (node (node (lf 11208417415) (lf 12684992683) (lf 132505178579089) (lf 66527500640313)) (node (lf 97317584773263) (lf 4094107701) (lf 53332287348809) (lf 3522845)) (node (lf 84122774184073) (lf 12685107357) (lf 1843297) (lf 3375457)) (node (lf 56628540203047) (lf 129206375243915) (lf 59930565173323) (lf 100065759117336))) (node (node (lf 2885804043) (lf 97318524510375) (lf 679955) (lf 16846332125)) (node (lf 5570224147) (lf 1396146674501828646) (lf 123709622509769) (lf 3359031)) (node (lf 10404224881745549475850) (lf 1745097) (lf 1013431976714764496) (lf 3441003)) (node (lf 1035923583082487942) (lf 14832771277) (lf 1941613) (lf 128653330300956))) (node (node (lf 86321394720907) (lf 3288702993) (lf 16443416787) (lf 2056415)) (node (lf 117108257235091) (lf 3825639449) (lf 6241804363) (lf 3506497)) (node (lf 6936696433977169445004) (lf 118211393151111) (lf 1612345298024710182) (lf 3539315)) (node (lf 1400875) (lf 122609573945487) (lf 62129722695761) (lf 117659958689846)))) (node (node (node (node (lf 4764803079) (lf 131955757547606) (lf 4764803079) (lf 4764803079)) (lf 1053937981860438154) (lf 101553310987325458780586000) (lf 203416228479026)) (node (lf 113811198697611) (lf 3959857203) (lf 118211661586583) (lf 3547567)) (node (lf 118209782161559) (lf 9224218816401005428890) (lf 14832738461) (lf 3473751)) (node (lf 123156108083344) (lf 15638012041) (lf 136904835915977) (lf 85771570872336))) (node (node (lf 9740205152083657170950) (lf 11879686285) (lf 132506252353681) (lf 13872528070709319761976)) (node (lf 114909770817673) (lf 7852236853) (lf 48934106505241) (lf 3260709)) (node (lf 119307817394325) (lf 4094107697) (lf 106390194929471084095537232) (lf 3539297)) (node (lf 10847144912192706764806) (lf 128656686538890) (lf 1630362445917470762) (lf 123155503644696))) (node (node (lf 5033517067) (lf 792729753094504590) (lf 14228807826) (lf 16443613405)) (node (lf 12013707411) (lf 100617327796375) (lf 119311441666201) (lf 3506487)) (node (lf 102265051635858) (lf 47834058006599) (lf 1013430876934635680) (lf 3178861)) (node (lf 3825541159) (lf 14832738445) (lf 1639371844329504812) (lf 1490998))) (node (node (lf 112710479126669) (lf 7583703057) (lf 14564368533) (lf 1056889)) (node (lf 117110136348821) (lf 8120639513) (lf 1558297154291384346) (lf 3195205)) (node (lf 8117414155484147122316) (lf 1035941177416278150) (lf 127558852821158) (lf 3252619)) (node (lf 32438747488267) (lf 936862535504150670) (lf 13577380161132188991536) (lf 131953610063926)))) (node (node (node (node (lf 4764917767) (lf 131956428636256) (lf 4764917767) (lf 4764917767)) (lf 4094009387) (lf 123709085573321) (lf 1675405039931916340)) (node (lf 927837190414786698) (lf 102816619602099) (lf 999917878962176150) (lf 3211535)) (node (lf 963853893275631750) (lf 4094124077) (lf 6510338127) (lf 3359067)) (node (lf 1482921) (lf 7181279307) (lf 136905372803241) (lf 117657408552976))) (node (node (lf 92919001391241) (lf 8707709976289488486540) (lf 8855446076609772716176) (lf 16712106200)) (node (lf 7674566190327676371080) (lf 12685058197) (lf 66526963769417) (lf 3211559)) (node (lf 972865490711134356) (lf 1441184869865881632) (lf 123710025212121) (lf 3359079)) (node (lf 100616656707719) (lf 7315497035) (lf 138004616011947) (lf 136349643374616))) (node (node (lf 13624254603) (lf 96218677297294) (lf 7852433491) (lf 137455329968348)) (node (lf 12013756563) (lf 100617260679318) (lf 136903762026649) (lf 3440955)) (node (lf 85837127663781805736280084) (lf 47834057990151) (lf 1884387) (lf 3375473)) (node (lf 7046897705) (lf 44535523106831) (lf 15906726093) (lf 1835104))) (node (node (lf 918828891648401546) (lf 97318524493969) (lf 9003002018649834406036) (lf 3162371)) (node (lf 1237015) (lf 1414163272303001642) (lf 6510321749) (lf 3162439)) (node (lf 2214830097) (lf 7047028807) (lf 66528037642343) (lf 3539321)) (node (lf 10994736874783114616842) (lf 1712209) (lf 132507057856689) (lf 123157785346106)))) (node (node (node (node (lf 13355786375) (lf 136354877866086) (lf 13355786375) (lf 13355786375)) (lf 3288702989) (lf 123709085573265) (lf 16443416757)) (node (lf 26940249612303) (lf 100067639189650) (lf 1777753) (lf 3277079)) (node (lf 48930482233367) (lf 103916399665309) (lf 15101321431) (lf 3490139)) (node (lf 30239724216359) (lf 7181262859) (lf 1080992019110232232) (lf 131951059927056))) (node (node (lf 900812294115631238) (lf 1360113478899417126) (lf 696403) (lf 2056427)) (node (lf 7674638256168252833928) (lf 1499191) (lf 103972048106303450790821912) (lf 3506479)) (node (lf 1269787) (lf 1441222253261226016) (lf 123710025179297) (lf 3309929)) (node (lf 127005875364007) (lf 14027432139) (lf 1126029664987136170) (lf 113260167282716))) (node (node (lf 11476885643) (lf 62125695688745) (lf 7852499029) (lf 1126034063100707004)) (node (lf 1220629) (lf 3825655849) (lf 136903761928345) (lf 3350935)) (node (lf 121506572230797) (lf 127007486189767) (lf 57731273252903) (lf 3391859)) (node (lf 11879653513) (lf 12322848423038629232654) (lf 132507057627309) (lf 2031736))) (node (node (lf 43433863536651) (lf 132503030800529) (lf 47834326425623) (lf 3260675)) (node (lf 47832446984211) (lf 103916399648939) (lf 53332555702301) (lf 3359055)) (node (lf 6509830161) (lf 14564270279) (lf 66527500754985) (lf 3359103)) (node (lf 102815948431499) (lf 62127843434569) (lf 132506990739632) (lf 136351925076026))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e4e13782630f25 0x209e200851707b1 0xfc2414c3850695 0x1cda415c3f506fa) (w 0x12ec3d8482d8f02 0x20c63c086e0905f 0x1ba2419c41507e1 0x20bc40946e98d1e)) (q (w 0x1dd43b9482f903e 0x18ac41bc6e3106b 0x133c1a54839867e 0x1dcc3ba87289077) (w 0x18a23b9c62d0a6a 0x1dfc332483d8aee 0x1e043b846918d22 0x21063c08726907f))) (q (q (w 0x1c9c421c7810efd 0x211e29a88458cca 0x1e42369c7810da5 0x1cea424c7dd081a) (w 0x21362b3884b8d16 0x1994421c8430ee1 0x1aee41886ba909f 0x168a41fc83f0d8d)) (q (w 0x841f9485183ba 0xfcc1df882890a7 0x215e3c0875690ab 0x19942f988598efe) (w 0x105420d834a90b7 0x217e3b7875090bb 0x1bc2430c5cd0d5a 0x217e1a185cd10be)))) (q (q (q (w 0x95a34cc72d0d31 0x69c11f4863840a 0x219e0de82d890cb 0x98c19f48698216) (w 0x21b63c4866490d7 0x1f42437c34d07e5 0xb52438c7cd040a 0x43424d487381ee)) (q (w 0x144143823690eb 0x21de02d808f010e 0x66a42ac85507e9 0x14543eb487790ee) (w 0x21ee0f8824090f3 0x17ca43ec7cd0fa2 0x1d5c19f85350c4e 0xb1a43fc6e10e4e))) (q (q (w 0x15ac2d0488185c6 0xe941f548838702 0x180c1e485fe910b 0x97c2c185ee910f) (w 0xdf41c2849a84bf 0xac1b181c69113 0x1cde42b87369117 0x196242bc6671109)) (q (w 0x17f2442c2270456 0x1dbc378488d8ba2 0x22460df856e911f 0x16f2449c4d10c75) (w 0x10742a648958ba2 0x2266396872a912f 0x1d6c381489b8dce 0x2276214854c8e07))))) (q (q (q (q (w 0x1c1244fc6750fad 0x228e35f88a18e5a 0x1c5a344c6890d95 0x1c5e39386cb8f02) (w 0x1fda36ac77d0da9 0x1d5435748a58cea 0x38607081930d36 0x1acc1a186850de9)) (q (w 0x140c20b834a8d37 0x229e2a4854d0a0e 0x1992454c36507d5 0x10442a547858f0a) (w 0x136c26a834b0a0e 0xd2a455c521114e 0x20ea456c5070a06 0xa4c3e7483b898a))) (q (q (w 0x22c60df8250915f 0x1af2459c89b0679 0x1c0a748b58d16 0x10441a5414f82a2) (w 0x22de28d87d282a3 0x1b3a363c7810d8d 0x1dd438646cf8d1a 0x1c263c087088e1b)) (q (w 0x34408c48b98ee2 0x1af43ad87869177 0x1b0235ec2430cca 0x1c3438046c18d1e) (w 0x22fe0df82da917b 0x1f5c460c4a90fbd 0x1f9c25487f09187 0x134431b47e78fd2)))) (q (q (q (w 0x1fa41718818918b 0x23263768342918f 0x1a160c986850d65 0x1a1e343875f0c19) (w 0x19a2359c05904ad 0x17c18448cb8c82 0x21840c948cd8616 0x233e36a86c890c3)) (q (w 0x19a2468c29305f1 0x1e0437f48d38a42 0x235621488ac8dff 0x1c2c38cc77d0e31) (w 0x19bc3ef470b89de 0xd2c211854691af 0x18ec30c8595115a 0x19bc40848d98c6e))) (q (q (w 0x23761ee87d291b7 0x237e3eb866d0fbd 0x1c3a470c5db0c01 0x23962b288e39096) (w 0x2372473c08f07e5 0x1a3635f868d0e0a 0xfcc1f5805d0125 0x1c1615882d28127)) (q (w 0x1f52380c7750e01 0x6fc12b48dd8a32 0xfc41b8806311d3 0x1dfa475c08f07e6) (w 0x20c6332833d1062 0xc32476c5770ac9 0x1ace33382030d66 0x2052477c5530fb5)))))) (q (q (q (q (q (w 0xacc07a48f18aa6 0x23d6101825291e7 0xcac0b748f7811e 0x112424b48f98a1e) (w 0x77430148fb898a 0x17fc1c385a091fb 0xad415048ff8c02 0x1e2639687889203)) (q (w 0x240e083829d05a9 0x24161c2838b0c05 0x17cc483c68b0eb1 0x1842e185589213) (w 0x89c11985c29217 0xd1c1a48436921b 0x1d0e3c08742886f 0xcfa3c0c36907e5))) (q (q (w 0x1dd43b0490f84c2 0xfd41df83ac9223 0x16c05a491387e6 0x1a3c3b3491580aa) (w 0x245e1b3802c8ecf 0x24660f3828b0611 0xfca48dc7710c5d 0x1b8419d491d87ee)) (q (w 0x24863bc8676923f 0x248e0c980010d52 0x1d7a0f5c1eb03e6 0x7c412241f38efa) (w 0x24961c6803e8ebf 0xcf2493c2e31045 0x235dc2410d76 0xdc233bc6790cee)))) (q (q (q (w 0xa41f9467986fa 0xb2c41f862e9253 0xfd433c83f0907f 0x24ae11282108cf3) (w 0x1eda496c2930591 0xd2a497c2e105c6 0x1a3c36d49318832 0x1b6e0d385668d1f)) (q (w 0x1712499c68b0d99 0x171249ac05f00c2 0xcfa49bc05b00ba 0x15dc317493985c6) (w 0x24f62e885be9277 0x1a2e3ac868b0dc9 0x1d6630883130cb5 0x195a467c8cf058d))) (q (q (w 0xa4c307493f8ba2 0x250e23686209283 0x13d44a2c6110cb5 0x25263ad8748928f) (w 0xae432b46d98db2 0x8b4129494b8cba 0x764129494d844e 0xb1c499873a929f)) (q (w 0xae4310473b8ace 0x16c2499c65d0cae 0x1b6417d495183e2 0x254e2e386568db3) (w 0x1b243a2c77d0e89 0x64621081908efb 0x178a4aac41907e5 0x171c32e45f98bf2))))) (q (q (q (q (w 0x1d843ba874692af 0x256634782f68ec3 0x19724adc58b0bf9 0x15d42b0495d88e2) (w 0x1bf63bc86fc92bf 0x9524b0c41d0a8d 0x15d4317496384b2 0xe040f249658c06)) (q (w 0x9843cf49678706 0x8e413187e18fc2 0x1f863c987e092d3 0xdba49dc6631275) (w 0x25ae24e849706fe 0x25b6263835d0935 0xfd23bac7750e71 0x11ac1a5496f86ca))) (q (q (w 0x1b443b3860e92e3 0x18040f085a08ecf 0x11b41a549738bfa 0x25de03083ac92eb) (w 0x25e626084c70695 0xd2a4bdc3670939 0xa2c16d497d89b2 0x258e4b185f292ff)) (q (w 0xa1614381950509 0x113a143c5750c75 0x105c0a8498188ca 0x261632185bc9307) (w 0x1bb24c3c7570be1 0x1bb61a180011242 0x248624b84650a91 0xd2a4c4c0d9089d)))) (q (q (q (w 0x118c227498b8852 0x9424e849b131b 0x15341e38548931f 0x1a6e34d81929323) (w 0x264e2a583850a91 0xdc24cac46d0cad 0xdfc1b6496792ce 0x22ce4598530932f)) (q (w 0x1d724ccc40d0a69 0x20ec43a475d8e5a 0xf1c1e780b890eb 0x266e14c82d4879f) (w 0x210e33288430c59 0x1e0a4cec8450a61 0x1994276899f8e32 0xe541cd86ec9343))) (q (q (w 0xe1c1be85709347 0x15240c28434934b 0x269e1a483470a8e 0xbd62d982f50c1d) (w 0x1c1a4d4c5890c05 0x103e2078343111e 0x1116222843b0dd9 0x1c1e26d84d50695)) (q (w 0x964447c5750c05 0x26ae177833f0c5e 0x262a4bec4d312f9 0x1d6c38e498b8846) (w 0x1c762d984ed0e92 0x6d400481fb0335 0x177c1a547498382 0xc223adc9050bfe))))))) (q (q (q (q (q (q (w 0x12724d6c2b50572 0x95a4d7c52306ca 0x8c049494f929e 0x1641f849b187e6) (w 0x1c5c29849b380c2 0x175c2de49b589de 0x1d7439549b78746 0x1b3e36787108e57)) (q (w 0x10042f6475d8592 0x26ee27d899c9373 0x26f60dc858d0add 0x71a4dfc3fd0a69) (w 0x1e2438849c183b2 0x1e0c33247898cca 0x270e0db82d88f07 0x4ca37ac6f50685))) (q (q (w 0x17d431949c58062 0x1dfc420852e938f 0x17b439b85608eff 0x1c4639687108e6f) (w 0xbf4420c68f0f15 0x1bac36849c98cca 0x1994164878b0da3 0x27361fb85ec9397)) (q (w 0x273e2498029092d 0xfaa4e8c17d1339 0xfd24e9c3f1004a 0x10744e949d58052) (w 0x273c1b7849293af 0xfac4e98370939f 0x276e20085f093b3 0x2776291837107dd)))) (q (q (q (w 0x151a4efc4c90c6d 0x213c41e49e18992 0xb5401381c6909f 0x216433249e385a6) (w 0x27962bb856090b3 0x18ea4f3c0d505a9 0x6e42b749e98b22 0x1bc41a149eb8b22)) (q (w 0x15bc015836c8de3 0xda42b949ed8ada 0x15b4428857293df 0x27c62c4863290a3) (w 0x170a4f9c02307e5 0x27624fac1e70726 0x7742cf49f78746 0x1bce379834293f3))) (q (q (w 0x15842b381d10b0d 0x27ee26489ce83a3 0x1c7a3bfc77f0cc9 0x2104332471f8e5a) (w 0x210607584768e5b 0x16fc2de80630755 0x1cb639682f893fb 0x13ba380c7010e71)) (q (w 0x153239cc665133e 0xf624cfc54b08d6 0x14844b049ff86aa 0x28061b2849292c3) (w 0xcfa501c5890bf9 0x9c1694a0585c2 0x33c4794a0785aa 0x22a629188a891e7))))) (q (q (q (q (w 0x20f24f0c51f13c1 0x42447d483d8cd6 0x23e603988f891f7 0x25b24bdc52312f5) (w 0x14844eb496d8a3e 0x270e08589c293af 0x229a12fc66b04bd 0x19c44cc48a78a42)) (q (w 0x269e28289a69333 0x26d2459c6751165 0x19bc43f49b58a2a 0x1a06340800090ff) (w 0x2341c6830001 0x19f4000467b8cf6 0x633f80008cfb 0x64a33fc6a90325))) (q (q (w 0x1ab40c946a98d56 0x1ab635781928d57 0xd0a0c9c6b10325 0x1e2c33243438dde) (w 0x19963c386648d5f 0x1cc2353c6eb0d4d 0x1de437b46b18ef2 0x1a763bc869c8dd7)) (q (w 0x19ea35ac7790d69 0x1dec354467b8ef6 0xd0e3bd83428d53 0x1aaa33ec76f0cf9) (w 0x1dbc37846ab8ede 0x63aa80008ddf 0x1a52356c7550d59 0x1c9437d46958e4a)))) (q (q (q (w 0x1a0639286808de3 0x1a0a379c7250de5 0x77444146838dbe 0x17e61e485f88dbf) (w 0x242a37bc00311d5 0xe644ff46fb80be 0x1cc618c833a8e4b 0x1a6a3aac3cd0c01)) (q (w 0x1b822bec57d0afe 0x21642f8476f8d22 0x18b445c84828ef3 0x1e1e2ed89728ef7) (w 0xfac3c5c05d0759 0x8cc2f1488387e6 0xd3c37648b98cb6 0x160434d434f86ae))) (q (q (w 0x1bb63b7833e86af 0x1cd2226c0d50899 0x6142a548eb8d06 0x27fe28484251217) (w 0x18ba504c6e10679 0x15d4505c33f106e 0x283630085fd04b2 0x283e08881130011)) (q (w 0x268a508c1d905a5 0x3f43bd4447888e 0x13b438f873c8ef7 0x1cf61cc83550ac2) (w 0xfca4d1c76f0675 0x284e02e800306e2 0x285e4ec8a15875a 0x196a50cc4430e71)))))) (q (q (q (q (q (w 0x8c0044a1b864e 0x1dee172877a943b 0x1cfa50fc6110c11 0x1a0c3a0473f8de6) (w 0x288e2e889fc9443 0x1c3a475c8eb0aa9 0x154c24085ad1292 0x2896221839906aa)) (q (w 0x186445cc8b90cad 0x28a630c8656944f 0x17ca515c6110c6d 0x279a345c33f0d16) (w 0xae432e49e781b6 0x5b406680f2945b 0x15d42fe4a2f82e2 0x26861cc89a09463))) (q (q (w 0x1dfa519c1791165 0x143c1a5477f8802 0x28de32e8a358a1a 0x265251cc6850ea5) (w 0x28ee499899588d6 0xcea51ec2f509e5 0x3542274a3f82fa 0x15b2520c49b0926)) (q (w 0x15443054a438b16 0x291e3218668948b 0x17f2524c3630ad9 0x17fa525c38106fa) (w 0x126a526c601070e 0xed41ec4a4f821e 0xbb40c94a518772 0x2956194819a94a7)))) (q (q (q (w 0x2da52bc7330aa9 0xed42d64a59878a 0x1a143a04a5b877a 0x79601b81e494bb) (w 0x15ba52fc39307b5 0x83a530c5730702 0x1582531c311064a 0xc645194a319462)) (q (w 0x29961b5849a9467 0xc4418682b1053d 0xe141c5888c94cf 0x29ae370833e94d3) (w 0x824536c14b0619 0x29c6084800894df 0x262c2a54a73821a 0x29de1aa848094eb))) (q (q (w 0x152253cc2010619 0x29ee28f8a750982 0x29f61a3837d1481 0xd8e1a383631481) (w 0x155a53fc6111085 0x174444689fd0b16 0x32c07a4a818c7e 0xcea541c13b027a)) (q (w 0x7da3acc8430eb2 0x14ca0fbc6ab0d72 0x211620086b9908a 0x15bc2b6802b0389) (w 0x2a1e24f8636950b 0xd2a544c5d30b79 0x130c1a54a8b8b2a 0x163c2b64a8d899a))))) (q (q (q (q (w 0x29262c78a48951f 0x2a462b6837f13d9 0x2a4e26f84d70695 0x18ea54ac49f1339) (w 0xf1c4144a978b12 0x165431d482988d6 0x1764486865c9533 0x2a6e2eb834a921b)) (q (w 0x18ec24d856b05b1 0x186c31a4a9d821e 0x1764192865c953f 0x2a8e190865a9543) (w 0x35c14f4aa58c36 0xc24554c30d154f 0x1e1448886089557 0x2abe2ba856c955b))) (q (q (w 0xb64233856b0931 0x2ac6087863b0c6e 0x18fc2ec832b0cb9 0x2ad631f86689567) (w 0x4ea55bc5970c75 0x8941404ab9806e 0xefc1e089e09577 0x2afe2a889fc957b)) (q (w 0x2232560c59b0335 0xcac0cd4ac39316 0x147c5204ac58652 0x10fe21f8446958f) (w 0x1e24223c44314ed 0x29de48887848f13 0x196a564c27d0c09 0x1b405a4acb8466)))) (q (q (q (w 0x2b3e2ee8658959b 0x15b2568c6110c69 0xdfc4ec4ad386ca 0xe8c1a54ad587d6) (w 0x2b662a9856095af 0x1b0e13886a90d85 0x214e1b388530935 0xd2c56dc6190c6d)) (q (w 0x2b7e233834a95bb 0x22c570c0870011 0x232437e83a095c7 0x1bf630c834a8743) (w 0x1754572c27d0c01 0x289e513834a95cf 0xc2a514ca290695 0xae41854ae981a6))) (q (q (w 0x5c1ad4aeb856a 0x24ca576c4830902 0x18fc1a58aef8bae 0x2bce31f893e95e3) (w 0x2bd61a3835d1481 0x138257bc05b07e1 0x2be62e88a69132a 0x372544c3a31511)) (q (w 0xd0c37c40e781ce 0x2bf61a3851095f7 0x9a6134826d0d09 0x15fe2bf81a30ac5) (w 0xfaa57fc3c112e1 0xe8c4194b018702 0x22a41e185fc9067 0xfaa581c4130b12)))))))) (q (q (q (q (q (q (q (w 0x104c4984b058746 0x27de1a289f69263 0x174453489950695 0x22a43c583f2960f) (w 0xd24270478b86ca 0xd744414b09868a 0x7d60fa85b29617 0x15c24f7c1c313dd)) (q (w 0x2802586c1c306d2 0xd94291849b01aa 0x36406889ae961f 0x15b41c58850935f) (w 0x2c4e38887649623 0x2c561a485db1265 0x2a3a58bc5dd0335 0xfdc4234b1986be))) (q (q (w 0x2c760ec81c49637 0x1a1258fc3c90695 0xd242f14b2185d2 0x18bc2f5833e9647) (w 0x226441a86e10a6a 0x2c9643687850d22 0x120a395c72b0be5 0x110c2404b278886)) (q (w 0x2bc64568af09653 0x220a595c28b05a5 0x2cb61a2837f14d2 0x196a597c61b0c6d) (w 0x20a43194b318c36 0x22b259ac6571667 0x2cde2a6854b09b2 0xbea59cc5d70cad)))) (q (q (q (w 0xf342fe42fb8d1e 0x10444be4b3b8696 0x2cfe14a8676967b 0x195c5a0c6310bf9) (w 0x8c432c4b438bb6 0x2d1e0a084ee968b 0x2d2601380d50011 0xc325a5c3670935)) (q (w 0x30c0704b4d8406 0x87c091845d0552 0x5640ab84ef03a6 0x1a9c365833b067a) (w 0xc6439787270dd2 0x3860f382408187 0x1fc2091c4cb0935 0x814188415985de))) (q (q (w 0xaa62bb8908843f 0xd9c24d846310a9 0x12ec4ce445d92f6 0x1424282834a9213) (w 0xcea5a8c547169f 0x23825a9c31505ce 0xac418848e1884e 0xc645044b55861a)) (q (w 0x92c58e4a098d22 0x13ec4da4b1d8046 0x2d66044825496af 0xc325adc27b04a5) (w 0x94a5aec643040a 0x23c1fa4b5f84ea 0x253c0e4825696c3 0x2d96158865a96c7))))) (q (q (q (q (w 0x1c2e59484430e15 0x24ae12a892b04ad 0x9525b3c6410cb9 0x118c2264b6984f6) (w 0x16fc1e183aa889b 0x107c2a54b6b8b8a 0xc9c0a4816a96db 0x98c2bb8a0a96df)) (q (w 0x5b406681709417 0x2dce0ee81c896e3 0xc225bac1b504a1 0x18025bbc30d01ae) (w 0x13443d74b79845a 0x95a5bdc2e1118e 0x15642b94b7d833a 0xd9c04583ec96ff))) (q (q (w 0x28c64258a3087db 0x182a5c0c5130cd1 0x171c2f84b838526 0x124c5a4849a970b) (w 0x1b6636c85b29693 0x2e1e0ca827511fd 0x225c4c3bf0865 0x10dc5204b8b81a6)) (q (w 0x2e3e0df82d8971b 0x15b42b981dd0389 0x2e4614982c6838b 0x2e4e18c81770679) (w 0x1fa25cac0e3026d 0x118c24d4b7b96f6 0x1e625cbc36712f6 0x98c13088170842)))) (q (q (q (w 0x2e6e2a885b29733 0x15ca467c8cf05f1 0xe0c09a4b9d86ca 0x7161b281c4973f) (w 0x65c5d0c2a105a9 0x248a5d1c2d9038e 0x18320d4c1a90342 0x155c2e04ba58526)) (q (w 0xd6657d8358974f 0x281257dc6c1047d 0xe0424d4a0584c6 0x8ec17b4ba98716) (w 0x942b94bab858e 0x22245854bad8046 0x298c1854889868a 0x2c2e0ce8b2a94c7))) (q (q (w 0x1b04347823f05ee 0x25561b089549657 0x223a5d7c5890add 0x2ec6314888f87ee) (w 0x19725d9c6410cad 0x2cf459b4bb58bc2 0xd7e1af88ac976f 0x2a125dcc36916fd)) (q (w 0x6744bf4bbb8ab2 0x2ef62b581c692ff 0xdc24afc95f0c65 0xac41504bbf8702) (w 0x2f0e1bf83709783 0x17f25e2c5530c15 0xf0c2e24bc78b2a 0x1f43c84bc98b7e)))))) (q (q (q (q (q (w 0xd541ee4bcb8fa6 0x2f3e20285f2979b 0x26e25e8c5d50b7d 0x256435749b98ce2) (w 0x94402c8a1c92b3 0xa7c1834a1d84a6 0xc345bb8a1c97a7 0x18825ebc1f917ab)) (q (w 0x19745ecc65908e2 0xc44113830a97b7 0x2f7e1b4802c97bb 0x2a825f0ca6106d9) (w 0xc942ec863f17b2 0x2f8e1a6857297b3 0x18825f2c3251555 0x7f4495495d92ba))) (q (q (w 0x17745c34be784ae 0x2fae2ec85be97d3 0x113a5f6c63f03fa 0x263424d836f068e) (w 0x2fc64c5860297df 0x1ef25f9c0db0541 0x17fa5fac7f709f6 0xe641ec4bf78ba2)) (q (w 0x2fee0de82da97f3 0x18325fec64316d5 0x190c1074bff9222 0x300e2a987ea9803) (w 0x2d405e83cb00f1 0x301e1e685e2980b 0x17125fec20517f9 0x301c32d4c09840a)))) (q (q (q (w 0x952605c659180f 0x2d62606cbad0382 0x240cd81b38366 0x22607c1f90406) (w 0x94c608c089010a 0x170c3ed4c0f981e 0x9041ed81e70732 0xd2a609c7cd00fa)) (q (w 0x95260ac4250856 0x305e5c58021004e 0x66a60cc2d905a6 0x144260dc27904ea) (w 0x11c451a83c7115a 0x199c32e8885183b 0x2f4260fc2270456 0xe2c4fc4c2183fa))) (q (q (w 0xba4fcc6350c6e 0x64a006c37b001a 0x28c10c800d0d2a 0x113c24c400d8142) (w 0x8661a484328143 0x1a5637088790d21 0xae44d6805f0615 0x14ca611c667056a)) (q (w 0x16c1084c258802 0x15dc2f74c2784aa 0x66a615c2631853 0x4d2616c27d04fe) (w 0x22f41ec4c2f8072 0x7640cd48bd8902 0x30c62fe86030bba 0xba619c6eb0cfd))))) (q (q (q (q (w 0x14d41ee837b001e 0x48a007c4030146 0x28b449f402f8a3e 0x307432e40a38ba2) (w 0x16242ff41238cb2 0x1bfc52f8c1286f7 0x14cc39787270d82 0x1f345e5817f0cea)) (q (w 0x21e41fb825904ea 0x10643e984290fae 0x13d4526842d0f22 0x293237fc5dd0cba) (w 0x1bfe2ee86ff045a 0x1aec0f8890d0fb5 0x10cc5c48675078e 0xc943e883130fae))) (q (q (w 0x2f2c19587b902ee 0x1bfc091879104c2 0x22dc34844338bba 0x186446b8b930dc2) (w 0x10cc456898b0cae 0x1e4419287d104c2 0x1bfc091832b0f72 0x15a412844338bba)) (q (w 0x8b42ff822717a2 0x262c30c8b870246 0x1f3437f88ad0cae 0xf6a35dc5dd0866) (w 0x146c1cc886d1142 0x243403d8252921b 0x186446b86bb0fb6 0xfdc456898b0cae)))) (q (q (q (w 0x10cc3e687d3044e 0x177437f8123045a 0x226427d85328867 0x1f5c33a86bb90da) (w 0x5dc1fb843310f2 0x48c19587b90f22 0x2672219c5dd0dfe 0x13ec0a085330186)) (q (w 0x21e43eb8675127f 0x1e440bb8433083a 0x1f4419587b907ee 0x177437f8123064a) (w 0x19d40bc893e8867 0x10cc21788790fae 0xc9419587d10f72 0x17741fb86ff0246))) (q (q (w 0x186c19086588867 0x244430746ff8c82 0x110c14586750f0a 0x18da49fc8ef057a) (w 0x149c2888a2d88d6 0x22b43eb4a5f82aa 0x165451a87b914be 0x2a941e6861b0c06)) (q (w 0x2cca52fc6ff0c82 0x19d44e84b338bea 0x2a7a4e8c52710f2 0x2ccc52f8b898bee) (w 0x190430d8aa50dfe 0x2cce33a884694bf 0x20a431a864f0bf9 0x18f25c9c597156e))))))) (q (q (q (q (q (q (w 0x262c2a34c138c32 0x30d62cb8634983b 0x118415683b90d35 0x49429a8531043a) (w 0x1a84393833b067e 0x3f40be86910dc2 0x1f543d2837305c2 0x176c5468a930696)) (q (w 0x19d42938879093e 0x149c34a42ad8f9e 0xcf412c85fe88c3 0xc9c3dc817908c2) (w 0x1904156865d0626 0x2c6c30242ad8cea 0x1ee40bc833d04b2 0x190432e8313064e))) (q (q (w 0x1a5633a852710f2 0x182a58dc9050695 0x1f6414588ef14ee 0x2c6c0ec856f05a6) (w 0x165c2e885db0ab2 0x29dc230869494ef 0x18442938879093e 0x30d430c82ad0cea)) (q (w 0xab60e585971726 0x1f5c4be84231685 0x18ec3208b93055a 0xab652f819b0b2e) (w 0x3072230c68d0485 0x110c307468d8c32 0x297e597819a8d2b 0xe4c36c4a77956e)))) (q (q (q (w 0x2ac3e683d303e2 0x1ee40c4814104f6 0xc4c1948a750c02 0x19843ed88ef0cce) (w 0x108c2ed8af30cae 0x25f426e84d3115a 0x19d40bc899c8157 0x198419487b909f6)) (q (w 0x24fe326893e8db3 0x7b417583530d35 0x212c2d7833b0ac2 0x26741dc87450dc2) (w 0x211c3c186910cca 0x23bc3dc81750cea 0x24fc32d83130652 0x1f543d2845308de))) (q (q (w 0x176c5468a930696 0x15d424f86d90b8e 0x2ac3eb88790546 0x18c457987db0b2a) (w 0x28ca36cc5890fb2 0x21e424f860104b2 0xd2c2ed87b90fae 0x13d451a882908d6)) (q (w 0x66c3ec80ab0db2 0x165c2ca85890c62 0x2ae53b82ad0fa2 0x2ac54f8b930335) (w 0x17f432286348db3 0x1e0c3a285ae927f 0x1f34477867503e2 0x306c3ec88790fae))))) (q (q (q (q (w 0x30c42b7897d0b8e 0x15645a185fd0c06 0x1f4444687db127e 0x1f5c0bf8b32927f) (w 0x1864498898b116e 0x127c61687910c6a 0x18d2519c93f07ee 0x17fc2ed834b0c32)) (q (w 0xab449f83851466 0x2a7c36c80ab14ee 0x23bc3ec40ab8156 0x1b661cc84f0855b) (w 0x27ea49fc42d0695 0x141b749fb8a3e 0x16ba519c44f1482 0x228c1214a7783e2))) (q (q (w 0x1dee258877a9637 0x1802599c4f50cb9 0x163c1a54b938866 0x30c603081529837) (w 0x148420f808d07e1 0x30de4ee83f0986b 0x12a461cc63b0fbd 0xcac3304c3b893e)) (q (w 0xb843764c3d946a 0x199261fc17d0cea 0x168a426c553109a 0x12c43d74c41870e) (w 0x12ac40c4c438952 0x1eb2621cc430f6e 0x1e92622c80b0976 0xad45f94c478976)))) (q (q (q (w 0x167c2fd825297e7 0xd2421a4c49870e 0x31144084c4b868e 0xad416948119886) (w 0x311608880089887 0x31362498381139d 0x113a627c05b04a1 0x34c1504c5188ce)) (q (w 0x1982629c2d905a6 0x31561a485030bc6 0x1f7c62bc4a90fa9 0x316e08787d498b3) (w 0x1da627cc4f04a9 0x5c432e805307a2 0x1c1c44e4c5d82d6 0x27d43ed4c5f868a))) (q (q (w 0x100c43e824107b6 0x1f343c887d31796 0x183a4fac52710f2 0x2c4e2218b271626) (w 0x31860f081dd04a9 0x31265df8c4907e5 0x318e1a283ad1055 0x1de6339826f0ef1)) (q (w 0x31963c8817f0fad 0x1d5c27a89570be1 0x255e20086910efe 0x1e2633c5d70cb9) (w 0x18741a54c6980ae 0x31ae4bc854c8c3b 0xd2a636c0e90279 0x8c42fc4c6f8c3e)))))) (q (q (q (q (q (w 0x1136244844c8bf3 0x2a92638c0d91301 0x148c4b74aa58c82 0x28062918a0092df) (w 0x2a82537c64314dd 0x148c1f64aa18c7e 0x31ce20c8bc687db 0x2c9a5cbc523172d)) (q (w 0x18fc0514b278a32 0x2fee0898bfa8147 0x29f2392c51b0e49 0x146c2234a7d870a) (w 0x214e2918852888f 0x2cb257ac52315e9 0x19c46124b2d870a 0x2f660cc8bd8984b))) (q (q (w 0x28fa615c66b1855 0x18fc57c4a3f8cea 0x1e2e291878a95f3 0x1e22583c63f160d) (w 0x148c44447898a36 0x213e335884e9113 0x2ac23bfc6710efd 0x147445e4ab18986)) (q (w 0x1cf628e873c917b 0x26aa506c66f1419 0x145c00749ab8cde 0x255e28b8956801f) (w 0x25e04b80030131 0x2bd204cc5191651 0x145c6124b29899a 0x28163398a04984b)))) (q (q (q (w 0x26823bfc5170efd 0xd1454049a18a36 0x1c2e28c870a9503 0x289222ec52308b9) (w 0x19cc5054a258a3a 0x31264a78c489417 0x255a061c1410185 0x8ac2f149578ce2)) (q (w 0x1c26384809898eb 0x158a63bc2230d35 0x172434d4c798aa6 0x18c115821098f7) (w 0x67412a4c7d8b72 0xefc1d54c7f80f6 0xa8400281c69903 0x32160fe85589907))) (q (q (w 0x321e0df81b111fd 0x2f02644c1bf13f1 0x2f0616c82d301a6 0x2872645cc8905b1) (w 0x29842d14c8d80be 0x8a405d45a38ade 0x324627d87b8991f 0x82a649c1b918a5)) (q (w 0x82e2df85bd00c6 0x18d22c2ca5d0b09 0x23c0044a5d8572 0x1f5264bc091192b) (w 0x2f842b94c99964e 0xc1d4867897c3 0x1c2638487269937 0x16ca405cb271015))))) (q (q (q (q (w 0x13ec3854c9d8732 0x190c1028bd48e17 0x2e4e2ee8b92993f 0x252650c0050299) (w 0x328e12a8c4f0042 0x1e2652c1fd04a1 0x23405c4ca787a2 0x32ae0d882d09953)) (q (w 0x3441838c010615 0x43c16a4c01800e 0x32be62d87a4995b 0x19725edc64117b5) (w 0x25745674cb18bba 0x8ac1844cb38bba 0x32de14b819a996b 0x53236ec6ad0db9))) (q (q (w 0x32e65bb830d00c2 0x2c062cf83871601 0x155a65dc5770c55 0xa5c1834cbd91d2) (w 0x22412b4cbf863e 0x330e01482d89983 0x6dc662ccb705a9 0x9a437a4cc7804e)) (q (w 0x332e1cc87da9993 0x182a666c6410cb1 0x25746664ccf91de 0x5240a5800899a3) (w 0x2c9a66ac7b919a7 0xc940cd4cd78962 0x2fee5fd8c4499b3 0x532603cc071999)))) (q (q (q (w 0x19046034cdb8a16 0x33445918620980f 0x28b2591cc070c82 0xab43054a2d8c32) (w 0x8c01082d899bb 0xe1c1c2863a99bf 0x338e26e811699c3 0x6f412b4ce58992)) (q (w 0x32fe0a58cbe99cf 0x218a674c0d105a9 0x43c3d24ceb926e 0x1cf6221873c99db) (w 0xb52677c711164d 0x6fc1694cf18222 0xb640dc8cb699e7 0xa5c5914cf585aa))) (q (q (w 0x33e61aa87d299ef 0xb9425880fd107d 0x1904190830a907f 0x21b445083de99f7) (w 0x33fe0d882d899fb 0x1f92680c1f916ed 0xb4a681c803034e 0x154c39e4d058532)) (q (w 0x29dc3b0860a8e7b 0x18fc49e47618aa6 0x1d861498760927b 0x2a12683c6410611) (w 0x15d45684d098b12 0x29dc3be82c695a3 0x1df61498553034e 0x161c1db84570e7d))))))))) (q (q (q (q (q (q (q (q (w 0x183c305837703aa 0x8fc2b185670b66 0x22d42a981f10efa 0x7cc36689491096) (w 0x69c14982c70d92 0x1f8c0f887ec8d93 0x1cfe33686b88d9b 0x1fdc3d4866d1211)) (q (w 0x19b4423477d90f2 0x8c10882529213 0x5043dc4d0b8006 0x90445183da9a1b) (w 0x118645b84609147 0x69c57dcafb0d5d 0x1fc40d3881e9a1f 0x344e21086029a23))) (q (q (w 0xcf25f5c20117d5 0xaac0c94d1584c6 0x186c46f42ab839e 0x308c60080089a2f) (w 0xb5401382b90332 0x202a15cc2b505a6 0x110c5d24c018e22 0x2a1e3088a86974b)) (q (w 0xf6c1aa83991035 0x69c40d4d1987ba 0x346e121887b0fda 0x3476339866f1049) (w 0x2ec05b81df0505 0x1bb617186ec83bf 0x66a51fc2ef147d 0x26fa68fc27304ee)))) (q (q (q (w 0x42c16c49bf896e 0x1bd2691c1c31a43 0x440d74d258b02 0x6b20d7c23f0482) (w 0x86c2e64d27802a 0x34a62f985ef080e 0x59a695c1490011 0x5241854d2d80ce)) (q (w 0x19fc35a81ae9a5f 0xc94190819a835f 0x34ce04587809a63 0x94a42fc3bd10bd) (w 0x34146294d35840e 0x23d604288f49a0b 0x94a69bc9490b5d 0x2eb45f04d39811e))) (q (q (w 0x2440de8254975b 0x34f636882c69a77 0x18da69fc5890c69 0x10bc3004d4189ba) (w 0xbee17d86ae9a87 0x15326a2c3a30b85 0x2f3a6a3c521083e 0x6741274d4984de)) (q (w 0x353660a854c9a97 0x2fda6a7c4110e0d 0x293451a4d518b1a 0x2cca6a9c5dd0cba) (w 0x38c08c4d558b8e 0x33226abc13b027a 0x8c5b94d59880e 0x356e4c1854696e7))))) (q (q (q (q (w 0x185a6aec4fb168d 0x1ad433f4d5f88ae 0x358e549863a9ac3 0x30542a74d658b2e) (w 0x15226b3c4dd0c32 0x5c26b4ca7509a6 0x135460a4d6b88de 0x1cb26b6c5490a96)) (q (w 0x19d44224d6f8526 0x1b8436988d0908b 0x32ee3358cba8da7 0x161a6b8c40d0d71) (w 0x161e2b1856706ee 0xd2a6b9c5751a25 0x35d63008905079a 0x2e0e2a886111705))) (q (q (w 0x14ba44bc521112d 0x7c44ac4d77896e 0x35e64be854c92b3 0x35ee28285091306) (w 0x152c2a6850912f9 0x35fe30c89309afb 0x357e3058d5f0c1d 0x1a14358876d0aaa)) (q (w 0x50c34046b18cfe 0x17443004d81828a 0x242e217890a9b07 0x180a6bac46b1ae9) (w 0x22b42a44d85883a 0xd0c38a84be9b0f 0x89411885c2897f 0x180c2ef8a8a9b13)))) (q (q (q (w 0x109c49f4a8b8c02 0x2ea6c5ca8b127f 0x313c60b4d8d80da 0x305e0df8b8f05a6) (w 0x183a60ccc4f1831 0x29340914d8f8aa6 0x13d44ce4d918c02 0x365608380089b27)) (q (w 0x18da6cbca350a21 0x2a7c30d859f0716 0x366e3b7886a9b33 0x15926cec42d12b5) (w 0x28e42e74d9f833a 0x36861db85ce9473 0x368e2c5842d0c05 0x20c26d2c2631061))) (q (q (w 0x1db46af4da78626 0x36a60d48685052a 0x36ae51a842d1501 0x28da42dc57710b5) (w 0x137c31d4dad9b3a 0x1d142d94daf8b1e 0x314a6d8c5530f06 0x16641a54db38362)) (q (w 0x25461cc89509b6b 0x36de45685391501 0x15226dcc19d18a5 0x61c6b64dbb92fa) (w 0x36f617187ba9adb 0x66a6dfc01d0271 0x24e26e0c31f0646 0x110c3064dc384c2)))))) (q (q (q (q (q (w 0x371e0de8c189b8b 0x199c536c20314d9 0x372e2c68d129b93 0x14926d3cda70615) (w 0x9543e64dcd811a 0x1ec0ce823d1b9f 0xd341f74dd184b2 0xb7c135833e9ba7)) (q (w 0xc7636e831c9bab 0x4e236ec08f129d 0x814660494f806e 0x375e54986369983) (w 0xd2c6ecc59b0c75 0x8cc116837a9bb7 0x286609f8a189bbb 0x18326efc09104ad))) (q (q (w 0x1c444888483150e 0x3786221886d0f0a 0x66a01fc38f007d 0x35c43ee4c239846) (w 0x233633388cc9ae3 0xc2a6f1c5910ae1 0x586333816102b6 0x243a329c6530c6d)) (q (w 0x138a6f2c6910dc2 0x18dc31a846b0716 0x165c13f86029bcf 0x9cc1294de98842) (w 0x1e9a6f6c1f91bd7 0x1e920acc92f02b2 0x11f45ff47a781fa 0x6c412a4bff8f0a)))) (q (q (q (w 0x2a9414f4def84ee 0x37126f8c14902b6 0x18446f9c78303e6 0x37de5978aa69beb) (w 0x83c0b785d700ed 0xa7c115800701c6 0x30ea6fcc6670cba 0x2e4c6b84c3b8b36)) (q (w 0x28d461d819b044a 0xc346fc84f50f22 0x5cc33383270302 0x4e261dc49f165e) (w 0x186414f88f301a6 0x35c659780370c6e 0x22143088bff1bc1 0xa2c333830d0336))) (q (q (w 0x2ffe6f88c3a910b 0x66c1928aa71109 0x2cbc5ff818d1ae2 0x1c2c3dc4885893e) (w 0x2a4c20a83ef069a 0x5340c68cb9010e 0xc0406b8df11bee 0x1c2e333813f060a)) (q (w 0x2a92553ca351bf1 0x2a9e26f8aa7146a 0x199c1158d930cb9 0x2cbc6b8819a97ff) (w 0x166c5ff819a9877 0x2cbc6fc8a350c76 0x2a9c3338327061a 0x199c1938181061a))))) (q (q (q (q (w 0x26ec3dc4aa782e6 0x22140b9870b154e 0x166c1a5470b8fae 0x175c5498dda910b) (w 0x8ac30c820f0336 0x2334552865d0cb6 0x199c19381610612 0x261656b898482c3)) (q (w 0x28663338a190615 0xc940558da50fb9 0x1ee427d8a190626 0x1c2c0b087d70f9a) (w 0x31cc51b416182e6 0x37d431b470b8bba 0x28d46fa865a9433 0x199c1458a1909be))) (q (q (w 0x23340044a37864e 0xc9c51b8aa7940e 0x261251bc1611206 0x175c54949859536) (w 0x13ec54a8a189537 0x5cc14587d70f72 0x33644664a37946e 0x18ec0ee800915af)) (q (w 0xb4c503812b165e 0x5844818a3705aa 0xd2c2ed865c8257 0x18ec30c8595146a) (w 0x4aa0b0c6670c6e 0x69c35e412b913e 0x148c09587d48d7b 0x333415a8cd08257)))) (q (q (q (w 0x18b44a38530946f 0x1b8c37388351132 0x12a41718dc317ff 0xc9c3e787df0f22) (w 0x237c0b986670302 0x1f7266cc7cd0256 0x21ac31782591ae6 0x1ca43748835067e)) (q (w 0xb8c27d85310e5e 0x1f3c3ef87b90952 0x1f340b98cd9031a 0x1832394c12b11be) (w 0x24444a2c4f5128a 0x12a42218785133a 0x5cc33383270fbe 0x35c61a6809899b3))) (q (q (w 0x1f7c3dc84a91375 0x237c0b9828b19b2 0xc9465a49bb8256 0x21cc5934cb58cce) (w 0x1f7c254886d0e22 0xc8415c8ccc99b3 0x26ec66c87288573 0x1f543eb812b11be)) (q (w 0x37e4185412b8a46 0x6641158aa88e53 0x233410749bb8cce 0x29e2554c6670612) (w 0x211a53cc667064a 0x4ac2924cd98802 0x364e1928cb09ae7 0x9843764ddb8cce))))))) (q (q (q (q (q (q (w 0x268e17189a29bc3 0x199c42189471339 0x37de2cc86029beb 0x2aaa4edc26313b5) (w 0x1cac6124df98cce 0x37ee131872b8802 0x1e426fec47511e5 0x5cc3e787df1bc2)) (q (w 0x85c0e7831c9bc3 0xcf41208243054e 0x1cbc37486c1121e 0x1e5420182610a66) (w 0xc7610b831c9bff 0x375419e824105ba 0x1cbc37486c1121e 0x1e4420182610a66))) (q (q (w 0x1f345e582f11bfe 0x199c394830c8e5f 0x22144494729864e 0x32d4554819b0bae) (w 0x197430c87291be2 0x1f4c39784f50cb6 0x2cbc0c68155064e 0x5cc3338d7309a2)) (q (w 0xba418e47298256 0x243c19e824105da 0x1f3218ec6e90d82 0x1f5c33a87291bc2) (w 0x1cbe4dd8cb48e53 0x66c08480cd129d 0x30ec466830b029a 0x30ee2688b2f0cce)))) (q (q (q (w 0x37ec27a872f0cb9 0x1cbe33388930aea 0x144630084270a21 0x2b3c2ee827d0c32) (w 0x1f726f0c6671bb6 0x1cbe61d8de10e5e 0x241c61dc2870be5 0x1004131833d0dca)) (q (w 0x66c44985970fba 0x1f4c3978313064a 0x5cc29284d1165e 0x1b963eb86750302) (w 0x13f627f84fd0de9 0x17746ed84710a21 0x13fe13e8667159e 0xcec37a831b0d09))) (q (q (w 0x1ba425984b707f2 0x37d439f825b04ba 0xb8c27d86ed0d5e 0x1f343e787df0f72) (w 0x268c3ef431b91be 0xc6c18985118f9e 0x1b943e987d711be 0x5cc3e687290302)) (q (w 0x36fc0e3431b8256 0x7742688ab101d6 0x1b96449810f05b2 0x222c2b581610b3d) (w 0x1b94193844f0932 0x224c0c682d903ba 0x4ac29284d1021e 0x2820b0c31b1206))))) (q (q (q (q (w 0xc40e38ab10ad6 0xb640ee8dfd0272 0x134408788930c6e 0x5840c08d73195a) (w 0x33420b0c31b1206 0x98418e42b98572 0x2f2c17887910d5e 0x5cc3ef87cd02aa)) (q (w 0x4ac0c6816111be 0x9fc47e82d8863b 0x6641928cb28dcb 0x10043ee86e5198a) (w 0x1ee427d873f07ee 0x199c3e987d70fbe 0x43c0b0812b02e6 0xc740c0831b1ae6))) (q (q (w 0x90400682428257 0x1ba436083151baa 0x1abc41888470d32 0x2aa006c26110da) (w 0x98c3ee81619726 0x1f4218dc66704b2 0xa2c396431d8256 0x1ae41898d548e53)) (q (w 0x199c20688310ef2 0x2ac195870a8e5f 0x6343c8872f0fba 0x1ee2385c1730cce) (w 0xc6c38581811412 0xcac658470b82e6 0xc7438585248e5f 0x9f45c9431d8f9a)))) (q (q (q (w 0xc7618e87d68e17 0x1f1a3bcc4f70d35 0x64a47ec7c91b06 0x1bcc17482ed062e) (w 0x984205890f1062 0x13dc3dc81810f22 0x267437083b909f6 0x1f4425486911212)) (q (w 0x1f543e681730fbe 0xcea18ec31d0256 0xff437084fd1642 0x102e4238691133a) (w 0xc7644f831d0fad 0x90c4d1c19d05b1 0x15ae2b5836e9563 0x100c33a811b0019))) (q (q (w 0x14445856a801b 0x7745f982a10932 0xb644498637195a 0x2cbc00687cf021e) (w 0x1f3429187d309a2 0x1a4c007400d8fa2 0x1aa434c88a11132 0xa9c17683170d7e)) (q (w 0x19d4487833d1562 0x1f3c087876f04c2 0x98400687df0dda 0x5cc08d87911796) (w 0x148c3e987d70cea 0xc7409587d10f9a 0x1f746168160801b 0x13ec3338845165e)))))) (q (q (q (q (q (w 0x148c3e984d10f72 0x14443948cac801f 0x1ee46868319001e 0x1f4433a800d0302) (w 0xc7409581730fae 0x3e070830c801b 0x66a070ccb50335 0x2aaa070c0e11376)) (q (w 0x4ae333819b0402 0x3632070c0e10cb9 0x2cbc095416184fa 0xecc278412b93d2) (w 0x13e43c186b90e32 0x22c0e18bde863b 0x5b21d9c0310216 0xc650456b80da))) (q (q (w 0x1a6610085be8d27 0x1afe0cd8cb719f5 0x386552866701c1 0x1492394c2b50335) (w 0x140a9476f87aa 0x10840b048458006 0x222e037816882c3 0x10541a58a9315b5)) (q (w 0xcac2b549bb8836 0x4f400d88ba8ad7 0x1bc0ae8a93026e 0x1bc549813c8037) (w 0x38c0cd8169006e 0xf4c5b88c3082bb 0x2ac602c89dc9177 0x211642281531862)))) (q (q (q (w 0x5a2567c039017d 0x3a40994b2181d6 0x278c167813a97bf 0x18641a58daf071e) (w 0x3286549863b0c6e 0xcac333850f1769 0x32c46508c529963 0x1bf2668c199032a)) (q (w 0x2cbc31d86371582 0x7746294ac19526 0x35ce0cd8d558c76 0x1ac0b481291741) (w 0x35cc0cd89c30012 0x76c099406b8a1e 0x38c083819b05b2 0x745ef406b80d6))) (q (q (w 0x42c4e182d90336 0x35ce0ed82d89743 0x19d43338bff067d 0xb1c48c824497ff) (w 0x199c6a984fe9b1b 0x745de849889ff 0xb6409d8bf303ba 0x13444498cad0c6e)) (q (w 0x3a409b4bbd821e 0x19bc13186ec9b7f 0x372e13f8dca9bab 0x3a697c29d1a5d) (w 0x3e33383130666 0x21165b881b91089 0x4dc099838d1469 0x2bec58582fc9bb7))))) (q (q (q (q (w 0x13ba17ec6af0d1e 0x199c221860d128e 0x106c5c281229bc3 0x2da5c2c66707ee) (w 0x19cc6d24df180ce 0x256458582449b4b 0x2c2e35786c103e2 0x20ea6c6c6671b19)) (q (w 0x15445f14dfb884e 0x8042ea823697c7 0x37ec3724dff80da 0x5b2372c10f1572) (w 0x3fc0f548bb9176 0xb1c08082df05ba 0x79c184828b059a 0x1abc368866715f6))) (q (q (w 0x20c33d869683d7 0xa2c166810101fe 0x2bec0f380470612 0x11e35786d10cce) (w 0x51e33e86a3028d 0x10fe278843f09dd 0x2cba33ec66716d5 0x13b2351c6ff1536)) (q (w 0x13d42f7860f0b4e 0x121c07087dd058a 0xd342ba85910b12 0x156422185730ade) (w 0x69c3ec819d0fb6 0x1c4438f87571222 0x21b4348878503d6 0x35c42b840e18fb6)))) (q (q (q (w 0x1f640958591093e 0x2bec0cd819d034e 0x1c446fc81e70402 0x1f5407086a310da) (w 0x69c2b887d881c3 0x11c6c641eb833a 0x18bc1a6857503d6 0x1b4438887710132)) (q (w 0x1abc43686910d82 0x12a41718bff02fe 0x14941ea80e10fbe 0x1e3a023c6750faa) (w 0x28da070c17902fe 0x11c3e641eb8cce 0x196a023c7d10f9e 0x18343088ccd079a))) (q (q (w 0x199c50c84431526 0x24444818aa70516 0xf363ea86750f0a 0x37842d3c28b05a9) (w 0xb640ce8afa8dff 0x1bfc09f830d03ce 0x1c443338b2701ee 0x1e14488886d0e3e)) (q (w 0x19d41e687df0952 0x199c15c43cd8faa 0x1f441e687cc8573 0x8946474047808e) (w 0x27a4524819b183e 0x69c03d8bcb0fb2 0x37e40f38afb0482 0x1f3c2688b2f0ab2)))))))) (q (q (q (q (q (q (q (w 0xf3629186af0d82 0x13d42948a7f0cb5 0x2040a346ff8cce 0x4fc064800f00fe) (w 0x5e437f89a109e2 0x1f7c17186ed0672 0x1c7c37486c1079a 0x1f4433a886d0d5e)) (q (w 0x1f4c3ed83990f9e 0x246457d40c98a46 0x1abc36886671102 0x1f640f38d0e879b) (w 0x1344351812b1bf2 0xff46bb412b8f9e 0x272c06281468d47 0xc2c007828b00fe))) (q (q (w 0xce4351843f027e 0x1b040bc86ff034a 0xf3438f88990dd2 0x199c43686af0dda) (w 0x1f7c17187d10cea 0x19d43e780c90256 0x3e29187d30fa2 0x3284064ccb10335)) (q (w 0x4ec16c8dfd03b6 0x2cbc31b8137195a 0x66a095c10f09a2 0x23bc65987d9137a) (w 0x276c2d682970fba 0x156415c85c705aa 0x1a4433287571292 0x4ac3ed86750cce)))) (q (q (q (w 0x1f4c3e887db0732 0x276a0a3c10f0a46 0x174434887dd0eae 0x51c09582b90b8e) (w 0x148c3e887d3001e 0x343e68675008e 0x18bc447852e801f 0x37d444c87710dfe)) (q (w 0x12a4023c86d0d22 0xc6c3ef812b85c6 0x98c3ee82590cea 0x1f3400787cf0faa) (w 0xb8c254862e828f 0x19d409543cd8cea 0x17441c381228257 0x1a5221fcbf71b06))) (q (q (w 0x1e143ec891111de 0xa2c65b8559137a 0x174415c46a39552 0x1f7418d8b930d46) (w 0x96433387d50fa2 0x1f3433a814704c6 0x2f8c3ec4147801e 0x8f40d385b307be)) (q (w 0x2524163819d0476 0x1abc33288a10da2 0x2aa41cc828b10da 0x1f7c171843f0fb6) (w 0x199c3e7831b09fe 0x98c3ee82590cea 0x148c3e982610f22 0x1b945c98cc48477))))) (q (q (q (q (w 0x1f743c8823b021e 0x98c13081470fa2 0x1f34333800f04b2 0x2adc0cd400f801a) (w 0x8ee6de87ca828f 0xd2c11ec0eb0279 0x1ee40bc88308573 0x10fe19383130cea)) (q (w 0x19d43dc81790a21 0x2f40288ca689ff 0x13fa351c601017e 0x10fc18d8313064e) (w 0x127c61d443f8f9a 0x1004348877f0eae 0x3c21f87d089ff 0x19d418d8830887f))) (q (q (w 0x22ca48cc7b902f2 0x22ce3dc817909f6 0x1a8c210840b0fa5 0x9843ee8791006e) (w 0x22cc12c826304b6 0x5e448c87df0952 0x1f540cd87b90396 0xc9c19083130cea)) (q (w 0x3c00687cd064a 0x2a5409d46a38fa2 0x5e427d82d903b6 0xc9c19287b9198a) (w 0x19d4351810f0fa2 0x3e21f800f001a 0x135c21fc0eb026d 0x22ce14986948d47)))) (q (q (q (w 0x246630882931be5 0x196a50cca930c6e 0x19d450c850f1232 0x282248cc7cf0cce) (w 0x24643dc8a1982f2 0x2b3a48cc6750636 0x196c32c8a350462 0x210c3ab8611170a)) (q (w 0x1b433387d30d22 0x1f7251bc66712ae 0x2ffc6328a370e16 0x2bb2385c6750cce) (w 0x1a1437586f50876 0x10ee2bb85830cfe 0x10242038317062a 0x1dc42978339079a))) (q (q (w 0x1bfc38888990dd2 0x19d443686af0d22 0x1dbc17184a917fe 0x157454287d88dff) (w 0x7c453b8afb0aa2 0x15d42e385d10fb6 0x184413f83cd0cb2 0x210c02387711292)) (q (w 0x19d433386910cca 0x1f7425487cf05c6 0xb8c5ff8c650dfe 0x1f7237fc4a90f9e) (w 0x1bfc12c82630256 0x24643ef87cf0faa 0x4ae00787d50f9a 0x1bfe31a86111749)))))) (q (q (q (q (q (w 0x160c2c084f90ef1 0x19d450c47798efe 0x7c46a287da9233 0x2ea50cc66703ce) (w 0x17ca51bc25900f6 0x25923bcc4010ef2 0x2674297833507ee 0x1a443b8886d1132)) (q (w 0x314a4b2c2590cea 0xf240cd806b108a 0x196c32e861b07a2 0x2b0429283450a1e) (w 0x1ee2035c66719a2 0xbc418d806b1232 0x101c21d862e80d7 0x267429783310812))) (q (q (w 0x21b444c87110952 0x10ee33a86910ee2 0x171c314825f06ad 0x13dc32d865d0c22) (w 0x199c21d84f509f2 0x1a443b887570952 0xe46f8425f8cea 0x28d45d0800915c6)) (q (w 0x196c07482bd0532 0x210c0238611185a 0x319419883f70e16 0x2264333899d0a5e) (w 0x24643dc867510da 0x16c427582fc86af 0x171c2e887db03e2 0x1f741ab84f50cba)))) (q (q (q (w 0x12a433383d504be 0xc5c33a86651292 0x1ac3ef8525062a 0x16042218aec84bf) (w 0xbf62548d290aee 0x174449e8dad0aad 0x199c1ea82fd0fba 0x1d4429287db03ce)) (q (w 0x7a433f86ab0dd6 0xba41768b2b03e2 0x97c418833918ca 0x1ac3ef89190f72) (w 0x1abc374886d0e22 0x97e33a86910eae 0x196c48486111761 0x259402384f5066a))) (q (q (w 0x97c12c82630fba 0x19d433386910ee2 0x1f3403587df0952 0x4ac00787d5001a) (w 0x1ae1498958808f 0x7c44ac82c115f5 0x6c0b2815c8257 0xdc05e80bf15c6)) (q (w 0x78437f401b8336 0x1f3c3e989bb0036 0x6e19583290336 0x171c32b8b830415) (w 0x6c27f89db09ea 0x2ac3ee812b0fb6 0x1ee463283390656 0x20c437487571222))))) (q (q (q (q (w 0x1abc34887851232 0xc4c17886750cce 0x1f5402387cf0636 0x6e00687cd001e) (w 0x2b0429285d71431 0x1ee40f8832b0fb6 0x19d435789191656 0x11c00d831b0626)) (q (w 0x1f6a00dc7cd001e 0x15d43ee8bf700d6 0xce41e6825904c6 0x1abc34886e90ee2) (w 0x1f7c3e782e30cea 0x576210860080d7 0xbf43ee85d1185a 0x1d443b787db0fa6))) (q (q (w 0x7a40c986ab0de2 0x3194595832903e2 0x20c417482ed0f72 0x1ac3ef83391232) (w 0x1ba443687110626 0x19d434887570d5e 0x25643038a7682cb 0x15d43ed85c70c52)) (q (w 0x10846898d830c02 0x97e03380088327 0xb5403d8107016a 0x66c4e180371616) (w 0xc4c4ac828b0652 0x19d40bc840a85fb 0x2be452682b886af 0x66c3ed80370ba2)))) (q (q (q (w 0xd5c3dc832905fa 0x2e4c47081930fa6 0x98412e87dd0f22 0x59412c826304b6) (w 0x1a4433287711292 0x1f7c25486750cce 0x1f3400d831300d6 0x11c00787d5001a)) (q (w 0x19442eb8dd68037 0x16fc113820a808f 0xa4c5d5406b8cce 0xbf4457416585c6) (w 0x7c44ac82fb1a1a 0x64e3338b930626 0x66c47f85690e09 0x1ac0b287cf0dca))) (q (q (w 0x64c3ed85d117ee 0x1f743c887df1726 0x96413182610636 0x1a3c36882f10cce) (w 0x1f3a0b2c3130d5e 0x1abc0f8812b1656 0x27a42ab806a8257 0x1de2023c4d1008e)) (q (w 0x2ae43ee81e9093e 0x1f3c08786e51656 0x11c3ef82e305d2 0xca40cd812b0fb6) (w 0xce43dc8c650656 0xc4c0b289191062 0x1d5c35786e905e2 0x19d429187d30d22))))))) (q (q (q (q (q (q (w 0x29342388d96808f 0x1ae33386590cba 0x1744095c9510fb5 0x1e44470806b0b8e) (w 0x96413182610fba 0x28d453082ac80d7 0x16cc0ce865d0aa2 0x25441cc8afb0b8e)) (q (w 0x252433387db03e2 0x9f44fa41658cca 0x199c05585d11aa6 0x143c55f860a8327) (w 0x171c32c865d0c22 0xa4c0c987dd13b6 0x19d43338bbd0f9e 0x64e29187d305e2))) (q (q (w 0x174432e8dab13e9 0x31b44ae42b98cce 0x196432e8a350072 0x21fc2e3849f18ca) (w 0x1f7420089db12ae 0x5940c987df0572 0x11c03589190f72 0x21b445082f10cce)) (q (w 0x1a443ab86af0d82 0x1e1448886651292 0x6c29187d30cea 0x36007800d0f9a) (w 0x4ea007c293119d 0x343eb401b9ae6 0xd3455789b8801b 0x1ae3338bea808f)))) (q (q (q (w 0x280a0b2c2250335 0x7840b241938bb6 0xbf668d87d08573 0x206a18dc1a718f1) (w 0x32721abc805088e 0x3ac310440b8aa6 0x13ae0ce85708877 0x53227fc4130c01)) (q (w 0x1e92314c30b119a 0xd5440e46e582fa 0x1bfe06780f28de3 0x1c2e3ea84ab0f49) (w 0x59c0b6847301e5 0x82e2e8820a8edf 0x18ea3bcc9371935 0x21162c48b03151a))) (q (q (w 0xd94588836310a1 0x233e0cb8c92915f 0xd9450084671481 0x25761b2849a92af) (w 0x302a48dc6911235 0x15dc48d4965968a 0x27d61b288549377 0x22a430083c31105)) (q (w 0x26c45ce4a1986ca 0xa424689969363 0x266e083899a891b 0x9961328859179d) (w 0x314a42cc02b038d 0x278a53fc9e31906 0x7842b74a858b2e 0x11a409c4a958372))))) (q (q (q (q (w 0x2aa665c85c49537 0x10363c7840d0f91 0x1e3e3d0807d1011 0x329a4bbc3c112ed) (w 0x144c0064aaf846a 0x2afe3218cea801b 0x2fe228ec51d1799 0x19cc6a44ac18a36)) (q (w 0x145628a8d5c959f 0x26fa435c67310d5 0x19ac61445178a2e 0x2be613e8dfe937f) (w 0x27d2105c63f0415 0x190453149f58a46 0x2c0e0cc8cb294c7 0x1dca4abc52312ad))) (q (q (w 0x146468c47738cda 0x2c462908d7a9617 0x22ba595c51b19f9 0x19b428b48af8a46) (w 0x2be61918af88a2f 0x1caa28dc51b0db1 0x19cc4ed46d98ce2 0x276e0cb8d548e57)) (q (w 0x2c4a5a2c66f1b85 0x19bc37645198a32 0x2c4e13e8d8a8ddb 0x8625b5c40307b5) (w 0x13ec2064219868e 0x2d5e0a08b56881b 0x83a5c1c5dd0c01 0x12c43d24b85844a)))) (q (q (q (w 0x2eae67c87d89743 0x1a525d8ccef10d9 0x267c2724bbd8516 0x35ac2a44bcd8a9a) (w 0x135453a4be38a0a 0x225fcc54917ef 0x6fc2d14bff853a 0x1fd425487f6983f)) (q (w 0x30a660b87cc8feb 0x326a070c0e10fad 0x641ac4c3b811e 0x6c40cd43598ac6) (w 0x323e0cb8db29907 0x109460a89791241 0xd9420e89b09243 0x1f7c42787d89363))) (q (q (w 0x21f43ed4c938fba 0x1972650cbcb10fb 0x28444f14ca7915a 0x309e61382509423) (w 0x12a440b4cb38362 0x1ffa668c825101e 0x184c34d4ceb8fea 0x18542be4cf98c2a)) (q (w 0x183c4bf856699fb 0x125c24d8439069a 0x343e477856092ff 0x33c260fcc8f183d) (w 0x21469a4d19853a 0x1476200851c9a53 0x71a69ac2ef1415 0x98c11f41db83b6)))))) (q (q (q (q (q (w 0x35260be87a89a8b 0x326a6a9c3f71ba5 0x216c3ec4c9b810e 0x3576131852d1aab) (w 0x190418683250d7d 0x29b469780089ad7 0x1afa697c641064e 0x2c8a35fcd6b03fe)) (q (w 0xa5c0048a6f03fe 0xc9c186830b053a 0x30ac2e3865e9ad7 0x184427a83130cbf) (w 0x213c4ce88310eae 0x35ce32082630d22 0x35cc3d882ef1b35 0x35ce3728c470f9a))) (q (q (w 0x33da5d8cbb10fa9 0xc34185820903fe 0xc4c6d24cf78c82 0x33de3e68cf71aef) (w 0x1904004829d1b4d 0xc2a6bdc7cd04c6 0x33dc6bd4d8b97fe 0x184427a865e99ef)) (q (w 0x1a44427899d0eae 0x1f646bb86410f9a 0x253c0c6465f8f9a 0x71c16c401b8036) (w 0x125c22784690036 0x1c0a58c5b0faa 0x34643ea401b8a4e 0x12a467b801b0012)))) (q (q (q (w 0x6e6b9865f093e 0x5e43208d6b0f71 0x6c0bc8cd50036 0xbbc3d2401b8fba) (w 0x1f343ec8c471416 0x253e2548bb08cbf 0x3dc32f810f0faa 0x21c1d483f08cbf)) (q (w 0xbb41748c769763 0x21ac615840718b7 0x3694370875710fe 0x15aa63bc2630d22) (w 0x2dc0ef8039146a 0x1c32f8ba299ab 0x2c841a5465f8036 0x335420d8415146a))) (q (q (w 0x3552590c067010e 0x1ee459087d30802 0x98c0bc86e518ca 0x197c0b987cd0a4e) (w 0x15ac52a816a9643 0x15ae01b8039146a 0x31dc2598613109d 0x31de131885b0812)) (q (w 0x335607181810265 0x33de3ec8c770f99 0x33546aac0e30ad5 0x31943dc81071ad7) (w 0x5cc29380090dca 0x2c865908cf702f2 0x10243798a5310d5 0x1b8418b831509ee))))) (q (q (q (q (w 0x36944ce8909063a 0x76c05c486b8d22 0x21ac3fc41db9382 0x1f52435c7cd18ee) (w 0x294e24f84a9092e 0x2406880d910d6 0x197c00d8b21027e 0x21ae6ae87cc8cbf)) (q (w 0x13c427784570741 0x1c7c17d81ef03e2 0x14ac20084070812 0x26ec42d886d0662) (w 0x21ac3ec87d11926 0x197c3e68263027e 0x6e3ee801b1642 0x1a144188223137d))) (q (q (w 0xba422f86f504d2 0x1d5c4dd884f05da 0x101c20487d90d22 0x23b21d0c909133a) (w 0x126c1a687d91346 0x12a425d87d519da 0x1e143ba83a1093e 0x101e01b819a8743)) (q (w 0x33ec1928cab0335 0x1eb414e8d8b1b2a 0x2222bc6410012 0x6040b3465f9a32) (w 0x81414e831090d7 0x2c860bc87b89347 0x34b45904c779a5e 0xa8415882b302e6)))) (q (q (q (w 0x32ae07b894e9927 0x1f546498873129d 0xb5267bc52718ca 0x31dc67b810f1926) (w 0x242938c650dca 0x19041938d8a98ef 0x15ae2b58cd499ef 0x2c842938d6b18c9)) (q (w 0x31dc0b986e5020e 0x2c8263bc3a10036 0x32ac3ea4d198296 0xacc6ed81709957) (w 0x5cc16a82a10562 0x32ac59086e5000e 0xcc439687d09957 0x34b63728cad0516))) (q (q (w 0xd3412c8d4b0ac9 0x127c296849b0be6 0x32ac0878d2d1376 0x1a443c287570eea) (w 0x34643ec86e50aee 0x4fc029805900be 0x4dc49281329957 0x34666958b20924b)) (q (w 0x32ac00480d719d1 0x6e1d0801b18ee 0x2d4c48d83170af9 0x1a4437082ef147e) (w 0x1f7c00d87dc8743 0x11541528cc88037 0x267418e872d0812 0x50435d85150676)))))))))) (q (q (q (q (q (w 0x1b8418c84fb1232 0xc76436871f0d22 0x188402a847502dd 0x1de458a888288ab) (w 0x13d404c8641069a 0x24244ce871107ee 0x12a43c487d310da 0x6c2ab87d90faa)) (q (w 0x12ec676897e8ef3 0x26743ba8911093e 0x1f6452388ef0f0a 0x196c0cb845492ff) (w 0x190419386bf061a 0x25fc27a84fb0f72 0x18c57b44558ef2 0x25fe0428b5a8ef3))) (q (q (w 0x298e004829d14c5 0x298a57bc4431b1d 0x96447e4a6388aa 0x242427d83f71062) (w 0x362c1898c57133a 0x298c2d2864319ee 0x115432f801b0bca 0x190c4d1800891fb)) (q (w 0x6c44b388829347 0x66c1fb87bf04f2 0x1f1467d89090f12 0x13ec58a829d0f82) (w 0x19044ce84f50012 0x115400d89a317d2 0x1f0622a8cf711fa 0x1f0425484bb08ad)))) (q (q (q (w 0x115432f845511fa 0x115e22387d288ab 0x3dc5d1465f8fb2 0x21b43888007164e) (w 0x1f0622a87d50952 0xe863d283a10fa1 0x267427c84f7021e 0x23f63ec80071746)) (q (w 0x23f425d8ced1745 0x1f0622a80070f82 0x239a47ecbef12d5 0x1f6c4268457069a) (w 0x23c3bc825691cf 0x1c444738457033a 0x24243ec83f710da 0x1f62473c7d50952))) (q (q (w 0x13e427b810f0742 0x21343e243a1933a 0xa84159816f0f8e 0x964418831305aa) (w 0xfcc1298057069a 0x23c3bc819d07e2 0xfdc1d088fd05b2 0x267448484f509f6)) (q (w 0x159a4b3c8e7000e 0x1f643c2877511de 0x126c16c834d033a 0x259c24f84bb19da) (w 0x11563e0845511ce 0x1f0422a82071279 0xd2a22ac01b0aae 0x1f0644487878f0e))))) (q (q (q (q (w 0x232434e89ab0205 0x2c9c04c801706ea 0x22266b88882802f 0x26ac3d288fb0f0d) (w 0x279c24b896b165a 0x222432f48e78222 0x89c58148898faa 0x259e31f820b127a)) (q (w 0xfac1a283c312e5 0xafc00b49a39106 0x13e400480c107ee 0x1b843b8871109ee) (w 0x1a44436899d108e 0x11543ea84a90036 0x298e06d8cf0802f 0x1b843b883f711cd))) (q (q (w 0x6c0048691108e 0x1e1a473c455002e 0x294a5f7c3490826 0x2408888e714c6) (w 0x198200bc455002e 0x115615082b50562 0x239e13c81b104a1 0x1d6634886e10eb1)) (q (w 0x298e49e82270415 0x2d925a6cb4d1b15 0x31de1508b65856a 0x32ae1bf83830271) (w 0x115c27983991005 0x1f5433c844306ae 0x54c02c8c31027e 0x21b438f8711002e)))) (w 0x3579196 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(6,123160269013145),(7,2213875032013177929754),(11,337598327793597836700651237424456643887136),(13,5030631862445897054113182163673182),(23,1013428126947156118),(31,1049431081818857606),(35,911193692718559914615343013959),(53,1058470172212813997),(73,67103057766500568564629638),(75,113261375783055),(76,188022394642502),(80,7969961830323932283026),(81,132506923532469),(85,16712081580),(97,874024356830108408167713210397),(100,1004415428926439581),(112,123155772473377),(115,64383048328715367900954771),(145,1126029663242092732),(149,13356496611057450049583),(163,1121528812863389868),(167,12483526811),(168,1013426478418354376),(172,136351656902713),(174,1085497266461343889),(176,72845418363038630533013646),(178,98967926169768),(200,72846045714492562034884760),(201,1121528813870252237),(212,31131758528153741401669642),(215,6125540256393235927987932551790632),(217,792729753027223687),(226,69823804979453883109982342),(232,891425031574052344718489616454),(237,569515288634114005683500318854),(239,594274089419844137426158207116),(242,8560081976655523029137),(245,9150648032680161534131),(249,3416435),(250,13355924648406880313355),(251,32038452888361113923944458),(261,8892389113697733558444),(268,1008923428546789520),(271,9224430485583491883162),(285,1116992773615460380),(286,7969952794534623781000),(303,707145415577936006),(306,38689795660254835544285201),(308,224857711607857),(322,131953275027600),(323,16711876713),(340,128453091245534903689412656),(341,1819518574713471015),(342,15705358435),(348,128105185681579),(378,916185040805901156987932467227),(381,4722789854223926640666),(382,747786514375157185341655736334),(397,13208350699117684908079),(398,38689795628729636810391581),(417,216059672625224),(423,26297235985448724523532298),(427,185597008928062597530418198564787371412978456511316000),(428,59485062437019035034756677438475403335),(431,1040455223813464263),(433,1040453574210543817),(445,1121528814205984944),(464,313095504342631423975650678610782132568096),(473,8523328107792261324935),(486,13872496536165609562167),(487,8154384215269987958920),(502,7933036814230610911367),(515,810742501195522185),(517,1630361895893065770),(518,8855139796093802094673),(519,29017319088589939268976656),(537,137455128420525),(539,1080987070167130256),(541,9150688541435227218069),(543,7969952794534623781014),(546,3210107309380807507974),(547,1540287703315832911),(550,14564352151),(554,1062970470822207634),(558,968387729405624455),(560,62262631504483561375055886),(582,119310837670039),(607,36271058496239748084465688),(629,127558852591655),(638,1837521980522823709),(639,1085497266461581488),(648,9150404786067171934240),(650,1558298802887548957),(651,12987052816778052313120),(652,441401147832811542),(653,1558304301116940314),(654,100949475365906288218857486),(693,396188268592027870081661952145),(702,36573880323514957748928556),(703,13208413748962376736809),(706,36271648864101102147436584),(707,891425031574052344718489354278),(721,9150666051479267508390),(723,12282150963),(764,130307833077937),(782,1121531011081502901),(788,75566091820550744108662930),(809,136904030486717),(815,1540357530223050839),(818,28455207006),(827,213856219643910),(828,69521425946094037854437510),(829,216055242899462),(830,8670987650768647307402),(831,213308745809960),(832,222652312666118),(833,224851335921670),(834,224853617901608),(835,229255959691314),(836,3449143),(837,38689795660247137419395104),(838,75264672261098003960135896),(839,3547451),(840,27717009502),(841,10470252679),(842,203416228519986),(844,9224435015574619644077),(845,3099395317540793450536),(846,3186967),(849,9187437903399454187670),(851,3547421),(852,216057524879400),(853,218256548134952),(854,220455571390504),(855,28992077918),(856,916111900756938981679667970088),(857,8228094636420488282251),(858,3186983),(860,4722803383716721328160),(861,4722803383715915628573),(862,38689426680315922522431502),(863,842273746907775115),(864,3547439),(865,33851841631294956146851856),(867,3383607),(868,297139463299507610567496359983),(869,3383643),(870,8633913996085943459883),(871,2810167),(872,3547447),(873,1445688469694636058),(874,3416379),(876,34155991763780352463994912),(877,13208332681418425950255),(878,932341341543014539),(879,136355079839911),(882,10201341985),(884,3547457),(885,3187015),(886,544987235649716256),(887,218258695880776),(888,8855473044873370263623),(889,222656742391880),(890,224306009833544),(891,549710062648836114465542234251),(893,1126029664449683595),(894,136905641001160),(895,954862089062776981),(896,2941263),(897,3481935),(898,103916131229862),(899,123709622419609),(900,194069708595270),(901,117657945514073),(902,3449175),(904,3514711),(907,2892123),(908,3416411),(910,32342381659918725506744362),(911,3514715),(914,12322906983028797079631),(916,134702188298408),(917,13577312604388260962351),(918,4722789854223926706202),(919,1126032412759138461),(920,11806492700365767835677),(923,316946806196426614562297086022),(924,576512435524616218),(925,31133455732197912253710374),(926,3948071662766114136143),(927,4464548966684787605536),(929,3383659),(930,3416427),(932,8523206506205483950226),(938,1085489020191482032),(940,619036515285680412161680539680),(941,8892375597952793968813),(942,1544765462205054998),(943,11142315338119445266446),(944,35062833747485956266975279),(947,170980635459634),(951,465519862336850895076083253388),(953,299616551934922587820161171488),(954,3449191),(956,999913480378474635),(957,316949224343168704206558650393),(958,67706708771828323725033504),(959,508960090381549647),(960,8523395675534191083655),(961,27918336094),(962,28186771550),(963,9150670554528199868616),(964,576517383058546767),(965,8634116676221453066444),(967,9150512881256066572303),(969,95667176218673),(979,83568722632727),(992,5030634339535196736551614888403094),(1008,131953073455153),(1011,9150593984536427307062),(1018,8265105217604838694970),(1029,12618581870388051640342),(1032,1117015867252736089),(1043,12322934001327489499206),(1044,14832836817),(1045,999912930287362190),(1046,3383655),(1047,9150621011629736509529),(1048,576512433376854048),(1049,8670969627573977489550),(1050,3449209),(1051,3088705),(1052,38690090862208706440200224),(1053,119311441690777),(1054,13872496542763753201752),(1055,38690090808156164995727385),(1056,73752592536779443454320793),(1057,4722911482202540408888),(1058,1121528813870309583),(1059,4722803383716452892704),(1060,131951059804241),(1061,3481959),(1062,4722848424660931493926),(1063,4464634545523806421080),(1064,9150666051479267770566),(1065,972895730972352647),(1066,8191331766408306016398),(1067,9261202387537900388491),(1068,1035937327380496551),(1069,38690090848697360352673840),(1070,116562259992721),(1071,4021867640762111950892),(1072,4021867631414115401768),(1073,1058448728514674830),(1074,11142297321521979711530),(1075,100617059221639),(1076,100617059246215),(1077,56825306493165181198278796),(1078,28723642462),(1079,999913480378236999),(1080,129204092354606),(1081,12282380311),(1082,8191322754810400415879),(1083,594282553118138617285909274763),(1084,1835103),(1085,11142315338119512449038),(1086,11142887365099632590862),(1087,1020099166546597750554042433568),(1088,1396182408629731366),(1089,8634076139976448901318),(1090,1121524414548639913),(1091,132506722082992),(1092,846821717518149754523095760984),(1093,66498483964537087903039633),(1094,132506923630800),(1095,132502963167313),(1096,1044962122311065775),(1097,136904768675993),(1098,1126032413766205642),(1099,1085491219751624864),(1100,3514721),(1101,2892097),(1102,8892344075504450085024),(1103,1835137),(1104,3514703),(1105,232756908816962640674497576974),(1106,123157785616442),(1107,123709555335328),(1108,1040449725382910154),(1109,123708950970521),(1110,15101305032),(1111,9150666051479267893455),(1112,1040432131049119914),(1113,1666385744035799095),(1114,3481903),(1115,1687647),(1116,9224471047120954818764),(1117,4787193422950786419182440184782988),(1118,26599578134329822517215302),(1119,1040432131183337622),(1120,136345952133207),(1121,136354474958935),(1122,136905573982361),(1123,1117015865104793657),(1124,213310893555784),(1125,1818811),(1126,1004406083547447435),(1127,127006076756137),(1128,1414163272303042586),(1129,16779059407),(1130,132506252452049),(1131,2031745),(1132,1121528813467713752),(1133,136353804197974),(1134,1753183),(1135,16644833409),(1136,132504909906065),(1137,2941271),(1138,1544791853705510950),(1139,1085468127255675049),(1140,1040432130981970062),(1141,3911169165215450349574),(1142,13208413754460270542886),(1143,15704318051),(1144,1053965465020031072),(1145,116560246309013),(1146,842269899086766219),(1147,932347939015483531),(1148,923333041904107668),(1149,999917329071677587),(1150,69521425950597084236365958),(1151,9150670557827942449320),(1152,134702658117778),(1153,102816619372691),(1154,132505715417264),(1155,3481969),(1156,4464548966684519170080),(1157,8892344075504718160017),(1158,576519581544865806),(1159,11806492698715896414225),(1160,3449203),(1161,8634076139426088599690),(1162,6494024117452704669832),(1163,64987400504012844940984455),(1164,436900844861259805),(1165,4722911475605470642232),(1166,999912930018443345),(1167,1855553419247812640),(1168,68010268676080447706546321),(1169,1918659564040838266886),(1170,50780788071051228687237254),(1171,1117021357562339383),(1172,8191291231259122057351),(1173,8633913992245169733770),(1174,1396148323836420118),(1175,136349642858551),(1176,132505379938511),(1177,1126036262123962580),(1178,1126029114626760843),(1179,1126029114626662539),(1180,11806492734450561318944),(1181,113643491664804369251631160),(1182,132506923581610),(1183,132505379938449),(1184,1666385743700254775),(1185,136355885293748),(1186,13651716617812245626930),(1187,137451570896989),(1188,3481963),(1189,137454792966325),(1190,103915594293390),(1191,64682254260854418026717206),(1192,13355929156954645553199),(1193,137455329837165),(1194,8892330556458223648903),(1195,1103508916796055759),(1196,38689574254271261716135983),(1197,1085497268072218825),(1198,8523395679932774998166),(1199,108208048433055081740124230),(1200,1085491220020134095),(1201,911176765543606636347134902352),(1202,9224471047120954556593),(1203,9150670557277918281902),(1204,131951059410991),(1205,69521425950599287017750662),(1206,1013428127551529110),(1207,1040449725315760270),(1208,121510599164104),(1209,9150670557827942711496),(1210,134704738697416),(1211,128657693171867),(1212,123709622509772),(1213,968389382498336903),(1214,136904298930380),(1215,1085463728873414795),(1216,14832787602),(1217,123709286916303),(1218,8670987644721400709307),(1219,15200693639618629337136),(1220,14228807835),(1221,132506252378321),(1222,14564352146),(1223,8191322725120096723079),(1224,1013431976446238880),(1225,1013431976714641568),(1226,137454792941781),(1227,977398780709625990),(1228,106389641527148872540094481),(1229,100617461899411),(1230,4722803383716721393696),(1231,1013431976244936864),(1232,576519582350196815),(1233,614091105900292574227858055366),(1234,127007620407462),(1235,72543851211628798608523421),(1236,1121528813870252208),(1237,931027632500442595834974175257),(1238,1126034609567867050),(1239,1040449725315375251),(1240,4888632711090813260835337293643920),(1241,999913480378343563),(1242,38689205310397982976507930),(1243,1126029114627186893),(1244,13577312604388730871887),(1245,38690090848697360352739384),(1246,1085494518957400233),(1247,13577348635934797389872),(1248,1035925232752582790),(1249,100616656593031),(1250,5903647236803349586055),(1251,9187577559523492823249),(1252,4722789853673566847002),(1253,4722789852024635015190),(1254,13577744960948678787176),(1255,69521425955105635693084872),(1256,53332488683545),(1257,999913480378728583),(1258,8191286724910715617415),(1259,1085491219147604103),(1260,69521425946094587946287304),(1261,1121515066954801321),(1262,569519823360496332880223518854),(1263,136905574064343),(1264,1121520017039089872),(1265,1035928531555958952),(1266,13208413754460270772294),(1267,14161469587),(1268,136904701575337),(1269,1121523315976364201),(1270,8560329705974331457736),(1271,1040455772629557383),(1272,1121530463808970968),(1273,8191291231262276378759),(1274,8523373161384681005198),(1275,71032878404550149388493005),(1276,1121530463741853863),(1277,75264118786712700272099528),(1278,9224435015574619799756),(1279,1013431975707648145),(1280,1040450275608510671),(1281,1121528814205984976),(1282,11806425144171730042905),(1283,12282380423),(1284,4722789853673432547357),(1285,36574175471422334782791712),(1286,72846488431799447536992288),(1287,118209782145162),(1288,1035928531555983534),(1289,569519521350406864456052703371),(1290,4746653366775841286068112920764616),(1291,579425459811504063240736440520),(1292,596757829619396427690647609520),(1293,1126034062026694813),(1294,792729753094414482),(1295,203426093613138),(1296,198463056855046),(1297,9224457533572756652236),(1298,3984978661712146915407),(1299,75567051285455598970831048),(1300,9224493562919128760520),(1301,16711876725),(1302,16711917781),(1303,544757697290793403921059741836),(1304,128457260727661745998151750),(1305,569519521424225368697598492872),(1306,14832697501),(1307,7674566190327541407759),(1308,4132561606655254822952),(1309,1126036262123962585),(1310,7505387926515592113481153430241339),(1311,1441218407722090521),(1312,999917878962192582),(1313,1085494518957547718),(1314,203424885801010),(1315,15772401851),(1316,1121523315976626377),(1317,132506990485703),(1318,132506990485680),(1319,8191327264457341984921),(1320,12322848430735546228806),(1321,8191300207120281772121),(1322,103915392925853),(1323,222108463186019),(1324,62871706699349633019265160),(1325,1630361895557636173),(1326,136904768463029),(1327,136903694581928),(1328,127008761258150),(1329,8892389113697934983342),(1330,8523395679932774531207),(1331,9224214310052061986962),(1332,132506923507913),(1333,1855553418979311648),(1334,9224218816400803995787),(1335,1058449279075721355),(1336,968358042658750598),(1337,118207768879242),(1338,8892344075504718610592),(1339,13355929156955920621615),(1340,1058468520529338522),(1341,1085491220020125856),(1342,122060220801225),(1343,8486340044054479618216),(1344,1085496716772884681),(1345,65289816489413132611166344),(1346,75264524651119363426238638),(1347,16711065689),(1348,9224457533572756660429),(1349,9187564032779745624237),(1350,136903762043084),(1351,1121523315976511686),(1352,8560329705974532849870),(1353,136903761952921),(1354,1040455771018895529),(1355,136905372786904),(1356,136905372664009),(1357,7969952822571901829256),(1358,75264155666690598900261017),(1359,16712007861),(1360,129207381745837),(1361,1126034062026694837),(1362,136903963140277),(1363,8228094636421025251474),(1364,75566534713545849337888924),(1365,9224218816401273946282),(1366,576524530555273298),(1367,130302598029450),(1368,4665506392969185958954791938908294),(1369,129207381631133),(1370,1925342),(1371,136905372663977),(1372,7969754636150751019153),(1373,797232803033186448),(1374,1121520016703463627),(1375,8670987630975357599883),(1376,1504261104783188038),(1377,1085496718383653076),(1378,12684951709),(1379,1013428677844304070),(1380,8892393620597372199057),(1381,1126034063167815853),(1382,53199119357155448965939336),(1383,1657386792259280913),(1384,16711065705),(1385,1044962122311327951),(1386,69521425959608685430431946),(1387,8228090128972771557515),(1388,1612347497450889286),(1389,16711876821),(1390,136903694844104),(1391,134704336044232),(1392,932325396946477190),(1393,113809252556943),(1394,1085497266528428177),(1395,1085496716772614289),(1396,9224218816399394660499),(1397,1126034609567867034),(1398,6937391252185562137352696987500616),(1399,9224489058769745641677),(1400,1117021915305377992),(1401,134156593750236),(1402,118761685901513),(1403,1666390692912095282),(1404,8892389092256384262289),(1405,4722789847626051567654),(1406,1008927826257715356),(1407,121510599155912),(1408,72544146395566073112510632),(1409,1126036262459244717),(1410,8670969628123868012742),(1411,132506923507916),(1412,1117015867454570701),(1413,100953940049923780578500622),(1414,1044962121035997319),(1415,1040450275608486035),(1416,9187491980133442781341),(1417,1121528812594897041),(1418,1126036262459506893),(1419,132507057422504),(1420,1121523315976560841),(1421,1508732266602610702),(1422,100067437764751),(1423,130306356682952),(1424,10469777441),(1425,74962256307208068865097900),(1426,316949224232501754411876810784),(1427,188022394642454),(1428,136903627759817),(1429,576504187979350030),(1430,1085489570551292105),(1431,16711876789),(1432,1126036810805772469),(1433,137454792704093),(1434,9224493567318249242833),(1435,1121520017173250208),(1436,1126034063033598157),(1437,8892375600151817486536),(1438,1121520016837714127),(1439,1751932694062776326),(1440,9187582063123053093072),(1441,75567051289951501815513293),(1442,11806461172968749006865),(1443,12765570287955020832797),(1444,8191327264457341853834),(1445,8191327264457945694343),(1446,75564800543959785588080774),(1447,123709890822301),(1448,8302034751047790559389),(1449,11806492700365566509081),(1450,1126002723327918234),(1451,38689205292380284388638749),(1452,792729752825897095),(1453,1085463728873414798),(1454,1058449279075868826),(1455,1085463729074946190),(1456,8191286724913870004363),(1457,8486322025257252274310),(1458,137453718905011),(1459,129757137567931),(1460,1085463728604979342),(1461,100948885029553636389298190),(1462,8302034753246746378385),(1463,8117409653533988520083),(1464,8117414157133615882380),(1465,1049465169229701263),(1466,1040428282691272873),(1467,1126003273486385299),(1468,1085497266528559277),(1469,8265118744350733107257),(1470,96218677100583),(1471,128658364219558),(1472,2048095),(1473,132505111232685),(1474,1053939631262097546),(1475,9150670557827942441133),(1476,1121528814272684209),(1477,98416425255046),(1478,594278926894208215643443478672),(1479,127005875363990),(1480,1396148323836420134),(1481,137455128150189),(1482,7969714102104837243027),(1483,968391031765778567),(1484,8265082711149895884847),(1485,1630427866859126826),(1486,1040455773166624934),(1487,65289410746611903719719060),(1488,83571004612695),(1489,69520097640890996886749318),(1490,1666395639640449079),(1491,1062978720112394410),(1492,1049460773398061206),(1493,126457662332999),(1494,8523413693231168536719),(1495,1121528813870399654),(1496,8670969628123867521163),(1497,134156258083003),(1498,1126020866880536749),(1499,9187491980683870068896),(1500,1053969320290599047),(1501,8634121188615428358312),(1502,203421664428119),(1503,1049465171377447046),(1504,103916332572838),(1505,1035947225669755014),(1506,1666395640982986802),(1507,1121528814205796553),(1508,1126029114627170474),(1509,113259361722383),(1510,614086269754220192650973413528),(1511,111225898279992691517685777),(1512,9224457533572756381866),(1513,56826413423925238221193362),(1514,9224218816400871252138),(1515,9224218816400871252141),(1516,136355213959341),(1517,1117022462577959092),(1518,1126002723126616218),(1519,6678442016945168629896),(1520,8523413693231168536710),(1521,68010268667061703579771020),(1522,9224214310052733231274),(1523,6862977020473640075402),(1524,1117025214175502509),(1525,1126029114627023021),(1526,129207784300717),(1527,9150670554527864299720),(1528,1085495068646342832),(1529,134704335896755),(1530,1008908581582118970),(1531,72846082666534655193514137),(1532,8892344075504718184601),(1533,7932924208295196156042),(1534,8670987641421523443850),(1535,842273747645841542),(1536,15828315339213513621526),(1537,1035927977034801206),(1538,435806883542358030672054009992),(1539,9003092100536308555948),(1540,9224430507025579335855),(1541,9224471047120954556588),(1542,1040455770549117063),(1543,6899893028269067485329),(1544,96217066512527),(1545,136904768684245),(1546,123709286916241),(1547,127005875372207),(1548,100617126535334),(1549,1121524415823773900),(1550,8892344075504718643412),(1551,74962256293718160636829871),(1552,9224457533572756398253),(1553,9039909001650465210507),(1554,12987016787981905813536),(1555,8633913992795529773222),(1556,127005875372078),(1557,13577348635934797389871),(1558,132503232192657),(1559,65289410570967669760229521),(1560,111612913737874),(1561,179773641162792),(1562,1013423729169260689),(1563,69520909405732027682111622),(1564,15571026040),(1565,71032878404550149321121931),(1566,1099008064873668765),(1567,436900844592824345),(1568,1117024664621293736),(1569,134702456807590),(1570,968374535333167238),(1571,83571004678233),(1572,4726370957172189611122971573862534),(1573,1080981022584717456),(1574,70428415494743934782554318),(1575,96768768655499),(1576,16443400338),(1577,102266863780006),(1578,73753330487613782400401580),(1579,117655865139289),(1580,136353803935833),(1581,36574027811894756190429241),(1582,619036517499519420876337610896),(1583,8892344075503443116185),(1584,128104850071694),(1585,8634076139426289926282),(1586,15033565217),(1587,1126029114224517308),(1588,918845935957803149),(1589,8302034750498034778272),(1590,7969808679346547925128),(1591,134703866249397),(1592,14832787611),(1593,1121528814205788361),(1594,1080994218401956011),(1595,1126020865605394578),(1596,1612347497450889254),(1597,279807396055062014500664606760),(1598,130305752514731),(1599,96768767614991),(1600,114912791191690),(1601,824257699600760999),(1602,124806315221163),(1603,74962293209700666021634215),(1604,9187577558970112794791),(1605,9187577558970112794774),(1606,792729752087707787),(1607,102266863739049),(1608,10469777501),(1609,460567799726843996890102243361),(1610,932341339932188806),(1611,113811198722191),(1612,188030850367510),(1613,71032878404550149320876171),(1614,1630361895557521450),(1615,1058449279075877039),(1616,747786513489713465411993206831),(1617,7600851288121161212048),(1618,1058442681200779430),(1619,1126029664315834556),(1620,62871780364736984255660168),(1621,905332936777318548),(1622,118209782366361),(1623,100615448084504),(1624,122609305231517),(1625,70729023460506727251017897),(1626,1067475719784120493),(1627,842273747646120104),(1628,9224286370945775779996),(1629,13872496542763753201720),(1630,1022417732472488078),(1631,6899906541816393212043),(1632,8670811983992216232071),(1633,109413689245831),(1634,842273747176325270),(1635,842273747176317063),(1637,15704121419),(1638,134156257820859),(1639,1666460512773005362),(1640,9150666047630171045977),(1641,102814874558598),(1642,5792966772361025167496),(1643,1540297598852866070),(1644,38689795628729638756933664),(1645,1013431422596300938),(1646,1666460520423522354),(1647,12282093703),(1648,16711819465),(1649,75263934283242612441890950),(1650,9187491977930661314694),(1651,824254950485901447),(1652,100617260589203),(1653,9150593984536695742522),(1654,118209782145048),(1655,235851150450710),(1656,118209782366355),(1657,127005875388591),(1658,1040434330542112918),(1659,6899906528621179781254),(1660,4464639028780387893288),(1661,102816485359770),(1662,36574323054390371930439724),(1663,100617059377302),(1664,9224218816400804126867),(1665,8486430115490425069607),(1666,102266863665299),(1667,103366643826858),(1668,75264524642109965081100456),(1669,70729023428980979902242951),(1670,10469466139),(1671,1612417316439253062),(1672,9150620988537844391975),(1673,1085495067438088337),(1674,11806492730052850343968),(1675,134705208270977),(1676,6899780417384910430241),(1677,747786514375139103323181146126),(1678,16644964481),(1679,98967926202513),(1680,100616455266439),(1681,127005875183751),(1682,15053088161831360036940),(1683,10847144907794660253719),(1684,1058442681200550027),(1688,12685107368),(1689,8523395675534191108231),(1690,36574175471422334178689049),(1691,1914089222441812010),(1692,932341891634380939),(1693,932345739992227975),(1694,1950089428668399654),(1695,136905574195431),(1696,136905574064281),(1697,1085497267669303441),(1698,1360149213027319846),(1699,1013428677307007121),(1700,837753100084658209),(1702,8302034751048058667153),(1703,1013429227197423769),(1704,1085496718316142761),(1705,932356183070220359),(1706,48362825755862776908226697),(1707,534854781217969166509856063622),(1708,34155733450810477590773809),(1709,8302034753247350784207),(1711,13726043988679308247090),(1712,162181455118376),(1713,136904768585881),(1714,1121528812057993369),(1715,75264672189037656981840017),(1716,9187564039927511089312),(1718,1013431976714248337),(1719,4722789854223926747162),(1722,1085489020795486384),(1724,9187491980683266064544),(1726,9187491980683265704093),(1727,1121531013564604623),(1728,222655064268806),(1729,132506923434160),(1730,1085495068646301872),(1731,1013431976446197920),(1732,1126029113016328365),(1733,75564800543959784178663558),(1736,1126032413833003184),(1737,1126032412759253165),(1738,824242854582894726),(1740,1121528264047108264),(1742,1085497268072161425),(1743,1612380482799722566),(1744,1639371844329496620),(1745,1085494517279621265),(1746,508958438966288416),(1748,503637843552256542921284476698188816113674),(1751,136904701452441),(1752,4722848424660931526698),(1754,1085495617529675945),(1755,8892389113150461157582),(1756,102266863779879),(1757,9187491980684071370912),(1759,7969808679346547925142),(1760,103916399558813),(1762,203417436479538),(1763,100617126535303),(1764,8228094636420488208523),(1765,1085494517682217105),(1766,8265145765398272155791),(1767,96768164479022),(1768,3288653839),(1769,936862535503691847),(1770,4464621024276342235168),(1772,136903694819497),(1774,1121528813870096557),(1775,932341341542989959),(1777,1121523314097201318),(1778,4722789852024097996817),(1779,9187577550176570228888),(1780,1121528812259319953),(1781,788225053955334286),(1782,842269349196734606),(1783,824254950418817166),(1784,62870046285209169762017416),(1787,1085481872895901865),(1788,8228094636420958159018),(1790,134702188167317)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404182,get4 s2404182 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404182 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30c41f883a111f9 0xfdc00b815300b2 0xd5e1ab88cb108e 0x17e41d0c3290cc1) (w 0x6c45f48a1d0336 0x119c02f82d91746 0x23f4638844f1366 0x1f5425d8caf14a6)) (q (w 0xd5c0a9814f0952 0xd5e465801b002e 0x1c441b883451111 0x1f5222bc3f710da) (w 0x268c43687110cbe 0x294c42383f708ae 0x5c1ab80d101b2 0x35c67844578036))) (q (q (w 0x2ad400b835708ae 0x18402c8678802f 0x115e655837086af 0x146e3ed851b0fa5) (w 0x268c05b838306e1 0x1f4a32fc421010e 0x197c401c7d90f12 0x149c6328b2100ce)) (q (w 0x12a400b801b02e6 0x2e7a32fc0090faa 0x10844d1837106fe 0x41c07184a91006) (w 0x1b946328b210faa 0x5cc00d85270cbe 0x2ae40cd465f802e 0x37418f844b08c6)))) (q (q (q (w 0x190c57c829d1b16 0x244b380e3020e 0x1f5425488031936 0x155c0b9801b0cbe) (w 0x2c842938c650dca 0x30b463240dd802e 0x324c16b44638a4e 0x2ec0ed8463197e)) (q (w 0x19c2108779010e 0x31940b9800911fa 0x1b940878b210a4e 0x38c087856a83b7) (w 0x319459080dd03b6 0x5cc00d85270dca 0x35c16a40dd802e 0x2c840a58d1883b7))) (q (q (w 0xe0c066813488c7 0x268c004837106fe 0x3dc210896706ae 0x1f544a784a91006) (w 0x3194372855702e6 0x26ca1abc4630a4e 0x319400488fd0842 0x76c372810f0a4e)) (q (w 0x3743728357021e 0x1f0206ec0170036 0x32743e941db8842 0x1e0c3a287db11de) (w 0x34a40f380bb0842 0x5cc4bf8067010a 0x319413d87d91642 0x33dc59043578a4e))))) (q (q (q (q (w 0x234210886e8ad7 0x1f5462b88030132 0x28f232fc52718ca 0x1f4c4b583990872) (w 0x23ec0ed87db11de 0x1c643a2865f156a 0x1e143c1870d1222 0x24083852718ca)) (q (w 0xd5c2b587d10dca 0x6c00b80dd0fb2 0xd5e646800883b7 0xfcc05e803906e1) (w 0x1f54401808d0842 0x319413d86e502e6 0x3645298cf10a4e 0x9ec1ab80d701a2))) (q (q (w 0x5c29381db18ca 0x2ee200bc01b01ba 0x24449541db8386 0x25ea2b5c1bd06af) (w 0x197e5cb8005089e 0x1f0646e8113116e 0x1a2a401c005131d 0x22b42a3486f85de)) (q (w 0x2bd2444c8790a26 0x260c444494f898e 0xb524b3c87915b6 0x1304226844f01b6) (w 0x311424e40db90f2 0x23743e0851310ae 0xbbc49d444d916e 0xd344f2882d0ee2)))) (q (q (q (w 0x22dc4bc8983089a 0x132c3d284c1093e 0x1f6c2a980db10f2 0x36e46e87d90c7e) (w 0x1a2c12c82530fc1 0x198c02e806305de 0x5cc20f83f70aee 0x22dc2a387d90a92)) (q (w 0x1f04088800910f2 0x36c24d810f0f4a 0x23745c085130fba 0x2d843c9886e889b) (w 0x43c00487a5089a 0x2374331849b0222 0x151c20f83f70aee 0x15240b987c1116e))) (q (q (w 0x144c43c87dd01b6 0xb52226c7d91702 0x1124247868b88aa 0xe840c4485791ba) (w 0x6c40fd819b0c3e 0x25a43e68c4f04a6 0x125c088810f0012 0x1d5c2f9825910ae)) (q (w 0x279439b882d0b8e 0x154c226834d07ca 0x198c320863f0fb6 0xfdc3ec857711ba) (w 0x22dc2a38983083e 0x1f7406d85490f82 0x22b428988791702 0x21e446e88b7129e)))))) (q (q (q (q (q (w 0x1f7c264896681b7 0x237445b894f01b6 0x131c3c340db90f2 0xe8620e84c90982) (w 0x10741d08af51111 0x22dc46e80db10f2 0x11361c0836e81b7 0x26c239bcb0f0011)) (q (w 0x2e740df8a19014e 0x2c142ac885114f6 0x1324263897915fe 0xd941f9805d0e6e) (w 0x1f0443c85131152 0x1f0645b88dd01b6 0x1f0443c841d116d 0x21be31b88ae90af))) (q (q (w 0x1562444c6370fbd 0x25e44ab886f156a 0x104442b80db0a26 0x237443c87c1116e) (w 0xf0c58e860081b7 0x22a45ce89f50f16 0x1f0606d87ce8f17 0x25e242bc3a312f1)) (q (w 0x215c45489730ba6 0x1f0242bc961098e 0x2e443e8486f85c6 0x15643c588ae92ff) (w 0x263e1d088788f17 0x79c1288259067d 0x1f341f583930b66 0x27940ce81a7069a)))) (q (q (q (w 0x1ba441687430ac6 0x24ec2bb87770ee2 0x1f642a9898f0fba 0x13040b9886f0f16) (w 0x144c2a3854b093e 0x22dc46e80db0cc6 0x1f7c3ed88790f82 0x36e46e887913c2)) (q (w 0x69c3ab89630f99 0x279439d882d033a 0x1f04331834d07ca 0x10743ee857707ee) (w 0xb221f5c8b710f2 0x124c07b84390ece 0x1f4414983eb0936 0x21bc3e085130c82))) (q (q (w 0x21e446e841112f2 0xd3424943eb916e 0x18ac3b8882d13ca 0xfac45c861108ce) (w 0x21bc4c186630a26 0x1f6c2a9841112f2 0x237445787d90aee 0x10743ee87df0ab2)) (q (w 0x259c45b887901b6 0x36c20b841112f2 0x36e43c88b711ba 0x36e06d85131569) (w 0x22b21f5c7a70fa9 0x36c43c8513929e 0x22b206dc8b711ba 0xc1d6466386ba))))) (q (q (q (q (w 0x2f411780788e77 0x2b3c3f74743816e 0x2a423b3c7e50f2a 0x2d3c2a447778b12) (w 0x1e561be84928f17 0x1f6a348c0db0d21 0x1e923e0c7d31342 0xf1c3aa417b82f6)) (q (w 0x20b61e08d890eab 0x21be21581870a99 0x247a404c66f1011 0x2c843eb48798632) (w 0x237613d8da2916f 0x4d248fc27d0f21 0x293249dc0e30212 0xd1457e494f8ba2))) (q (q (w 0x1f4c20087dc92c7 0x263e174867e92cf 0x22b24d8cd0d05f1 0x56419f4a19898e) (w 0x1e940ba87b8943b 0x294e0e08b58947b 0x378a57cc4cb0a99 0x7042b94afd836a)) (q (w 0xc4c5ea41c186d6 0x273a587c33b04b2 0x9025acc46508d6 0x5dc3c84b819796) (w 0x2c3c19f4b9f8f72 0x1ce606d8738961f 0x2e8e4e78b591465 0x14d2240c0db0901)))) (q (q (q (w 0x36c298453581b6 0x13c606d84f08a63 0x13b2277c0db09dd 0x36c29944ed81b6) (w 0x14be06d852e8a67 0x121a242c0db0909 0x36c241448781b6 0x13ce06d84f28907)) (q (w 0xf6a43fc0db10fd 0x36c1ee43db81b6 0xf6606d83d887bb 0x26721efc0db07bd) (w 0x36c4cc499d81b6 0x272e06d89ca9333 0x1aba421c0db1085 0x36c3c246af81b6))) (q (q (w 0x1e0e06d87828f0b 0x1992436c0db10d9 0x36c3bd466581b6 0x272606d89c88ef7) (w 0x30a528c0db14a1 0x36c38e40c381b6 0x2bb606d8aec8e3b 0x2d1a423c0db108d)) (q (w 0x36c4264b4781b6 0x2ab606d8aac909b 0x30fa3b9c0db0ee5 0x36c5044bb981b6) (w 0x1ae606d86b89413 0x228a427c0db109d 0x36c39648a381b6 0x1bb606d86ec8e5b))))))) (q (q (q (q (q (q (w 0x1cfa484c0db1211 0x36c4ac473f81b6 0x20c606d883092b3 0x36c235dc0db0d75) (w 0x36c57d4c3181b6 0x144606d851095f7 0xbea35ec0db0d79 0x36c48c42fb81b6)) (q (w 0x30fe06d8dd49233 0x35ba622c0db1b49 0x36c4dd4c5781b6 0x99606d82649377) (w 0x246a5b5c0db16d5 0x36c06e491b81b6 0x5e06d801681bb 0x6a638c0db1bc9))) (q (q (w 0x36c66c401b81b6 0x2c9606d8b249927 0xc7242dc0db10b5 0x36c3ac431d81b6) (w 0x1d6667f8cc481b7 0x2852657c02119cd 0x107430089d90786 0x33165a1897c997f)) (q (w 0x1f3a242c7110909 0x1d7424143eb87d6 0x239647284808ebb 0x1d72661c02b1985) (w 0x8c0e44cc981fa 0x339e15a8a7e99b3 0x121a68cc97d0c75 0x2dcc1294d298886)))) (q (q (q (w 0x2c2c4064b7384a2 0x194c2a34b0b8732 0x113c23386368ca7 0x2aa61028aa89a57) (w 0x2f92401c0211005 0x19c0b44be58c82 0x12d425c86f49a5b 0xe640f888a2896b)) (q (w 0x226e44d85348973 0x30a20c9c4230325 0xcf468a88a384b2 0x352e62186369a5f) (w 0x294c1288c8517c1 0x21c1f94c8584e6 0x35ae6ba854c9abb 0x62a14cc29919e1))) (q (q (w 0x2d2a678c0b900da 0x2b7a5a5c5230226 0x2b7e31d86370b2a 0x35be1fc84f90a65) (w 0x167a6b8ca3502e1 0x310c69f4ba99752 0xc00381169887 0x8fe0e7823e9ae7)) (q (w 0x2f25bcc5dd16f1 0x16340f24cf199e2 0x18644f841e58372 0x280c11889a893e3) (w 0x226e44d890e9aef 0x1732487c5d506f5 0x148c4ae4d7b83e2 0x16160eb858492bb))))) (q (q (q (q (w 0x1aaa11fc23f035d 0x226429746ab85d6 0x14be33684a910da 0x36260b488290279) (w 0x4d46c6c829017d 0x57e0af80b69b1f 0x37c2056c0ad02e1 0x1c6464d97810e)) (q (w 0x366e37486ae991b 0x261e2e38691130d 0x11bc159812f01e5 0xc2c02a816f02da) (w 0x4be0a58007061a 0x153a6d2c1f11391 0x14c26d3c1870e0e 0x37644564dab8976))) (q (q (w 0x32e42e14dad8a6e 0x36ce0de88629b63 0xc4264acddf1929 0xa7416a829d01a2) (w 0x6f45ff4dbd8cce 0x87a6e1c2d905aa 0x32dc188421f8c86 0x375e0df85729bab)) (q (w 0x35da6ecc64116ed 0x150c1f94ddb883a 0x1ce622187388a87 0x329e2e8894f194d) (w 0x2adc29b853d1989 0x36d45614cc58cce 0x36d622184f29587 0x1f7a6f0c6730fb9)))) (q (q (q (w 0x14f431d4de58156 0x36da6f8c5970bfa 0x25f45974db78a42 0x8cc6f24df38336) (w 0x252c0cd4df58cde 0x297a6ffc6671bf7 0x28a252fcdff0a6e 0x2de429c84230852)) (q (w 0x235c3338df114be 0x22b2514cdf5113e 0x199c32e8539178e 0x17746628df294bf) (w 0x235c5148a5f0bb6 0x28a633987dd113e 0x1f3252fc3c10755 0x15c5574cc58486))) (q (q (w 0x25826f8c3f10172 0x205a289c89f0a26 0x29026f9c6750ce6 0x260c2a386631452) (w 0x198e51485131be6 0x198c2898adb1a39 0x205436487e88a27 0x227a331c6751026)) (q (w 0xa02364c5130992 0x92c5bf4df596f2 0x37fe4a1866096ff 0x2dfc140819916f2) (w 0x176c30085fd0b1a 0xd2c1b289f510ae 0x13042638787115a 0x1b2446f8d1d083a)))))) (q (q (q (q (q (w 0x155c49e42818a26 0x131a289cabb098f 0x166452685130492 0x292c4d183f30bfa) (w 0x28a44b088ad12b6 0x131e68e88df083a 0x1eda289c66f0ffd 0x37c08e80f70272)) (q (w 0x1c3419b8157090e 0x1c8438d86e90d4e 0x1f2c18c8141168e 0x5cc28584f50cde) (w 0x9641c1834d112e 0x141c44183811b0a 0x10745148961115a 0x110c3ea8d1d11be))) (q (q (w 0x26cc0a6411d8faa 0x1074514830d16ee 0x4742898d1d11be 0x192c32a850b0502) (w 0x237c4b084c70ba2 0x924631411d9a3a 0x361408e8779041e 0x17742e888830702)) (q (w 0x258428388ad098e 0x28a446f8d1d083a 0x17ec6098930823b 0x1de44658210866f) (w 0x18f21c1c2251452 0x10441248c610dfa 0x37cc1428289082e 0x4741128383066e)))) (q (q (q (w 0x105c2088adc8493 0x28b449843379be6 0x204a1c1c11d066e 0x89c33044118cea) (w 0x18641c18de50bba 0x47431183371262 0x16541d689d8866f 0x180430187790bb6)) (q (w 0x18f408e43839352 0x19cc221880e898f 0x121c00a8a208b33 0x212c388856703a2) (w 0x1c743b18765073e 0x208440e85530c12 0x18442cc8673101e 0x241b980c1098e))) (q (q (w 0xd344e989d9177e 0x188c3bc8883075a 0x151c28384f503ce 0x92419b83831be6) (w 0x3065148281023a 0x3040e8c35f1105 0xe0c6f985470a0e 0xa045148249066e)) (q (w 0x280c4fb40c1823a 0x1864124c9310696 0x17446398a290c6e 0x9266398248866f) (w 0x378414083370239 0x19d440a40c18182 0xd7e20e889e866f 0x180c2ed8595142d))))) (q (q (q (q (w 0xe0e6c186011352 0x66a263c5f70c75 0x159e32e894b16f2 0xb7c16e8a390ec1) (w 0x29fc33186750fd2 0x66c10982750f9a 0x18dc45286110c36 0xcdc20885670c82)) (q (w 0xeb41d883c10a8e 0x155c2cb8a13127a 0x31cc50185fd13b2 0x17941af8383098e) (w 0x47431182811452 0xc32060cde10182 0x13646f9411d864a 0x19bc411435f9a3a))) (q (q (w 0x28a4596835e898f 0x64c1a5435f8182 0x159e20e84d313b2 0x24c42ccc46d1a7d) (w 0x159c44f45f78182 0xa04060835f11ae 0x19822b3cde11452 0x17f431885971bea)) (q (w 0x28a420985db0706 0x37ca31ec0c10502 0x2c1c1a58d1d09a6 0x159c1af80c10746) (w 0x19545f78a148cab 0x28a446f8d1d083a 0x19562b3835f0502 0x28a41c182750155)))) (q (q (q (w 0x2bfc31e82810caa 0x1954060897d06be 0x54433987dd0ace 0x19541af80c109a6) (w 0x16641a54151913e 0x37cc2fb8a030bb6 0x5441af80c111be 0x25f40c98de08503)) (q (w 0x235c0a880c10327 0x64c2a340c18502 0x37ca0a8c8d71452 0x64e0608421083e) (w 0xfca140ca290cd1 0x22b43008a4b014e 0x18dc46f435f9a8e 0x304325864706be))) (q (q (w 0x378451481930502 0x66c68b863686bf 0x237c6f4860104fa 0x28a40c9835f0a8e) (w 0x18da2b3cde10182 0x151c46f85670c8a 0x28a40c9828106be 0x2a345c4838286bf)) (q (w 0x64c2ee85db0336 0x237c6f4835f1452 0x2b522b3cde10182 0x220c5468bc30e76) (w 0x1ec1a688548b33 0x1b043ba8d1b0ac2 0xfc22fbc74d0e8e 0x16cc1c983d3014a)))))))) (q (q (q (q (q (q (q (w 0x278c2cc83490bee 0x19842a981f10562 0x18c4208819b0f9a 0x96413e827b0aea) (w 0x159c30085fd1406 0x237c45283371bd2 0xa0431f86410182 0xd7c6f08a290326)) (q (w 0xeb40558bee814b 0x32fc56a827d1426 0xd7c596863f0742 0x64c5148de10502) (w 0x2940a880c1014a 0x2ac46f40a58326 0x2946ba88ad04fa 0x64c6f0835f165a))) (q (q (w 0x1c3a052ca290182 0x289422385c71462 0x66a060c55306aa 0x1c042b14151953e) (w 0x94403d819d07b6 0x31fc1ed419384a6 0x1d2c3ba88a10ac6 0xa062a98c9d0e8e)) (q (w 0xcde44f897d098d 0x2022140c3990501 0xd7e44f80a512fa 0x154c14081e70325) (w 0x25f440f41938732 0xcda140c89f0cde 0xd7c1fb863f0326 0x29d20c9c89f0846)))) (q (q (q (w 0x15142a08a29132a 0xa4c66443a1913e 0x19bc0ac87f10f6e 0x22f41a68573190e) (w 0x25e438387d50886 0xa042c485130732 0x18fc0c98559066e 0x15d41af83a10c82)) (q (w 0x108c1fb849f0bfe 0xd541404193913e 0x110c1cc8a91117a 0x25e419b87d50ab2) (w 0x294404819b0146 0x108c2a083f7093e 0x9d413c8151113e 0x25f20c9c1930bf6))) (q (q (w 0x2a421d0c89f0846 0x25e42fa80a50ab2 0x227c21181930ba2 0xa0451288da8823) (w 0xcdc1d089790822 0x64c2e385d106be 0x64e44f8423093e 0x1e3c1308b1b07b5)) (q (w 0x15cc0ce866f0f42 0x22f41a683550502 0x15641cc88db0886 0x134c1af8b07066e) (w 0xfdc24f80a50982 0x64c3e6842f0846 0x262c44f4193913e 0x25f446b41938326))))) (q (q (q (q (w 0x141c5a14281913e 0x227c46b81930502 0x1c1446887ec866f 0x1c4c0a0819d0d1e) (w 0x111c3fd87c711ca 0xd5418980c10886 0x238c59340c18652 0xb540ce80f70ac6)) (q (w 0x1d72158c2b10e0a 0x3f4170835f8526 0x110c2a982b10fca 0x30440287ab0fe6) (w 0x2de43ec819b014a 0x15d40f086310cc2 0x141c2ed86010bfa 0x1f542ac82810eee))) (q (q (w 0x137419b86410c7e 0x127c05288d70992 0x2966f08193113e 0x30628581850a91) (w 0x361a0c9cc4d0c65 0x28cc2254281913a 0xcde2ee8bc68563 0x177461e86191625)) (q (w 0x165421485fc8743 0x37842ee88d7113e 0x22b421985468823 0x378444f80a51452) (w 0x192431b44478822 0x111e052844711ae 0x28a4223868d0cc1 0x177444f88d7014a)))) (q (q (q (w 0x227c20888ad1bc2 0x2966f088d70156 0x29aa208c9c70cc1 0x165c58b44478d22) (w 0x21ec3ed444b8c76 0xc3c45a84c18fa2 0xe94032807b0cca 0x144e55889b2898f)) (q (w 0x144c18682a1098d 0xd2c1d283d30c8e 0x96431b80a50c32 0x24f413a87cd045e) (w 0x2430082250aae 0x1654225814716f2 0x376462944c78c76 0x1faa289c6011382))) (q (q (w 0x182430685530526 0x125c21c87d10fb6 0x1fe435e87e28a83 0x24643eb45459a36) (w 0x32c47c87d10f72 0xfcc5df854101a2 0x236430886190696 0x24442ca86670c6e)) (q (w 0x22d42a2807b0f0a 0x131c28987cd0cca 0x155c49e863b04ea 0x9640a3822516f2) (w 0x32e052844b0c02 0x18641a583c1186d 0x1ec06586590cba 0x29433288b50a8a)))))) (q (q (q (q (q (w 0x144c3e682590b2a 0x24f413a863b098e 0x51c1128b790aae 0x144c5f2844b0c02) (w 0x180413a8225098e 0x32e225814716f2 0xc3c32e897713a5 0x1414f86411bf2)) (q (w 0xd3468787d8853f 0xd2c1e083ef061f 0xf0632c865d0c32 0xf04333830f07e5) (w 0x1dd445a854500f6 0x1f3414f87850cca 0x18ec2ca8575014a 0x155c49e827504b2))) (q (q (w 0x2de40658601044a 0x284214fc44b028e 0x1a4a187c60104ea 0x1904186865d146a) (w 0x1414f830f0542 0x51c5bc82250196 0x18ec2ca844b0c02 0x32c0cc80aa8197)) (q (w 0x110c55640cb952e 0xc3e6cd833a853f 0x108463283f70d71 0x10743eb80a5083a) (w 0x1cc43e143c18196 0x3242225c0a50fee 0x188c6f287d70656 0x13d46bf8411083a)))) (q (q (q (w 0x48a065c0cb0782 0xefc4fe41238ba2 0x9d45eb43c18b7a 0x20b4113865c898f) (w 0x1f4a289c5dd127a 0x1a443ab45418196 0x6c460c45458be6 0x27b41be856c8363)) (q (w 0x17de2218aec8acf 0x183645680391505 0x18ce0ce8bcb0485 0x37aa31ec5210fa5) (w 0x15442b7464783fa 0x15445564649833a 0x198e1928bb48cab 0x25f2346c0a510d9))) (q (q (w 0x199c31b85371672 0x1b263338bdc8d4f 0x2bea380c263088d 0x33a4364470f92d2) (w 0x32d466d865c8e27 0x199c389832515ae 0x25143e046c98d92 0x1f543c1844303e6)) (q (w 0x1c6e1458713814a 0x199c290851f064a 0x1b260ca81990d92 0x1e0a38ecb0b07b5) (w 0x1c8622186878d0e 0x147c33383250e25 0x2e3c3e6473b8a42 0x1d2e64487cc8e8f))))) (q (q (q (q (w 0x2ff23a6c1d91781 0x294418475d8aae 0x1d8e38186648ec3 0x1d9604480310179) (w 0x2fe2284c5091115 0x4ca3bbcc5f169e 0x4d2019c0330216 0x1634301478f8042)) (q (w 0x1fc607181688b1b 0xa0a07ac47301e9 0x138a239c1970332 0x25243324809801a) (w 0x94c66c8250901f 0x215e26d886e905b 0x22766b6886f915a 0x2c3a380c6730e01))) (q (q (w 0x100429a489f840a 0x18643068d66914b 0x18360c38b2f0c6e 0x302a45ec575159d) (w 0x272a46bc1990c36 0x325412b48d987d6 0x25241cc85b091b7 0xf8c30148e38cca)) (q (w 0x162c5f843e38dbe 0x1dda2c5c8ad0a06 0xb042c346df8306 0x9642ba88388583) (w 0x210a2c3c6010bfa 0x2c741f9477785ca 0x239669e86ae9073 0x1f6c221839909e5)))) (q (q (q (w 0x129c37a48f98fa6 0x1d8c39244a18942 0x1b843b889aa8e4b 0x50418c82fa9233) (w 0x251618c87609263 0x1214436495b82ee 0x2a46b8448586aa 0x9ac4c740a98072)) (q (w 0x99e19e833b04ce 0xfc41f9837f15fd 0x27842648ba284d7 0x964223437f8a3e) (w 0x95c042828892ef 0xa1c2b0498f989e 0x1e142428775093e 0x1e0a143c3550aa6))) (q (q (w 0x123457e4995814a 0x203c2d9448d93d2 0x203e17187fe8b67 0x1f324d4c0a5088d) (w 0x177447f49ab84ea 0xa4c4e448ff832a 0x1b044b48240938f 0x27d658385409393)) (q (w 0x92250ac63f0759 0x81c2e242498ba6 0x14403c43a98752 0x296250bc0bd017e) (w 0x3445744a21877e 0x28a60c08c2e944b 0x2232218c9a70861 0x152a4d3cd8303c2))))))) (q (q (q (q (q (q (w 0x218a518c50b0306 0x28ce102825303b2 0x296632d89ad1bf1 0x4f2535c10b1b29) (w 0x61c45687070072 0x2145ba875c94eb 0x28cc1028277011a 0x4dc1c689708ebb)) (q (w 0x5240b3438d8266 0x135426d8af092e3 0x56e0ad815e9523 0x297a056c0b30159) (w 0x2a8411b85c300ae 0xfba0afc2010bb2 0x20a46ba45d98b72 0x13246a0811694bf))) (q (q (w 0x122c67188089563 0x2d9c20289868917 0x261e27188ad0c7a 0x63c3b7896316cd) (w 0xd1426c807718ea 0x18d43ee846d130e 0x78413c87910c76 0xbfc18281f91bde)) (q (w 0x32bc12c8165014a 0xa5c14e88631b8e 0x44c0858cdf059e 0x1c3464c446d97fe) (w 0x127c3b7c0a50f0a 0x2f2c4e486ae930f 0x26540f98cdc9393 0x261a56bcbeb1577)))) (q (q (q (w 0x2ffc089898781ee 0x66c2ab8ad695d3 0x18ec308859b0b1e 0x199c1458ae90c6e) (w 0x2a8439d4ad7852e 0x1f6414387da8e77 0x27ac143c0a50faa 0x378c2ab4ae98ab2)) (q (w 0x175c32e82ff0b7e 0x2ba435386190696 0x22b439d819b0c7a 0xb3c07b82970516) (w 0x1a9e33380290226 0x1f52574c9691701 0x2f3c3c8429f853e 0x1a9c5ff4aed8fba))) (q (q (w 0x1b943eb46a795ae 0x18dc3088aba95fb 0xeb41a484e31617 0x202c42383f707de) (w 0xa466f80f70516 0x14940858afd15ae 0x44c3c2870d0d4e 0x23c440944e397fe)) (q (w 0x138c24f8b0a91e3 0x14c2271c0a50516 0x77c4058535081a 0x2abc386889907c2) (w 0x1e1443685c50316 0x127c05282ff064e 0x18dc579865b0cae 0x26145f58a2d0c32))))) (q (q (q (q (w 0x3dc29285570cce 0x2bf456b846d19be 0x2ffc08984e30216 0x28d40a6418b8d4e) (w 0x1f52206caa114f2 0x66a236c28b0a32 0x15c42c88559081a 0xa7456b818b0ae6)) (q (w 0x2ffc01482cf052e 0x103614387d28317 0x36ea0c5c18b1195 0x138e5a789ff030a) (w 0x83a1e2c3c518d1 0x229a107c0b90452 0x2cf456d4229976e 0x190433145199306))) (q (q (w 0x2bb43e945358a0e 0x1f72331c0a512d2 0x170c55d46a78a8a 0x280c32c80610c22) (w 0xc9421981ff0d7e 0x190405581950bba 0x2f42405c18b0516 0x2a4c08b49858c86)) (q (w 0x2f143e34a2d951a 0x80c167825695af 0x100435d4b0b8316 0xc9c3e987d70f72) (w 0x1640528641169a 0x1f740c580031616 0x232a585cafd1016 0xc08b8b0b0a3e)))) (q (q (q (w 0x2c2e3e6829d0316 0x62c16786b31195 0x2afc2064b0f8f9a 0xc0435f848d0aae) (w 0x43c16780f7161e 0x12363e6818b1616 0x43c142815f0e25 0x52c5168a3d0c1a)) (q (w 0xa2c0cd86bf0a6a 0x62c0018297053a 0x1904405848d0472 0x18ec0f18a8282bf) (w 0x28f46a084dd0c32 0xf4463a453582e6 0x52c5b3816d061a 0x57c29a8a6f0a16))) (q (q (w 0x202c0c582970c82 0x18446e2415f82e6 0x4a44ca863703e6 0x52c3ea806702ce) (w 0x2bf445b8c65021e 0x62c145817302be 0x5bc00680f282bf 0x18ec2cd8a350cd2)) (q (w 0x28b4287812e81e7 0x154603861901e6 0x52c35f830d032a 0x3ce320800314de) (w 0xd141a4848b0cd1 0x4be3208003145a 0x66c245c9e91575 0x184414b828b0bc2)))))) (q (q (q (q (q (w 0x163c55d45358c6e 0x184414585350696 0x4bc31d86370c32 0xa740c5848d0472) (w 0x175c442819a8a6b 0x18ec5b385351542 0xa5c09786370c32 0xa740c5848d0472)) (q (w 0x17861048db08a6b 0x122e31b86110915 0x1f4c3ee86d90fad 0x122c0cd823704b2) (w 0x57c145830d00a6 0x178427a863b0aea 0x14d409786370c9e 0x202c246823901e6))) (q (q (w 0x62c320829d052e 0xf3c05289c881e7 0x7842cd81e30696 0x79c02d83050d7e) (w 0x18ec30c853501e6 0x62c14e812f0c6e 0x3ce405848d0472 0x17840cd86c90cd1)) (q (w 0x18dc31d864f0b36 0x14d428588ad09b2 0x62c14b80f30c82 0x4be4c68d2a81e7) (w 0x19a20afc3a70b85 0x1f72182c0f30606 0x2bf418983cf988a 0x8e40798305001a)))) (q (q (q (w 0x2b6a182c80b091a 0x2ac431b448b89a6 0x18f428f8286891b 0x166c1a5815f0cd2) (w 0x1944672863b13d2 0xc1435f848b091a 0x3cc17f83010606 0x62c00180f7053a)) (q (w 0x5cc05a8c6481e7 0xe0443b854282bf 0x151c32788ad0b36 0x8a431d89830ca6) (w 0x14842468ce50916 0x148c08b42298006 0xc3598117801a 0xa5c40582290cd2))) (q (q (w 0xa74167818b01e6 0x45c46542878c82 0xbfc18086bf0dba 0x3cc1148003050e) (w 0xa7414b818b1016 0x323c0cd40f385b2 0x8a613987cc8317 0x244a143c40507b9)) (q (w 0x32cc0cd429d8056 0xfd41df83f2859f 0xc0e09f81688603 0x71e0e3885913e5) (w 0x229c2a58b2d1159 0x3cc1694305883a 0xefe0cc8be481e7 0x14d61a589051839))))) (q (q (q (q (w 0x3ca2a1c4a90a61 0x2a3406545e1836e 0x194e0db81c68c9f 0x2612359c6431811) (w 0x19cc68a42018402 0x79613f81e48d7f 0x2faa284c1850a11 0x190c34c46d98c86)) (q (w 0x1b7633888a48d33 0x304a00bc66d002d 0x61c45544d389a6 0x45e29081168e27) (w 0x2762182c5210609 0x19b406e480b9426 0x19b61a38b5881bb 0x31aa42cc63f1445))) (q (q (w 0x137454848778a3e 0x229628f8920910b 0x34ba42dc66b10b5 0x141c53a46738ce6) (w 0x10c61a38430914f 0x35ea482c6751649 0x1374306421b8436 0x227e321889e8c1b)) (q (w 0xc722c3c66f0b0d 0x19bc06d431d82f2 0x17fc2b485c081b7 0x17545af805d174e) (w 0x15a613a81fd04a2 0x5a19ec0a50679 0x18fc28940178c46 0x170633589ba8a27)))) (q (q (q (w 0x324a06ec62301b9 0x18fc091466b8ce2 0x19be31f8ca68247 0x359a338c6431551) (w 0x190452c4921830e 0x10c61a48430930b 0x1bd218ec6750639 0xd2a257c4a5095e)) (q (w 0xb8c3e7467586c2 0x2726698865a9377 0x20ae4158b1f07e1 0x2d1a4f9cb5f0f99) (w 0x108c56f4a138886 0x1f4a1bfc37f13f6 0x1c764508bcb0e3a 0x1f7a4fdcd490fed))) (q (q (w 0x237e3eb88df1b56 0x66a511c9371465 0x288c5fe4a2d96ca 0x180464085c29447) (w 0x17540fe856904ea 0x180415c85fc8ad3 0xae65e485d30782 0x174e0b9816b1479)) (q (w 0x54c0a7805302e1 0xc9465a8b66829f 0x296656586568bab 0x54a53ac1d905b1) (w 0x1741d74a9180b2 0x340878cfe875f 0x5b445b4aa18a3e 0x26ec3ef4aa982e6))))))))) (q (q (q (q (q (q (q (q (w 0x203e40787e29563 0x18a215cc2b910b1 0x9bc3c846298cce 0x9dc0d9426f8fba) (w 0x2afe0848cd48367 0x17f2565c83b1275 0x5ba56fc60103c2 0x5aa028c0511522)) (q (w 0xd54240414f829e 0x2c3e59787b69617 0x41c5c5820711b5 0x236e5c78cf3037e) (w 0x1de220bc4170f15 0xa2c45f4b17883a 0x2c6e2a885570c1e 0x2c764cd88690011))) (q (q (w 0x2cea378c6f1100d 0x367a403c46b1052 0x81c4c74b258aea 0x12c10a81f6931f) (w 0x1f7a0fbc2f905ee 0x32b410ac7a505de 0x1ee418c89b09673 0x6c613c81b09363)) (q (w 0x1bfa59dc3271479 0x1bfe0b5830b08ea 0x286c37f8149181d 0x2cec57e8a3d0a16) (w 0x1bfe3208d1f02e6 0xdc06880cd0265 0x327c38d830a9687 0x33c099471b8c82)))) (q (q (q (w 0x2f845d540d381a6 0x16cc450855107be 0x1f4c03d824d10da 0x30125a3c1e70faa) (w 0x1f6c1cc8b47064e 0x1c6c069821f0622 0x6cc60780071686 0x227405287d30a3e)) (q (w 0x19040ca8d1f1156 0x2343e040d3806e 0x20ec05e87d50886 0x4d427a850f1052) (w 0x19040718a2516de 0x22dc6078327193e 0x34c01b8d1f014a 0x2362069c1730dfe))) (q (q (w 0xb842828c1510ee 0x33c3e785d30a12 0x1e941858d8b0516 0x28f40a480a5000e) (w 0x138a10fc00502e6 0x3272271cd7d0856 0x14845ea87d303ce 0x23bc3c1874509c6)) (q (w 0x14163ec87db014a 0xb2c3ee811f0b81 0x2f43e7842f05ca 0x5cc0ce801d037a) (w 0x1e1434482550112 0x14262e087de85cb 0x141404482e50fbd 0x29457e821f0012))))) (q (q (q (q (w 0x2cec3d2817314da 0x87a172c6410fb2 0x2457e821f8c82 0x2cec1728a5311ea) (w 0x2bf459d821e85cb 0xc1c1598166843f 0xc1e0a5820300ce 0x70427185090fb1)) (q (w 0x272c1f5811f0a3e 0xa5c3e7855905c2 0x9ec3ee87a50516 0xc1c0048afd014a) (w 0x5cc59d82e51a3e 0x142c4a5411f843e 0x1f620e0c5c70c82 0x17bc47785750ade))) (q (q (w 0x19943a289070b5e 0x7043ed85590f06 0x47c68381e7048e 0x347c3ee80a515fa) (w 0x2cec172825904f6 0x67417088e4823f 0xa2c14b8cc10f9e 0x5241848009014a)) (q (w 0x2d743218a6f1a3e 0x8e408f8871193e 0x28f459d87a505e2 0x35b442b8afe823f) (w 0x7062908c351a8e 0x2346f683c50175 0x23e210fc41f186a 0x4fc123c86d0e3e)))) (q (q (q (w 0x227428f87d50e36 0x87c6988c9f014a 0x87e0b9811f116e 0x229a069c19701a5) (w 0xc244d689c90566 0x1904178823910e2 0x24cc2e388e28567 0x26b430f88a703ce)) (q (w 0x1f6c4b288d70576 0x9ec05286410566 0xc8438987d31a3e 0x47c45b821f1a3e) (w 0x38c4b8421f81a6 0x42c55888428567 0x4f40998611093e 0xaf63ef80a5057a))) (q (q (w 0x272a172c64111ae 0x1f3c558813301ee 0xb94183c28b052e 0x29b405281490012) (w 0x370432088d701d2 0xb941838cfa85cb 0x19046e080a511ae 0x9c66042e581d2)) (q (w 0x21c45bb80090266 0x2a417282f10472 0x37043208a6d04f6 0xc415e40a981d2) (w 0x3a415a8cfb19a6 0x302c64f864111ae 0xaf664f81990c82 0x28d452f803918d9)))))) (q (q (q (q (q (w 0x2449f876485cb 0xb9450d8b6f0c3e 0x29b407480a9057a 0x2b32054cdc10c82) (w 0x2415ec0890062 0x2a468f819b1a02 0x87c6e0864114da 0x2a60b9811f01a6)) (q (w 0x34e60a842f0861 0x142c060899312e9 0x25e420f80d2823f 0x17f2069c9ff10ee) (w 0x9bc418421f8c96 0x28f426e8d4685cb 0x1dea183c173173e 0x15441e044318886))) (q (q (w 0x1364670854e8a0b 0x158428287da8a13 0x1f4c5d585750e4a 0x152433385210c76) (w 0x121a282c3f70fb2 0x48622180990242 0x174e3ea849f0131 0x98c3e8889f0f99)) (q (w 0x1a442238d0d0dc2 0x2c0a37fc0a50e72 0x17ec2cf471b845a 0x28243e8477b870e) (w 0x96442bc0a50f72 0x6fc629487182e6 0x18ec2ba86a690ef 0xd2431083f704b2)))) (q (q (q (w 0x151c33080a50332 0x8b4118865d0cce 0x12e625c87da913f 0x6541c386fd1881) (w 0x229e0528a1c8dfb 0x5cc453818310ad 0x96405286af0dd2 0x227c37e84d316ce)) (q (w 0x199c2a385490cc2 0x215e11682310cba 0x208a453c85b0fb1 0x188246bc7ed1272) (w 0x66442b88d99a32 0x199c2a3889f0dfa 0x8b411886610cba 0x23660cc88d890af))) (q (q (w 0x15ec2bc8c7b1045 0x15e62f985f10aee 0xbbc3e481830f69 0x1e7c41287fd12b6) (w 0x1a142e48d248af7 0x15e40eb881b103e 0xa9c2bd85f30be2 0x199448389a91062)) (q (w 0x224446c845309a6 0x1bf442b80a5050a 0x2d9c1098259113e 0xfdc31f85590cc2) (w 0x151c2a480b302e6 0x8b4118865d0cce 0x273c38e868c89a7 0x2f2c23045798f9a))))) (q (q (q (q (w 0x15b42b7834d033a 0x107423387cd0af2 0x30742fd82750852 0x1564330825909a6) (w 0x152405983f70c7e 0x8c432e86670a8e 0x140c60d4461845a 0x1f4a269c4610a0e)) (q (w 0x1f622bcc63d1106 0x141c2bc457b8aa6 0x1cf43ec457988c2 0xe043bd85750af2) (w 0x65427a84d3115a 0x1f52269c7db08c2 0x22b41c084d3158e 0x16fa269c4610a06))) (q (q (w 0x18fc456858f0aae 0x1184118822509a6 0x142c3dc44d38c76 0x2f6c28588708af3) (w 0x147c4568a7d0a9a 0x8c4116846109a6 0x39431444618332 0x1bf6541813d11e6)) (q (w 0x13d43dc8a130fa1 0x34c45ae46cb8d96 0x11cc541471d84ee 0x4fc53c8a170e3a) (w 0x110c3e08a810e72 0x28943144473814a 0x13d429084728e3b 0x14e428385030a16)))) (q (q (q (w 0x147c3ea85370a76 0x1ce43ea4473915a 0x1ee423987d10282 0x29428584f50a3e) (w 0x2a0c15b86fc88e7 0x199c38e42b7827a 0x55c06f813c8dfb 0x1b2c0a083190d4a)) (q (w 0x1f543dc82b70fa2 0x14ec28184f50a3e 0x142c2398b9f0a6e 0x1f44365887882af) (w 0x1ce215bc0a50f72 0x343428f87d509ea 0x11ce3e880a50a16 0x142c5cf80391159))) (q (q (w 0x32dc08c838c8d4b 0x664190862911e6 0x4645ec86c88c53 0xe3c29b838d0c76) (w 0x1c314819b01ea 0x140c283853b006a 0x22b4285803d0a3e 0x1f3207ac15708e6)) (q (w 0xe3208ccd0118e2 0x199c19080e5144a 0x66c1928118871b 0x18ec4818ab1071a) (w 0x3d400480a50cce 0x14dc29d85070f22 0xe3c01e86a508e6 0x55c45680350072))))))) (q (q (q (q (q (q (w 0x50453c87d0806b 0x110c3e08739027e 0x14843ea87b90336 0x29428584f50a3e) (w 0xbbc6d687de807b 0x1f0456187dd0dfe 0xf43ea87a50886 0x140c27a851f0a42)) (q (w 0xd451e80a50a0e 0xb8437f403d8a16 0x1f543d287cf0fba 0x142c01a8a3d09ea) (w 0x1c3a07ac51f1b6e 0x26c0ce87cd03be 0xb6c0f3820500f2 0x1bf418488cd0d26))) (q (q (w 0x36dc07a829719f6 0x141c28585210cce 0x664052853b0a72 0x1fb207ac03d0642) (w 0xb242e387e511c6 0xa2c052815903d6 0x33ec18681e7165e 0x1abc3688247027e)) (q (w 0xfac19080a50cce 0x91c3ea41198faa 0x46414b8cfb027e 0x29429b851f0a42) (w 0x3d607a803d006a 0xf601e8537165d 0x1e943ef82ef056d 0x3d43ea803d147a)))) (q (q (q (w 0xd628f850b006a 0xf605185690659 0x369a07ac6110ca9 0x10bc6d34119982a) (w 0x1e44130895a82af 0x9bc01e866e83d7 0xd44ad824704b2 0x1e4405287d50cce)) (q (w 0x1f4468681eb0f9a 0xf6290851f0f72 0x1a440f5c4b11231 0x37940ab8a3d0f4a) (w 0x199c01a8b9311c2 0x10bc052851f0faa 0x7c417d42b7807a 0x30b43e680a30fb6))) (q (q (w 0x29401a82b704f6 0x1ee43e883191a1a 0x20459f42b7807a 0xb4c33f819d0486) (w 0x18343ef8ab105da 0x7bc0f48339054a 0x28f437486c10516 0x3114357872d05f6)) (q (w 0x343429087d3014a 0xf43dc87d10632 0xa9615b87dd04c6 0x23a451e808514d5) (w 0x17142ab8b1b0ce6 0x315c27987cf0726 0x79c3e688f90886 0xa9438f86e91222))))) (q (q (q (q (w 0x21b4357878505f6 0x1f5429082b70fba 0x1f4418c8d0d014a 0x147c333803d0f72) (w 0x1e242aa8aac807b 0x1ccc280845f094a 0xe6c33b86810e46 0x110c27984ef072a)) (q (w 0x183a152c0fb01f2 0x1e2415bc5550b4e 0xb6e25780a50886 0x13b45288355056d) (w 0x1a0c39982db072a 0x149c15281451b02 0x14843e9803d02aa 0x3e407b80a50886))) (q (q (w 0x147c3ea87a501f6 0x26540f9871f1142 0xade6eb87cc854b 0x29441de834d12a2) (w 0x117c2d3868685b7 0x1f6439182db0a02 0xbd40a285530cee 0xe644d088f90ab2)) (q (w 0x1d140f982a50b4a 0xf40aa8527132a 0x29422185210fa6 0x1e9407d80f901ee) (w 0x1c7c450851f0faa 0xd2c2ac8a8e81f3 0x29646588ab30c32 0x2eac4678b2f0336)))) (q (q (q (w 0x121c3ef849f069a 0x3e43888cd7164e 0x1e9422180a510da 0x199c01a85210f9e) (w 0x3e601e851f0faa 0x3ee05282931395 0x1f5407c87a7125e 0x7cc5d241558a3e)) (q (w 0x3e428f87d5132a 0x33bc43642a58c22 0xa9431b849f05b7 0x3e43d38155014a) (w 0x3e63e8851f0faa 0x8d403b84070269 0x5ac0b8800701a2 0x250c1a480eb029e))) (q (q (w 0x1bc08c40778c42 0x199c01a817118ba 0x34601e80f90306 0xd432e80770cb5) (w 0xf407c81830cce 0x199420282a880ef 0x1f743c887d904de 0xce208cc0a50fbe)) (q (w 0x6c45588511013e 0x27e052807d0f9a 0x153c56f85db0e0d 0xf407c8183006a) (w 0x1ba404f83da82ab 0x21b435783991142 0x2943e987910fb6 0x2bcc07a82b8813f)))))) (q (q (q (q (q (w 0xd4290809f0886 0x1dc18980a50cce 0x3e40ab851f0faa 0x27e3338035162a) (w 0x66c04f83f702a9 0x27e01e80770656 0x26940dc81bb1aad 0x153c28f823d15e2)) (q (w 0x3e40c18035110a 0x312c57840f5807a 0x5562908389006e 0x11dc0b5c0d508a1) (w 0x4620ddc0eb026a 0xf0432881bb182a 0x153c0aa80f50aae 0x199c01a8521110a))) (q (q (w 0x1dc01e80f90306 0x3d628f809f0c7a 0xa8406b80cf02d1 0x40430a8922819f) (w 0x51447181ed174a 0x23e43ed87cf0286 0x3dc16a87d10fbe 0x153c24f80cf05b6)) (q (w 0x22e42e383c907a2 0xd429086211266 0xf407c81830cce 0x1c6404f863d014a) (w 0x147c3ea899503e6 0x4f2067c0f50396 0x153c21a80f5806e 0xd1c1a484d501d6)))) (q (q (q (w 0x60c01a8521019e 0x66c04f803d01f2 0x1de01e80770656 0x3a432d861f01a1) (w 0xd433381990652 0xd2a04fc03d01f2 0x153c32e83c90a12 0xf407c818309ba)) (q (w 0x199c01a865b0c32 0x18da067c09f00ee 0x27a428240d18ca2 0x1dd40cd84dd0a9e) (w 0x137405280d10f0a 0x60c01a809f00ee 0xf4067832b01f2 0x1e6a01ec51f0faa))) (q (q (w 0x1de1aa86f1159e 0x121c16285650fb1 0x1d9c03b84430d0e 0x1dd448387d51242) (w 0x1e1433280f30e22 0x2942ba81dd10da 0x18dc31d863d0c22 0x147c29089e9156e)) (q (w 0x2bb203bc035007a 0x2c7c2a7818504de 0x166c31e8665120e 0x29431d85750b2e) (w 0x186433383270cba 0xf4552819b0c6e 0x319c206409f806a 0x33e30c86510696))))) (q (q (q (q (w 0x1e945d581210675 0x1ba4067865d0626 0x1abc3ea83eb0e22 0x166c0ee80f310da) (w 0x147c29086670b22 0x28f4052803d006a 0x3465d58d28819f 0x1dc31b80cf0c75)) (q (w 0xd401e8aa50336 0xfac16d4077813e 0x27e0ee80f30faa 0x1c443ea8bab0ba5) (w 0x147c052852110da 0x25f42eb8558819f 0x136429080cf13da 0x29424f84dd013e))) (q (q (w 0xa7a067c51f007a 0x27c26c89ed0aa2 0x2aea07cc49f09ba 0xb5414582ff0b7e) (w 0x1c4464c80f707d6 0x197407c855710da 0x27c31a8611019e 0x199c01a851f0a42)) (q (w 0x137424f803d014a 0xd4552819b00ee 0xa1c3c84077807a 0x15c4450834d0fba) (w 0x2dd405281e110da 0x28cc2ab807b036a 0x199c102875d1446 0xc4c59d86be813f)))) (q (q (q (w 0x33e3e68059061a 0x369c0678cdf0135 0xfdc1c985c30bae 0x199c01a83dd07be) (w 0x1a44370868d1142 0x27c04b807b014a 0x3e6290803d0c7a 0x33c2ba89cd1b4d)) (q (w 0x171c2eb81b90ae2 0x17449b85c30aae 0x3e41a68cdf0136 0x27c3338035012e) (w 0x1b84290803d0c7a 0x25e05286910eae 0x8f42f68dfd12a5 0x369c0c383f7027a))) (q (q (w 0x13541a48667006a 0xb4c5788d730cc6 0x15d42c981e319ea 0x1dc052803d0a42) (w 0x1afa067c1b90a3e 0x153c32d81730626 0x265c1a3837d0c42 0xd4290866706da)) (q (w 0x147c05286910dc2 0x33c6de800881f3 0x33e01e81b90ae2 0x17bc1c380b912d1) (w 0x15d40f081e30b3a 0x14fc1c84119814a 0x20c201dc03b016e 0x4860528969173e)))))))) (q (q (q (q (q (q (w 0x11da01dc42b0075 0x369c0ef80f10a7e 0x55613185f081e3 0xec57880f107ee) (w 0xc9c32881190242 0x15c228830d0626 0x17142e38007126a 0x155c2df8bc90cfa)) (q (w 0x1f3433380f9019e 0x1d5c290863d013e 0x147c03b80a50d22 0xd401e819b012e) (w 0x4660528154819f 0x2e405e818500f1 0x48434a87968243 0xa416a8a750516))) (q (q (w 0xfdc001851f003e 0x17bc090896882ab 0x15c42ba81e103c6 0x4641fb840502aa) (w 0x199c1d585c30b8e 0x26540f980a50c7a 0x19f42ab8551036e 0x2bc20aac5210006)) (q (w 0x33c0aa83450692 0x66c04f87cd012e 0x1d5c290803d0c7a 0x25e03b80a50d22) (w 0x33e002869314cd 0xec2b889690c65 0x1afa0aac5210b26 0xfdc08c41b5973e)))) (q (q (q (w 0x55457881b501e2 0x155c2e385d70ca2 0x14c02c89350df6 0x1b842288a67029a) (w 0x1abc36086910eae 0x33c07c8313014a 0x199c04b8985064e 0xd40cd809f0f9a)) (q (w 0x148401e851f0c7a 0x14fc0ef405380ee 0x170c32884770a7a 0x199c1a483ab00f2) (w 0xf419380350a42 0x2abc2c9803a80f3 0x6d403c893315e2 0x199c01a80cd01b2))) (q (q (w 0x1b8431e809f0f9a 0xc4c03b80a50d22 0x19f42ab803d064e 0xc4201dc521000e) (w 0x26c2a8803b177a 0x3e402980070cfa 0x1f544c28327019e 0x26540f98667012e)) (q (w 0xd40cd809f0f9a 0x1dc290803d0c7a 0x48201dc7dd0a3e 0x46400f81e107ee) (w 0x21444f68bad17c2 0x29434887570a42 0x30ac3ec40538a3e 0x1f7a04bcd1100f3))))) (q (q (q (q (w 0x35140ce805300f2 0x1b0457486910eae 0x1f7429080a50d5e 0x175c2da8621068e) (w 0x199c32e865b0b8e 0x66c04f87cd0412 0x79c01e863d006a 0x14e29080770076)) (q (w 0x98c19c82d31561 0x1f746a2819d014a 0x1b04029831305fe 0x1a4435787cd0dc2) (w 0x18f40cd809f014a 0x79c290803d00ee 0xb4c04b403b8076 0x1f746a2819d0b46))) (q (q (w 0x1abc3e687570d82 0x8142da80a50d22 0xc842e3830903ce 0xec0cb894b16ca) (w 0x1dc01e8667006a 0x29447187da8077 0x171c4d681e700a7 0x199c32e865b1646)) (q (w 0x23bc33987d880f3 0x1a4437087dd0a22 0x28f407a8b9e812f 0xc4c052809702e6) (w 0x1d1431e87db193a 0x294123409f932a 0xc4409f87d50a42 0x147c333809f03ce)))) (q (q (q (w 0x79c04b8c9c813f 0x199c123813f0622 0xc4c4ca8745014a 0x109423a88b8812f) (w 0xd404f854f182a 0x25c5cf81730cce 0x147c31e87db0faa 0x27e01e83270a42)) (q (w 0x33c18880590135 0x2fc16a81e704ee 0xf4407b8053016e 0x28ec38382db0b8e) (w 0xdc04f849f0a7a 0x25c0b98a3d173e 0x66c33387db0faa 0xf403c83270642))) (q (q (w 0x18f401d80a5006a 0x14e290851f00ee 0xdc09980f70edd 0x1645cf82e480b3) (w 0xd141a484e511e6 0x127c29f8a3b0bc6 0xc9c190819b0cce 0xd401e80790626)) (q (w 0x1dc31e803b014a 0xb92029c0530a3e 0x25e5cf8059814a 0x1f74288867301a1) (w 0x1c4434886e10faa 0x1f3204fc0a510da 0x3361f58759079e 0x5cc0c3809f01ee)))))) (q (q (q (q (q (w 0x332067c51f0a42 0x33607b83131676 0x3dc06680370269 0x3d459d809e819b) (w 0x109445c8475019a 0x25c067854f182a 0xc84193819b00a6 0xf429080790626)) (q (w 0x1dc01d863d0a3e 0x1f5201dc667006a 0x1484185813f11f2 0x265438c8667007a) (w 0x1c8440640538a3e 0x200203cc0a511c6 0x26f455d40978e42 0x25c03c81e71556))) (q (q (w 0x14c1458a2d16ca 0x171c2ac803d0a42 0xd432d86110cba 0x147c01d80a50cce) (w 0x28f40ab8b9e80a7 0xf7c6e8884c80f3 0x20c44de8bab0fb2 0x1f6c03c83990a22)) (q (w 0x1f4c45083130ab2 0x1f5429080a510da 0xc84193819b0a3e 0xec58a803d00a6) (w 0x14e03b8667006a 0x1e46a882591061 0x66c2ab8313064e 0x216405180a50cba)))) (q (q (q (w 0xec58a80530ba2 0xf433380350a42 0xa2c39d403b80ee 0xd401e803b0baa) (w 0x8bc05b8284806b 0xf65d087de8077 0x22a41f9805d0e6d 0xd642b0405390a6)) (q (w 0x1e8444e881880ef 0x5d40bb81790f6e 0x75c0e7856280f3 0x27e1a48248812f) (w 0x3363fd85530ff1 0x211a067cc030fd9 0x20b400640f18952 0x3e60f8886481eb))) (q (q (w 0x223201fc1e3007d 0x379c63b41198246 0x53607982d30243 0x24220aac0911b65) (w 0x55e412881719a2 0x15620bbcb85041d 0xeb20dac9ef148e 0xc4e986010bbe)) (q (w 0x6ee69d87cc8373 0x35f45888b3d0a91 0x110c156860e8397 0x1e0c0f987d503af) (w 0x244a0dac1b5014a 0x78e00180210052 0x78c16880230539 0x291c00181b50516))))) (q (q (q (w 0x21b44238c00836b 0x5ec3c841e39022 0x281c14581d682f7 0x2943c181f30faa) (w 0x85463841ed83b6 0x11b450342098f22 0x8be10a8446841f 0x3dc0068811041d)) (q (w 0x6d4290815505b2 0x27bc2a881ed0386 0x331a107c1c301e6 0x1ae079855700d6) (w 0x83c03580a50411 0x7b40aa87cd001a 0x1ae0da852118ca 0x55640c8a0b102d))) (q (q (w 0x204c40c8d350f5d 0x2bf4408884702ae 0x2941fb8421083e 0x5520abc7cd00d6) (w 0x55640c87af05de 0x18b410e845f19f9 0xbbc3178a3f088e 0x1a443b886af0dd2)) (w 0x1f7c423899d0772 0x1b5814a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(6,123160269013145),(7,2213875032013177929754),(11,8486502173637977514081),(13,614090803521227667738425557089),(23,1013428126947156118),(25,6752269527285920596103),(26,1843423),(29,594274089530533616215502471304),(30,136349643120727),(31,128102769434758),(35,911193692718559914615343013959),(40,544750443661985150461935739019),(41,69823657410009292852551878),(44,131951059501088),(53,7896138811487173083271),(59,7261360160768925175141195976376392),(60,1117014761431900189),(73,67103057766500568564629638),(75,1612345298024603689),(76,188022394642502),(79,75264524660122166715080909),(80,7969961830323932283026),(81,132506923532469),(82,129),(84,102816082436129),(85,16712081580),(86,66498631664601462463430801),(96,1013431976445845649),(97,106692426361853992258240541),(100,1004415428926439581),(101,136905372664015),(102,1053968769124950074),(103,1053968768856514614),(104,1540357530223042582),(105,8302034750494813167761),(109,9224362895299156836384),(110,69521425806464302900519009),(112,123155772473377),(115,64383048328715367900954771),(120,4722911471756710117408),(121,136901748514982),(122,569520126145240954462455267481),(124,91277847448039477437923375),(125,32439351566358),(139,8228180197664971964550),(140,1085496718383448252),(142,1126002722791047322),(143,74055008486140484449968273),(144,5071218968805221827073700973969554),(145,1085496716839944380),(149,13356496611057450049583),(151,16711835794),(163,1121528812863389868),(166,5071218968805221827072050834112658),(167,66497856892333821558685842),(168,136904768323752),(170,5030631860629925420212055469056032),(171,41210733353442742770227469030754812039),(172,136351656902713),(173,66800826086393288456257672),(174,1085497266461343889),(175,8264934056631018258465),(176,72845418363038630533013646),(178,98967926169768),(181,14363025559),(187,579418808948415062281202778248),(189,10201727009),(197,837770148085883052),(200,72846045714492562034884760),(201,616567892525618061064776859854),(212,31131758528153741401669642),(215,6125540256393235927987932551790632),(216,132503433502889),(217,96218610016391),(218,9150048984653776551961),(220,596757829287291979568898220167),(221,932345739991900206),(224,8301967174510170022033),(226,69823804979453883109982342),(227,69521425919072438211379367),(229,9187491980683198595229),(232,579425762153675467284199104716),(235,1666460520423284786),(237,1053969320290738311),(239,594274089419844137426158207116),(241,614085967227338116648910716950),(242,8892371075658583056529),(245,124528251687765581783891993),(249,3416435),(250,13355924648406880313355),(251,6368939076971017257972522568499240),(256,1085496717980688557),(261,8892389113697733558444),(266,16644243513),(268,1008923428546789520),(269,13429720619805338624043),(271,1130536013192208592),(276,97318390079534),(279,1116976279061921824),(285,1116992773615460380),(287,6125540257300004097690147737665578),(303,707145415577936006),(306,4722875446807444709393),(307,117277610995353480843231249),(308,224857711607857),(309,8191349783555661750414),(311,16107307057),(320,1085491220154351776),(323,12322933991431280402446),(332,118209782390931),(341,1819518574713471015),(344,69521425955103986492752072),(345,56826413324833400894414988),(347,1040455772025577518),(350,435807790716356108556700885127),(352,59822521210098784730594229708680224808),(359,70729023460508926341406892),(378,916185040805901156987932467227),(381,576493741612023834),(382,747786514375157185341655736334),(384,999912930488664206),(385,8117288054694178029595),(386,132506252337312),(387,1121520016166191137),(391,70372771168288),(397,13208350699117684908079),(398,62128917012509),(411,1121528812326690989),(414,175925887369248),(417,216059672625224),(423,26297235985448724523532298),(427,70729798237268071574225031),(431,26599578134318276101464086),(433,1040453574210543817),(445,1121528814205984944),(447,616566985831266860891777908936),(449,75264524601570973110100144),(464,9187564026180326891665),(468,9224430507025914781835),(471,128656686538895),(473,8523328107792261324935),(479,102816552427690),(480,9224435015574619824334),(482,111611974221965),(486,13872496536165609562167),(487,131945422250016),(492,1504246261309063238),(493,1504246261309063182),(494,1504246261309030414),(497,74962293151167066548863143),(501,117659959230487),(502,7933036814230610911367),(517,1630361895893065770),(519,29017319088589939268976656),(520,75264635367607107359219900),(523,68010268680584050488115357),(536,4722911482202070376473),(537,137455128420525),(539,1080987070167130256),(541,9150688541435227218069),(543,7969952794534623781014),(546,3210107309380807507974),(547,70372502667296),(549,96722330548270654896406560),(550,1049465170840576134),(554,1062970470822207634),(555,69521130730605173787492486),(558,968387729405624455),(560,1013428677844017325),(561,842258351462817825),(576,1540279456911474758),(577,1540279456911474710),(578,4722830402015615115286),(579,1540278906820018198),(581,16711950549),(582,9187577550721627865222),(592,1837521980254511180),(602,1837521980254421017),(604,70725112282324409625468942),(607,36271058496239748084465688),(608,11142887365091176865806),(611,9224457507731615899821),(617,1121520016770343085),(625,9187491980680044454033),(629,127558852591655),(630,190221686292554),(631,190221686292506),(632,190221686226970),(638,1837521980522823709),(639,1085497266461581488),(648,1116992771736436768),(649,1085496717980836013),(650,1558298802887548957),(651,12987052816778052313120),(652,136904298864847),(653,1558374127755821082),(654,100949475365906288218857486),(663,544988887400505424),(664,12987084341976316444704),(665,12987084341976316379168),(666,72846082666534654858330288),(672,136905372663886),(673,106390195037559124419862560),(674,576522881690370096),(691,8560329705974331482318),(693,70729798237272470224715911),(700,15101304860),(701,15435915363),(702,36573880323514957748928556),(703,13208413748962376736809),(706,36271648864101102483046444),(707,72846488431799449416040480),(709,1085494518890602672),(710,1085494517749383337),(716,616564870211069025041126121676),(721,9150666051479267508390),(723,12282150963),(729,576519582752784426),(736,544997684231733304),(748,71637525718743957326094478),(752,1121499123834757255),(763,103375185313602399407554632),(764,130307833077937),(782,1121531011081502901),(803,1058442131310518414),(804,127558851780647),(807,1121528812796502220),(809,569519521129041418775824752775),(815,118211392749703),(818,3473536),(821,508960090113040416),(822,8486502194534135013582),(824,8670987631525918793884),(826,954876934147858567),(827,213856219643910),(828,69521425946094037854437510),(829,216055242899462),(831,213308745809960),(833,224851335921670),(834,224853617901608),(835,70376529477682),(836,3449143),(837,8707854096975793406098),(838,428),(839,3547451),(840,3383424),(841,10470252679),(844,1062978719843836077),(845,3099395317540793450536),(846,3186967),(849,9187437903399454187670),(851,1080934286293073968),(852,216057524879400),(853,1787960391637499929),(854,220455571390504),(855,3539072),(856,916111900756938981679667970088),(857,1058470170803527855),(858,3186983),(860,576514084792041504),(861,576514083986341917),(862,4722830383871055749134),(864,3547439),(865,33851841631294956146851856),(867,3383607),(870,8633913996085943459883),(871,2810167),(872,3547447),(873,1445688469694636058),(874,3416379),(876,129207784399021),(877,13208332681418425950255),(878,12987016787981637378080),(879,1085491220153868441),(882,10201341985),(884,3547457),(885,3187015),(886,66524144861216),(887,218258695880776),(889,222656742391880),(890,224306009833544),(891,549710062648836114465542234251),(896,62126165450784),(897,3481935),(898,103916131229862),(899,123709622419609),(900,194069708595270),(901,117657945514073),(902,3449175),(904,3514711),(905,123708950913169),(907,2892123),(908,3416411),(909,1126036262459154605),(911,3514715),(912,70376529518642),(914,4722848424660461813839),(916,134702188298408),(917,13577312604388260962351),(919,1126032412759138461),(920,11806492700365767835677),(924,70374918905882),(927,544988887400448032),(929,515044717463179285298995609736),(930,3416427),(931,127005875159086),(932,8523206506205483950226),(933,9187577558970112729134),(934,851282596436779177),(938,132505983885488),(940,842273747377684630),(941,8892375597952793968813),(943,11142315338119445266446),(944,4026925088),(945,2744448),(946,62870636662092568835793031),(953,36574286124865180886564896),(954,3449191),(955,4722911482202137485337),(956,999913480378474635),(958,67706708771828323725033504),(959,508960090381549647),(960,8523395675534191083655),(961,3408000),(962,3440768),(963,9150670554528199868616),(964,576517383058546767),(965,8302034751047253360797),(967,65287897906425678936473735),(969,95667176218673),(970,8191327264458147504329),(992,1053955571093045330),(1008,131953073455153),(1011,9150593984536427307062),(1016,66496823744058005826723980),(1018,8265105217604838694970),(1025,122060220260487),(1027,1085495068377948360),(1028,67708074123674889355853998),(1029,69521425946094587946270859),(1031,1116994974383554617),(1032,1117015867252736089),(1043,12322934001327489499206),(1044,14832836817),(1045,8744756606617729450126),(1046,8486322025807343861928),(1047,9150621011629736509529),(1048,70372771102752),(1049,8670969627573977489550),(1050,3449209),(1051,3088705),(1052,67103057766500569101770919),(1053,119311441690777),(1054,13872496542763753201752),(1055,38690090808156164995727385),(1056,73752592536779443454320793),(1057,576527280542253112),(1058,1121528813870309583),(1059,576514084523606048),(1060,131951059804241),(1061,3481959),(1062,576519583088295974),(1063,544999334170386520),(1066,8191331766408306016398),(1068,1085496717980844236),(1069,544997684231667760),(1070,116562259992721),(1071,4021867640762111950892),(1072,4021867631414115401768),(1073,1058448728514674830),(1075,100617059221639),(1076,100617059246215),(1077,56825306493165181198278796),(1078,3506304),(1079,1013431976781357201),(1081,12282380311),(1082,8191322754810400415879),(1083,1040433780786364591),(1085,11142315338119512449038),(1086,11142887365099632590862),(1087,124523824041332732282142752),(1088,1396182408629731366),(1091,132506722082992),(1092,16376332408),(1093,66498483964537087903039633),(1094,132506923630800),(1095,132502963167313),(1096,1044962122311065775),(1097,136904768675993),(1098,1126032413766205642),(1099,1085491219751624864),(1100,3514721),(1101,316941969755170280864213106705),(1102,123709957546129),(1104,3514703),(1105,127005874331694),(1106,8302003221998886633617),(1107,1035894442332651568),(1108,1040449725382910154),(1109,123708950970521),(1110,15101305032),(1111,9150666051479267893455),(1112,1040432131049119914),(1113,1666385744035799095),(1114,3481903),(1115,15033663521),(1117,4787193422950786419182440184782988),(1118,1657452763560927249),(1119,1040432131183337622),(1120,136345952133207),(1121,136354474958935),(1122,136905573982361),(1123,1117015865104793657),(1124,213310893555784),(1125,1818811),(1128,1414163272303042586),(1129,16779059407),(1130,132506252452049),(1131,792356587177355434948380983328),(1133,71032915230467257751773318),(1134,1085494517279613073),(1135,12987624843750588809241),(1137,576520133112619050),(1139,1085468127255675049),(1140,1040432130981970062),(1141,3911169165215450349574),(1142,13208413754460270542886),(1143,15704318051),(1144,1053968771675086944),(1147,932347939015483531),(1149,999917329071677587),(1150,69521425950597084236365958),(1151,1117025214175510701),(1152,134702658117778),(1153,102816619372691),(1154,4464621025927824343072),(1155,3481969),(1156,544988887132012576),(1157,8892344075504718160017),(1158,576519581544865806),(1159,9187564045425672847533),(1160,3449203),(1161,8634076139426088599690),(1162,6494024117452704669832),(1163,64987400504012844940984455),(1164,124528251687765581851000857),(1165,576527279736946744),(1166,999912930018443345),(1167,132503030833168),(1169,1918659564040838266886),(1170,50780788071051228687237254),(1171,1117021357562339383),(1172,8191291231259122057351),(1173,8633913992245169733770),(1174,1396148323836420118),(1176,70372703944733),(1177,1126036262123962580),(1181,65289927079803932852248712),(1182,132506923581610),(1183,132505379938449),(1184,1666385743700254775),(1185,136355885293748),(1186,32438814507037),(1187,137451570896989),(1188,3481963),(1189,137454792966325),(1190,103915594293390),(1191,132506923376816),(1192,13355929156954645553199),(1194,8892330556458223648903),(1195,1103508916796055759),(1196,4722848401019082522671),(1197,32438814482449),(1198,1040450275608486038),(1199,108208048433055081740124230),(1200,1085491220020134095),(1201,123160135016604),(1203,131955220553809),(1204,131951059410991),(1205,69521425950599287017750662),(1206,1013428127551529110),(1207,1040449725315760270),(1208,56826413324833400558870668),(1209,9150670557827942711496),(1211,97315369451552),(1212,123709622509772),(1213,968389382498336903),(1214,136904298930380),(1215,1396218142824783910),(1216,14832787602),(1217,123709286916303),(1219,14564376727),(1220,14228807835),(1221,132506252378321),(1222,14564352146),(1223,72544219934816898037104779),(1224,1013431976446238880),(1226,416),(1228,12987016787981636993041),(1229,100617461899411),(1230,576514084792107040),(1231,1013431976244936864),(1232,576519582350196815),(1233,614091105900292574227858055366),(1235,132506923434153),(1236,3758489632),(1237,132503030833198),(1238,1126034609567867050),(1239,1040449725315375251),(1240,172633795026994),(1241,999913480378343563),(1242,38689205310397982976507930),(1243,1126029114627186893),(1244,13577312604388730871887),(1245,12214804537),(1247,13577348635934797389872),(1248,1035925232752582790),(1249,100616656593031),(1250,5903647236803349586055),(1251,576493191587774490),(1253,576491542320398358),(1255,69521425955105635693084872),(1256,53332488683545),(1257,999913480378728583),(1258,8191286724910715617415),(1259,1085491219147604103),(1260,69521425946094587946287304),(1261,1121515066954801321),(1262,569519823360496332880223518854),(1263,136905574064343),(1264,1121520017039089872),(1265,1035928531555958952),(1266,13208413754460270772294),(1267,14161469587),(1268,136904701575337),(1269,1121523315976364201),(1271,1040455772629557383),(1272,1121528813870317781),(1273,1085462629361762350),(1274,1121528814138654798),(1275,71032878404550149388493005),(1276,1121530463741853863),(1277,1008908581313396769),(1278,9224435015574619799756),(1279,1013431975707648145),(1280,1040450275608510671),(1281,1121528814205984976),(1282,11806425144171730042905),(1283,12282380423),(1286,72846488431799447536992288),(1287,118209782145162),(1288,1035928531555983534),(1290,138002401157258),(1292,123709890961623),(1295,203426093613138),(1296,7564079388915934544008),(1299,75567051285455598970831048),(1300,65289410557456870878118033),(1301,16711876725),(1302,1126020865135575208),(1303,544757697290793403921059741836),(1304,1013431975908974745),(1305,1058448728514699406),(1306,14832697501),(1307,7674566190327541407759),(1308,4132561606655254822952),(1310,10470228001),(1312,999917878962192582),(1313,1085494518957547718),(1314,203424885801010),(1316,1121523315976626377),(1317,132506990485703),(1318,132506990485680),(1319,8191327264457341984921),(1320,1504253408134668358),(1322,103915392925853),(1323,222108463186019),(1324,137455329837229),(1325,1630361895557636173),(1326,136904768463029),(1328,127008761258150),(1329,8892389113697934983342),(1330,8523395679932774531207),(1332,132506923507913),(1333,100615582834826),(1335,1058449279075721355),(1336,968358042658750598),(1337,118207768879242),(1338,100617193595030),(1339,13355929156955920621615),(1341,1085491220020125856),(1342,122060220801225),(1343,8486340044054479618216),(1346,75264524651119363426238638),(1347,16711065689),(1348,9224457533572756660429),(1349,9187564032779745624237),(1350,136903762043084),(1352,102264984453263),(1353,136903761952921),(1354,1040455771018895529),(1355,136905372786904),(1356,136905372664009),(1357,7969952822571901829256),(1358,75264155666690598900261017),(1359,16712007861),(1360,1004420926685913241),(1361,1126034062026694837),(1362,136903963140277),(1363,8228094636421025251474),(1364,8265132240304329556001),(1366,70376529608786),(1367,130302598029450),(1368,16644489273),(1369,129207381631133),(1370,1925342),(1371,136905372663977),(1372,7969754636150751019153),(1373,128658296438834),(1374,1121520016703463627),(1375,7932807100959110078600),(1376,1504261104783188038),(1378,12684951709),(1380,8892393620597372199057),(1381,64987289796530653948436616),(1382,53199119357155448965939336),(1383,1657386792259280913),(1384,16711065705),(1385,1044962122311327951),(1386,69521425959608685430431946),(1387,111834272093205015187308572),(1388,1612347497450889286),(1389,16711876821),(1390,136903694844104),(1392,932325396946477190),(1393,113809252556943),(1394,1085497266528428177),(1395,1085496716772614289),(1397,1126034609567867034),(1398,111230030490289986723242032),(1399,9224489058769745641677),(1401,134156593750236),(1402,118761685901513),(1403,1666390692912095282),(1404,8302034750498034417817),(1405,576487143736950822),(1406,15033630753),(1407,121510599155912),(1408,72544146395566073112510632),(1409,1126036262459244717),(1410,8670969628123868012742),(1411,132506923507916),(1412,1117015867454570701),(1413,12618036865563303231567),(1414,1044962121035997319),(1415,972877035515871256),(1416,9187491980133442781341),(1417,1121528812594897041),(1418,1126036262459506893),(1419,8892344075503845859467),(1420,1121523315976560841),(1422,824258249356419210),(1424,10469777441),(1426,1612416770911297606),(1427,188022394642454),(1428,136903627759817),(1429,576504187979350030),(1430,1085489570551292105),(1431,16711876789),(1432,1126036810805772469),(1433,137454792704093),(1434,9224493567318249242833),(1435,1121520017173250208),(1436,1117010917370249273),(1438,1121520016837714127),(1440,9187582063123053093072),(1442,11806461172968749006865),(1444,8191327264457341853834),(1445,972895730905047175),(1447,123709890822301),(1448,8302034751047790559389),(1449,11806492700365566509081),(1450,1126002723327918234),(1451,38689205292380284388638749),(1453,1085463728873414798),(1456,8191286724913870004363),(1457,8486322025257252274310),(1458,137453718905011),(1459,129757137567931),(1460,1085463728604979342),(1461,12322861933837510909966),(1462,8302034753246746378385),(1464,8117414157133615882380),(1465,8597218666330316988586),(1468,132505111339181),(1469,8265118744350733107257),(1470,96218677100583),(1473,132505111232685),(1475,9150670557827942441133),(1477,98416425255046),(1478,594278926894208215643443478672),(1479,127005875363990),(1480,1396148323836420134),(1481,137455128150189),(1482,7969714102104837243027),(1483,968391031765778567),(1484,8265082711149895884847),(1485,1630427866859126826),(1486,1040455773166624934),(1487,10470162465),(1490,1666395639640449079),(1492,72544146395566073649102998),(1493,126457662332999),(1495,1121528813870399654),(1496,8670969628123867521163),(1497,134156258083003),(1500,53330005327897),(1501,8634121188615428358312),(1504,103916332572838),(1505,1035947225669755014),(1507,1121528814205796553),(1509,113259361722383),(1510,614086269754220192650973413528),(1513,56826413423925238221193362),(1517,1117022462577959092),(1519,6678442016945168629896),(1520,8523413693231168536710),(1521,68010268667061703579771020),(1523,6862977020473640075402),(1524,1117025214175502509),(1526,129207784300717),(1529,134704335896755),(1530,1008908581582118970),(1531,72846082666534655193514137),(1533,7932924208295196156042),(1542,1040455770549117063),(1543,6899893028269067485329),(1544,96217066512527),(1546,123709286916241),(1547,127005875372207),(1550,8892344075504718643412),(1551,74962256293718160636829871),(1552,9224457533572756398253),(1553,9039909001650465210507),(1554,12987016787981905813536),(1555,8633913992795529773222),(1556,127005875372078),(1557,13577348635934797389871),(1558,132503232192657),(1560,576519583088328746),(1561,179773641162792),(1564,15571026040),(1565,71032878404550149321121931),(1566,1099008064873668765),(1567,544997681010171936),(1569,9187564043223428407462),(1570,62126433886240),(1571,83571004678233),(1572,4726370957172189611122971573862534),(1573,1080981022584717456),(1574,70428415494743934782554318),(1575,96768768655499),(1576,16443400338),(1577,102266863780006),(1578,73753330487613782400401580),(1579,576493741612130330),(1580,136353803935833),(1581,36574027811894756190429241),(1583,8892344075503443116185),(1585,8634076139426289926282),(1586,15033565217),(1590,7969808679346547925128),(1591,134703866249397),(1592,576491541783379985),(1593,1121528814205788361),(1594,1080994218401956011),(1596,1612347497450889254),(1598,130305752514731),(1601,824257699600760999),(1602,69823362217046124644319377),(1603,74962293209700666021634215),(1605,9187577558970112794774),(1606,96768768565387),(1607,102266863739049),(1608,10469777501),(1611,113811198722191),(1613,71032878404550149320876171),(1616,747786513489713465411993206831),(1617,7600851288121161212048),(1618,1058442681200779430),(1620,62871780364736984255660168),(1621,905332936777318548),(1622,118209782366361),(1624,122609305231517),(1627,842273747646120104),(1628,9224286370945775779996),(1629,13872496542763753201720),(1630,1022417732472488078),(1633,13356163207),(1634,1360182748199043086),(1635,842273747176317063),(1637,15704121419),(1638,134156257820859),(1639,1666460512773005362),(1642,5792966772361025167496),(1643,1540297598852866070),(1648,16711819465),(1651,74055192791440091363262632),(1653,9150593984536695742522),(1654,118209782145048),(1656,554660008236503444125805297800),(1657,127005875388591),(1659,6899906528621179781254),(1660,4464639028780387893288),(1664,9224218816400804126867),(1665,8486430115490425069607),(1666,102266863665299),(1668,75264524642109965081100456),(1669,70729023428980979902242951),(1670,10469466139),(1673,1085495067438088337),(1679,98967926202513),(1680,100616455266439),(1681,127005875183751),(1683,10847144907794660253719),(1686,66496823744058005491163275),(1689,8523395675534191108231),(1691,1914089222441812010),(1692,932341891634380939),(1695,136905574195431),(1696,136905574064281),(1697,1085497267669303441),(1698,1360149213027319846),(1701,1121515066753458342),(1702,8302034751048058667153),(1703,1013429227197423769),(1705,932356183070220359),(1706,48362825755862776908226697),(1708,34155733450810477590773809),(1709,8302034753247350784207),(1710,8191291231262276198539),(1711,13726043988679308247090),(1712,162181455118376),(1713,136904768585881),(1714,1121528812057993369),(1716,9187564039927511089312),(1717,72846082666535204345479328),(1718,1013431976714248337),(1719,12987084341975443939360),(1721,117657945956491),(1723,1121528813870252205),(1724,9187491980683266064544),(1726,9187491980683265704093),(1727,1121531013564604623),(1728,222655064268806),(1729,132506923434160),(1730,1085495068646301872),(1732,517507299247044817684809220232),(1734,66801158213357756927279240),(1735,4482848325663525781442146834940040),(1736,1126032413833003184),(1737,1126032412759253165),(1739,62871780292669494613074056),(1740,1121528264047108264),(1742,1085497268072161425),(1744,1639371844329496620),(1745,1085494517279621265),(1746,4722848400468722704410),(1748,503637843552256542921284476698188816113674),(1751,136904701452441),(1754,190221350682650),(1756,102266863779879),(1759,7969808679346547925142),(1761,842273747377504394),(1764,8228094636420488208523),(1765,1085494517682217105),(1766,8265145765398272155791),(1767,96768164479022),(1768,3288653839),(1769,936862535503691847),(1770,75564763632451192010113178),(1773,9187564043226247192749),(1774,1121528813870096557),(1775,932341341542989959),(1778,16174645368),(1780,1121528812259319953),(1782,842269349196734606),(1783,824254950418817166),(1784,4807480784314668964044092661153928),(1787,1085481872895901865),(1789,1126029663980060840),(1790,134702188167317),(1791,9150648031032840257716)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404182 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30ac482840918b5 0x1edc3da84f7188a 0x211c4ce83b9036a 0x294348875702aa) (w 0x24120aac81115fa 0x207440987b105de 0x2bf44088155103e 0xeec309840e82ab)) (q (w 0x216c615883d06a6 0x103a0dac09904c6 0x98c42d8c2b0776 0x1eb43da84ad0946) (w 0xbbc2e087dc83db 0x7b40da42098962 0x1f643ef82090f6a 0x1dc40aa85270faa))) (q (q (w 0x1a3434887110eae 0x1f34035809d014a 0x1a4448c415587aa 0x1e940528afd1022) (w 0x16e413f8dd4836b 0x1a4c6f886430402 0x7c1e18185075a 0x25541f98973179a)) (q (w 0x22c001852113ae 0x6d43ef401f80d6 0x155c0ab8155003e 0xf0c2e883ac803f) (w 0x344aa89d312e6 0x108400f808b0006 0x28843a1415580d6 0x14840c389d70dbe)))) (q (q (q (w 0x22c001842102aa 0x556035801f0062 0xb4584846f0ce9 0xa0c0ec80331572) (w 0x1c4c08580bd0076 0xa0a01dc08b0062 0x7c0aa810b14ea 0xeb4661830082af)) (q (w 0x55c00182310d32 0x1c4c006855713a6 0x55e00f806b0116 0x1c4c00683c513a5) (w 0x1a641d689d2836b 0x2e455781b500e2 0xc01d818102ae 0x554389800d0aae))) (q (q (w 0x7c035808b0062 0x1f7c13188a6803f 0x7c1fb803b8fba 0x78a00fc7cd02aa) (w 0x2941fb841f15fa 0x70c16c80f70766 0x8ba038c06b003e 0xb4a05cc0a504c6)) (q (w 0x372c5738155996e 0x76c57e80b90fba 0xecc03887810a42 0x22c3e6801f0386) (w 0x37b40aa401f80d6 0x22c00f81bd1bde 0x37f431b401f80d6 0x1c609d81390302))))) (q (q (q (q (w 0x137c26b880910a9 0xc4045807109ba 0xb540018dc300d6 0x1c600f8cc30216) (w 0x5dc1d68cb11971 0xfcc33386d9064a 0x22c001885d07de 0x27e205cc01d0aae)) (q (w 0x148467841558c32 0x10841008c2d0372 0x155c04580b902aa 0x330c6638297003a) (w 0x178403580f313c6 0x3ca035c071003e 0x1ae00f806b0386 0x7c03581bd01e5))) (q (q (w 0x7c5f3819a803f 0x323c04881bd0006 0x18fc0a6406b803e 0x1403582d3056a) (w 0x6f400f80911256 0x1ae0de8d210006 0x338431b84750695 0x71c1808a930272)) (q (w 0x8c035800d0216 0x7401581b70386 0x7c3e8401d9a42 0x2c3c4ed8a7e80e3) (w 0x188c3ea849f0956 0x6dc67389f88173 0x2e459380f705b2 0x1f543468a070e22)))) (q (q (q (w 0x74035801f0fae 0x5362c48b0c8173 0x5560018a0f0cbd 0x55e2ba87e10d4d) (w 0x377c0fe8d4b0335 0x156458685910386 0x2cf420f815713de 0xfdc0a68b0d014a)) (q (w 0x1f74131854482af 0x55c03587cd02ef 0x2c342ba80a507ee 0x1e920abc14d02aa) (w 0xeec2e687510d56 0x1d5c03885ef062e 0x31143488447054e 0x27bc2ac85a504c6))) (q (q (w 0x2bf403587cd02ee 0x2c342ba8155003a 0x5343ee80a5029a 0x11c46a0818880e3) (w 0x25f44cf854716a2 0x14845828d330696 0x163c2ac815700e2 0x1c61b48b0d13de)) (q (w 0x3504480810b05a9 0x16ec4ea414d800a 0x377c46988671256 0x14840018091037a) (w 0xa428c83f28123 0x2a12014c5210042 0x2bfc2ed85fd08aa 0x107406584d912fa)))))) (q (q (q (q (q (w 0x244002807113ae 0x2bfc1e1868a82af 0x5de00284d912fa 0x274c0bb85790a8d) (w 0x55c1e785190632 0xa404887cd0a42 0x72c51e40298fa2 0x534290802902e6)) (q (w 0x2462648b4a8053 0xa6048801f0051 0xb62048c0211251 0x1ac03880910ca6) (w 0x240409040918052 0xa400e801f000a 0x2460488a070cce 0x2d2c089898d12f5))) (q (q (w 0x2d2a048c0050122 0x4860488413151a 0x5361ea849f0a81 0x35fc33085f50c69) (w 0x20c43e18313146a 0x1fdc3cc8b9912b6 0x53442384190842 0x1ac00e87cd15fa)) (q (w 0x2441fb8121003e 0x2e200ec029014a 0x1c400e802902aa 0x217451083ec803b) (w 0x22c1b3852310ea 0x42c5cb81730062 0x4d423580ac8053 0x8b405b885d01d6)))) (q (q (q (w 0x1382035cacd00da 0xb4075807186c2 0x66c0db80331572 0xa445b8bdf00d6) (w 0x5cc632808b0062 0x15aa014c10b003a 0xa457e40338006 0x5cc452854c8053)) (q (w 0x28f4265851f173e 0x147c57c406b916e 0x1a43bc80648123 0x19604389b3074a) (w 0x1522034c0351139 0xd7a043c54b1a9e 0x17ec41c40ad8886 0x2e61b28ad3173a))) (q (q (w 0x1532090c3010695 0x1e544e741358992 0x4861b28120829b 0x2dca0aac71709d9) (w 0x244a0abc2271bba 0x5de5ce8365049a 0x34a0dac1410f95 0x1b462a40d3830a)) (q (w 0x27fc60a811f17c6 0x47e28580350a96 0x1bd20dbc34d09d5 0x267442384f707fa) (w 0x21b444c8d6f096a 0x97417584468373 0xbbc25d889a838f 0x35ac2a541cb82fa))))) (q (q (q (q (w 0x78e25d890483b7 0x26b20f6c3bb10c1 0x15320fec2050c86 0x48a100c52104d6) (w 0x7746134123929e 0x199c5984209832a 0x8be2b38602841f 0x199c12983e90b89)) (q (w 0x5e60bc86ba846b 0x8f61fa80631225 0x6f60de81bf002d 0x36a091c1231b05) (w 0x183a123c2ef0962 0x19dc37782910882 0x173c51c874f0ea2 0x4c11081d50bd2))) (q (q (w 0x91457d83770092 0x212c35786c118f2 0xedc3c181f30cca 0x180a110c5530b66) (w 0x10741e042458412 0x9363b18ac08493 0x10d2141c50b0a91 0xa161e3851f14fa)) (q (w 0xa46294847d09dd 0xa5e1ec852b09e1 0xa7627b84f91191 0x149214fc6e50f5d) (w 0x24243eb42a5806a 0x7e41df42a98fbe 0x74601a81d0855b 0xd41408a1914f5)))) (q (q (q (w 0xa044568bf6856b 0x1b1c35042b998be 0xb465f98496858b 0xfc209ac51f0269) (w 0x10644d142db883a 0x146a172c5a10702 0xd455a42eb9a1a 0xc265468b2e85ff)) (q (w 0x26a2186cccb0fa5 0xcb6558831184de 0x246a0e8c50703a1 0x16041ff85f3066a) (w 0xd6605286910eae 0xd7e62f88ad1ad9 0x3207ec0fd053d 0x2942a2429f9b9a))) (q (q (w 0xa4c16e81f686c3 0x9d465241d383a6 0x1ddc4a3899c83ef 0x1f7a1b3c0a50976) (w 0x18fc5dd4369988e 0xcfe052833e86db 0x14c219cc0a50671 0x2943164377814a)) (q (w 0xe06052862a86fb 0x17b21c3c0a50be1 0x2942f7438d814a 0xe5605285328723) (w 0x17ca19dc0a50675 0x2944ce439b814a 0xece05289ca8757 0x1a421dfc0a51369))))))) (q (q (q (q (q (q (w 0x29442143c1814a 0xf3e05286ae878b 0x19921e8c0a50f09 0x2944d043d9814a) (w 0xfb6052878887bf 0x2d4a061c0a50185 0x29442343fd814a 0x1036052890c880f)) (q (w 0x2ab2207c0a51099 0x29435c4419814a 0x10ae052883e884b 0x256221ac0a51655) (w 0x2946184441814a 0x11460528afa888f 0x1af222ac0a50a21 0x29417d446d814a))) (q (q (w 0x11ce0528c5685f7 0x2d5a132c0a504c9 0x29448d4477814a 0x12960528c708947) (w 0x1f0200dc0a50035 0x2946b744ab814a 0x12c60528738895f 0x1cc225ac0a5138d)) (q (w 0x29413344d5814a 0x1216052848484cf 0x238a26cc0a50b65 0x29439244e1814a) (w 0x13ae052854289cb 0x1a1a277c0a515d9 0x29449844f1814a 0xc3e052830e89e7)))) (q (q (q (w 0x10c2280c0a51b49 0x29446b4431814a 0x142605289768a0b 0x72a0e3c0a5038d) (w 0x29439041cb814a 0x6e605281b88a23 0x3c20bcc0a502f1 0x29411040f1814a)) (q (w 0x296052824c8443 0x1522126c7931989 0xc743ee451b806a 0x14ae3e887b90fae) (w 0x1ec1eb88551009 0x90c1c883610b52 0x22d448382631a8a 0xb421ebc34d07b2))) (q (q (w 0x2314656810f09a2 0xc6418742d18cce 0x14ce34483d08a63 0x26a229bc49f0c71) (w 0x176c637453982b2 0x34da29dc65d0cb6 0x273a29ec3d90aa6 0x1f6a29fc6670562)) (q (w 0x3bc0b745438b6e 0x252418685b08a8b 0x150c0f385c707b2 0x101c3eb430d8b6e) (w 0x11422a7c49f0a87 0x30c1ca4569833a 0x20643e584fb08ee 0x1c2427540c38ffe))))) (q (q (q (q (w 0x3a23bc4fb0952 0x231c3f481410632 0x262007c4770fee 0xa4c25488810d9e) (w 0x3c3de87bb0f86 0x38469f84430186 0x6fc3a487d50a8a 0x1914325864d12de)) (q (w 0x2c5c02a805f000e 0xd3421083f71056 0x67463e805b07ea 0x199c3bc85f9189e) (w 0x19041068211061a 0x1f0a007c5b70456 0x1f12061c7f709e6 0x30c0bc87c7081e))) (q (q (w 0x49616281248187 0x20543d982cb0976 0xb2a162c8230fda 0x1fac3d8882f024a) (w 0x56407b82c5081e 0x11a40758173092e 0x5b416780df08de 0x30c333854502de)) (q (w 0x67400786790c9e 0xfdc2fc834d189e 0x1de458b83f51056 0xc02f805500b6) (w 0x176c108820d18fa 0x199c320864d0c96 0xc3411585b703ce 0x19043bc8210801f)))) (q (q (q (w 0xc340078c750792 0x3e33385b70456 0x1f643ed88ef14ed 0x2dc40a9816c8187) (w 0x206428a87ca81bf 0x54e2bb8c78824b 0x36620b7c1e10411 0x20a4330420d832e)) (q (w 0xc36388868c858b 0x15642b9834d0132 0x11be3ea849f0c7e 0x19041c5816f0b3d) (w 0x33420c416f8c7e 0xa4c06744778886 0x11dc62984190a22 0x18fc32086110c36))) (q (q (w 0x1ec48e44778886 0x190433382fd06c2 0xa4c0eb42fd8c7e 0xf4448880cf09d7) (w 0x6a228ac7d50c7e 0x29dc22385cb073e 0x1b3414a828f18f2 0x183c3f687ef0fd6)) (q (w 0x1dd422185151166 0xf4448883d91292 0x6a632087d50c7e 0x1fec3fc831b0fc5) (w 0xf443ba81a9052b 0x167c3e6819718a6 0x18d42ba838b02de 0x1f5431f846f08ee)))))) (q (q (q (q (q (w 0x244427541a98c82 0x3562237c7d507a2 0x13ae27b84778812 0x27445dc840707fa) (w 0x14561e786e902fa 0x101c1d5831509d5 0x2bf2275c9a9061e 0x1f5a2a2c4c909a2)) (q (w 0x184420c84e70756 0x207428a87ea89cf 0x2fd41d545158f62 0x834629456b8fee) (w 0x1da2c8c6410af3 0x19ac2048bb90bd6 0x1fe406687a90fc6 0xee41e887750ffa))) (q (q (w 0x2aea2c9c3ab080e 0x179c03b45978526 0x139c2d6866b0812 0x165c3f680cf0fde) (w 0xee427b85930a2a 0x18443eb84070756 0x13242688479093e 0xf443ba81a90a8a)) (q (w 0x164432083d91292 0xf5c2b240778c7e 0xc6c0d388210ac6 0xf443ba863f0cce) (w 0xf5e28a8812819f 0x98c1a682fd1a05 0x1fa456c8c790cd6 0xf5c06787ed0fde)))) (q (q (q (w 0x15d40b787cd052a 0x1dd436080770c6a 0x127c32083d1079e 0x18fc26184c909a2) (w 0x1de2c881a90a8a 0x2bf43eb8967080d 0x13442648077173a 0x18fc2ac849f0352)) (q (w 0x33e149850080ef 0x1c9a0b7c5071611 0x184420c41a98782 0xf5e1fe826885fb) (w 0x2da273c30d164d 0x2d0433041318262 0x14561e086e08a0f 0x2fd421245458672))) (q (q (w 0xfdc29745638fee 0x1f3403e846c8b23 0x2b222c9c25904ea 0x1fd41e2442d885a) (w 0x165e1d982930ffe 0x2b22cdc13701ee 0x166c4fd881101fa 0x364a056c7d502e6)) (q (w 0xa0405640fd8c82 0x9f463240ad82e6 0x17742ceca4d0b37 0x3842138ae48b3f) (w 0x664310834b187a 0x1e43e540e18bba 0x16c614984f080f3 0xf142cb87f508fa))))) (q (q (q (q (w 0x38423a8c3d00f2 0x1f542ee80ad0b3e 0x22da056c1730502 0x5cc14085dd187a) (w 0xa042ce80ad0c22 0x1982056c1730bba 0xe2c1c28b03043e 0x250c2ee8c3d0656)) (q (w 0x1c6c30242818332 0x5bc1a5838b043e 0x5be2ee882908d6 0x8b42ff85750945) (w 0xa0403c816f0cc2 0x664056849f1286 0xc945ed40798bba 0x177403c80ad8332))) (q (q (w 0x5be19588b680f3 0x1e433380351606 0x5cc15a816e80f3 0x1e40b982b482df) (w 0x11ae5258a40843f 0x22dc0368b71029d 0x250c23a89570432 0x8660b981990cc2)) (q (w 0x38410c850d116d 0x2b45c18a4d11fe 0x5bc10f85dd0b36 0x1e615f8ab100f2) (w 0x5cc6b488d5166d 0xe842ca842c81c3 0x22dc632816f8bba 0xd4070421980f2)))) (q (q (q (w 0x307203cc0790432 0x198430c898b0a0e 0xcac2ee80350a16 0x205407c881281c3) (w 0xf3c20386c10fee 0x96413a87cd06da 0x18c4283875b07ee 0x1e40ca82bf093e)) (q (w 0x177407e86610c32 0x199c53e853e8433 0x1fec27287f8843f 0x87c3ea85110526) (w 0x342210fc3f707aa 0xdb60ca837b04ea 0x1f543e68ba50529 0x244429f82750aea))) (q (q (w 0x2f1c30085fd0eea 0xf541b6821f07a2 0x18642ac82190a82 0x19843978ab30c22) (w 0xcac2ee82bf01fa 0xcdc51a40fd81c2 0x10943eb429581fa 0x1e414a83f709ea)) (q (w 0xa04070c0fd01c2 0x28d45258a4281fb 0xcac581863f0ab2 0xeca140c5dd01c2) (w 0x3dc14982bf1376 0x161c1fb80a4852b 0xa5440787fb0fe6 0xa5624b8a01057e)))))))) (q (q (q (q (q (q (q (w 0xfdc3fb8ceb0ee5 0x203c3d485870dbe 0xafc22184310b62 0x2c0c33380ad00f2) (w 0xa0433080e10c22 0xcde23c85dd0656 0x1f54249834d0529 0x199c0568079066e)) (q (w 0x184407e8b030c7e 0x3840cc862108ce 0x177419582810cc2 0x207a07ec0e10fbe) (w 0x141437687ff01f2 0x9641e786e90d82 0x3f45f488ff0f9a 0xafc0568b030c7e))) (q (q (w 0x38419580790bba 0x12a422183be81c3 0x1f5a07ecd0d0fae 0x1f7c3e880fd1922) (w 0x2a6c24b40fd8faa 0x24fc41d82818cce 0x109c2b180fb01ee 0x9f430083f7015e)) (q (w 0x38403c85dd031a 0xfc14040af8c82 0x1f4201fc66714ca 0x262c01f80f701f6) (w 0x350c47f86010bfe 0x177405784cb08c2 0x1fd42b5403f8c82 0x28343e540af8ffe)))) (q (q (q (w 0x1ba420383f709aa 0x11f40924281879e 0x2bc49682810952 0x1ba436887190896) (w 0x2be3ea83cf132a 0x1f6c092cd0d019d 0x18fc32080e10fa2 0x14cc4bf42818f9a)) (q (w 0x156420e8be1033a 0x2e1c6068601015e 0x38403c85dd04ea 0xfc31f85590c82) (w 0xfe15f8ab10502 0x2be3df85310fe5 0xa0615f82590a71 0x6742b9834d0149))) (q (q (w 0x158c6a18188852b 0x5642ac82951722 0xfdc1e786d1057e 0x2bc20e81908313) (w 0xa0447f86010312 0x190407080790bba 0xafc01f81590c7e 0x135418c86d28313)) (q (w 0x6463e387fb0282 0xafc01f81590312 0x18fc32080e100f2 0xc3c18c87b8807f) (w 0xafc0ac807901c2 0x10ac15a87d48313 0xfdc2ba8563052a 0xa0447f86010bfe))))) (q (q (q (q (w 0xfc2ac85dd0fe6 0x18fc15f81590322 0x1ea43ff807901c2 0x1df20acc6410312) (w 0x1ffc0ac830517ea 0x190407080790312 0xfdc2b14159807e 0x203c15c85090c02)) (q (w 0x38403c85dd057e 0x56401f86410cce 0x2e446e8840c8313 0xf3c4d480af0da2) (w 0xae40bc8818815f 0xafc05782e30476 0x190433380e100f2 0xfe0c48159007e))) (q (q (w 0x2be13a81250f99 0x1d411b817701f9 0x7ec69c40758ab2 0x1a245588b9081fb) (w 0x234412886d7033a 0x3f403a8313044e 0x104c68680cf0f9a 0xfdc01f815d083a)) (q (w 0x62405788ff0c02 0x38403c85dd057e 0xfe31f86410cce 0x1e401f89270321) (w 0xfe31f864101c2 0x1d60a0831908e5 0x190407087c70ff6 0x184410f40af8c7e)))) (q (q (q (w 0x1d5410c86610a82 0xdb432083490846 0xafc31f8559007e 0x1f62092c5dd0c02) (w 0x5061ec89490816 0x5042a086310589 0x654416815703ce 0x18fc2ac803f06da)) (q (w 0x17fc30080af057e 0x1dd418d41418bba 0x5043e683d10fb2 0xfc1b685ff0aea) (w 0xafc2ee863f0ab2 0x69c2284141815e 0x9d43e681f10fb2 0xfc1b6814104b2))) (q (q (w 0xafc2ee863f0ab2 0xb046af40af815e 0x1ab434287690e82 0x10420a0c2dd05be) (w 0x1fdc30c850312fa 0xfdc09281790696 0xc3c52686010626 0x1dd448881410a12)) (q (w 0x1ef43fc80cd07a2 0xfc311836d015e 0x1794320863f0ab2 0x1e42ee8213057e) (w 0xc4c6c8403f81c2 0x17940a08509061e 0xfc03c85dd0426 0x2be1e889110eea)))))) (q (q (q (q (q (w 0x4960ca81f91059 0x144c42c83d513e9 0x18c4639880682af 0x5662ee8541100a) (w 0x364458985930f39 0x18640ac803f0bba 0x3341928b67199a 0x188c2ee80af0aa6)) (q (w 0xc3a057c55702ae 0x2c0c056880f0626 0x2bc3ec40cd8bba 0xfc03c82bf019a) (w 0x1f1a03ac075015f 0x55c56b40cd8aa6 0x177432c8b030c22 0xb8c066814082af))) (q (q (w 0xc4c113830f127a 0x24443ec807502ae 0x2bc14983d10eea 0x1e410985e50aae) (w 0xdb203ac03f01c2 0x19645818611148a 0x22b422540af8bba 0x231a066c3cf0dd2)) (q (w 0x13d421280cd115a 0xb8c1c040cd857e 0x6d40668a590c22 0x17fc52683f70aea) (w 0x37741168b7911a2 0xbc414980af0626 0x38403c85dd057e 0xf3c3478075007e)))) (q (q (q (w 0x2be1e88911106a 0x46432e842912c5 0x16245018ddd0ab2 0x1fda066c5dd06da) (w 0x195c27a858b072a 0x20d444c83810c22 0x203c19d86e30dce 0x2bc2ff85750ffe)) (q (w 0xc4c1168b7907ee 0x1d40668b03015a 0x38403c85dd057e 0x349c163403f807e) (w 0x176c27f40758592 0x31b44c38cd480f3 0x2b601c8173157e 0x28d2057c4430955))) (q (q (w 0x2b657e8c65015a 0x336006829f16d1 0x38613e806d017d 0x3840cd827f1bed) (w 0x28d449f8039015a 0x14340b98c6515fa 0x2cb405740ad916e 0x29a4632827b001a)) (q (w 0x2be57e84cf0faa 0x3863ec83ed0fa5 0x1f540578da31a26 0x13d424f84cf0716) (w 0x1434287834b15fa 0x26a057c8b718ca 0x19c5718c110f1e 0x2fe05f80bd02c6))))) (q (q (q (q (w 0x2bc05f8c6d1859 0x319457e893f0072 0x143c1a580ad02e6 0x1702056c8b70a1a) (w 0x4fc0b340af8952 0x28f42858afc817f 0x46401a886e8233 0x10620abc8b7173e)) (q (w 0x2ea0acc43d08be 0x9ec0b1c76504be 0x79c5be82c682ef 0x1a2446884b50662) (w 0xa4c4ca86d507a2 0x646171833a8313 0x219a0dac033002d 0x2b8463242198226))) (q (q (w 0x37409787de843f 0x8406a8c97022e 0x85c0e78c3281bb 0x90c253801906b6) (w 0xa9c24184870482 0x12943b0870d116a 0x5fc13083d107b2 0x1f542ad87910872)) (q (w 0x663e6807b01ee 0xd942938a971719 0x1e4467681cb0fbe 0x2402e88a907ee) (w 0x45c00c84890f9a 0x325c06e83d50042 0xc34241401981aa 0x863ea87df0952)))) (q (q (q (w 0x122424785231481 0x148c2a340dd82d6 0x26a42468214822f 0x45c20f817b04de) (w 0x374233846512c2 0x5ac2448b4b021e 0x8540f140dd81aa 0x33b43ee86370fbe)) (q (w 0x119c0878afd0fae 0x45e0b5848901ba 0x1ee427d81550729 0x15c03083f702d2) (w 0x63c1fa83f30726 0x123c29184390032 0x3542448b4b0012 0x43c06e8afd0fae))) (q (q (w 0x660b5846508d2 0x148c00c84211ab9 0x12245a58009091e 0x113c08b80d502d6) (w 0x15d41cd401981aa 0x3762a68afc80af 0x2ad208bc1811a59 0x1f7a0aac16b0a46)) (q (w 0x171c5d9417f8c72 0x72e4ca87450b5a 0xb2c2ba862502fd 0x325c3e681a70636) (w 0x1f440e5839307ea 0x119420c860f0526 0x10e45208c5111de 0xf3c36887db0a46))))))) (q (q (q (q (q (q (w 0x1f641e889110eea 0x123c24480d501ee 0x643e7815502d6 0x289c320852a82ff) (w 0x2bd44578437022e 0x34e20e5c3490ab2 0x8f403081cb0172 0x4540e28c9716c2)) (q (w 0x11945ce8b49004e 0x14c520855908d2 0x148c00c80d502fe 0x5540b5848f0912) (w 0x14e11e8256804f 0xcb205cc9810a8d 0x1c0208ac41d083e 0x4520aac7dd1562))) (q (q (w 0x260c232851b02e6 0x9c06a80190172 0x4bc0b585230912 0x323c144401981aa) (w 0x2e60748166804f 0xafc3d283eb19ad 0x22b206ac68d0e22 0x3543ea411589b6)) (q (w 0x5ae0548c6481ab 0x4fc25884f51549 0x280400c895c82ff 0x9641898122838b) (w 0x72e171833f0322 0x25ca0f1c84b07b1 0x7442a342179496 0x15443541d18a42)))) (q (q (q (w 0x2a1c273405580be 0x10e424c423789e2 0x8ee2b0860f069a 0x8f64318a330391) (w 0x2bf451e80d302f5 0x39e22480e684a3 0xeaa12fc8df0f49 0x46627a83690232)) (q (w 0x135213ec26f09dd 0x71c342417582ea 0x190408e42818372 0xa5607887de823b) (w 0x22ba0eec1dd01e5 0x4da14fc1c509a2 0xad607184cb0306 0x21e04384db169d))) (q (q (w 0x60c04384170a99 0x140a48cf6810f 0x14845b642b9800e 0x34e28f80d28583) (w 0x8e015802307dd 0x28c2015c0350181 0xd459b40c1806a 0xb2631f8894858b)) (q (w 0x303a165c5211ab5 0x342c61342df9a3e 0x146003805085e3 0x1f343c8826110f9) (w 0x2e7c0e08a3c861b 0x9020e0c173116e 0x32f203ec26100fa 0x81e10383a9011e))))) (q (q (q (q (w 0x31e218dc1bf1885 0x2345b441e383c6 0xf42e04337837e 0xdb6145851086b7) (w 0x1f6a068c0d10fa9 0x2245b4437b83c6 0xe2e089845c8113 0xbe20fac39d03e9)) (q (w 0x5c2025c2f70096 0x58a1cec06d0656 0x304459086e502e6 0xbda0b1c52718ca) (w 0x1a24347892d0662 0xe8614983d1079e 0x259a1dfc3550869 0xfb63e98403123e))) (q (q (w 0x28421f7cbb90f9d 0xfbc54b86370e52 0x9fc00687a504be 0x100c4b3879104f6) (w 0x6a41bb8395093e 0x147c3eb85230fa6 0xfb421241a984b2 0x147c3eb85230352)) (q (w 0x8b41188b328353 0xca43a6819a8463 0x29bc55d4377864e 0x314c00485710516) (w 0x444089849105a6 0x66c53a81d903c2 0xcfc41b837c8227 0x32b410a83690fbe)))) (q (q (q (w 0x9640898b65041e 0x8c41bb865b0c22 0x199c3eb84fb0f72 0x44e28f81a909ea) (w 0xfbc55888930f49 0x9640cd81e1067e 0xf0437082310fae 0x147c08981a90cce)) (q (w 0x83c37687de83b3 0x6a427a825903b2 0x1d82089c1130f9e 0x44e12c81130626) (w 0x26ec67687590019 0x379405588df04be 0xf044d489670e4e 0x1d8418c87d102f2))) (q (q (w 0x147c3eb87b909f6 0x32ac05041a98a46 0x28b451a850d099e 0x85459c810f01d2) (w 0x28614c81970cce 0xca4107850f0611 0x7640508ab083b3 0x153a050c1a91352)) (q (w 0x7744ed41a98a3e 0x2ac4b381a90c76 0x6a628f87d70a46 0x8541b4811901b5) (w 0x199c55081a90fbe 0x15a0d4c51f0fae 0x1d5c44987dd12ce 0xf043d287df1bca)))))) (q (q (q (q (q (w 0x6a43e783ef0dda 0x147c3eb80a10336 0x15d461c40578a46 0x19ac1b0887f093e) (w 0xde42c240a18782 0xcf419f86dd054e 0x2820ecc6e10e4e 0x15c5c987dd12ce)) (q (w 0x1f5c29187d30cce 0x182a02bc1130a3e 0xb7416380750aba 0xae416f41dd851a) (w 0xbe427484f083c3 0x7843e88315051e 0x9a415181dd0f9e 0xde414e86f50d6a))) (q (q (w 0x196c2e38611071a 0x1d5c368868f1222 0x13d427b84f91666 0xf041e783d10f72) (w 0x1f5c3358179084a 0x77613187cd04da 0x74c31d85a50411 0x1f440d487cf08aa)) (q (w 0xc9c194830f0336 0x1ee434783130656 0x5e41e781dd093e 0x9bc13187cd0cd6) (w 0x1f4c33387dd12ce 0x147c08980570fae 0x12cc37741798a46 0x9c415786c5078a)))) (q (q (q (w 0x87425785170d86 0x26ec34684551132 0x171c30385ac83a7 0x364444087db1996) (w 0x7540e681cb0702 0x1b443b889490626 0xf6422a81d30dd2 0x1f5c3e983cf0782)) (q (w 0x26ec3e780ab0bca 0x74e3338b931bca 0x94c0e9807b16d5 0x138400681e70472) (w 0x1f6c66585c70f4a 0xc4c0e58d9106ce 0xf3c22a88a10dd2 0x1f5c3e987cf0d1a))) (q (q (w 0x199c5c98de50156 0x154c45887d88397 0x252427085ad03ce 0x1c146c841d387b2) (w 0x74a0eec667190e 0x171c2e887db1996 0x199c5c980ab03ba 0x96c14087a483a7)) (q (w 0xa8c0e987cd001a 0x1f5c3e981a90336 0x5e40e586671726 0x148c28f811300ae) (w 0xca451a853a80af 0xf6c1da84248227 0x5e634688a107f2 0xcea0d4c27f0b19))))) (q (q (q (q (w 0x72e30b82e7055e 0x31920e9c51f0fad 0x118c18541dd84e6 0x78600286670536) (w 0x38c4b8806f1595 0x66c45b8c65006e 0x5cc3338d0103c2 0x147c00681d300ae)) (q (w 0x6cc15e819a83c3 0x22dc63280091a3e 0x27120d9c00d02e6 0x22dc00480e9021a) (w 0x15c0b981b318ca 0x22da0f0c1e10a3e 0x3402b81e11b92 0xc409d41e18a3e))) (q (q (w 0x4da107c10d0413 0x127c10780090212 0x171c599820f8efe 0x199c1e08757070e) (w 0x347c074825902e6 0x9ec3ee8401116e 0x148c00687d318ca 0x8760e980570a3e)) (q (w 0x43c09b849f0efd 0x13d409f81890f9e 0x19c042814f10d6 0x1f440b9821d000e) (w 0x22dc68f80e903c2 0x1f4c632827b0fba 0x147c29181d3001a 0x20ec09b421d80ae)))) (q (q (q (w 0x147c05680568463 0x97c10787dc84bf 0x31943e9817309ea 0x15c0e988b701d2) (w 0x8c2107c51f0a46 0x37c0a7806f0212 0x7840b980e9041e 0x15c28f8c65116e)) (q (w 0x66c01b8aca841f 0x22dc0b9806d00de 0x15c10781b318ca 0xe451a42318a3e) (w 0x8740848d8f04bf 0x8c406f8c6501c6 0x83c0d9817303c2 0x78628f8057116e))) (q (q (w 0xf1c01c80eb0695 0x58c0af81671552 0x1c0338085191a 0x22dc632821d03c2) (w 0x340e9805702e6 0x97c0af41638a3e 0x319404288b700ce 0x74e28f800d00ae)) (q (w 0x74c0f0c3291a3d 0x3402b88b718ca 0x66a0e9c51f02c6 0x57c0b4803701d2) (w 0x19c0428173191a 0x784107c8b718ca 0x22dc6328085129a 0x58c28f800d00ae))))))))) (q (q (q (q (q (q (q (q (w 0xca445b41d383a6 0x58e28f805702c6 0x4dc01b80c91075 0x6cc08480e3157e) (w 0x22dc0e9817302c6 0x2bf402b851f18ca 0x200c02bc51f00ae 0x38c1ce819a8193)) (q (w 0x125c075844e82c7 0x434f81048367 0x2f41e580b483a7 0x78649587cc816b) (w 0x82608681730411 0x15c104854d18c9 0x5cc02b80dd02e6 0xc406480b681bb))) (q (q (w 0x22dc41d806f02e6 0x32606e84cb18ca 0x37651e80d302f5 0x326064820995fa) (w 0x31945cf84cb0f15 0xe240b9805702f6 0x34c51e421d8192 0xc412fcafd0463)) (q (w 0x132c09d421d843a 0x8740b980dd021a 0x9c601d87cc81bb 0x8740b9810d0275) (w 0x9c2139c0dd15fa 0x4cc074819b04ee 0x319445b8afd02e6 0x941b580b5045a)))) (q (q (q (w 0x43410e83f702e6 0x131449f883b09a2 0x3746328afd04e6 0x43424e40258192) (w 0x263402b80dd15fa 0x961398005004a 0x940b880e91bfd 0x134441d83cb0792)) (q (w 0x2bf445b82731052 0x960b980c901ba 0x2d3a05ac85d07e1 0x15c4bc854914fa) (w 0x5cc02b854c8193 0x436034823081bb 0x3ee239833101f5 0x132c0b982850a91))) (q (q (w 0x15c0bd8b9f0dbe 0x1fc4227410d821a 0x4ce1a483c70796 0x87649d80d91aa9) (w 0x4ca08bc0eb022d 0x15c55a41339312 0xfdc1a680a50fb6 0x15c24e40a58fa6)) (q (w 0x131445b81730266 0x57a116cafd1076 0xc4c548854504b2 0x1f3c0a7816905c6) (w 0x4b408781090252 0x29445b8173045a 0xf2c41484d10fbe 0x4a60868afd1076))))) (q (q (q (q (w 0x3ea096c057149d 0x124c07b84650606 0x57e0b980570936 0x2902116c24f0f99) (w 0x8c605280570252 0x19c11880eb02bd 0x319445b80250012 0x4a409687cf0fa2)) (q (w 0x57e0868afd014a 0xe422481330695 0x57c084893b092a 0x5cc02b80a50252) (w 0x43463288b715fa 0x210400c8136814b 0x1dc465d8611146a 0x1f7c00d8ab10782))) (q (q (w 0x22dc57e80eb02e6 0x15c56d87d90fba 0x20ec3eb81c5004a 0x1054210841b10ba) (w 0x4360528afd18ca 0x107c0bd8087173d 0x29602b80a5021a 0x25b41ae80190925)) (q (w 0x5ec57c8c648033 0x62086c17300ae 0x29406e401980ae 0x4a604687cc81bb) (w 0x2344b98c7d16b5 0x29cc6df81648267 0x95412b82770ef2 0x43404688b702e6)))) (q (q (q (w 0x23b40ce80a500ae 0xfcc1a681330fba 0xf443ba808d07e2 0x1f7c02b80a5021a) (w 0x2e52099c0dd0fb2 0x5cc10f81378212 0x4da0afc8b7004a 0x5c3eb413782e6)) (q (w 0x96407c87cf0463 0x19c5d880bb0fb6 0x1f340af81370012 0x15c1e786c10266) (w 0x294086802502e6 0x1f643ef87d1116e 0x2b2c004413381ba 0x4cc1a280391b2e))) (q (q (w 0x940b980dd116e 0x8c2099c0a5021a 0x132c3ef802500ae 0x221c3ee41378266) (w 0x23b42b282590aea 0x2c1403d834d08da 0x69c1e887751066 0x3e451b875e82bf)) (q (w 0x1f3c0d3815f0fb6 0x1f341e786c1026e 0x1f643e8817300ae 0x133c262834b00de) (w 0x1f7c45b80a5021a 0x37a07cc1330996 0x9ac01b81dd14aa 0x3e404680b70176)))))) (q (q (q (q (q (w 0x1bc0b9805700ca 0x43426784c50696 0x4cc26588b7014a 0x196052810d04be) (w 0x82405281730121 0x25cc1a3846a8123 0xebc5be40df80ae 0x1bc3ee83d302a6)) (q (w 0x133c41d8787146a 0x21453840f9898a 0x6741a682570936 0x37c3ee815313ca) (w 0x7c42e387cd01f2 0xe6420585ad03ce 0x15c31f87db0aa6 0x1f7c63288b7004a))) (q (q (w 0xf443ba89950e8a 0x182a06fc7d30fb2 0x1f3c149857f19f2 0x27941a68351025a) (w 0x1dd42a985c90b96 0x87424a40f987a2 0xd140048a7306de 0x15c2de89fd074e)) (q (w 0x319445b802502e6 0xe6407c85ac821b 0xd0c38a40f98aa6 0x17041c0845b097a) (w 0xe3419a83fb07fe 0x4342e389b9137e 0x11e42bb80f90fb6 0x1d5c3ef85570236)))) (q (q (q (w 0x7cc3a283c10ee2 0x37c3e987d9132a 0x19410480910fa2 0x25ca07cc7dd014a) (w 0x16b42e38933068e 0x21643ed85530732 0x1d142ab80ad162a 0x4363e987d9132a)) (q (w 0xca41d78d1f0175 0x171c3e688bb07a6 0xe6420585ad03e2 0x1f440b987db0aa6) (w 0x22dc632806f0fa6 0x133c41d8a3515de 0x37c08680f9098a 0x1f443ec89950e8a))) (q (q (w 0x1940528091116e 0x2ca451a40658412 0x2460b98135116e 0x19b4520844d0c75) (w 0x134401280570122 0x2460b9813515fa 0x15c0978c4d1125 0x28a415840bb89a2)) (q (w 0x42407188fb12d6 0x22dc01280570176 0x2ee57e84d118ca 0x125c1a580d91115) (w 0x15c08480e311f6 0x31441a6895e81bf 0x3e602b84970936 0x3e40938ac5029d))))) (q (q (q (q (w 0xdc2a983d10eea 0x245d88d970fb6 0x15c05d8b2901be 0x1f6463288b7004a) (w 0x4d40488afd09a2 0x196052806502e6 0x77a048c4cf1451 0x1f3c45f809b0bb6)) (q (w 0x940b9823308e6 0xa5c3eb409b8626 0xe4c34688a10e3e 0x1f4c1a6809b07a6) (w 0x35c4d787d1093a 0x5c4265813f01b2 0x28d403780df02d2 0x2940b980910696))) (q (q (w 0x19447d8109000e 0x3192048c0e300ae 0x1ac0848091056a 0xd8c51a406b8212) (w 0x37445b806500ae 0x26e02b8a9c8123 0xc4c07b81b302e1 0x5cc02b847301f6)) (q (w 0x4fc562816c8177 0x27a404d87cf0176 0x2403387d102e6 0x319445b802500d6) (w 0x19603280dd0122 0x24b40a1801503a5 0xa4c17180bb1102 0x1f4408d84790f9e)))) (q (q (q (w 0x1ac00480670086 0x24463288b7004a 0x10e06e83cf0da2 0x43c24b843f089d) (w 0x37445b817300ae 0x10c3ef409180d6 0x1f32021c09100ca 0x2a44098406584f6)) (q (w 0x22dc0b98aa902e2 0x133c0528a3518ca 0x94035800900ce 0x10c2658c65116e) (w 0x26e51a88b68123 0xf4c2e385d70255 0x1f444ca87450136 0x1f3463288b700ce))) (q (q (w 0x87c02e80850fa6 0x1314267834b014a 0x3194012806b0012 0x2b1202ec0430996) (w 0x24402e80b7006e 0x22dc632800900ce 0x5cc03580430996 0x10e10480a5004a)) (q (w 0x176074831f02cd 0x240a581ff0239 0x5cc03683230566 0x22dc57e8043004a) (w 0x29d46c6406b98ca 0x5b45e9810f1572 0xdc0b9804300ba 0x2160878ab880db))))))) (q (q (q (q (q (q (w 0x1c632832700d9 0x22dc0a5805d0336 0x1ac0b9804315fa 0x69c1b187d880db) (w 0xe1404287cf08a2 0x319457e817300ae 0xf1c1938aa8810b 0x362407580850696)) (q (w 0x24543e680b704b2 0x1b40f3820300b6 0x52c02e819b006e 0x22dc57e804302e6) (w 0x2afa02dc06b18ca 0x52402e819b006e 0x940b9805b0012 0x319445b8afd0086))) (q (q (w 0xa6c073405b80d6 0x28a401b834b0336 0x2b2c0a4810901c6 0x19c03780091076) (w 0x22dc632806b00b6 0x10c012817315fa 0x15244378b9e804b 0x5cc02b82510996)) (q (w 0x15344c880c9004a 0x5cc02b82510996 0x19ac3da4025804a 0x224c24f8b7b0f56) (w 0xca021c0250c76 0x223c251401f803e 0x7a442f405b880e 0x1ae3208aa280bb)))) (q (q (q (w 0x4e0088013081d 0x1c2a036c0570fa9 0x15c292408580ae 0xd404287d68123) (w 0x199c5758636810b 0x2960fe86368137 0x1f7c3eb8119048d 0x2bf402b87d50cce)) (q (w 0x2ee18b823e816f 0x2da064c3170679 0x3ca05bc7a5006a 0x28cc0cd40d79906) (w 0xa9206cc6b307d2 0x1bac14e40dd80ae 0x1c4404c83750bee 0x37e34683ab080e))) (q (q (w 0xf5429080e78fae 0x15c2ad87d501ba 0x3843ea40dd810a 0x15c04280dd01c3) (w 0x72c2d3851081d7 0x2641a986f30ed6 0x1c4437084f709f2 0xf041d580f707d6)) (q (w 0x188c04284e70d1a 0x15c3ea87d9016e 0x37407585210fae 0x21401a8afc810b) (w 0x230c03640858f4a 0x2145c7800c816f 0x2441ea80e681bb 0x2de05b855b00da))))) (q (q (q (q (w 0x2402073c39709d9 0x18dc67980f3020e 0x21400681bf01ba 0x3ae5158ba481bb) (w 0x26540f987d50fa2 0x5fc04d40f380ae 0x66a04dc0570faa 0x1f3c079809b055a)) (q (w 0x37c24f89e901ba 0x1f5c3ea809107aa 0x156c042800d00ae 0x81c58e40b7816e) (w 0x9542d181650ab2 0x6fc19b88e91bde 0x37604680850cce 0x22cc5c885750c91))) (q (q (w 0x3743e78ab1079a 0x319402b87d50fbe 0x340b587d10fae 0x3a402a40dd810a) (w 0x2e3c6298bc114d6 0x15604281bf11d2 0x39e29480e70941 0x6744bf82dd0c2d)) (q (w 0x17dc1a683410ae6 0x1be42aa80e70132 0x19ec34187330ed6 0x154411b81011b02) (w 0x2e941498143028a 0x1543e781891166 0x5ac3e880dd0c46 0xf5404684430fae)))) (q (q (q (w 0x1c7c0f986d10122 0x26541e787710e22 0x21400683c10d1a 0x1f5463288b70ab6) (w 0x66a02ac057016e 0xf8c2ec40a38146 0x1084066815d16b6 0x34046805704f6)) (q (w 0x6c40cd40b7810a 0x1872066c085163a 0x66c6b186370b2a 0x3760428d651526) (w 0x82079c25900b5 0x3a409c80f70886 0x28c0cd838f12c6 0x27d44d3888d12e6))) (q (q (w 0x174416483e1160e 0x1b454483d500ae 0x1542ab80911842 0x1f5c042800d0cce) (w 0x2c7406c818a8043 0x28e33383a9010a 0x1f7c55889050fb9 0x28c03688c101f3)) (q (w 0x155c048802117da 0x426042800d00aa 0x1f3c1498a2b09e1 0x2fb403684430146) (w 0x3402a85570122 0x26dc549410d810a 0x24433387d1021a 0x42404280550aae)))))) (q (q (q (q (q (w 0xc40ad41098fae 0xa2411e806b0ce2 0x65c5aa89ad0642 0x36411a83e907c2) (w 0x28c08482050d66 0x199c048802117da 0x1542ab8085001a 0x18ec5928d4a8043)) (q (w 0x11ec50f863680d7 0x15c62c4109893e 0x46651682d4821b 0x1f5427380f70cce) (w 0x323c08683ab09ea 0x47602b8085001a 0x127c03588ef0211 0x1dd44ca81f30faa))) (q (q (w 0x462035c05707a2 0x139c1d580f709ea 0x199c0cd811d00d6 0x323c3ec80570faa) (w 0x1540108085001a 0x42602a87d880d7 0x1540428be90019 0x31e456886088233)) (q (w 0x1f5422187db0aa6 0x1dd44ca81f300ae 0x664629819d07a2 0x42403580210232) (w 0xf9c30041098fae 0x7e426382530466 0x308c004411984ea 0x12a43ef8ab70c6e)))) (q (q (q (w 0x2143ac8107093e 0x7c3ac80f709ce 0x3402b809100da 0x199c0488119010a) (w 0x4243eb8085001a 0x9e4122401f8042 0x309c2fd89dc8213 0x2adc0e4863b1532)) (q (w 0x18c010849f021a 0x3402a808f16c6 0x7c0488003010a 0x101c6a980988233) (w 0x23c5b180630232 0x1f54042800d0006 0x1543468711003e 0x1f3a08cc09100ae))) (q (q (w 0x18dc30887d1174a 0x15c4ca81f30faa 0x7c24f810d023b 0x154c4a087ce821b) (w 0x49e01087d10a0a 0x44a08ec01f0239 0x24940c6811d09be 0x66c00480e5024e)) (q (w 0x7cc1e086e10cce 0x11fc3ec80f7132a 0x139c34687110132 0x20b413d82590faa) (w 0x43420383f70212 0x84402a801f00ae 0x21400680210232 0xeb41e1894a81cb))))) (q (q (q (q (w 0x3941ab819b0046 0x101c27a83f70212 0x24408c810d0756 0x84042800d0cce) (w 0xfdc59984248047 0x3d411582270c02 0x199c011819504ea 0x7c02a8085001a)) (q (w 0x26540f988b28047 0x8c3fb87e911e2 0x7c3ea802100aa 0x9d4092402380ae) (w 0x1f7c04d814681cb 0x15c3ea849f0952 0xb0c06d8de481eb 0xeac27a87cf03ae))) (q (q (w 0x1f5433380f509ce 0x7c042800d01ca 0x1544ca81f30046 0x7e3eb802100ae) (w 0xdea011c6f30555 0x18ec6298575033a 0x843ec849f18b2 0x1ac0cc805500ae)) (q (w 0x110c2a982fc81b7 0x13d4333882314b2 0x213c011815281cb 0x1f6c27b8409015e) (w 0xee41e887750fba 0xdb2011c3ab080e 0x3d664582d50c22 0xeac07b802301ca)))) (q (q (q (w 0x1ac10980db09ce 0x21400687d50fb2 0x15c02a8021003e 0x1f7c04d80d680d7) (w 0x3dc273849f0952 0x26e042800d0eb2 0xc94288828b154d 0x1f7c31b89030c22)) (q (w 0x35e042849f0952 0x37c01180f50fbd 0x84c06b84e701ee 0xf54035806d0136) (w 0x7c042800d0122 0x101a011c7d70042 0x28ac20c406b8812 0x12a447787df0886))) (q (q (w 0x15c3ea87d9093e 0xcfa036c0550042 0x13dc14682c308ee 0x101c3e787dd03ae) (w 0x1b8403684e70756 0x7c4ca81f30782 0x8c3ea802100aa 0x28a00fc7d700ae)) (q (w 0x214006809117da 0x842010c0550aae 0x10840b08177000e 0x2222003c08516b6) (w 0x15c3ea849f0952 0x8c43984e68047 0x154c20c828b0c22 0x1f6c3ec844315ee)))))))) (q (q (q (q (q (q (w 0x1544ca81f30042 0x1f7a011c0570faa 0xb4c0ce89f902a6 0x8440a80551026) (w 0x332036c023102e 0x9ec0b0800711ee 0x1064145861100da 0x244046844315ee)) (q (w 0x21400688b718ca 0x204c00f87d502e6 0x8c01088f1102a 0xf443ba899503e6) (w 0x2da003c05700aa 0x191c3338a8901ba 0x86042800d011a 0x8e3ef8ab1015d))) (q (q (w 0x26442e83a31ba5 0x1b624f84d71526 0x3ac3e880a501b1 0x843ee802300da) (w 0x3194048808d0c8e 0x155c042800d0fb2 0x7c00387cf0faa 0x26540f9868d0e22)) (q (w 0x1f42010c05700aa 0x31942a988b30152 0x1f54042800d0fb2 0x843ed80070f9e) (w 0x1544ca81f3003e 0x1e01a87d700ae 0x5d2006cd6100e9 0x1cbc6fd401f85de)))) (q (q (q (w 0x8e25986f48043 0x305a01ac0d30fa9 0x1c55a405584f6 0x67403d875e80af) (w 0x1b6003857307e6 0x862e8863f0041 0x127c25481c50fa9 0x19a2042c90500eb)) (q (w 0x6141604091800e 0x7641cd409b8a16 0x1c1405c40a38802 0x347c02f80671ae6) (w 0x95449588e9171e 0x28a02fc08d037e 0x307c3e6408d8eae 0xc54136800c8147))) (q (q (w 0x32404640a5862e 0x123c16c408d8dc2 0xef40238a508153 0x2960528190808f) (w 0x6fc05bcd050011 0x21c160817a8173 0x1f52064c00702e6 0xe2c00b40cd81e2)) (q (w 0x1c0da40d7800e 0x1c10c801681b3 0x25ac4f388fc81b7 0x14a06ec0070432) (w 0x1f32029c7cd000e 0x30fc05240db81b6 0x1fac14986ed05c6 0x1a241e086e1103a))))) (q (q (q (q (w 0x3643e640a587a2 0x16bc6d084d881b3 0x1d4c3b68d5f05e6 0x244418a83170d0a) (w 0x7340f140e587a2 0xc3c4d480e503aa 0x9246c140e58aa6 0x18fc2e8876104b2)) (q (w 0x189c00a848481d7 0xd5420785610356 0x14404a40f58aa6 0x180c6c28253085e) (w 0x3bc29d85a1001e 0x65c2858535068e 0x242a007c0070bb6 0x88c0f64051800e))) (q (q (w 0xbb419789bf0736 0x47a04ac57705d2 0x1c36f40ef830a 0xce01987cc8213) (w 0x943ea84ad06b1 0x170419a839a821b 0xa0c2a5849f07ee 0x1c2bb81730a16)) (q (w 0x2cd430c893e8227 0x4662e8863f111a 0x16246bb81a902a1 0x159c26189f0823b) (w 0x4762c4811d127e 0x66a08fcb2f10ed 0x15ca092c6471bde 0x89409140a98152)))) (q (q (q (w 0x49e531893d0416 0x472095c4cd1531 0x4662c481190ab2 0x273c31b8439143d) (w 0x130c090411d800e 0x21a090c007038a 0xe4c2234087800e 0x1ae25b806a825b)) (q (w 0x4be08088eb1165 0x154c0d382210db5 0xf443ba87d90186 0x30e0f889950e8a) (w 0x4c64598d8114ad 0x64a099c9670529 0x4c2224135800e 0x4d43ea851d094e))) (q (q (w 0x182c30786110872 0x23bc24f81f514b6 0x1f74149866b184a 0x22843e887d30fb2) (w 0xf44488868d1132 0x333a009c9950e8a 0x71431b87d90c22 0x153209bc3d11222)) (q (w 0x1c1f94139800e 0x50e003854a827f 0xfc20a3c00707e9 0x1c24b4149800e) (w 0x24e00380928297 0x274a0a9c0070ded 0x1c4ec415b800e 0x57e003899082bb)))))) (q (q (q (q (w 0x232a0b0c00713fd 0x1c4054167800e 0x5ae00389f682d3 0x2cb20b6c00715a9) (w 0x1c5824175800e 0x5fe0038b0082ef 0x31220c4c00718c5 0x1c33c418b800e)) (q (w 0x64e0038d6c831b 0x2f320cac0071af9 0x1c00b4197800e 0x6e003801a802f) (w 0x30ea0ccc0071345 0x1c3bc41a7800e 0x6ae0038c9a8353 0x2ea20d8c0070705))) (q (q (w 0x1c2cc41b3800e 0x7260038912836b 0xc020e5c0071a99 0x1c27141d3800e) (w 0x27e003809e83ab 0xb920a6c0070299 0x1c1af41d9800e 0x76e00381da83bf)) (q (w 0xb6a0f1c0071af1 0x1c0de41e7800e 0x2d600380b4837b 0x8ea003c0070505) (w 0x23bc149892d01ee 0x24443ba83cf0da2 0x22b416541e987a2 0x66264801915b6)))) (q (q (q (w 0x78e20e809f03c5 0x7b63e689691941 0x1f320dfc1bf0f99 0x23c3e641f58496) (w 0x7e613b87cc811f 0x24a0fdc1fb0f99 0x54c3e640938472 0x7f65f487cc82a7)) (q (w 0x1f320ffcc4f0f99 0x321c3e64203992e 0x81e65487cc840b 0x1f32104c8e90f99) (w 0x22443e6418b8316 0x87617887cc8417 0x29fa10fcbfb0f99 0x239c3e642218472))) (q (w 0x49e11c81268447 0x27020d3c1a70f99 0x23743e642258472 0x8ae64287cc844f) (w 0x1f32118c2cf0f99 0x30443e6423391b6 0x46b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(3,123709554950301),(6,6287799533827022899667315317899304),(7,2765620476202553940696024432849808076991340678),(9,41377089726535842166114838651278385184),(11,1035928528602734689),(12,136904298913999),(13,9150666050926625734753),(14,136903090692231),(15,1441218405171699737),(16,1085496717577879709),(17,15053088153034193207368),(18,1761313),(19,72542412189929220768891024),(20,1008920128266493985),(21,123709554925713),(23,1013428126947156118),(25,8634008573885799260206),(26,123705595404374),(29,1117024664418910255),(30,136349643120727),(31,16174653495),(33,5050914272654085565475512958525464),(35,7464753747913861870062463093432397),(37,1414163272303001611),(40,1085491220019650705),(41,8634008580481728233518),(42,1085494516071653521),(43,235),(44,131951059501088),(45,72844274430684240670031904),(46,269902968529905427266192924715),(47,38884604643228138406625153414631497873),(50,132503030603822),(52,15100747921),(53,544997683828957216),(54,6125859696912937899834266526113839),(56,614085967338297850456077557895),(58,1040445321497026649),(59,1130540411775557798),(60,132505044361392),(62,1360130521329647633),(66,69823103579789034422468640),(67,123708950945945),(68,1085463728604979335),(70,8356649896469834682729152777682976),(71,113809051181102),(72,250),(73,7674777888647355088943),(74,111225640025576760706310201),(75,1612345298024603689),(76,188022394642502),(77,123708950945937),(79,9187564045424532250829),(80,4169401053807980707872),(81,74962256293718160636829742),(82,72544035498873316356612128),(84,8523413693781260034214),(85,16712081580),(86,132506185343009),(87,4464621029226963460152),(90,954876934013198478),(91,837770147146055814),(92,8523233532201562882182),(93,50180425797706665224329715836525076522),(95,6936696433976766726171),(96,123709018054809),(97,8634112113238197329967),(100,1013430876330237985),(101,136905372664015),(102,963836847220981792),(103,481917599413035034),(104,1540357530760888342),(105,123709487816849),(106,117657945710647),(107,69521167660138610362884193),(108,579425459257975626490215931950),(109,8486470648439713308718),(110,8486470661088258416790),(111,3763572688584954200096),(112,126458200178776),(114,896304860349756372202084040736),(115,1010263648088307099613103013921),(117,8892389113700349870112),(119,8855491121401065349265),(120,544988887064903712),(121,72842245180744791612596256),(122,487333201014065487681190789789440178241576),(124,9150666024532574928928),(125,265742616799428630),(126,932341891634405515),(132,132506251927705),(134,544997682620997665),(137,111229477146510722905989153),(138,123709890961561),(139,66498779098929819039178891),(140,1121528813870235793),(142,916150893189927583728709206114),(143,9187518998981018837167),(144,9187518998432672448654),(145,132506923270320),(146,8670793972343089799310),(147,1085496717980680239),(148,113809185431598),(149,136905372655817),(150,111607611711530),(151,7504754027470264956863247135424522),(152,916107669368928827742095630342),(153,9150666037726714454048),(154,75264635318065312367788238),(155,9187532509781847302194),(156,123709555343520),(159,114363102445710),(160,7505377954691153512173338444095532),(161,123709823778976),(163,113813011087502),(164,114363102478478),(165,118761685926038),(166,8486475169637500330190),(167,66497856892333821558685842),(168,136904768323752),(169,64685206127272410330783790),(170,1117024661197414432),(171,14832336929),(172,53882311598165),(173,114363102478471),(174,8486466158589753508040),(175,123709555318944),(176,123708816728209),(177,544748025146276650297196699793),(178,98967926169768),(179,187),(180,8486466158589753491595),(181,8671005660219488985293),(182,8486479672687237652682),(183,1121528809977520273),(186,132505715466441),(187,1058460275534569670),(188,436892599731879950),(189,10201727009),(191,8855486620551492485288),(196,1053956125748215946),(197,576949579437753851419110195246),(198,8486466158039661658246),(200,1441218405239021600),(201,123709823328401),(202,1121520016233332893),(203,74961702814824861019668632),(204,74962293200719307437891782),(211,8671005660219421319214),(212,114363102224523),(213,8671005660219421368459),(215,6125540256393235927987932551790632),(216,9187564033879257505968),(217,8855486620552029077654),(218,75264266383184387462783180),(219,127558851551271),(220,1837521979582971929),(221,932345739991900206),(222,824254950284402785),(223,127005875298350),(224,113811198804001),(226,127008090284239),(227,25841274978329),(228,1053956125546889354),(229,1013428677642551441),(232,8634116681719548084431),(233,113813212414094),(234,1121520013012082833),(235,1666460520423284786),(236,74962293200720958181728424),(237,1085491219214500000),(238,1008903635055517729),(239,1085491215993086097),(240,8633913987295756763182),(241,75264524660123815982522528),(242,8892371075658583056529),(243,1085491219147604110),(244,579421228312385541313386709047),(245,124528251687765581783891993),(246,91282754872015458261123216),(249,3416435),(250,97317987409966),(251,1085496714558021798),(252,97318121644078),(253,95119232557102),(254,1117025214175485998),(255,96768164454446),(256,8302030243050049241230),(257,113809252540462),(258,74962293209700666021568558),(259,62871780364720491245666350),(260,1040432130646196270),(261,1044962122311065646),(262,136905305669813),(263,554663635013971306208237281313),(266,16644243513),(267,9150670557827942711495),(268,118209782341767),(269,13429720619805338624043),(270,8633913992795328143406),(271,7932924208293585436718),(272,8486340044054479568943),(273,1085468126920122414),(274,1035925232282550319),(275,1085494517279367214),(276,97318390079534),(277,69823362217045024662757422),(278,792727004046802990),(279,72846340961487382107504816),(280,70729023460508926341382190),(281,71032915230467256275222574),(282,80274080784430),(283,1121444141474398230),(294,11142617126028152455182),(306,508963937799495697),(307,14316114619603850887185),(308,224857711607857),(311,16107307057),(318,1657456613932204111),(323,12322933991431280402446),(328,104575662465883921071685655),(332,118209782390931),(335,8855477611153751400601),(340,1117015858796429344),(347,1040455772025577518),(350,435807790716356108556700885127),(354,136904298856608),(360,9261387039519393898649),(373,12766200854579981811771),(378,916185040805901156987932467227),(381,32989308600346),(383,1925345),(386,132506252337312),(387,1121520016166191137),(390,11142887365099633377294),(391,4026990624),(392,131951059468320),(397,9187564043223428407471),(398,62128917012509),(406,1117024661198209056),(411,8892371088853662294161),(412,175925887434800),(414,175925887369248),(415,175925618933792),(417,216059672625224),(423,26297235985448724523532298),(429,74959009171303100767199288),(432,62129386946608),(436,136349643186265),(447,616566985831266860891777908936),(456,1657386792527921200),(464,265742617403465750),(469,53332488683552),(473,30790016974870),(479,463918595677175822),(480,413),(482,66528238829624),(486,13872496536165609562167),(487,432),(488,420),(491,123624471480742204001222681),(492,424),(494,1504246261309030414),(495,58830046773327),(510,1441184319908610073),(515,53332220182560),(519,58830784872486),(530,53332488618016),(537,137455128420525),(541,9150688541435227218069),(544,481918149437308975),(546,3210107309380807507974),(547,58830784905258),(552,26391433527334),(555,69521130730605173787492486),(567,1053968771003670583),(576,1540279456911474758),(578,463919145969901590),(581,16711950549),(592,1837521980254511180),(593,66527433523256),(594,30789479956497),(602,32439284351002),(604,70725112282324409625468942),(607,36271058496239748084465688),(608,11142887365091176865806),(617,1121520016770343085),(618,1441184320109936669),(620,58830449360938),(629,4169401058204685107232),(631,13577884581332616077360),(633,3959767069),(638,1837521980522823709),(640,481917599077490714),(650,321),(651,12987052816778052313120),(652,136904298864847),(653,123709823844512),(663,544988887400505424),(667,136905574121561),(670,59380809392170),(673,123151208546336),(674,4026990640),(692,91812442529834),(700,9187559539074246566054),(701,15435915363),(702,36573880323514957748928556),(712,941318849084227671),(721,9150666051479267508390),(736,544997684231733304),(807,1121528812796502220),(821,508960090113040416),(829,216055242899462),(831,213308745809960),(833,224851335921670),(834,224853617901608),(838,428),(839,3547451),(845,3099395317540793450536),(846,3186967),(849,9187437903399454187670),(852,216057524879400),(856,916111900756938981679667970088),(858,3186983),(864,3547439),(872,3547447),(874,3416379),(878,12987016787981637378080),(886,66524144861216),(890,224306009833544),(896,62126165450784),(897,3481935),(899,123709622419609),(904,3514711),(905,123708950913169),(911,3514715),(917,13577312604388260962351),(927,544988887400448032),(930,3416427),(931,127005875159086),(933,9187577558970112729134),(944,4026925088),(954,3449191),(1011,9150593984536427307062),(1027,1085495068377948360),(1043,12322934001327489499206),(1058,1121528813870309583),(1060,131951059804241),(1061,3481959),(1069,544997684231667760),(1070,116562259992721),(1076,100617059246215),(1085,11142315338119512449038),(1088,1396182408629731366),(1094,132506923630800),(1099,1085491219751624864),(1100,3514721),(1104,3514703),(1105,127005874331694),(1108,1040449725382910154),(1109,123708950970521),(1110,15101305032),(1111,9150666051479267893455),(1113,1666385744035799095),(1114,3481903),(1115,15033663521),(1118,1657452763560927249),(1122,136905573982361),(1129,16779059407),(1143,15704318051),(1151,1117025214175510701),(1152,134702658117778),(1155,3481969),(1156,544988887132012576),(1159,9187564045425672847533),(1160,3449203),(1163,64987400504012844940984455),(1169,1918659564040838266886),(1174,1396148323836420118),(1186,32438814507037),(1192,13355929156954645553199),(1203,131955220553809),(1214,136904298930380),(1215,1396218142824783910),(1217,123709286916303),(1223,72544219934816898037104779),(1226,416),(1228,12987016787981636993041),(1229,100617461899411),(1236,3758489632),(1237,132503030833198),(1240,172633795026994),(1244,13577312604388730871887),(1245,12214804537),(1249,100616656593031),(1263,136905574064343),(1264,1121520017039089872),(1269,1121523315976364201),(1273,1085462629361762350),(1274,1121528814138654798),(1282,11806425144171730042905),(1290,138002401157258),(1303,544757697290793403921059741836),(1306,14832697501),(1310,10470228001),(1316,1121523315976626377),(1325,1630361895557636173),(1326,136904768463029),(1328,127008761258150),(1339,13355929156955920621615),(1347,16711065689),(1349,9187564032779745624237),(1350,136903762043084),(1353,136903761952921),(1354,1040455771018895529),(1355,136905372786904),(1359,16712007861),(1368,16644489273),(1373,128658296438834),(1374,1121520016703463627),(1378,12684951709),(1383,1657386792259280913),(1389,16711876821),(1390,136903694844104),(1401,134156593750236),(1403,1666390692912095282),(1406,15033630753),(1413,12618036865563303231567),(1416,9187491980133442781341),(1420,1121523315976560841),(1428,136903627759817),(1431,16711876789),(1442,11806461172968749006865),(1469,8265118744350733107257),(1477,98416425255046),(1480,1396148323836420134),(1485,1630427866859126826),(1486,1040455773166624934),(1487,10470162465),(1490,1666395639640449079),(1493,126457662332999),(1495,1121528813870399654),(1500,53330005327897),(1504,103916332572838),(1505,1035947225669755014),(1509,113259361722383),(1519,6678442016945168629896),(1520,8523413693231168536710),(1546,123709286916241),(1555,8633913992795529773222),(1556,127005875372078),(1570,62126433886240),(1573,1080981022584717456),(1577,102266863780006),(1586,15033565217),(1593,1121528814205788361),(1596,1612347497450889254),(1607,102266863739049),(1617,7600851288121161212048),(1637,15704121419),(1642,5792966772361025167496),(1648,16711819465),(1654,118209782145048),(1666,102266863665299),(1670,10469466139),(1679,98967926202513),(1681,127005875183751),(1695,136905574195431),(1696,136905574064281),(1698,1360149213027319846),(1721,117657945956491),(1723,1121528813870252205),(1727,1121531013564604623),(1730,1085495068646301872),(1742,1085497268072161425),(1745,1085494517279621265),(1748,503637843552256542921284476698188816113674),(1751,136904701452441),(1754,190221350682650),(1756,102266863779879),(1767,96768164479022),(1773,9187564043226247192749),(1774,1121528813870096557),(1780,1121528812259319953)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404182 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1f3211dc98f0f99 0x347c3e6423d857a 0x91643487cc847f 0x9320fbc1f70f99) (w 0x6f43e642478472 0x3f607e87cc837b 0x1f32124cc270f99 0x7043e64027804e)) (q (w 0x92e11c830c8383 0x1f32126c3370f99 0x7743e6424f8636 0x22604487cc83bb) (w 0x1f32107c20f0f99 0x4943e6400f801e 0x94664787cc824b 0x1f3208fc11f0f99))) (q (q (w 0x328c3e640dd81ba 0x2e605c87cc84a7 0x1f3202ac0550f99 0x17c3e642198432) (w 0x7b611c81ec80bf 0x8da11cc0250fa9 0x163c56e42378886 0x223427a859084ab)) (q (w 0x128c308857515e6 0x1ee212bc4a9078a 0xc4418c849f0056 0xae3ee830f0b82) (w 0x5cc00381570a35 0x49e2ab8126800f 0x2b720abc2010285 0x146a100cb29151a)))) (q (q (q (w 0x1e94285818309ba 0x28f20c1c3190f72 0x13744be817b02c2 0x6140ea4161800e) (w 0x5cc58880c884bf 0x5cc01281e28193 0x1f5c25480f883c7 0x3e43eb426b8fbe)) (q (w 0xc540e6800c81f3 0xc3c4d48b91062e 0x3614983cf0da2 0x19ec35483170095) (w 0x18544bf81ad0d6e 0x1b4408080ff0b06 0xecc25183c50daa 0x12e1498995079e))) (q (q (w 0x127c00341ad8952 0xafc4dd82390096 0x89c0cb40078fa2 0x940b9817b085e) (w 0x4040d282cc8097 0x2a4c12a863a832f 0x7361318390834b 0x2a5a113c2690941)) (q (w 0x3240e042559526 0x127c2bb81e88383 0x9ac07c87dd0faa 0x1f7c3ec87d11562) (w 0x1f6a07cc057057e 0x3e402b87d70026 0x13ac17087a48027 0x1f5409b849f09a2))))) (q (q (q (q (w 0x3e43eb87dd03ae 0xf4448887d10526 0x22ca009c01300ae 0x1f6c3ec87d10aa6) (w 0x244400980f98472 0x207a009c05707a2 0x277c3ea40a5814a 0x4de3058af70c22)) (q (w 0x26c20f4c0570fb5 0x4dc15f832d0136 0x1a3c3ec81e90aa6 0x4c1e88911079e) (w 0x4d209bc7d10526 0x2ac401541358992 0xafc05282bf0fbe 0xac09a846e8057))) (q (q (w 0x183c30584390c22 0x244414987db0af6 0x4c3e8813707a2 0xc4c077401380ae) (w 0x1b840c887de8057 0x244407c40a58782 0x8e2077c05707a2 0x3bc00940f983ae)) (q (w 0x3415f8ab08027 0x26643c640ef8ab6 0x127c5bd87b50252 0x29240e2829f0242) (w 0xcbc2d482f68243 0x1f743ab89b9011a 0x1e9446286110c16 0x15d43e987db0fae)))) (q (q (q (w 0x1c9c15f81210086 0x24441e7868f0782 0xb84171829307a2 0x15c2ac855b001a) (w 0x10e00987d101de 0xf545d28a8701bd 0x4863ea83d11222 0x1f4c36e82270119)) (q (w 0x1e940d283b10242 0x10c3ea87d70fba 0xb7417183c10e4e 0x3bc2ad800d05c2) (w 0x1e92021c0130fa2 0x4d64c181d109ba 0x1a431d88bd0f21 0x1f743d287d309ba))) (q (q (w 0x15c1e08757026a 0x3bc021848b05c2 0x4c2ad87d1001a 0x1f5c0d687dc801b) (w 0x156c15f87df1562 0x343e882390026 0xa440a286828087 0x2172073c23901ce)) (q (w 0x4fc0e48061022e 0x39c04c834d028e 0x8dc08080ff0fae 0x10c58c8a350886) (w 0x319445b8afd0252 0x8e400985590fb6 0xa4c346871f0e22 0x18602b800d0fa2)))))) (q (q (q (q (q (w 0x1e3ee80070fbd 0x4c2ad80610382 0x11c1a74061801a 0x117c3eb8145104e) (w 0xe641ef80ff1b6a 0x1f742218ba5046e 0x15643ed80430fa6 0xf043ab82390026)) (q (w 0xa4c346871f1142 0xf44488800d0fa2 0x1a021c06100ae 0x4c2ad804302c2) (w 0x16ac0974007801a 0x3ec6da804f01fe 0x22cc346871f096a 0x361e889110472))) (q (q (w 0x1f5c3d2829f0241 0x5543e8855b0ab2 0x1b8450282bf0026 0x10e02b80070782) (w 0x10c3eb808d0fa5 0x188c1e0855b04c6 0xafc009800702aa 0x60a021c7dd0fa2)) (q (w 0xf043708c45140a 0xafc0aa87d10fba 0x248a021c0070086 0xc5418b80ff033e) (w 0x11602283a11a8a 0xf4448881310019 0x11443d400d8472 0x340f880cf0882)))) (q (q (q (w 0xa4c0cb86c104c6 0x1f7411c83cf0da2 0x1c009855b0fa2 0x117c2be40078086) (w 0x1a742548104801b 0xc5c12c867f00b6 0x220400a80a50dda 0xa4c1d983cf0da2)) (q (w 0x31c07c8013800e 0x18542a981a30c1e 0x1f6c3eb8abb0fb2 0x244415f8ab10766) (w 0xf3c368888107a2 0x1f4414987df00ae 0x31940328248802b 0x1b44440819d01de))) (q (q (w 0x1f7c02b8007079e 0x12ec07940438526 0x10c00a817d1772 0x1f5c3e88007007e) (w 0x563ef82bf1562 0x1bb40ce82590491 0x392021c0571102 0x208c40f85530282)) (q (w 0x179405283170086 0x1dd41e786d1007e 0xf4448889950e8a 0x1c02b87d10526) (w 0x26c2021c7d101de 0xf3c06a868f0212 0x1c3ef8043004a 0x5600a87d10526))))) (q (q (q (q (w 0x31402d84bb0025 0x1b443ef80cf125a 0x1f441878315079e 0x2ac44d4825d04b2) (w 0x15c00387db057e 0x6742b74013802a 0x1b442ac80c31722 0xf342ba87db079e)) (q (w 0x2ac43eb80130472 0x1dc43e887df057e 0x4e02b80150782 0x1ee4021c50b00a1) (w 0x2d1426a80458f22 0x13cc03e8044808f 0x11c0b983050fa6 0xf3c37086c10026))) (q (q (w 0x1f7c3ed81f10782 0x15c15f87d11562 0x2aa009c015000e 0x1e0038013007e) (w 0x76a009c9ab1515 0x2e7a00ac42f00ca 0x116025803f8212 0x96405780950ec1)) (q (w 0xf040dd87d50eae 0x1f7c3eb801b01b6 0x1c3e787dd0fb2 0x3643eb40478b4a) (w 0x12e00387cf0fbe 0x42c1194047808e 0x1f5c04282150e8e 0x1c3e787dd0fbe)))) (q (q (q (w 0x1f9c06f404f808e 0x28c45787e90faa 0xf54003804f0ab2 0x1f3a023c0470ab6) (w 0x8a4103404f800e 0x1cc517818f10ba 0xb440208349146a 0x94400e8b290402)) (q (w 0x1061958091041a 0x1a3438f82f51b69 0x26543a283d11222 0x5fc31a40618886) (w 0x182430880610726 0x1ee402087d50886 0x1f6c0cd88ef063a 0x1f743ec87d10fae))) (q (q (w 0x94402b83d11222 0x1060278047041a 0x314a032c0fd0461 0x11c0488077165e) (w 0x106020804f037e 0x2c405984d70279 0x594013885d01da 0x373c0fd81a91ae6)) (q (w 0x9443a3820903c2 0x9e0df8559173a 0x24094899b0249 0x69c0148c6515fa) (w 0x1043e78025008f 0xe4c0304073800e 0x1f640948553031a 0x8e4014802518ca))))))) (q (q (q (q (q (q (w 0x1f44039807d8fb6 0x1ce00380410f9e 0x216014823315f9 0x5cc632805f116d) (w 0x1c3e78085004a 0x106020807300bf 0xe4c6da81131a19 0xf043ab87df0472)) (q (w 0x1ce346871f0fb2 0xc6410a80870f71 0x14c09480590622 0x31e42b0819d069a) (w 0xf442bb85530eea 0x1f443ed87d90fba 0x14e02b80410fbe 0x25f450a84d300c9))) (q (q (w 0x2af41b8405991a6 0x4fc0a48059068a 0x10410685190336 0x16612880570066) (w 0x182468286110e95 0x1f6c3ec82030aa6 0x1f5422183d11222 0x16402080570032)) (q (w 0xdc2029c04f00a6 0x2e7a02cc1c90312 0x55a032c7dd0226 0x1d5c032841f0252) (w 0x7043ef87d90782 0x14e020805302e6 0x102032c08f0171 0x1564051404185fe)))) (q (q (q (w 0x14c046c04f010f 0x19401340a58082 0x29402780410066 0x171c10b402780a6) (w 0x79c09f83930b5a 0x189455d4041883a 0xcf419f853d05e6 0x17f42b082590b8e)) (q (w 0x6640ec834d1b0a 0x1f7c0fe82110446 0x1f441e086e1083a 0x10404783d10eea) (w 0x1f642a989950e8a 0x13c02b804b0fb6 0x62c0a84041804e 0x63402c806313e6))) (q (q (w 0x22029c0270066 0x5240cd83a50532 0x193c26184130026 0x4e019802700a6) (w 0x127c0da83f70a85 0x15c02080270196 0x1660fa80b680a7 0x4c047805300f2)) (q (w 0x13c12880570066 0x14e02080270196 0x4c0d8816900b1 0x5d4029841d0032) (w 0x9c02b80330196 0x4e027804104a2 0x13c02b80330171 0x17ec0a940338026))))) (q (q (q (q (w 0x2984019804183fe 0x15c2ac820b173a 0x13c00981bf004e 0x15644d5890e8027) (w 0x1f5a019cbaf0336 0x5ea014c029002e 0x5444b816b0e0e 0x5cc3ef8029083a)) (q (w 0x4540bd4053804a 0x107400a88970286 0x5cc01380530096 0x12e00380130f9e) (w 0x11612680450109 0xf9402f88ad0285 0x82c530804103c2 0x6fc0228559056e))) (q (q (w 0x940b980270096 0x10600380130f9e 0x11601281e3008d 0x1143e881c100f9) (w 0x4c3e78041004e 0x93c0194013800e 0x1041288013037e 0x4e00387cf004e)) (q (w 0x1c041e087570129 0x1f743ef87d9188a 0x4e2013c0130b4a 0x940b9807302da) (w 0xa442d83f70fa2 0x1f743ef87d904c6 0x9e0278013004e 0xb409d845300e1)))) (q (q (q (w 0x42c48b81810dea 0x6c424806b0062 0x1724060807b0fae 0x1ee4342819d10f6) (w 0x1d5c36081cd07ee 0xc5c10a82ed08a2 0x15dc42d8945062a 0x1c040f883c1079e)) (q (w 0x1f6c3ec8263188a 0x4c3ee87df0fa2 0x28f2013c04f004e 0x1f6401481131156) (w 0x1d5c0b987dd0fbe 0x9e02780270782 0x12940f580350f21 0x1f7c08482150f4a))) (q (q (w 0x1c4c3c8402d8782 0x7c19e87a504c2 0x107401687b90632 0x1b843e887df0026) (w 0x49c009402d8782 0x4b40ad4033804e 0x35c3ea80f107ee 0x1f6401687d7002e)) (q (w 0x1c3e787df004e 0x4c01987db03e2 0x22c12540358fa2 0x5c019803500f6) (w 0xf3c360802d0fae 0x4c00387cf0fbe 0xc140144033804e 0x1f3c0b980270fbe)))))) (q (q (q (q (q (w 0x86a013c0070066 0x18940e683610776 0x1cd43a985550c16 0x24440d7868505e6) (w 0xc5c17687570d82 0xf041e783d1062a 0xa61318c450e02 0x1c0436083150175)) (q (w 0xce13183cf188a 0x1f6c0f8855b0fba 0x1b41c98b9a806b 0x1060f883651152) (w 0x1f542ad83d501bd 0x1b043a283f70082 0x1f6c1e789951212 0x1d400987d100ae))) (q (q (w 0x1f5a020c7df004e 0x15c01a8041005a 0x1f4400380270026 0x5ec04d8a3c805b) (w 0x8201ac1731156 0xd82010c8b7015a 0xdc2ba80bd07ee 0xde2d1856f152a)) (q (w 0x1a5c1b085810685 0x2d404183f708a6 0xe4c02483b70292 0xdc2a884d914ee) (w 0xf5457e8c65013a 0x26543a281730fbe 0x4403d819d04c6 0x1b040f887dd1a8a)))) (q (q (q (w 0x98c2608035079e 0x1b043e880270fba 0x4c02b87db079e 0x4600387cf005a) (w 0x156404c834d00d9 0x1c4411c87d1006b 0x1f6c1e786c10d1a 0x3194210801300ae)) (q (w 0x1f5c03a8011005a 0x4418287df004e 0xca008c02d02e6 0x5dc1a540278ab6) (w 0x1a8c01c845710ba 0x240838cd501c6 0x940b9801d0356 0xb657e8c65116e))) (q (q (w 0x36a201bc0c9060d 0xc5c0d081f3073e 0x11444ca84d9054e 0x98c0f889a90ec2) (w 0x1f743ec88ef0fb6 0x15c00886230fa2 0x1f7400380270026 0x4c02b87db03e2)) (q (w 0x15e402740278fa2 0x1f6c0f88451033a 0x98c02b80110fa2 0xd201cc0130fba) (w 0x15d41b083f70a5a 0x1b040ce80390ade 0x1a341e784510e22 0x98c01382390ab2))))) (q (q (q (q (w 0x15c3ed81f10fba 0xdc3eb87d10026 0x1982013c011004e 0x8942fe86311782) (w 0xfdc0da80790bb6 0x741d5840709ea 0x32c24f8013009e 0x27d201ac011004e)) (q (w 0x198201cc3d5013e 0x17746bb8ddd1afe 0xe42ac89eb0336 0x32c54f8175100e) (w 0x9a01cc8450b12 0x1f5a020c013024e 0x4401c8041006a 0x24a01ac027009e))) (q (q (w 0x25f45e181d3014e 0x32c18280190362 0x9c009801d083a 0x66008804f006a) (w 0xd400c8ddb0155 0x57200cc0270022 0x111c2e3839318e6 0xb43ed81f10a7a)) (q (w 0x319421080250fb2 0x1bc52e8170803b 0x201c12a819b0576 0x35dc6d78a971a7e) (w 0x10846f4801d0b12 0x2bf445b8c650fa2 0x440138013009e 0x6401b801902e6)))) (q (q (q (w 0x6dc1ee40118022 0x98c05040138486 0x28c06d87d48033 0x7600887df0266) (w 0xdcc25f83d70de9 0x1f644778a5b023a 0x11e431187db0fba 0x116424f83c10dc2)) (q (w 0x52c5c5821e804f 0x9c0df80a903fe 0x1d140f9849f04b2 0x265433584250142) (w 0x1f7400887d30802 0x1f4410c8559003a 0x9e02b804f0fae 0x1f645d58db9081d))) (q (q (w 0x19ac24f8b2f023e 0x1f743e980270faa 0x443eb801d0fb6 0x6402780570ab2) (w 0x1f4c3ee87d70802 0x7c401440198022 0x1a401e401d8066 0x6406e87d501c2)) (q (w 0x15dc5678791009e 0xf043ab87d30fbe 0x9e3ee80110fb2 0x33b400f80d30f71) (w 0x1e4401380f701a2 0x1b843ab8711159e 0x1f741e0868d0aee 0x1f643ef87d10fa6)))))))) (q (q (q (q (q (q (w 0x7e02780110032 0x132412881b30c75 0x9e00c801f009e 0x13d428582eb0fa1) (w 0x2b6c227814d13c2 0x1c7c013811100ae 0x1324008804f0d1a 0x36e2013c019003e)) (q (w 0x1f6c5d5840f041a 0x1f5402780570022 0x7e3ec801f004e 0x9e3ef821506b5) (w 0x99410a80690f21 0x1f4c3ee85770e02 0x6400887df0fb2 0x157c1434029803e))) (q (q (w 0x2f2c3c884ef048e 0x311418c87b904be 0x1f643e987dd04c6 0x241c45a87030fa2) (w 0x4400c802907b2 0x122c60a401f803e 0x15c0434029858a 0xb600f80070f9e)) (q (w 0x2440df8077023d 0xb6016804f003e 0x1f7c3e8855b0039 0x1f74016801f000e) (w 0xa40c387a2803b 0x73c1218bcb04be 0xf6445a8011038e 0xbcc358870104c6)))) (q (q (q (w 0xc5418c831703e2 0x1c3e88c450066 0x188c00f855b0032 0xb400e83d11222) (w 0x84411640198fba 0x8fc0de823d024a 0x2f7c0028003046a 0x1c3e7810b0062)) (q (w 0x259c00d803b02e6 0x1f5c57e88b718ca 0x4400c80070f9e 0x1a401340038fbe) (w 0xc00c87d90472 0xc3ab827c8007 0x15dc00887d30782 0x2e2001c7df0fb2))) (q (q (w 0x6e00387cf048a 0x6c10781f90475 0x9400881bf0456 0x6457e80070f9e) (w 0x11440ac805c8037 0x15c42b6819d0aa2 0x2042228481069a 0xef42ba801300fe)) (q (w 0x6c131872b06c2 0x22d4381871109ea 0x1a34086852f0eae 0x1f442d283c107b2) (w 0x12a400889670fa6 0x4e00c82390fae 0x6bc17483150a89 0x7c41b085cb0b06))))) (q (q (q (q (w 0x22d404682630e56 0x4c3ed83d9120e 0x1f7c00387d712ce 0x156c00887d30fa2) (w 0xac19c40138006 0xf043708a3d042a 0x23413180690032 0x4e001801300ae)) (q (w 0x15d40f685590415 0x15c1ec8361116a 0x4c1378791080a 0x1f3c00887d30006) (w 0x1212001c7dd000e 0x15d407b89010a6e 0x158416c82d31a0a 0x1f6c2078553033a))) (q (q (w 0x212c3e9835500ae 0x4411c87d907b2 0x1c00c87cf0006 0x270c5ef82208027) (w 0x72a00dc10b0062 0x13746a0819308e2 0xd2a00ec1d5147a 0x13746258ce102be)) (q (w 0x31945cf817b032a 0x6400181730022 0x2411d8558803f 0x2f840ee81f9020e) (w 0x6fc6148747048a 0x7c00980250022 0x1c00c87cf15fa 0x19c05f8500804f)))) (q (q (q (w 0x341407480090516 0x6745e08c5305a6 0x15c3ed81f11a8a 0x7c00981731a46) (w 0x1f3c57e87d1116e 0xf6445a8027000e 0xa82004c0190fba 0x42c01882d717be)) (q (w 0x1f3c0b980050386 0x740044005800e 0x640018173003e 0x260de80888007) (w 0x24003801b0f9d 0x1f5c00387cf002e 0x4e3ef80030212 0xc00380550f9d))) (q (q (w 0x1984074843a8033 0x58a00dcac5029e 0x367451a801b1336 0x15c3ed89510b8e) (w 0x79400887d30fa2 0xc00c80070f9e 0x4e00989950e8a 0x3200cc0430005)) (q (w 0x128c12d831507f2 0xc3c15483ab078a 0x243eb87df1352 0x1f5c1b4800d802e) (w 0x1f7c00187d90032 0x1f4c3e880070f9e 0x6600982150022 0x1443eb836900b5)))))) (q (q (q (q (q (w 0x26a412c8da3146a 0x6400dc2150fbe 0x1f62009c0130006 0x1f3c3ef8003001a) (w 0x443e987d1000e 0x6143eb8369042a 0xa006c0130302 0x4c0c0800d0036)) (q (w 0x1f5c1228016801b 0x4e3ef80070f9e 0x1f5a00cc0030212 0x8c400b8205001e) (w 0x23fc091821d0492 0x26a418782590626 0x1f7c0018019042a 0x1a6a007c0070f9e))) (q (q (w 0xbb418b84b70966 0x1d84154801985d2 0x9843ef84a502f2 0x2f2c3e987d70806) (w 0x6e3e880110f22 0x42400ec2150949 0x1e44001800f0036 0x43c3a3400f801a)) (q (w 0x100c06680070f9e 0x1f4c3ef81090fae 0xc00687910022 0x94c3a3401b801e) (w 0x6fc008833f04b2 0x85428a80070f9e 0x3e007800d0036 0x26a40bc80190ec1)))) (q (q (q (w 0x100c3eb87df0552 0x1f4400181090fae 0x9840088bcb0fa6 0x740068791001e) (w 0x360068791001e 0x77a004c009002d 0x243eb800f830e 0x43c1a6802e8013)) (q (w 0x3d40ce87d5081e 0x7f407587db0492 0xf6442587d90fa6 0x1ad43b0825905da) (w 0x1f3c004879104ce 0x1b843ef8003000e 0xc3c10a80130782 0x1f4418c85570022))) (q (q (w 0xc6445187608027 0x343dc80130fa2 0x8a009c0070f9e 0x13f439f83ab07f2) (w 0x1a1400787d70a2e 0xbb4130825b0f22 0xc3c3b0889905d2 0xc643ef80030d1a)) (q (w 0x1ee400887d30fa2 0x6410a830e8033 0x343dc83190026 0xfc632400d8fa2) (w 0x1f7c00180090027 0x2600680070f9e 0xc57e801502f5 0x154001401582e6))))) (q (q (q (q (w 0xc00a80090026 0x2600680070f9e 0xefc199804d05f5 0x40f7807f0482) (w 0x2c2c06381030d3e 0xf3c24287110d82 0x2c11c80070d1a 0x1f7c3eb80170952)) (q (w 0x1f4c3e880070f9e 0x2400682390022 0x2e7a000c11b0fb2 0x4005c109001e) (w 0x382000c00d0006 0x9411c8001007a 0x8ba000c011001a 0xce42ba855904b2))) (q (q (w 0xc00884a304ae 0x1f7c25483c10dc2 0x7c42b48be0801f 0x9400887db0ab2) (w 0xcd400280210027 0x9411c87d1001e 0x31940f287d7116e 0x1600180070f9e)) (q (w 0x156400981c30add 0xcc425182570aea 0x1f4400180050666 0x1f5c25480070f9e) (w 0xc00587df0472 0x60008009001a 0x2bf40bd80431479 0x6001800d0002)))) (q (q (q (w 0x84c07280970d09 0x15c05587db11de 0x212c31185e50372 0xf0437083fd07b2) (w 0x1f4c3e889950e8a 0xb443d287d90022 0x1c3e780030122 0x4ac1bf40058002)) (q (w 0x143eb84c90006 0x182002c0010022 0x15c3ed88ef1996 0x1f6400887d30fa2) (w 0x66a002c0050faa 0x6fc128855903ee 0x1624027820b049e 0x18fc25c40078006))) (q (w 0x2f2c1fb843304c2 0x2ac08c8d770f22 0x443e987d10006 0x160008005000e) (w 0x22dc632816f0155 0x58400080050006 0xb380050002 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h31 h55 h57 h59 h61 h79 h92 h95 h96 h97 h109 h119 h123 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u32 := (R (R (R Z3966 u15 15) u79 79) u96 96)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2404182 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4103,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1058,Z2019,(R (R Z2909 u119 119) u128 128)⟩,⟨Z319,(R Z1229 u96 96),(R Z2191 u59 59),Z3325⟩,⟨Z532,Z1479,(R Z2355 u62 62),Z3683⟩,⟨Z814,(R u98 Z1828 98),Z2664,Z3881⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4158,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1089 18),Z2047,(R (R Z3015 u114 114) u121 121)⟩,⟨Z377,(R (R Z1286 u81 81) u121 121),Z2224,Z3432⟩,⟨Z575,(R u126 Z1533 126),(R u127 Z2416 127),Z3741⟩,⟨Z924,(R Z1875 u33 33),(R Z2697 u114 114),Z3916⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1153 u31 31) u55 55),(R u57 Z2074 57),(R u127 (R u126 Z3154 126) 127)⟩,⟨Z406,Z1343,Z2250,Z3543⟩,⟨(R u45 Z628 45),(R u34 Z1720 34),Z2472,Z3800⟩,⟨Z962,(R u98 Z1936 98),(R Z2749 u119 119),Z3950⟩⟩,⟨⟨(R u65 Z238 65),(R u32 Z1190 32),(R u34 Z2135 34),(R (R u126 Z3229 126) u128 128)⟩,⟨(R Z483 u2 2),(R u32 Z1400 32),Z2270,Z3614⟩,⟨Z713,Z1779,(R (R Z2615 u55 55) u59 59),Z3837⟩,⟨(R u82 Z1009 82),Z1986,(R u126 Z2799 126),Z4030⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4112,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1069,Z2028,(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨Z332,(R Z1234 u96 96),Z2200,Z3333⟩,⟨Z542,(R Z1495 u95 95),Z2370,Z3716⟩,⟨(R (R Z824 u79 79) u96 96),(R u98 Z1838 98),Z2678,Z3885⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1108 82),Z2054,(R Z3092 u59 59)⟩,⟨Z391,(R u18 Z1302 18),Z2229,Z3488⟩,⟨Z595,(R u126 Z1545 126),Z2448,Z3760⟩,⟨Z936,Z1894,Z2707,Z3924⟩⟩,⟨⟨(R u1 Z207 1),Z1158,Z2094,(R u126 Z3210 126)⟩,⟨(R u1 Z424 1),(R (R Z1364 u31 31) u59 59),Z2255,Z3574⟩,⟨Z650,(R u98 Z1739 98),(R Z2484 u128 128),Z3806⟩,⟨(R Z967 u81 81),(R u98 Z1943 98),Z2756,Z3957⟩⟩,⟨⟨Z277,(R u32 Z1197 32),(R u98 Z2152 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨Z497,(R u32 Z1407 32),(R u45 Z2283 45),Z3619⟩,⟨Z719,Z1791,Z2624,Z3847⟩,⟨Z1025,Z1999,Z2872,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4122,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1074 u81 81),Z2039,Z2965⟩,⟨Z345,(R u57 Z1245 57),Z2214,Z3341⟩,⟨Z554,(R Z1499 u95 95),(R Z2377 u109 109),Z3722⟩,⟨(R Z829 u96 96),Z1850,Z2682,(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨Z172,(R u82 Z1115 82),Z2058,Z3111⟩,⟨Z398,(R u82 Z1319 82),Z2233,Z3495⟩,⟨Z606,(R u32 Z1618 32),Z2458,Z3765⟩,⟨Z948,Z1905,(R (R Z2724 u55 55) u61 61),Z3934⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1177 u95 95) u119 119),(R (R (R Z2116 u97 97) u109 109) u121 121),(R u126 Z3221 126)⟩,⟨(R u65 Z443 65),(R (R Z1388 u92 92) u95 95),Z2259,Z3579⟩,⟨(R (R Z668 u79 79) u109 109),Z1752,Z2488,Z3813⟩,⟨(R u18 Z974 18),(R u98 Z1950 98),(R u126 Z2781 126),(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨Z289,Z1205,(R u98 Z2160 98),(R u63 Z3272 63)⟩,⟨(R Z506 u66 66),Z1447,(R (R u45 Z2300 45) u61 61),Z3635⟩,⟨Z723,(R Z1796 u97 97),(R (R Z2645 u119 119) u123 123),Z3858⟩,⟨Z1038,(R Z2008 u119 119),(R Z2883 u55 55),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4139,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1082 18),Z2043,(R u126 Z3003 126)⟩,⟨(R Z351 u79 79),Z1264,(R Z2220 u123 123),Z3397⟩,⟨(R Z564 u79 79),(R u32 Z1503 32),(R u63 (R u45 Z2394 45) 63),Z3735⟩,⟨(R u82 Z910 82),(R u45 Z1866 45),Z2692,Z3909⟩⟩,⟨⟨Z185,Z1129,Z2064,(R (R Z3121 u92 92) u123 123)⟩,⟨Z402,(R u82 Z1332 82),Z2241,Z3521⟩,⟨(R Z615 u92 92),(R u32 (R Z1628 u31 31) 32),Z2463,Z3787⟩,⟨Z952,(R u34 Z1916 34),Z2736,(R (R Z3940 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z231 65),Z1182,(R u34 Z2128 34),(R (R u126 Z3225 126) u128 128)⟩,⟨(R u65 Z450 65),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2266,Z3594⟩,⟨Z695,(R Z1768 u33 33),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3829⟩,⟨(R u82 Z997 82),(R Z1979 u55 55),(R u126 Z2788 126),(R (R Z3975 u15 15) u79 79)⟩⟩,⟨⟨(R Z298 u66 66),Z1215,Z2170,Z3318⟩,⟨Z516,(R (R Z1470 u31 31) u61 61),(R u45 Z2331 45),Z3644⟩,⟨(R u32 Z793 32),(R u34 Z1813 34),Z2653,Z3866⟩,⟨Z1051,Z2013,Z2901,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4108,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1063,Z2020,(R (R Z2910 u119 119) u128 128)⟩,⟨(R Z322 u15 15),(R Z1230 u96 96),(R Z2193 u59 59),Z3327⟩,⟨(R Z533 u15 15),Z1480,(R u126 Z2367 126),Z3684⟩,⟨Z816,(R u98 Z1829 98),Z2665,Z3882⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4160,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1094 18),Z2051,Z3071⟩,⟨Z378,Z1288,Z2226,Z3445⟩,⟨Z581,Z1534,(R u127 Z2425 127),Z3742⟩,⟨Z926,Z1881,(R Z2699 u114 114),Z3918⟩⟩,⟨⟨Z194,(R (R Z1154 u31 31) u55 55),(R u57 (R u45 Z2076 45) 57),(R u127 Z3165 127)⟩,⟨(R u1 Z415 1),Z1344,Z2252,Z3546⟩,⟨(R u45 Z637 45),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2476,Z3801⟩,⟨Z963,(R u98 Z1937 98),(R Z2750 u119 119),Z3952⟩⟩,⟨⟨(R u65 Z239 65),(R u32 Z1191 32),(R u98 Z2145 98),(R u63 Z3235 63)⟩,⟨Z486,(R u32 Z1401 32),Z2271,Z3616⟩,⟨Z715,Z1780,(R (R Z2616 u55 55) u59 59),Z3839⟩,⟨(R u82 Z1012 82),Z1989,(R Z2802 u114 114),Z4034⟩⟩⟩,⟨⟨⟨⟨Z88,Z4115,Z88,Z88⟩,(R Z1070 u81 81),Z2029,(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨Z333,Z1235,Z2203,Z3335⟩,⟨Z546,(R Z1496 u95 95),(R u126 Z2371 126),Z3718⟩,⟨(R (R Z826 u79 79) u96 96),(R u98 Z1839 98),Z2679,Z3886⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1109 82),Z2055,(R Z3093 u59 59)⟩,⟨Z393,(R u18 Z1303 18),Z2230,Z3489⟩,⟨Z598,(R u126 Z1546 126),Z2450,Z3762⟩,⟨(R Z938 u17 17),(R (R Z1900 u97 97) u109 109),Z2719,Z3928⟩⟩,⟨⟨(R u1 Z211 1),Z1161,(R (R (R Z2111 u97 97) u109 109) u121 121),(R u126 Z3211 126)⟩,⟨(R u65 Z434 65),(R (R Z1366 u31 31) u59 59),Z2256,Z3575⟩,⟨Z652,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2485 u128 128),Z3808⟩,⟨Z970,(R u98 Z1944 98),Z2757,Z3959⟩⟩,⟨⟨Z282,(R u32 Z1199 32),(R u98 Z2154 98),(R u63 Z3269 63)⟩,⟨Z498,(R u32 Z1411 32),(R u45 Z2285 45),Z3620⟩,⟨Z720,Z1792,Z2630,Z3848⟩,⟨Z1027,(R Z2005 u119 119),Z2878,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4135,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1076,Z2040,(R u57 Z2968 57)⟩,⟨(R Z347 u79 79),(R u57 Z1248 57),(R Z2217 u123 123),Z3352⟩,⟨Z558,Z1500,Z2382,Z3724⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1852,Z2683,Z3900⟩⟩,⟨⟨Z175,(R u82 Z1120 82),Z2059,(R (R Z3118 u123 123) u128 128)⟩,⟨Z399,(R u82 Z1322 82),Z2235,Z3496⟩,⟨(R Z612 u92 92),(R u32 Z1620 32),Z2459,Z3773⟩,⟨Z949,(R u34 Z1906 34),(R (R Z2726 u55 55) u61 61),Z3935⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1179 u95 95) u119 119),Z2117,(R u126 Z3222 126)⟩,⟨(R u65 Z446 65),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2261,Z3589⟩,⟨(R (R Z670 u79 79) u109 109),Z1754,(R u57 Z2499 57),Z3817⟩,⟨(R u18 Z981 18),Z1955,Z2782,(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨Z293,Z1211,(R u98 Z2161 98),(R u63 (R u32 Z3273 32) 63)⟩,⟨(R Z509 u66 66),Z1452,(R (R u45 Z2302 45) u61 61),Z3639⟩,⟨Z777,Z1799,(R (R Z2646 u119 119) u123 123),Z3860⟩,⟨Z1039,(R Z2009 u119 119),(R Z2884 u55 55),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4153,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1083 18),Z2044,(R u126 Z3004 126)⟩,⟨(R Z352 u79 79),Z1267,(R Z2221 u123 123),Z3417⟩,⟨Z565,(R u32 Z1512 32),(R u63 (R u45 Z2396 45) 63),Z3737⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u45 Z1867 45),Z2693,Z3912⟩⟩,⟨⟨Z186,Z1130,(R u45 Z2065 45),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨Z403,(R u82 Z1334 82),Z2242,Z3536⟩,⟨(R Z616 u92 92),(R u32 (R Z1629 u31 31) 32),Z2465,Z3789⟩,⟨Z953,(R u34 Z1917 34),Z2746,Z3944⟩⟩,⟨⟨(R u65 Z232 65),(R u32 Z1184 32),(R u34 Z2131 34),(R (R u126 Z3226 126) u128 128)⟩,⟨(R u65 Z452 65),(R (R Z1393 u95 95) u123 123),Z2267,Z3596⟩,⟨Z701,(R Z1769 u33 33),Z2594,Z3830⟩,⟨(R u82 Z999 82),(R Z1982 u55 55),(R u126 Z2793 126),(R (R Z3976 u15 15) u79 79)⟩⟩,⟨⟨Z300,Z1218,Z2172,Z3319⟩,⟨Z521,(R (R Z1471 u31 31) u61 61),(R u45 Z2333 45),Z3649⟩,⟨(R u32 Z794 32),(R u34 Z1814 34),Z2654,Z3868⟩,⟨Z1052,Z2014,Z2904,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4109,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1064,Z2021,(R Z2911 u128 128)⟩,⟨Z329,(R Z1232 u96 96),(R Z2195 u59 59),Z3328⟩,⟨(R Z534 u15 15),Z1490,Z2368,Z3686⟩,⟨Z818,(R u98 Z1836 98),(R Z2671 u50 50),Z3883⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4163,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1103 82),Z2052,Z3086⟩,⟨Z382,(R u18 Z1290 18),Z2227,Z3451⟩,⟨Z588,(R u126 Z1535 126),(R (R Z2430 u79 79) u109 109),Z3756⟩,⟨Z934,Z1882,Z2700,(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1155 u31 31) u55 55),(R u45 Z2077 45),(R u126 Z3208 126)⟩,⟨(R u1 Z417 1),Z1355,Z2253,Z3547⟩,⟨(R u45 Z638 45),(R u98 Z1735 98),Z2479,Z3803⟩,⟨(R Z964 u81 81),(R u98 Z1938 98),(R Z2752 u119 119),Z3955⟩⟩,⟨⟨Z244,Z1192,(R u98 Z2148 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z488,Z1404,Z2273,Z3617⟩,⟨Z717,Z1789,(R (R Z2619 u55 55) u59 59),Z3840⟩,⟨(R Z1021 u92 92),Z1991,Z2859,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4119,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1071 u81 81),Z2031,(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨Z336,(R u57 Z1239 57),Z2205,Z3337⟩,⟨Z547,(R Z1497 u95 95),(R u126 Z2374 126),Z3719⟩,⟨(R (R Z827 u79 79) u96 96),(R u98 Z1840 98),Z2680,Z3895⟩⟩,⟨⟨Z139,(R u82 Z1113 82),Z2056,(R Z3094 u59 59)⟩,⟨Z395,(R u18 Z1305 18),Z2231,Z3491⟩,⟨Z600,(R Z1547 u96 96),Z2453,Z3763⟩,⟨(R Z940 u17 17),(R (R Z1903 u97 97) u109 109),(R (R Z2721 u55 55) u61 61),Z3929⟩⟩,⟨⟨(R u1 Z212 1),Z1167,(R (R Z2112 u97 97) u109 109),(R u126 Z3212 126)⟩,⟨(R u65 Z437 65),(R (R Z1367 u31 31) u59 59),Z2257,Z3577⟩,⟨(R (R Z666 u79 79) u109 109),Z1746,(R Z2486 u128 128),Z3809⟩,⟨(R u18 Z971 18),(R u98 Z1948 98),(R (R Z2778 u50 50) u62 62),(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨Z287,(R u32 Z1200 32),(R u98 Z2157 98),(R u63 Z3270 63)⟩,⟨Z501,(R u32 Z1412 32),(R (R u45 Z2297 45) u61 61),Z3632⟩,⟨Z721,(R Z1794 u97 97),(R (R Z2641 u119 119) u123 123),Z3849⟩,⟨Z1032,Z2006,(R Z2880 u55 55),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4136,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1077 18),Z2041,(R u57 Z2969 57)⟩,⟨(R Z348 u79 79),(R u57 Z1254 57),Z2218,Z3357⟩,⟨(R Z559 u79 79),(R u32 Z1501 32),(R u63 (R u45 Z2385 45) 63),Z3726⟩,⟨(R u82 Z906 82),(R u45 Z1854 45),Z2690,Z3901⟩⟩,⟨⟨Z176,(R u82 Z1121 82),Z2060,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨Z400,(R u82 Z1323 82),Z2236,Z3498⟩,⟨Z613,(R u32 Z1623 32),Z2460,Z3774⟩,⟨Z950,(R u34 Z1910 34),Z2733,Z3936⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1180 u95 95) u119 119),(R u34 Z2119 34),(R u126 Z3223 126)⟩,⟨(R u65 Z447 65),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2262,Z3591⟩,⟨Z671,Z1763,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3823⟩,⟨(R u18 Z983 18),Z1958,Z2783,(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨(R Z295 u66 66),Z1212,(R u98 Z2163 98),(R u63 (R u32 Z3274 32) 63)⟩,⟨(R Z510 u66 66),Z1464,Z2329,Z3641⟩,⟨(R u32 Z789 32),(R u34 Z1800 34),Z2647,Z3861⟩,⟨Z1043,(R Z2010 u119 119),Z2897,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4154,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1087 18),Z2045,Z3007⟩,⟨Z353,Z1273,(R Z2222 u123 123),Z3422⟩,⟨Z568,(R Z1525 u62 62),(R u63 Z2399 63),Z3738⟩,⟨Z917,Z1868,(R Z2694 u114 114),Z3913⟩⟩,⟨⟨Z187,Z1135,(R u57 Z2067 57),(R (R Z3123 u92 92) u128 128)⟩,⟨Z404,(R Z1337 u92 92),Z2245,Z3540⟩,⟨(R Z617 u92 92),(R u32 (R Z1630 u31 31) 32),Z2466,Z3791⟩,⟨Z960,(R u34 Z1922 34),(R Z2747 u119 119),Z3945⟩⟩,⟨⟨(R u65 Z233 65),(R u32 Z1187 32),(R u34 Z2132 34),(R (R u126 Z3227 126) u128 128)⟩,⟨Z455,(R u32 Z1395 32),Z2268,Z3602⟩,⟨Z702,Z1777,Z2598,Z3831⟩,⟨(R u82 Z1000 82),(R Z1983 u55 55),(R u126 Z2794 126),(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨Z310,Z1224,Z2174,Z3321⟩,⟨Z522,(R (R Z1473 u31 31) u61 61),Z2342,Z3661⟩,⟨(R u32 Z796 32),(R u98 Z1826 98),Z2655,Z3875⟩,⟨Z1053,Z2016,(R (R Z2906 u119 119) u128 128),Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4110,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1065,Z2025,(R u57 Z2921 57)⟩,⟨Z330,(R Z1233 u96 96),(R Z2196 u59 59),Z3331⟩,⟨Z541,(R Z1494 u95 95),(R u126 Z2369 126),Z3691⟩,⟨Z821,(R u98 Z1837 98),(R Z2673 u50 50),Z3884⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1107 82),Z2053,Z3091⟩,⟨Z387,(R u18 Z1299 18),Z2228,Z3458⟩,⟨Z593,(R u126 Z1536 126),Z2435,Z3758⟩,⟨Z935,Z1888,Z2706,Z3923⟩⟩,⟨⟨(R u1 Z206 1),Z1156,(R u57 (R u45 Z2083 45) 57),(R u126 Z3209 126)⟩,⟨(R u1 Z421 1),(R (R Z1363 u31 31) u59 59),Z2254,Z3572⟩,⟨(R Z639 u15 15),(R u98 Z1736 98),(R Z2482 u128 128),Z3805⟩,⟨(R Z966 u81 81),(R u98 Z1942 98),Z2753,Z3956⟩⟩,⟨⟨Z275,(R u32 Z1196 32),(R u98 Z2151 98),(R u127 Z3255 127)⟩,⟨Z489,(R u32 Z1406 32),(R u45 Z2281 45),Z3618⟩,⟨Z718,Z1790,(R (R Z2620 u55 55) u59 59),Z3841⟩,⟨Z1023,Z1993,Z2871,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4120,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1072 u81 81),Z2033,(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨Z342,(R u57 Z1242 57),Z2211,Z3339⟩,⟨Z548,Z1498,(R u126 Z2375 126),Z3721⟩,⟨(R (R Z828 u79 79) u96 96),(R u98 Z1841 98),Z2681,Z3896⟩⟩,⟨⟨(R Z165 u2 2),(R u82 Z1114 82),Z2057,(R Z3096 u59 59)⟩,⟨Z397,(R u18 Z1306 18),Z2232,Z3493⟩,⟨Z604,(R u32 Z1617 32),Z2456,Z3764⟩,⟨(R Z941 u17 17),(R (R Z1904 u97 97) u109 109),(R (R Z2722 u55 55) u61 61),Z3931⟩⟩,⟨⟨(R u1 Z213 1),(R Z1176 u95 95),(R (R (R Z2115 u97 97) u109 109) u121 121),(R u126 Z3220 126)⟩,⟨(R u65 Z440 65),Z1381,Z2258,Z3578⟩,⟨(R (R Z667 u79 79) u109 109),Z1751,(R Z2487 u128 128),Z3810⟩,⟨(R u18 Z972 18),(R u98 Z1949 98),(R (R Z2779 u50 50) u62 62),(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨Z288,(R u32 Z1202 32),(R u98 Z2158 98),(R u63 (R u32 Z3271 32) 63)⟩,⟨Z504,(R u32 Z1413 32),(R (R u45 Z2299 45) u61 61),Z3633⟩,⟨Z722,(R Z1795 u97 97),(R (R Z2642 u119 119) u123 123),Z3854⟩,⟨Z1037,(R Z2007 u119 119),(R Z2881 u55 55),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4137,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1081 18),Z2042,(R (R Z2991 u50 50) u62 62)⟩,⟨(R Z350 u79 79),Z1262,(R Z2219 u123 123),Z3384⟩,⟨(R Z560 u79 79),(R u32 Z1502 32),(R u63 Z2390 63),Z3733⟩,⟨(R u82 Z907 82),(R u45 Z1860 45),Z2691,Z3907⟩⟩,⟨⟨Z184,Z1126,Z2063,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨Z401,(R u82 Z1331 82),Z2240,Z3500⟩,⟨(R Z614 u92 92),(R u32 (R Z1627 u31 31) 32),Z2462,Z3784⟩,⟨Z951,(R u34 Z1911 34),Z2735,Z3938⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1181 u95 95) u119 119),(R u34 Z2125 34),(R (R u126 Z3224 126) u128 128)⟩,⟨(R u65 Z449 65),(R (R Z1391 u92 92) u123 123),Z2265,Z3593⟩,⟨Z694,Z1764,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3826⟩,⟨(R u18 Z985 18),Z1965,(R u126 Z2787 126),(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨(R Z296 u66 66),Z1214,Z2166,Z3317⟩,⟨Z512,(R (R Z1469 u31 31) u61 61),(R u45 Z2330 45),Z3642⟩,⟨(R u32 Z791 32),(R u34 Z1802 34),Z2652,Z3864⟩,⟨(R Z1046 u17 17),Z2011,Z2898,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4156,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1088 18),Z2046,(R u126 Z3010 126)⟩,⟨Z361,(R (R Z1285 u81 81) u121 121),Z2223,Z3427⟩,⟨Z572,Z1532,(R u127 Z2414 127),Z3739⟩,⟨Z922,(R u45 Z1872 45),(R Z2696 u114 114),Z3914⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1151 u31 31) u55 55),(R u57 (R u45 Z2070 45) 57),(R u127 (R u126 Z3152 126) 127)⟩,⟨Z405,Z1341,Z2247,Z3542⟩,⟨Z618,(R u32 (R Z1631 u31 31) 32),Z2468,Z3799⟩,⟨Z961,(R u98 Z1932 98),(R Z2748 u119 119),Z3949⟩⟩,⟨⟨(R u65 Z237 65),Z1189,(R u34 Z2134 34),(R u126 Z3228 126)⟩,⟨Z459,(R u32 Z1399 32),Z2269,Z3613⟩,⟨Z706,Z1778,Z2604,Z3835⟩,⟨(R u82 Z1008 82),(R Z1984 u55 55),Z2795,(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨Z316,Z1227,Z2185,Z3323⟩,⟨Z528,Z1478,Z2344,Z3680⟩,⟨(R u32 Z797 32),(R u98 Z1827 98),Z2656,Z3880⟩,⟨Z1057,Z2017,(R (R Z2907 u119 119) u128 128),Z4063⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
