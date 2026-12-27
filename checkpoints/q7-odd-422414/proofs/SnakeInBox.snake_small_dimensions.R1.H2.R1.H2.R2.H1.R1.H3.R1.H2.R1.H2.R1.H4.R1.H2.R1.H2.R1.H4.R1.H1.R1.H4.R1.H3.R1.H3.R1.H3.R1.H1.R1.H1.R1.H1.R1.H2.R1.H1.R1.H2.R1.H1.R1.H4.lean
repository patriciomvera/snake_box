import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2521636 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 32439015923739) (lf 127558852591782) (lf 3441023)) (node (lf 84628054252200188107210772) (lf 5973286921) (lf 203417436569682) (lf 1335386)) (node (lf 30239724199943) (lf 14832804051) (lf 3187075) (lf 15369683030)) (node (lf 11879678120) (lf 50033349713947) (lf 3293523) (lf 11879678120))) (node (node (lf 13691617421) (lf 95509714816837451367415836) (lf 136904835915977) (lf 15704342544)) (node (lf 33537319477275) (lf 6241755211) (lf 2039929) (lf 12214255662)) (node (lf 12416589993) (lf 12617996333166656897046) (lf 3375389) (lf 126458870415456)) (node (lf 4094107701) (lf 68725987057693) (lf 3514795) (lf 4094107701))) (node (node (lf 14161240211) (lf 1441222253261226016) (lf 1062978719843958954) (lf 126454038577176)) (node (lf 2214830097) (lf 13960298694) (lf 136904768684216) (lf 12214550582)) (node (lf 4094009387) (lf 66526426882121) (lf 3359031) (lf 131956831289446)) (node (lf 1396146674501730326) (lf 106390194929471084095537232) (lf 3309933) (lf 1396146674501730326))) (node (node (lf 10256777027746147745798) (lf 1630279) (lf 1974385) (lf 126454307012636)) (node (lf 368681) (lf 5839151123) (lf 16980353213) (lf 128655343566906)) (node (lf 1360113478899417126) (lf 136903762043033) (lf 3473729) (lf 1360113478899417126)) (node (lf 8120639541) (lf 860261) (lf 3252619) (lf 8120639541)))) (node (node (node (lf 4764917767) (lf 1414162721943142426) (lf 62129454243913) (lf 10200743952)) (node (lf 972878684850667656) (lf 14564335817) (lf 2007157) (lf 1335397)) (node (lf 127005875314855) (lf 16443449557) (lf 3416479) (lf 136353804124246)) (node (lf 3959857203) (lf 12765561280206010400794) (lf 3490135) (lf 3959857203))) (node (node (lf 1812127763) (lf 139100905906333) (lf 8855486620552901755048) (lf 85772107743256)) (node (lf 85837127663781805736280076) (lf 5436448781) (lf 66527500640313) (lf 737326)) (node (lf 32438747504683) (lf 118211661586583) (lf 3195173) (lf 138553498501216)) (node (lf 12416622771) (lf 123709890863261) (lf 3342691) (lf 12416622771))) (node (node (lf 46731190542357) (lf 680003) (lf 62129722712109) (lf 138548666662936)) (node (lf 53328528744465) (lf 53331750363153) (lf 1925307) (lf 126456051843126)) (node (lf 7315267629) (lf 66526963769417) (lf 3506487) (lf 136355146301546)) (node (lf 101167352135846) (lf 123709890961617) (lf 3408241) (lf 101167352135846))) (node (node (lf 12282175639) (lf 12027736542807803314182) (lf 13577380161132188991536) (lf 138548935098396)) (node (lf 1482915) (lf 117661972979858) (lf 25636634718) (lf 14362001475)) (node (lf 1450033) (lf 136904298930377) (lf 3178821) (lf 1450033)) (node (lf 94300641405253634983526424) (lf 1908965) (lf 3449251) (lf 94300641405253634983526424)))) (node (node (node (lf 13423149193) (lf 4094124077) (lf 66528037642313) (lf 12214255632)) (node (lf 50031738707987) (lf 1663051) (lf 8389566517) (lf 15704342563)) (node (lf 3825541159) (lf 9003002018649834406036) (lf 3547567) (lf 1876058)) (node (lf 3959840787) (lf 53332555817037) (lf 3391835) (lf 3959840787))) (node (node (lf 5570453523) (lf 4094107681) (lf 59930565173323) (lf 100065759117336)) (node (lf 990895282651873420) (lf 15906480331) (lf 13872528070709319761976) (lf 15435874350)) (node (lf 58827831894059) (lf 118761685827734) (lf 3326245) (lf 15705350250)) (node (lf 16443187381) (lf 1135028616360984732) (lf 3211625) (lf 16443187381))) (node (node (lf 954862087250813074) (lf 11953940565911115726914) (lf 110016824881924623227781164) (lf 100066027552796)) (node (lf 319523) (lf 15101206729) (lf 14020102025498824900700) (lf 138550679928886)) (node (lf 12685025453) (lf 123709622509781) (lf 3391803) (lf 138555109113976)) (node (lf 1515577) (lf 15101264080) (lf 3539313) (lf 1515577))) (node (node (lf 14429642899) (lf 15503909063) (lf 132507057856689) (lf 12215148598)) (node (lf 1482925) (lf 5973385299) (lf 1056893) (lf 15435874371)) (node (lf 3288719377) (lf 9150593986187843240136) (lf 3342661) (lf 3288719377)) (node (lf 136901614297257) (lf 57731273482279) (lf 3375485) (lf 136901614297257)))) (node (node (node (lf 5033517067) (lf 4094074909) (lf 108807751488355205353373736) (lf 737296)) (node (lf 12550643867) (lf 15772262603) (lf 139104933028053) (lf 16643981347)) (node (lf 7046897705) (lf 52232775720983) (lf 3162391) (lf 16643981402)) (node (lf 837768498751226002) (lf 68725718605901) (lf 3375457) (lf 837768498751226002))) (node (node (lf 10403111059) (lf 1441184869865881632) (lf 1630362445917470762) (lf 10201284632)) (node (lf 1261718) (lf 14027432077) (lf 136905574121688) (lf 16912449582)) (node (lf 128654404575394) (lf 66526426882133) (lf 3440943) (lf 16644874360)) (node (lf 31339772796951) (lf 1843297) (lf 3441003) (lf 31339772796951))) (node (node (lf 47832447000599) (lf 1745101) (lf 139104396091597) (lf 10469720092)) (node (lf 1368227) (lf 132506252353737) (lf 16980549869) (lf 123157785346106)) (node (lf 15906349229) (lf 136904298930391) (lf 3350935) (lf 15906349229)) (node (lf 8120639543) (lf 106993846205060452603936802) (lf 3539315) (lf 8120639543))) (node (node (lf 1253401) (lf 7047028807) (lf 132506990543024) (lf 1335363)) (node (lf 1368103) (lf 5973385237) (lf 8657969249) (lf 16912449603)) (node (lf 7583703085) (lf 52233044189267) (lf 3162443) (lf 7583703085)) (node (lf 833265998702641304) (lf 1612345298024710182) (lf 3539325) (lf 833265998702641304))))) (node (node (node (node (lf 1335443) (lf 1414163272303001642) (lf 127008761233574) (lf 3473791)) (node (lf 84628054252200188107210760) (lf 14027399367) (lf 203417436569650) (lf 15033172003)) (node (lf 56628540203047) (lf 16443416787) (lf 3293443) (lf 126458199326806)) (node (lf 1466419) (lf 12765570287955625001034) (lf 3342675) (lf 1466419))) (node (node (lf 10035389090458612408332) (lf 139100906021037) (lf 136904835915945) (lf 16107044880)) (node (lf 51129505521691) (lf 7315497035) (lf 66528306077785) (lf 12482723886)) (node (lf 15637815465) (lf 12617996332616565440534) (lf 3391773) (lf 128657893703776)) (node (lf 3825639445) (lf 139103322218709) (lf 3539297) (lf 3825639445))) (node (node (lf 14161436819) (lf 11806492700915523780640) (lf 1941613) (lf 128653061865496)) (node (lf 53328528777233) (lf 1712209) (lf 1121530463204868280) (lf 123157516910646)) (node (lf 7315234859) (lf 66526426882073) (lf 3408183) (lf 136354877866086)) (node (lf 1396146124410372118) (lf 106390194929471084095537184) (lf 3342701) (lf 1396146124410372118))) (node (node (lf 10268893331) (lf 56630687899719) (lf 62129722695761) (lf 128653330300956)) (node (lf 10773348927599370633250) (lf 6107586579) (lf 139104664527069) (lf 131953878499386)) (node (lf 166029477404714) (lf 136904298930389) (lf 3506497) (lf 166029477404714)) (node (lf 3825541145) (lf 893029) (lf 3375481) (lf 3825541145)))) (node (node (node (lf 4765048839) (lf 846779546229620890) (lf 62129454243881) (lf 10469212176)) (node (lf 972878684850651272) (lf 15638077641) (lf 8389599349) (lf 1876131)) (node (lf 100066833784994) (lf 14564368533) (lf 3449251) (lf 138552827412566)) (node (lf 32439284424723) (lf 12765570287405265141786) (lf 3539287) (lf 32439284424723))) (node (node (lf 3422740499) (lf 851282596235411612) (lf 9150634525732254580904) (lf 10200834072)) (node (lf 121506572230805) (lf 7315628109) (lf 13872528070710125199448) (lf 15033172014)) (node (lf 58827026571307) (lf 118761685926086) (lf 3227941) (lf 15435874405)) (node (lf 12685058227) (lf 139103322218653) (lf 3359079) (lf 12685058227))) (node (node (lf 10182981059645284720658) (lf 811075) (lf 68727060930637) (lf 10469269532)) (node (lf 6509830169) (lf 62128917192721) (lf 16913350842) (lf 128655075131446)) (node (lf 7315365933) (lf 53332287234073) (lf 3522871) (lf 138554169589866)) (node (lf 101167352135830) (lf 123709823844560) (lf 3457393) (lf 101167352135830))) (node (node (lf 14429659287) (lf 14430052551) (lf 13577380161132188794928) (lf 376867)) (node (lf 1417385) (lf 14228807826) (lf 8658067577) (lf 737347)) (node (lf 3288719405) (lf 123709622395033) (lf 3195205) (lf 3288719405)) (node (lf 101717107974297) (lf 1941733) (lf 3539321) (lf 101717107974297)))) (node (node (node (lf 2885787659) (lf 4094124061) (lf 66528037642281) (lf 12482723856)) (node (lf 50031738707979) (lf 58829979623499) (lf 7852433461) (lf 15704809578)) (node (lf 7046766631) (lf 1761367) (lf 3383707) (lf 15435874394)) (node (lf 92484965266054652776169490) (lf 68725987057755) (lf 3440987) (lf 92484965266054652776169490))) (node (node (lf 10134659219) (lf 8657543225) (lf 59930565173291) (lf 102264782405656)) (node (lf 8117414155484147122316) (lf 13758980237) (lf 136905641238745) (lf 15704342574)) (node (lf 58827026554891) (lf 118211594469526) (lf 3244331) (lf 16107044965)) (node (lf 16443154581) (lf 6510338139) (lf 3309929) (lf 16443154581))) (node (node (lf 954862087519248530) (lf 1679561) (lf 139104396091627) (lf 102265050841116)) (node (lf 352291) (lf 16174948553) (lf 14020102025498824900668) (lf 12482797626)) (node (lf 11879686285) (lf 136903762043093) (lf 3506491) (lf 11879686285)) (node (lf 3825655861) (lf 123709823844560) (lf 3359091) (lf 3825655861))) (node (node (lf 118209782145171) (lf 126458200129735) (lf 132506789224625) (lf 12482723875)) (node (lf 1876141) (lf 6241820755) (lf 8658034801) (lf 15704342595)) (node (lf 7583703087) (lf 8265118743802991411352) (lf 3162439) (lf 7583703087)) (node (lf 136901614297241) (lf 1612345848116297798) (lf 3391869) (lf 136901614297241)))) (node (node (node (lf 15944059559947) (lf 8389107765) (lf 136905372803303) (lf 15033171984)) (node (lf 102814874558611) (lf 15705145547) (lf 139104933028021) (lf 16644333688)) (node (lf 11879653543) (lf 52232641470487) (lf 3293463) (lf 16912449626)) (node (lf 3825639475) (lf 68725718605853) (lf 3408225) (lf 3825639475))) (node (node (lf 12013723795) (lf 1441222253529727024) (lf 1630362445917274154) (lf 123155503644696)) (node (lf 18143888220177) (lf 15906611405) (lf 136905574121656) (lf 102266795671606)) (node (lf 128655344099490) (lf 53332287348809) (lf 3457327) (lf 16912449637)) (node (lf 31339772698647) (lf 53332555800657) (lf 3457387) (lf 31339772698647))) (node (node (lf 47832446984211) (lf 1876173) (lf 139104396091565) (lf 123155772080156)) (node (lf 1400995) (lf 1728595) (lf 16980549853) (lf 12483076154)) (node (lf 15906218125) (lf 123709622509721) (lf 3375425) (lf 15906218125)) (node (lf 66524279136297) (lf 126459139874978) (lf 3277173) (lf 66524279136297))) (node (node (lf 31337759301653) (lf 5973352521) (lf 132506722107568) (lf 14362001443)) (node (lf 30239724216359) (lf 7852499029) (lf 1056881) (lf 14362034262)) (node (lf 3288670225) (lf 52233044189211) (lf 3244363) (lf 3288670225)) (node (lf 1116994424494424216) (lf 128108608643271) (lf 3359103) (lf 1116994424494424216))))) (node (node (node (node (lf 1327250) (lf 1414163272303001626) (lf 1908841) (lf 3506559)) (node (lf 972861642219094152) (lf 14564270279) (lf 203417436438578) (lf 15033720928)) (node (lf 56628003266567) (lf 14295916693) (lf 3326211) (lf 128657222615126)) (node (lf 32439284441139) (lf 12765570287955625000986) (lf 3359063) (lf 32439284441139))) (node (node (lf 10035389090458612408328) (lf 139100906021021) (lf 136905372803273) (lf 16643981328)) (node (lf 85835946946058649289785356) (lf 6241787981) (lf 66528306077753) (lf 548910)) (node (lf 15637881001) (lf 119311441748119) (lf 3490077) (lf 131956428636256)) (node (lf 7852204085) (lf 123709890928797) (lf 3162467) (lf 7852204085))) (node (node (lf 7748434236364146507923) (lf 581699) (lf 68727060930667) (lf 131951596797976)) (node (lf 6509830173) (lf 62128917192781) (lf 2072811) (lf 12214640694)) (node (lf 4094042157) (lf 66526963769429) (lf 3424567) (lf 138553901154406)) (node (lf 101717107859607) (lf 106390194929471084095471648) (lf 3285391) (lf 101717107859607))) (node (node (lf 100615582834835) (lf 56630687883271) (lf 62129722499121) (lf 131951865233436)) (node (lf 1384611) (lf 102157552558725185994768402) (lf 1139544861982818492) (lf 136351925076026)) (node (lf 166029477404710) (lf 123709622493337) (lf 3522881) (lf 166029477404710)) (node (lf 8120639529) (lf 958565) (lf 3408249) (lf 8120639529)))) (node (node (node (lf 13745036271623) (lf 1548349) (lf 66527500755017) (lf 1335312)) (node (lf 1269787) (lf 14027399305) (lf 8121131093) (lf 15435874339)) (node (lf 126455112851618) (lf 16443482325) (lf 3482023) (lf 15033172058)) (node (lf 3959873587) (lf 1810525) (lf 3211609) (lf 3959873587))) (node (node (lf 5570224147) (lf 1135011022027194524) (lf 9150666052578913616040) (lf 10939990040)) (node (lf 990878240020267148) (lf 7315496973) (lf 13872528070710125199416) (lf 827438)) (node (lf 58827831877675) (lf 972895731106496662) (lf 3260709) (lf 15436914790)) (node (lf 12685090997) (lf 139103053717661) (lf 3424615) (lf 12685090997))) (node (node (lf 117108525670547) (lf 598083) (lf 68727060930605) (lf 10940022812)) (node (lf 6509830161) (lf 15101206733) (lf 2072701) (lf 131953610063926)) (node (lf 7315234829) (lf 66526963769369) (lf 3326265) (lf 136355548954736)) (node (lf 101167352037526) (lf 15101296856) (lf 3482023) (lf 101167352037526))) (node (node (lf 118209782161559) (lf 15503794375) (lf 13577380161131920359472) (lf 1335342)) (node (lf 1482921) (lf 14363025554) (lf 8658067569) (lf 15033172035)) (node (lf 3288719401) (lf 136904298930329) (lf 3260741) (lf 3288719401)) (node (lf 136901614297269) (lf 2007269) (lf 3187075) (lf 136901614297269)))) (node (node (node (lf 2885902347) (lf 8389107771) (lf 108807456308923179341512744) (lf 548880)) (node (lf 10404368996933625331722) (lf 58829979607051) (lf 68727597867093) (lf 16107044899)) (node (lf 3825606697) (lf 52232775721043) (lf 3490065) (lf 15704342618)) (node (lf 100617462112403) (lf 53332555816989) (lf 3490139) (lf 100617462112403))) (node (node (lf 10403094675) (lf 4094042145) (lf 58830516477995) (lf 10201096216)) (node (lf 990895282651824268) (lf 14832771277) (lf 136905641238713) (lf 16107044910)) (node (lf 58827831861259) (lf 1777753) (lf 3359023) (lf 16108003440)) (node (lf 1499191) (lf 6510338135) (lf 3342697) (lf 1499191))) (node (node (lf 1237015) (lf 1745097) (lf 132507057873101) (lf 10469531676)) (node (lf 417827) (lf 16175079633) (lf 14020102025498824769596) (lf 117660227125306)) (node (lf 15906250925) (lf 119311441764505) (lf 3522875) (lf 15906250925)) (node (lf 3825655849) (lf 1859683) (lf 3391859) (lf 3825655849))) (node (node (lf 14429905047) (lf 5436416071) (lf 132506990739664) (lf 12483584058)) (node (lf 1876149) (lf 7852433491) (lf 8658034785) (lf 16107044931)) (node (lf 62125695688721) (lf 9150562459341049888920) (lf 3211591) (lf 62125695688721)) (node (lf 136901614280857) (lf 1612345848116297766) (lf 3416479) (lf 136901614280857)))) (node (node (node (lf 24740957921293) (lf 8389107757) (lf 132506789404873) (lf 1875984)) (node (lf 12550627475) (lf 1679437) (lf 1117027413064843444) (lf 16912449571)) (node (lf 12416524455) (lf 47834326425623) (lf 3490073) (lf 15033213024)) (node (lf 4094074931) (lf 68725987057749) (lf 3440993) (lf 4094074931))) (node (node (lf 14161207443) (lf 1441222253529727008) (lf 1630361895557480490) (lf 10201374744)) (node (lf 2214830105) (lf 14027415751) (lf 136905573990584) (lf 12214362166)) (node (lf 1417261) (lf 66526963769431) (lf 3522863) (lf 16913309820)) (node (lf 1396146674501828646) (lf 53332555800609) (lf 3539307) (lf 1396146674501828646))) (node (node (lf 47832446984199) (lf 1876181) (lf 8855504637150434525356) (lf 10469810204)) (node (lf 1466531) (lf 6107603027) (lf 16980484317) (lf 15369453626)) (node (lf 8707709976289488486540) (lf 136903762043081) (lf 3408193) (lf 8707709976289488486540)) (node (lf 66524279136281) (lf 128658163130530) (lf 3309941) (lf 66524279136281))) (node (node (lf 48930482233367) (lf 7047094345) (lf 7852548147) (lf 14362632278)) (node (lf 25841275035655) (lf 7852433429) (lf 1056865) (lf 123159664394326)) (node (lf 7583703081) (lf 51133398278219) (lf 3342667) (lf 7583703081)) (node (lf 1531963) (lf 127558852821190) (lf 3383707) (lf 1531963))))) (node (node (node (node (lf 2617319431) (lf 1414163272302936090) (lf 66528037642343) (lf 3539327)) (node (lf 972878684850667668) (lf 15638012103) (lf 203416228479026) (lf 1876003)) (node (lf 56628540137479) (lf 14832836821) (lf 3350935) (lf 131955757547606)) (node (lf 3691421747) (lf 12765570287955624935450) (lf 3424599) (lf 3691421747))) (node (node (lf 1204243) (lf 139100905971869) (lf 136905372803241) (lf 16912449552)) (node (lf 85837127663781805736280084) (lf 7315529805) (lf 66528305946681) (lf 14362001454)) (node (lf 1400875) (lf 119311441649815) (lf 3178789) (lf 136354475212896)) (node (lf 7852236853) (lf 139103322218701) (lf 3309923) (lf 7852236853))) (node (node (lf 15944596496403) (lf 614467) (lf 62129722712141) (lf 136349643374616)) (node (lf 2214797329) (lf 62128917192777) (lf 2072763) (lf 15369420854)) (node (lf 3288702989) (lf 53332287332377) (lf 3473719) (lf 131957099724906)) (node (lf 828762948696850582) (lf 106390194929471083827036192) (lf 3375473) (lf 828762948696850582))) (node (node (lf 118207768879251) (lf 12027664485213765386246) (lf 13577380161132188991568) (lf 136349911810076)) (node (lf 1417379) (lf 118211795902611) (lf 1056863) (lf 138550948364346)) (node (lf 166029410254886) (lf 136903762026649) (lf 3547567) (lf 166029410254886)) (node (lf 8120639513) (lf 1876195) (lf 3424633) (lf 8120639513)))) (node (node (node (lf 40133852274697) (lf 4094124085) (lf 66527500754985) (lf 376848)) (node (lf 50031738724379) (lf 15638143177) (lf 8121131061) (lf 15436374118)) (node (lf 3288670247) (lf 14832803989) (lf 3514795) (lf 827482)) (node (lf 3691405331) (lf 53332555817045) (lf 3359067) (lf 3691405331))) (node (node (lf 3422773267) (lf 4094107697) (lf 1925227) (lf 10200924184)) (node (lf 990895282651873428) (lf 14832738507) (lf 13872528070710125068344) (lf 1876014)) (node (lf 32438747488267) (lf 118761685926038) (lf 3309861) (lf 15704342629)) (node (lf 12416622741) (lf 139103053652125) (lf 3457383) (lf 12416622741))) (node (node (lf 117108525703317) (lf 630857) (lf 110016824868412175078228012) (lf 10469359644)) (node (lf 1335331) (lf 16174948557) (lf 68726792364093) (lf 136351656640566)) (node (lf 11879686315) (lf 103972048106303450790821912) (lf 3359035) (lf 138554572243056)) (node (lf 100617260679318) (lf 15101296848) (lf 3506545) (lf 100617260679318))) (node (node (lf 12282159251) (lf 127008023060679) (lf 132507057856721) (lf 12214255651)) (node (lf 1876137) (lf 1744981) (lf 8658067553) (lf 1876035)) (node (lf 62125695688745) (lf 136903761928345) (lf 3293509) (lf 62125695688745)) (node (lf 101717107875993) (lf 1892455) (lf 3219847) (lf 101717107875993)))) (node (node (node (lf 5033385995) (lf 68723570860061) (lf 108807751456828358694338600) (lf 14362001424)) (node (lf 10537361555) (lf 12175328511995280900106) (lf 112434676557187076642734132) (lf 16107462768)) (node (lf 7046832169) (lf 48934106587159) (lf 3227925) (lf 16107044954)) (node (lf 102816619585683) (lf 68725718605909) (lf 3318163) (lf 102816619585683))) (node (node (lf 14161191059) (lf 3825606689) (lf 1630362445917470794) (lf 117657945423896)) (node (lf 1269911) (lf 15906513101) (lf 136904835801273) (lf 16643981358)) (node (lf 90068884478223274941366282) (lf 53332287348821) (lf 3408175) (lf 16643981413)) (node (lf 31339772796967) (lf 6376087639) (lf 3391851) (lf 31339772796967))) (node (node (lf 47830433718291) (lf 1876169) (lf 132507057873069) (lf 117658213859356)) (node (lf 811043) (lf 132506252353741) (lf 14020102025498287898684) (lf 12482986042)) (node (lf 12684992653) (lf 123709622509769) (lf 3277117) (lf 12684992653)) (node (lf 3825655833) (lf 7181492323) (lf 3424627) (lf 3825655833))) (node (node (lf 963870386017198226) (lf 5973286983) (lf 132506990739632) (lf 548899)) (node (lf 1026919682631073954) (lf 6241853525) (lf 1056889) (lf 16643981379)) (node (lf 3288702993) (lf 9150593986187708924056) (lf 3342663) (lf 3288702993)) (node (lf 136901614182553) (lf 1612345848116068390) (lf 3441021) (lf 136901614182553)))) (node (node (node (lf 13691486349) (lf 8389107741) (lf 132506789404841) (lf 15435874320)) (node (lf 102265051635858) (lf 5436448843) (lf 1135041811574325428) (lf 16912769148)) (node (lf 15637749927) (lf 12617996333166656897094) (lf 3162395) (lf 15369764960)) (node (lf 7852171315) (lf 68725987057741) (lf 3490145) (lf 7852171315))) (node (node (lf 12013756563) (lf 1441222253529661472) (lf 15906726091) (lf 15369175064)) (node (lf 53328528777241) (lf 1712327) (lf 1121530463204868280) (lf 117659958689846)) (node (lf 3288703019) (lf 53332287348761) (lf 3326259) (lf 128658296356966)) (node (lf 1396146674501828630) (lf 53332287299617) (lf 3244397) (lf 1396146674501828630))) (node (node (lf 10256632912558071889926) (lf 125358554317000) (lf 9298226494919463764140) (lf 15369207836)) (node (lf 1859747) (lf 6107619411) (lf 16980484285) (lf 126456320278586)) (node (lf 26941189349415) (lf 119311441666201) (lf 3440961) (lf 26941189349415)) (node (lf 3825639449) (lf 827491) (lf 3342709) (lf 3825639449))) (node (node (lf 48932092846103) (lf 7047159881) (lf 7852417075) (lf 737315)) (node (lf 56628003282983) (lf 14564368595) (lf 3162371) (lf 14362124374)) (node (lf 7583703057) (lf 52232909905947) (lf 3162451) (lf 7583703057)) (node (lf 33539064487979) (lf 127558852821158) (lf 3408255) (lf 33539064487979))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x183a3a9c3e3089d 0xfca3aac17f02e6 0xfd23abc2450496 0x97a3acc0d101ae) (w 0x17f42d5475b8512 0x14e62f485388b57 0x156a3aec34d0c81 0xd34322475f8bfa)) (q (w 0x15923b0c74d0e4a 0x1d7439045658a22 0x17a42f3475d8e86 0x9023b1c55f0bcf) (w 0xd7c12f476582fe 0x1d9e2fe853486bf 0x12aa3b4c5e90b39 0x17ec274476b880e))) (q (q (w 0x17f42f1476d8a26 0x1dc62fe85fa8edf 0xf1c3b9c4e90b32 0x1dde2d585e28eeb) (w 0x16ba2a7c5fd0a9d 0x1dee1fc87798a1a 0x13a43b8c7710bc5 0x1dfe2f184ac8efb)) (q (w 0x150229ac75f0a69 0x7440e5476f8ede 0x1e0e08f842c8f03 0x1e162fd85fd0b8d) (w 0x16fa3c3c4e908da 0x113e227852b0bc2 0x173c28ac5a10a29 0x173e08181608b7f)))) (q (q (q (w 0x19923c4c1730481 0x13a23c5c717072a 0x1444303478d8c0a 0x84c332478f89d2) (w 0x1e4e07c81ce8f23 0x1e561d983b50df5 0x1e5437e83b70e19 0x1e5e09881628f2b)) (q (w 0x9041e384a908d9 0x1e662ad85990b8e 0x8ea3cdc1d90379 0x104c234479d842a) (w 0xa24198416f82de 0xb3c12f479f8506 0x153c2ad42838506 0x1e8e22984748f43))) (q (q (w 0x130228bc5e10a2d 0xdac1e847a586c2 0x17cc2fa859a8f4f 0x1eae16a83d08f53) (w 0x1a9c3d6c06b0171 0x1ec633e80048f5f 0xf422cfc5a10b3d 0x142c2a247b385b2)) (q (w 0x17cc2fa855c8a17 0x163a3dbc23f0f6b 0x143c2a9458f8bfa 0x1ee62fa85508a1f) (w 0x1b62287c50f0b29 0x13c439447bb89fa 0x1efe27e870c8f7b 0x26c340c6810009))))) (q (q (q (q (w 0x1eb43ca409b8dae 0x1f0e2c785f08f83 0x1f1638d83b70e15 0x123e3c69f0009) (w 0x19d400246858d0a 0x94428385708ceb 0xb4412f47c98a62 0xf341e883a70746)) (q (w 0x1f3613882c08f97 0xf3a300c60109d1 0x97c1d387cf859a 0x1f463e5836b06ca) (w 0x97a3c7c78f0a95 0xd7a3e9c3a70746 0x1c043e8435586aa 0x143429d435f876e))) (q (q (w 0x1f5e2b081650fab 0x97a3ecc7670be1 0xedc36047db859a 0xedc38847dd8d7e) (w 0x1a2c00247df8e02 0x17f42a0468b84be 0x1f863b184ae8a83 0x7043f1c5410ab5)) (q (w 0x1f9e2f485868fcb 0x178c2c2c5fd0b09 0x1fae33880048fd3 0x14ec3f6c5cd0c05) (w 0x1fbe0b2853b89d2 0x1c2229ec5110a79 0x70a3f8c6bf03b2 0x17d42f947f3831a)))) (q (q (q (w 0x1b0c0ec87268feb 0x1c0433e80f68fef 0x1fe62b482508cfb 0x1a7e39e869f01ed) (w 0x141e07185070a61 0x68e12881a30ae2 0x14c628485d50909 0x2743fdc0630171)) (q (w 0x1aec33880050ffb 0x36406e81ce8ce3 0x200604e86808fff 0x812227c44f01c5) (w 0x17d42c84803831a 0x97c16b83ca8b23 0x130424c84250fa6 0x13dc3934805897a))) (q (q (w 0x14e42a2480789fa 0xb04157825e8a73 0x20261668545879e 0x202e10a82130cd1) (w 0x13a411f875f0bf5 0x1ae23afc21f0bf7 0x12406c64f043e 0x1ffc002480f8cda)) (q (w 0xc3c05580528fff 0xa0c23d40ab806a 0xc3e173832e8507 0x1812086c0d90219) (w 0xfb425d46058b42 0x65c0e5481187d2 0xa3c23d481380ca 0x14342e548158512)))))) (q (q (q (q (q (w 0x1a9c19e86b6902f 0x1ca41cd870c9033 0x4c4103481b8cb6 0x5c4120481d842e) (w 0x5c43eb8240903f 0x17a42eb482189ce 0x17f62fe85d29047 0x602412c48b09a9)) (q (w 0x208430c48278242 0x20a61d986a90206 0x20ae26a87b50479 0x20b636081030e25) (w 0x1a02410c1031041 0x25c05c482f8766 0x20ce2f184b09063 0x117a41ac0710009))) (q (q (w 0x1fd42f2483787d6 0x20e625684d10bcb 0x81241dc55b0479 0x13fa41ec23d0f42) (w 0x4293883f8bda 0x4ac099884181c6 0x21161d986d69087 0x6fa423c5f50ba9)) (q (w 0x178c2a184af0632 0x174c2ea85130a12 0x1dbc257431989ce 0x121418d8315037e) (w 0x8fa18ac4e70632 0x71a18cc1630a6a 0x20e3c0f90306 0x172218dc50109fe)))) (q (q (q (w 0x122c24244ff8fea 0x14260c682028a03 0x144e2a885f50a6d 0x191a29ac18d037d) (w 0x81a29bc1d703b2 0x4c435b45518f42 0x76435045d38dca 0x1dbe169825e8bab)) (q (w 0xfe2288c5110aa9 0xf9c1ed45558206 0x153c2f843db81be 0x212e28685469093) (w 0xc560c6848b0629 0x12c2426c1d90481 0x14342b0484f880e 0x139c109883c8a1b))) (q (q (w 0x143628685ca907b 0x63441e45cb8482 0x21460c68486907b 0x16ea429c3090939) (w 0x212c2d745bb8b9a 0x16de2fa85b68b9b 0x17a42dc484b8a86 0x144410145b98bae)) (q (w 0x1c841d987128baf 0x215e03880b890ab 0x1b62417c82f0d09 0x15fa422c09d108a) (w 0x17b42bc457f8bda 0x216616a83ca8af3 0x188a3b2c4e70ec9 0x5cc42dc6b502e2))))) (q (q (q (q (w 0x216e3aa885a90bb 0x135a427c4e7109d 0xd4412f485f888a 0x2186199832f04d6) (w 0x16b2431c44508d5 0xc1c12f45ad8bd2 0x219618083cc8bd3 0x11d423c81230855)) (q (w 0x219e18483cc8247 0x21a61a8835704bd 0x97a435c53902c1 0x21a41e8486d86d2) (w 0x21c60c181ce90df 0xcc2439c0eb03f5 0x1ddc1fa487590d2 0x13040d8849e8eef))) (q (q (w 0xfc05c41b18972 0x130243cc1cf10ef 0xc04175487b880a 0x12f4092842890fb) (w 0xb443ed487f8972 0x58c3ec84d68fb7 0x1f662738131088a 0x1ec2440c2d50581)) (q (w 0x432441c681076e 0x73c0e58885823a 0x2e4444c03f110f 0x12446c06f1117) (w 0x20fc2b4462d8c5a 0x3c00682510002 0x2040418049008e 0x62c420400d8176)))) (q (q (q (w 0x394002400f830a 0x12616c825e808f 0x20625c83ed0361 0xf32041c2ff05d5) (w 0xdd4072c3d1056a 0x38a16cc25304b2 0xa241e645698f92 0xbfc17447c9879e)) (q (w 0x1b541db86d6907f 0x1bec0478656911f 0x1c0c1db87129123 0x22561db86a89127) (w 0xedc31c48978d4e 0xe6c26b48998c6e 0x1c5a44dc4e7088a 0xf1a44ec707076e))) (q (q (w 0x49425e489f8596 0x1f8c12048a18972 0x6540e548a3837e 0x13a43b884ae832b) (w 0xf0a452c48b0ee3 0x16442ff48a78ee6 0xe4c27483831153 0x8f2455c3b309de)) (q (w 0x8f2456c4f1043e 0x117a3f0c4f70fc2 0x804243445f8576 0xc9c18848af887a) (w 0x111421b48b18652 0x22d620d847a9167 0x22de1b5836504bd 0x22e60b4840508f5))))))) (q (q (q (q (q (q (w 0x22ee0f382410962 0x122436c36310d9 0x55422f404985ae 0xcca22fc47b08ea) (w 0x15642be48bd84e2 0x15f600082970a0a 0x161e2c387690785 0x1da6084841f07fd)) (q (w 0x162245fc11b0219 0x13a2302c4e90c0a 0xe8445348c18bfe 0x23161c988a69187) (w 0x13a42f985f50bfd 0x9422ffc4d10be7 0x56c05a45718ae2 0x231e2f884d282b7))) (q (q (w 0xfcc27487ed0b5d 0x135a2d7c6b5080e 0x11bc25c47ed8f6a 0x16262d085889193) (w 0x824465c5110c0d 0x212426b48cd89d2 0x233e2b288ac9093 0x181c2a5c5670a95)) (q (w 0x229a2b3c4e9037e 0x85c10248d18196 0x235619a832a91a7 0x21fa46bc2730581) (w 0x1df43b548d986b2 0x236e08681c88efb 0xfca3c2c78509d1 0xf40e548dd880e)))) (q (q (q (w 0xffc08e84c091bf 0x4241ff48e18846 0x1342472c42311c7 0x100a473c46709fe) (w 0x12e23c1c3fd0f06 0x19b441a48e98836 0x20d6066860e8cdb 0xdda475c29911ad)) (q (w 0x23b6195833300da 0x10622b7c56f04a1 0x23be1f983f90226 0x13a22cac5a10b29) (w 0x1df435a48cb9196 0x16be2d786b091e3 0x812478c8f10d61 0x22a41c248cb9196))) (q (q (w 0xc1c1e848a989d2 0x9c419548f3879e 0x23de20d847491eb 0x66247cc1d70481) (w 0x364085419981ba 0x12761f6849c8217 0xf7224fc3ed093d 0x36c09c43dd81be)) (q (w 0x4ee06d813a8273 0x10a222ec3eb08b9 0xfa4216442987d2 0x10ae1f4842a885b) (w 0x4da429c3ed10a5 0x13cc3b5413781a6 0x10561f084148ed7 0x105a14bc247052d))))) (q (q (q (q (w 0xf8420c441787c2 0x125e1f284968833 0x11420c9c0d50325 0x924172445187c6) (w 0x9a6122826885cb 0xf62133c24504cd 0x13cc0b743d981ae 0x227e27c889e82df)) (q (w 0x15f247dc3a50799 0x34c421457d848e 0x23161d988c49087 0x2012404c2531011) (w 0x13c43af48059022 0x1e6627b87988ebf 0x2281c5030001 0x149c07140018a0a))) (q (q (w 0x149e29480e28a0b 0x38a294c52b01c5 0x14bc071452b8a5a 0x14b62b5825081c7) (w 0x13a2128c56d04a1 0x180c274452f8c0e 0x148e2fa852289d3 0x149228ec5a10a39)) (q (w 0x17b42d245258b42 0x15b62f685728ad7 0x147a28cc5ed0a31 0x17bc293451f8bda) (w 0x14b62f7852c8a4f 0x14aa294c5e10a51 0x1714128452b8b8a 0x146e2cb851a84a3)))) (q (q (q (w 0x140a2b9c5970b01 0x165c2b745038b2e 0x14fe2ac853e8adf 0x22a6c5590a99) (w 0x36400240018ab2 0x3a6074800481b3 0x1206fc0df0009 0x36c00240cf819e)) (q (w 0x37606e800481b7 0x12073c0e70009 0x1a2400245598cf2 0x165e34780048b03) (w 0x122d0c6970009 0x1a6c00245a58c9a 0x178634980048b8b 0x3da002c60d0009))) (q (q (w 0x92c1ec40038006 0xf9c1ee40f787be 0xf76278879c87b3 0x20222f6c4ef1189) (w 0xce42b745ef84b6 0x98416043398682 0x3ac215847a8beb 0x10ae091883702aa)) (q (w 0x12b2301c08f11a5 0x178c23484d3045e 0x23043b688170fea 0x84c11e460789d2) (w 0x193613d85688c1b 0x19e6206840f0ad1 0x156a344c03d110d 0x1e14235468f8eda)))))) (q (q (q (q (q (w 0x12bc3f483208d27 0x1a6e22c81228d2f 0x20da3c2c29b0581 0x1e7623a847b02aa) (w 0x9023f4c21d0a0d 0x1fb411f468f8d1e 0x202600085a88fdb 0x8fa462c1170a0d)) (q (w 0xa443e648d38ab6 0x9043b184b091fb 0x11d40b4840511ff 0xc407490188f2) (w 0x2416046838a9207 0x117a483c12d0ad1 0x60c3c049098836 0x110c0b487ec9217))) (q (q (w 0x1fb620d847508f6 0x203a349c4450d25 0xb541e7490d80e6 0x24462f984d4921f) (w 0x1f0c1c24913901a 0xe941c689128f87 0xe8c35c86b70916 0xc8a489c6af04be)) (q (w 0x245605c826100aa 0x1a5a48bc8f5112d 0x1f0c26a469780b2 0x13423e1c217011e) (w 0x1fd41c184810862 0x225c33688609233 0x1abc12f83011226 0x1a8c04788a890c3)))) (q (q (q (w 0x135a48dc2df1227 0x119c2e487f5043e 0x1726222838d0586 0x90e2fc85650485) (w 0x132435985c907a1 0x1ae41c686b51236 0xa6c46b45c98c9e 0x244c26482d51237)) (q (w 0x1a9c16f85c911d2 0xe9432783a3071a 0x218425c84050d52 0x1abc12f8307061a) (w 0x180c23f83848b93 0x1ee42c8891389aa 0x85c3b688c10be2 0x23d443f491d811e))) (q (q (w 0x11fc26a491f8d5e 0x17243d5891e9243 0xc1c18688610602 0x21fa2e4c6af04be) (w 0x21842e489170f56 0x97c1838301061a 0x21861e685c98d5e 0x1a5a48bc0590641)) (q (w 0x15bc2d9469783ba 0x149c2d88414923f 0x202640480f68a4f 0x248e1e68351112d) (w 0x15a23e1c39b0f85 0x2e2492c44d0896 0x24a6046892780aa 0x5fc0f380c70d1d))))) (q (q (q (q (w 0x1adc16a860f0d6a 0x97c43083650c5e 0x24ae2e483cf0d5e 0x24b60f382150fc1) (w 0x1724357892304bd 0x111423345c99256 0x17241b188609247 0x12f22e4c6af04be)) (q (w 0x218626a81d10912 0x244a495c2150bf5 0x11b2489c39b011e 0x24be120850d8a1a) (w 0x1ede10f87b71135 0x1a22286c50d047d 0x226e17586898086 0x10f421b814308a1))) (q (q (w 0x240e35789029263 0xcba20ac1190829 0x120416d893380d6 0xeb41d7825e926b) (w 0x24de1ea8486875b 0xe2a49cc5070b85 0x111426848af915e 0x24f616d832a9277)) (q (w 0xcac49fc03d05d5 0x10741fe49418662 0xb6c1c2441d84de 0x1ebe3d78933011a) (w 0x38a4a1c3d907f9 0x1054257494583ca 0x105629685b10956 0x120c240803105c9)))) (q (q (q (w 0xaac15084368063 0x16c628385b48543 0x24ea3d4c7a90785 0xa1c1ff493b8916) (w 0xa3c3d149478806 0x156c12047a38512 0x19e033880e9293 0xf3a4a5c03f0395)) (q (w 0x7941ee494d8092 0xd441e6494f82fa 0x9bc4a04951929a 0xb6c242426f84aa) (w 0xcc02949538306 0x12ea019c0890116 0x8f426a81d10912 0x168c2cd85650fea))) (q (q (w 0x14e3f682c3078a 0x2262948533026d 0xf12029c41b00a5 0x247c20b408b8ee6) (w 0x14ce08583fe826f 0x73c0e681a90331 0x166e19a84bc8353 0xd4c12f47ed83a2)) (q (w 0x10841fe495586ba 0xdbc1b3825e92af 0x23a418681b086cf 0xad43ad436f8836) (w 0x10940d8475b860e 0x115423a495984aa 0x257610a823c92b7 0x11ac13f8117026d)))))))) (q (q (q (q (q (q (q (w 0x85411f413788ce 0x126c0f684ba92bf 0x95414581b092c3 0x180441184808363) (w 0x25960cb81ce92c7 0x13024b3c40507ed 0x484260496983e2 0x25ae229842708ee)) (q (w 0x17224b6c14f0301 0x240a2e4c25504b2 0x2113c2270452 0x1a8c457813505c6) (w 0xe441c784c70ae2 0x10f433586a50d5a 0x25c611384e492df 0xf1a4b9c08d0171))) (q (q (w 0x1244ad49758196 0x25de470853292b7 0x25d2029c21500a5 0x25d60f9862f067e) (w 0xe12489c2171225 0x16242ca83211252 0x25ee13883fc92f3 0x235a4bec0c90c1d)) (q (w 0x229a4bfc2c1050a 0x1aac1b0862f12fa 0x25e43c64981866a 0x2604353897985be) (w 0x9a24c0c6a9066a 0x42be8577049e 0xe1400480170052 0x93e190831f0706)))) (q (q (q (w 0x98435883d707e5 0x260e16087cd0aef 0xb6c47a85770655 0x260c14888ab0aef) (w 0x261e0388830930b 0x247648e864f101e 0x262635984c90d46 0x18042d68405130a)) (q (w 0x262e173880e930b 0x26224c2c9850d71 0x110c23a86b5088a 0x12243b685f109a2) (w 0x261635c89850972 0xe0a43fc49910fd 0x15de4c182910aee 0x15c4481813d0a0d))) (q (q (w 0x1ad4350840903e2 0x1a8c23a8189031a 0x1a9435684c709b2 0xa7424d84050cd6) (w 0x120c12f811305ba 0x98413583f90902 0x1264358894107ae 0x12e4260897b0912)) (q (w 0x1acc1ec8577080a 0x16544c286af098a 0x180441185ad0f1a 0x95612a887e8227) (w 0x1eba083c1070d41 0x18bc3c685950626 0x1db42cc83c512fa 0x1aac4c081130586))))) (q (q (q (q (w 0x1fe42bc82968227 0x23448a82c08af3 0xa7c41a83c48f5f 0x1a94356842f0af2) (w 0x106c086487f802e 0x248c35a4915884e 0x25da491c4050836 0x248e49184c112ea)) (q (w 0xc6c202826507e5 0x121c244802f0972 0x125a017c3d70902 0x25d62408487033e) (w 0x23a4169849904bd 0x10c409b86b5059e 0x1ac449186b912ea 0x176c3d782c3005e))) (q (q (w 0xf6414987f904a2 0x1ab4357887f0d66 0xcec250866b0d4a 0x1db42e38599066e) (w 0x180441185ad0b12 0xe1400b829112f2 0xb7c3c685950706 0x260435581130d4e)) (q (w 0x44e19f8916805f 0x4de26081f312ed 0xfcc130866d0661 0xbc35442518d4e) (w 0xc7c0048268805f 0xf419842698642 0xa4e47a8271101e 0x10c6353881912f1)))) (q (q (q (w 0x1ae2127c2df049d 0x132426286a3123a 0x1aa401786ab0862 0xcc4033862e8863) (w 0x19b619a8067869a 0x164c2f387810961 0x23b416d80430706 0x203c0858259121a)) (q (w 0x23f419a828f0536 0xbc35b82930f9a 0x9c4201811f080a 0x1aa421883d912f6) (w 0xe0e03a88bc8527 0x100c08f810b1316 0x9c43c182cf04be 0x25ec149828b005e))) (q (q (w 0xa4e357843107b2 0x206435389790d51 0xbc35582930b27 0x1e0641a88a68527) (w 0x15dc3d7c4a31269 0x1e0419a834d0c5e 0x1e342ca83d70d52 0x1ac430088230b5a)) (q (w 0x1ebc12845778d6e 0xf0419a834d0c5e 0xf5c18985770586 0x208c2d6876d0b32) (w 0x94635b86b10c02 0x1124234813f0871 0xfd42b7811101c6 0xb14246848f0962)))))) (q (q (q (q (q (w 0x1ad44788407058e 0xf5c33586a50d5a 0x16b43b685e30b8e 0x1ac446085b70c02) (w 0x1acc12885928aef 0x15d6296857484a3 0x1aac218829304a1 0x5f4283402f805e)) (q (w 0xabc2f4425182f2 0x10c6039832e8527 0x1f342c9c2b108e9 0xb022f4c2cf0836) (w 0xb3c3b747818532 0x1ebe12988ea8edf 0x1f3243fc12108f5 0x9641b848eb8536))) (q (q (w 0x9ac3c2437184a6 0x164e2c9879c91fb 0x16642c2858f049d 0x15bc2ee424f8786) (w 0x245e20d897a921b 0x245c35b82710cd9 0x12ac13e84148cdb 0x10562cc85e3078e)) (q (w 0xbc35c83930d51 0x227c307491d8d56 0x183e35a876d0b32 0x1aaa491c0831179) (w 0xf447a460f8c1e 0x23b249ac2710662 0x964059810b006e 0x1f34475880f0566)))) (q (q (q (w 0xf641fe8403023e 0xc2447a403784e2 0x11bc12f84e50606 0x47c1138037059e) (w 0x100c1fe8917083a 0x1abc30784c507b2 0xe54327891d071a 0x9c4355802f0d52)) (q (w 0xe445e40378d4e 0xdc407841d8082 0x131448e40378d4e 0xfd400583f28c1f) (w 0xdf421b896f08c6 0x13341eb857712ea 0x16dc3c685950d62 0x18042d688c1108e))) (q (q (w 0x1ad4163856f0bba 0xe441c786a50d5a 0x1aca2bbc02f0d56 0x16641e385770c1e) (w 0x15de355891d0eda 0x170c171800b0001 0x22bc09a83f507e6 0x50c351840508a2)) (q (w 0x10dc21e84c708ea 0xb043c2829108b2 0xe44266866b0d4a 0x1acc1eb84610d52) (w 0x22c404b8044826b 0xb9c02684890306 0xdf44078481090e 0x110c22c843704be))))) (q (q (q (q (w 0x9ac1f9840508ea 0xf1c161813504c2 0x16542db88470b5a 0x1e3446086010b32) (w 0x131435983d70eda 0x1abc01b86b10aee 0x1aa41ca864f0d4e 0xbc1c6891d0d56)) (q (w 0x42c0e284bc806f 0xcc41818783023e 0x100c1fe866d1282 0x1abc13888f504de) (w 0x1d40834045866a 0xb6c1be832f12de 0x9fc25c84890902 0xfcc1fc86b7080a))) (q (q (w 0x247401786ab0b5e 0x1e342ca83d7066a 0x16b446088470b6e 0x25d2083c6b10c02) (w 0x2c1fa8407127a 0x15bc2b685dd04ce 0x41c13082770ff2 0x133435286ad0d6a)) (q (w 0xbc1c78391123a 0xf5c19a86a70d56 0x18042d688c1108e 0x23244b841078d62) (w 0x1ada0e2c4991142 0xb4c12f81c500ce 0xe343578135059e 0xcd435483950c9e)))) (q (q (q (w 0x12041be893080cf 0x16cc2e088ef0946 0x9841f9827f0ade 0x16b4083846100ce) (w 0x18042ca85b7108e 0x1ac41eb878d1182 0x131435983d9008a 0x1a9435686a7006e)) (q (w 0xe3c1c8891d099a 0xde355802f0d52 0x1161fe828f0f05 0x9a2033c5e30955) (w 0xb1c083c7f90ada 0x1e342cc8589078e 0x1a9435686b50eda 0x240c4b0810a826b))) (q (q (w 0x11ec23a811b02aa 0x1f9c2ce83c70586 0xff41ff8261063e 0x241405941c58836) (w 0x127420a81b30b1e 0xacc11384e50912 0x107c12c84590522 0x1ab41fe87850582)) (q (w 0xfbc1ec86a90d4a 0x89a0d9c6b708c2 0x89e23a84e5083e 0x25c010804d0165) (w 0x116426f825f101e 0x1054244822708b6 0x984136831f0b0a 0x1a9435686af0366))))))) (q (q (q (q (q (q (w 0x11841ca864f071a 0xfbc09a81c50d6e 0xf640178391071e 0xdc35482df0c1e) (w 0x25c2026c6ab123a 0x100c1fe810908de 0x12c425584890baa 0xc7c083826104f2)) (q (w 0x16642ce85850bce 0x1a9435682c3078e 0x1340e286b707de 0x24741c683ef026a) (w 0xe54327838f0722 0xdc16f86ab005e 0x13630783d90d52 0x15c44b782950001))) (q (q (w 0x121c00482630056 0x16dc4238321063e 0x1e3446085890b2a 0x1acc02686b107ae) (w 0x19ac35286ad0c1e 0xbc1c78391123a 0x1aa401b82df0d56 0x108c0fb84c08057)) (q (w 0x171c3aa846c809b 0x106c20286b50eda 0x41e26283d9026e 0xf5c460884712e9) (w 0x41c358860f0d66 0xcfc2b7862f0bba 0xeec19e88190676 0xc4c16f802b066a)))) (q (q (q (w 0x1aa41c8838f006e 0xbc35586a50d5a 0x255a015c91d099a 0xb0c3ba402f84da) (w 0x41e08d810a806f 0xc8209ac90d12e9 0xb7c18f413785be 0x1aac41a802a8367)) (q (w 0x71624588f08057 0xf3a0fbc48b0fc1 0x1abc01585c90fb6 0x98e03780b8844f) (w 0x1a8424582df0d2d 0x1aa4407809704c6 0x18bc35b83350d72 0x21b443486a7116e))) (q (q (w 0x1f6c11383a907a2 0x89e357802b0b92 0x6ca13bc2611101 0x48c0e242b38c0a) (w 0x1f6c1ac82710d6e 0xcd4357802b0b92 0x71415986a6838b 0x94c2f782bb04c2)) (q (w 0xf441e783350762 0x1abc01585c90fb6 0x71611386b90d52 0xda4113c7d3079d) (w 0x105626281c48567 0x17243ed82270389 0x1e120e2c02b0d5e 0x714129849d850a))))) (q (q (q (q (w 0xac2e487db082a 0x60c0e441c58d5e 0xa143d18784882b 0x14fc2b844df84a6) (w 0x7141e841938326 0xac35785c90fb6 0x716186825e8057 0x1ae229fc4fd0d55)) (q (w 0xf422bbc02b09e2 0x14fc35782b38566 0x16be3e983cc8b3b 0x172601584fb0d69) (w 0xac2eac4f70d6d 0x16762bb802b0b3a 0xb5c015886d0ba9 0x1241d183cd0d5e))) (q (q (w 0x1abc2bb85c90b3a 0x81a015c02b0a7e 0xaec23a453f8a22 0x17341f9457784be) (w 0x21b43e987ce8b3b 0xb3443645c986d2 0x17560c8831a8b9b 0x66224fc309093d)) (q (w 0x17be0e481cd00de 0x362302c08f0709 0xbe40d1460f807a 0x29c08a81470552) (w 0x25c3f541478152 0xaa61ad83308347 0x249217cc1e70d9d 0x8f2327c4110826)))) (q (q (q (w 0x1412335c1e10436 0x257a336c16b02da 0x97a2a8c2150aa2 0x114234bc3a9074a) (w 0x77c11e46a3854e 0x5b407141df841e 0x84c46946a982d6 0xc3f546ad8eda)) (q (w 0x122c24046b18d8e 0x1ad620d89428d67 0x1e8e1b1895b10d9 0x1faa3e7c7c906e9) (w 0x101c47f47e1813a 0xd405a480f82e6 0x54423c40b18162 0x20d615d81229033))) (q (q (w 0x2b405781570041 0x2b6047881c8043 0x75c3fb83610c75 0x1fde0c6848282af) (w 0xcc225fc489097d 0x228a307c32b0c1e 0x1f94120481d83ae 0x220601d80dc8fcb)) (q (w 0x1f9240ec4e71039 0x1c434047e583ae 0x2e420e882e9147 0x42a457c7951146) (w 0x42e1fe8403023e 0x6f208fc1710c31 0x33430c48b1831a 0xcbc020882e91a7)))))) (q (q (q (q (q (w 0x1c6403587c106c2 0x1e540eb81d90c72 0x1f0446988288f83 0x1f0645788550e1a) (w 0x1d405c8889105d 0x582414c8af0f2a 0x144c10348af8262 0x20a43e086c091db)) (q (w 0x1c420e80b88f83 0x1b0a20ec795105e 0x59407c8103039e 0x84c11f855b0ece) (w 0x186c32d81710182 0x2e44228097007e 0x107442a882f00e2 0xecc355879509ce))) (q (q (w 0x30411f441d8f82 0x55c36146ab8426 0x1d96063876482af 0x80a3cac1710c35) (w 0x1002289c1630a26 0x5c440e47c1851e 0x20a6038862c903b 0x42a417c2710805)) (q (w 0x6640e5410b84e2 0x6a408680ed023a 0xe6c10b88488333 0x2102056c4e7015a) (w 0x12020d4c10501fe 0x5d4309484587ae 0x215640887389093 0x99a1edc3db0881)))) (q (q (q (w 0x582133c2450aea 0x25ec39645758a7a 0x23e2477c3e707d2 0x11d439a48f182e6) (w 0x6f247cc3e907d6 0x80a47fc55b0a82 0x12b2482c1bd02be 0x1e7c47e490d8916)) (q (w 0x5c44af479f84a6 0x245e03787b091fb 0x58410180f90829 0x72220ac53d0a22) (w 0x1c82440c1cd1102 0x87c0fb491d8206 0x24f620d83fe9263 0x1f924a1c0f902c1))) (q (q (w 0x1f9606384e700b2 0xf341e883a50fb5 0x25be20e836d12af 0xf424b8c0630d01) (w 0x1074043804f0fb6 0xea41e7497592e2 0x25e61b288b70fb6 0x8fa4bac41d12ea)) (q (w 0x1964060821f0fae 0x18e43e8871b12ea 0x1f7c20e84e70fca 0x47c1db8619076e) (w 0x74c4204975876e 0x1c6c1ee8129025e 0x1c3c26484c5111e 0x9c1ec86eb0cfe))))) (q (q (q (q (w 0x159429e868102c6 0x100c202846d0ba2 0x40427382bf0802 0x18640ba82c301f6) (w 0x107416a889d076e 0x25d407c81031126 0xdb40ec87188803 0xd405c4403883a)) (q (w 0x18e44b88403010e 0xc5438c408783ae 0x21c3fe836d111e 0x1f7c3e9871b1106) (w 0xedc20e8401079e 0x4bc28e800c862b 0x6340df85130a92 0x1bac33f870f042e))) (q (q (w 0x233c2e8400d82ea 0x11141ff840508d2 0x223c264871507b2 0x23dc44e8175001a) (w 0x22641ba80590176 0xea415d8659062a 0x1f4c12f871b053a 0x186407c808709ce)) (q (w 0x25d408188931106 0xc1c19a83b70fbe 0x36200841d079e 0x3e4006826d0f81) (w 0xf444ba81031126 0x72a006c41d0802 0x1a04043c06f10ee 0x361db800d0d82)))) (q (q (q (w 0x1074136c5c90f95 0x1d9c2ad86aa862b 0x1bc441440182ca 0x186427384008807) (w 0x25c32c8801111e 0x2e401f81cf01f2 0x5c420183b70d02 0x20f2200c3b70c32)) (q (w 0x25c44786590182 0x2e4340808d1002 0x13240c6888e8807 0x1c3c0c788428a27) (w 0x144c38a81630dd6 0x20742ad8767030e 0x31c08080fb0482 0x1544b888990fca))) (q (q (w 0xedc27381710806 0x10043ee800d03a2 0xf3a006c3b70c32 0x100620e83cd0b9a) (w 0x9ca201c0f910e1 0xa141394513850e 0x360068894850b 0x6e00d801d1081)) (q (w 0x1b0a00ec42508e9 0x26405c451d923a 0x172627d874e8a93 0x8542e8c5d70a5d) (w 0x1aae1ca86c08baf 0x217a3e0c0030ce9 0x87c060839b0486 0x11ec15b88368487))))))))) (q (q (q (q (q (q (q (q (w 0x1a405c47e588ee 0xe4c1ca8668903b 0x1b6404e8684906f 0x1c641a68638907b) (w 0x21c61ec83fe9083 0x2d243bc45308ed 0x220e1d483cf0572 0x1ffa42bc09d10ad)) (q (w 0xe8438d488f80ea 0x189a449c8370cb2 0x3941d848958916 0x161c09b48cf879a) (w 0x24761eb86c88b0f 0xf3240dc8931035 0x8ea449c38d066a 0xa9432648ff91fe))) (q (q (w 0x119c0a281150342 0x13b423484d309a2 0x1936203846888cf 0x106c23b497582e6) (w 0x2606098843892fb 0x235c13982af0f09 0x1ef627e87bc9307 0x8a61d6822909c9)) (q (w 0x32c27e81d70d1d 0xf5c3bd84e8930b 0x1b941a186328ef7 0x262e06c88809313) (w 0x263619e83430c75 0x2634323833f0e4d 0x1bf41a68636931b 0xf3414581c4931f)))) (q (q (q (w 0x1c22145c3d101ca 0xbaa4c6c98d131e 0x22dc3d943038606 0x109c3f2498f84a6) (w 0x94c12c83728fcb 0x36189800c9323 0x245a4c9c04110f9 0xd7c20e491780ea)) (q (w 0x257e278895e86bf 0x72431c4ed10c5 0x13ac412401d85a6 0x217e276885e904b) (w 0x256209bc3b7026d 0xa2426f495984ae 0x19ae275866a89bf 0x9524bac4f312e9))) (q (q (w 0x91c2bc425584ba 0xa2e1f4828a8af3 0x1f92114c0f30451 0x13cc3be47e581d6) (w 0x229627588a48efb 0x1eda473c4ed11cd 0x13c441547b789da 0x24961f189249057)) (q (w 0x6a2327c3e10c9d 0xf8433c41a981a2 0x90e27d82428cf3 0x181a468c4fd11a1) (w 0x13dc480460789d6 0x22ee27b88ba9203 0x44a127c3b3049d 0xedc0d94113876a))))) (q (q (q (q (w 0xed6279893a8367 0x23f21dbc4f10aa1 0x13ec478455189e2 0x23f6278892a91e3) (w 0x90a2ebc4f10bad 0x13ec407424382fe 0x14e27e8052901f 0x20aa3e0c6dd0f81)) (q (w 0x52c2b4492b843e 0x26561eb83f49277 0xf42223c4470ad1 0x6ac0e5499790da) (w 0xfa41f584769333 0x267604b82629337 0x10b61ff89470859 0x251e3a284070ea1))) (q (q (w 0x105a4cfc1090bdd 0xc2e249a18b62 0x1bc4a549a38e72 0x2696245870a9297) (w 0x1cf24d3c3a910d1 0x1f1a4d4c7390916 0x26a400185c50916 0x7e00f815c9357)) (q (w 0x37a2dfc5bf0049 0x3624d6c3e70006 0x122c3a749af8006 0x199c1cd87189363) (w 0x155e29585569367 0x12b2261c4050985 0x13fc43149b5880e 0x205c43144ff90be)))) (q (q (q (w 0x9461288570936f 0x20924dcc343026d 0x13022f9c4eb0be6 0xd04255449f893e) (w 0xd0627589250c9e 0xf6c09388ed02c5 0x85c04787d90c86 0x182442b81750c66)) (q (w 0x18fc09186450c5a 0xea4314862f0f9a 0xd5c43482930576 0xe3431f86391132) (w 0x2262317c4a10792 0x1f6c3ad830111ea 0x18b23ecc41d0c7e 0x1f341578869126a))) (q (q (w 0x22643ec841d0c7e 0x10741ac83d08fb3 0xf4420e49bb9132 0x191c31783d0937b) (w 0x1f2a317c9bb083a 0x19244ddc7d306ae 0x107431f88990c5e 0x87c0bf850c8c5f)) (q (w 0x101c286c4e70182 0x192446c86290c8e 0xc341d286091132 0xb543ed87d30c8a) (w 0x190431782c305a2 0x18be20e863f0fb2 0x1ed611f87b51049 0x8ea3ecc06f0c59)))))) (q (q (q (q (q (w 0xc31647d78fae 0xc2f049bf8c7e 0xc06d49c18e62 0x26042dc84829387) (w 0x14ca2dcc18d07ae 0xf2423a49c58836 0x6f24e3c4b909ca 0xf5c08189811096)) (q (w 0xbd448f484b831a 0x9e408b84190546 0xfe421e84870906 0x4c4425816107ea) (w 0x16ec3bc87d507ae 0x6f42a188470a8e 0x7a2a1c103031a 0x4c4365401f8276))) (q (q (w 0xe54340413b8d76 0x1a12425c5a50d0a 0x30c002491f8006 0x1dd2061c0030b4a) (w 0x1e3c45849c989ea 0x247e38f891e8f1f 0x272e39680030b2d 0x22c24e6c1031161)) (q (w 0x4c408181610a72 0x1b0c36c87230e42 0x15d62ba852e8a73 0x273e36781030e85) (w 0x25d24e8c4ed09d1 0x8fa2e5c1730b96 0x62c0e149d382e6 0x201a4ebc02913ab)))) (q (q (q (w 0x13024ecc7bd0936 0xa2e1b684bd0516 0x422cdc4890b35 0xd4042828d851a) (w 0x12e201ac0630172 0x1cfa4edc3ed07d2 0x5943cb86cb0206 0x277e1ee874a93bb)) (q (w 0x278627d84f70e99 0x21ca347c1d90d1d 0xe742b7487381e2 0x1fa610d87e893c7) (w 0x15c24f2c48b0ef9 0x278a4f3c39f073a 0x25c3fd49e3873e 0x27ae29e816293d3))) (q (q (w 0x26943fb49ed8a5e 0x27c62dd843893df 0x12ea4f9c3930789 0xdb425e49f58836) (w 0x14fe29f852e93ef 0x20ac19a838d10b1 0x27e626689a503ee 0x1074384898d1391)) (q (w 0xb2c4f949fb8dfa 0xb3445b49f389da 0x27fe1ca860493fb 0x1b5217ac2f5092d) (w 0xf32500c6bf031a 0xf32501c94d06c6 0x24c46647cf8f9e 0x281e0c688ca940b))))) (q (q (q (q (w 0x28262ad854f1005 0x22a271c4e30971 0x5cc47e4a0b872a 0x283e0668616941b) (w 0x14bc2b285510c2d 0x283e5078a1189e2 0xfd41fc82790831 0x62c4eb88ca9427)) (q (w 0x1c2a0c5c52f0a96 0x1b5420e86fd141e 0x63447f49d78d4e 0x283e081821509e2) (w 0x250ac1710c2d 0x40401485a9025e 0x14d440180f70406 0x1ba44f7818d1162))) (q (q (w 0x15042a785fd0cf6 0x28541ee8a0f0ab6 0x85435386bf085e 0x1fc438486d50e16) (w 0x205415d825e93df 0x153c2844a1788f2 0x4c410a83dd0ab6 0x27bc3828a151433)) (q (w 0x1c2c35386bf0fe2 0x13c43f749ef8daa 0x130c2864a1b8206 0x1f6c30b8657061a) (w 0xb0c1b6870112de 0xf3450d87ab0e0e 0x75c31b836d07a2 0x28543858a0f03a2)))) (q (q (q (w 0xf5424487f68987 0x106c3d189770972 0x1afa286c6bf0e02 0x156c2a782150a12) (w 0x1244241450987ba 0x140c2d480e301ee 0x40407d80290002 0x200c0c688b10a6a)) (q (w 0x17f4284812f0252 0xf742ad85410a9e 0x1afc33d86ff0dd2 0x18da248c42f042a) (w 0x14260e881d70516 0x1afc50a84c30922 0x142450c44918e16 0x27bc2488705142a))) (q (q (w 0x1c2c35386bf13ae 0x3ec0de44918daa 0xe4c26a41db83b6 0x142609885d08987) (w 0xe941d487db132d 0x21b23fbc4010ba3 0x25be1e783d10752 0x1bea4bbc56b01ed)) (q (w 0x224436a49ef8122 0x14bc2a589cc9123 0x101443b8706941f 0x5941fb816902e6) (w 0x4a407185030012 0x80c0e18705025e 0x7540e9818d0a12 0x14f42a585ad139a))))))) (q (q (q (q (q (q (w 0x14bc300818b0f72 0x19ec37f86e91182 0x40c37e84fd083a 0x124435386d50d7e) (w 0x1afc3c786d48317 0x1e3e37e84fd083a 0x80c43bc15f0475 0x230429787b90aca)) (q (w 0x1afc36a878f031a 0x1bf427e841d0d4e 0x116412f478f8fe2 0x286624c876e939b) (w 0xbd624182f5090d 0x141c2b585df01ee 0x7540e98a1b8a0a 0x287443b81bc943b))) (q (q (w 0x15942a582030252 0x230429787b9108e 0x19ec37f818d0a12 0x133435386bf0daa) (w 0x1bf427e841d0922 0x62e0c5878f0942 0x28123c7c4fd141d 0xb41728503025e)) (q (w 0x211c2418487091a 0x10ea016c5731182 0x5c4fd88f10d46 0x18428180790196) (w 0x3dc09888cd0052 0x146c2b585c3005a 0x40407185050a0e 0x15942a588b103b6)))) (q (q (q (w 0x230429785670b6e 0x1bfc374878f031a 0x133435386bf0cf6 0x1bf427e841d0922) (w 0x1b540c5820f0422 0x1e6a016c7f10e12 0x8bc0b2406190d6 0x14bc29e854b1162)) (q (w 0x1bf427e841d0206 0x8bc4578a1c83b7 0x10ee0c68211037a 0x140a28dc0930df5) (w 0x4c4466851b13de 0x15ac2ef82f501ee 0x3ec07185050a0e 0x14f42a5843b0202))) (q (q (w 0x634460852f108e 0x19ec37f86e903b6 0x1bf427e841d099a 0xb4250820f0422) (w 0x1a9c35f86d50316 0x123c241402d8922 0x62e2d380e301ee 0x105a0edc12902c1)) (q (w 0x52c235846904fa 0x114c23c4417828a 0x146e50a88fe8877 0x1c140988a1502c1) (w 0x1e6c2a387d5098a 0x62a2a3c103031a 0xa409781290a06 0x17f40df82050406))))) (q (q (q (q (w 0x8ec2ad85410a9e 0x19ec37f86e9142a 0x146c07d81010a8e 0x285411d451b89ee) (w 0x4c4101854f0ab6 0x1fc427b8a010a36 0x1afc35384910e12 0x1314382451b8daa)) (q (w 0x18650a80608ae7 0x1a8e1d5890f0e0d 0x10b407688530799 0x11723c7c3ab09ca) (w 0x22dc1ba830b02b6 0xf3c3e483cd056e 0xf6435184610f1e 0x10bc2a387030e02))) (q (q (w 0xeac098806101f2 0x28042b986bf0e12 0x146c10682130cae 0xb424886a70daa) (w 0x56e1838a1680c3 0x185a22ec2d508f5 0xdfc172451b818e 0x3dc24184870926)) (q (w 0x450d85a70b06 0x4c409781290a06 0x14d440182030052 0x15042a785fd0eda) (w 0x156c081810101f6 0x60c6823b11fe 0x2c4272849b00a1 0xd8c44182b9056e)))) (q (q (q (w 0x25bc1e6886d06da 0x83410986570756 0x263c2d740518e02 0x143438242b786da) (w 0x80c08181310e06 0x15042a785fd1162 0x18dc28d82390ab6 0x427d8707056e)) (q (w 0x19ec38086ff0dd2 0x1a9c50a84a1099a 0x602886bf031a 0x40eb87d10c6d) (w 0x124435f86d50e02 0x19f2000c061005a 0xd3a016c1ed03e2 0x80a030c52d0b1a))) (q (q (w 0xdc45d42b78262 0xae61eb8486806f 0x12f2172c0650f61 0x258424d8429051e) (w 0x49609288e2869f 0x11421bfc4c513ad 0xa8c22844299272 0x13f420e89ec8923)) (q (w 0x285436a81310dfa 0xdfe353837f0e0a 0x58415180ff0851 0x16dc3ea8981087a) (w 0x83c1eb88c109d2 0x19ec37f85fb0422 0x1b540988461099a 0xa8c2e184508927)))))) (q (q (q (q (q (w 0x6244c0843d0a0e 0xf5c46085090b6e 0x1184266867b0dfe 0x5ac0b686d50262) (w 0x3e443844518926 0x8fc2ad876702c2 0x106c36a8a150262 0x101c3c344938e0a)) (q (w 0x23042db843c8a1b 0x16d4509451b87ae 0x22dc3d5452d8a0e 0x1ebc4fc81e70c6e) (w 0x8541bf870105aa 0x224c3b545478daa 0x157c3fa85e7104a 0x284436a45838aba))) (q (q (w 0x1c222c6c6a70e16 0x160c4af45478a8e 0x1c0c2a3870702e6 0x1b54385821506fe) (w 0x151e38489a50d4e 0x28543da838d121d 0x1b5410a837f09e2 0x110415e87828b07)) (q (w 0xf5409387c9079e 0xde41bd8481040e 0x1ed41c687010df6 0x156c2fe854f0e12) (w 0x15743fa84d30886 0x5cc278821512be 0xdfc2a385830e0e 0x163435386d50e16)))) (q (q (q (w 0xaf62658709134a 0x12c0f180fd0fad 0xa5c2bd85170a52 0x53423f83890afa) (w 0x64417e82ad0026 0xedc26a84d70312 0xe6c30180a70152 0x1fd43fb86571122)) (q (w 0x15742a7858f0a46 0x1bec50a895f0ab6 0xdfc33d87010dfe 0x1b54385821509e2) (w 0x1634353842f057a 0x29e262804b8996 0x14f450a87970da9 0x13dc05387050a5e))) (q (q (w 0x1e5a054c6a70e12 0x131438286a7142a 0x3f63b3804b0daa 0x136c2708425138d) (w 0x11442498702829b 0x1c1411f81730e0e 0x1a9c025837f00a2 0x3f42ad80a70daa)) (q (w 0xd8c4a640a78152 0x285411c81d1100a 0x1c1c353837f0e02 0x201214bc04b09f6) (w 0x116422d886d005a 0x5343e9402d8e02 0x1c1c0168701052e 0x41bf804b09f6))))) (q (q (q (q (w 0xdfc36a80a700a2 0x2a407e855b0096 0x1f3c43384e4805b 0x83410986570756) (w 0x4c4273831880a3 0x5a4054c573014f 0x14435382d508f2 0x12c01686fb06be)) (q (w 0x2a207ec6d506fe 0x14407e870702e6 0xdfc36a86fb06be 0x146353802d0096) (w 0x84c1418169014d 0x1f4c1d18657050e 0x1c143c2890f0756 0x1c04229845905aa))) (q (q (w 0x4c44a183fe814f 0x11a438283d9080a 0x15843b38817098a 0x172c3c487030ab6) (w 0x1a9c053870702e6 0x1bec1af863703ce 0x139c025837f0daa 0x1442218709005a)) (q (w 0x12c380831480a3 0x25ba016c051005a 0x1e5a025c3a50092 0xa2a028c13111da) (w 0x26dc2b040a783e6 0x267406086568153 0xb400087b10c2e 0x3f62458668805b)))) (q (q (q (w 0x1c620a6c5ed0d81 0x2132141c7510726 0x15409b428782e2 0xab600b8578852f) (w 0x1aa42b782a709ad 0x206c1e142bd83a6 0x109c36642fd8ee6 0x92419143198d62)) (q (w 0x127c25d435f848a 0x8862ab822086f3 0x5660ac815112f9 0xdee3b6855b103d) (w 0xdfe30881d70c11 0x18c21c4c3931221 0x17ea17cc53705f2 0x7d425e43b782e6))) (q (q (w 0x40c3f744518936 0x127e08d85328927 0x5c431281d90c21 0x186226dc23f047a) (w 0x1d3a270c6270726 0x1bf228bc665043e 0x87c2f9452389fa 0xf941f084aa8a53)) (q (w 0x3e40e881cc8a8f 0x13020e6c1650482 0xa7c1c345578836 0xe44460808b0b22) (w 0x8f43c48516870f 0x15ce3f489e68ac3 0x5722bdc0030009 0x174c3a4415d841a)))))))) (q (q (q (q (q (q (q (w 0xab614f82ac8afb 0x1a3a29dc53b02cd 0x134a2c1c4f702e6 0x13ec1db41a5834a) (w 0x314066860a876f 0x163e16f88aa8b1b 0x172e35881d91345 0x1ab205ac04f0169)) (q (w 0xc2d045d3818a 0x63416f84868d47 0x174a358c3d50d5b 0x1bac2b445d389fa) (w 0x1c523b3c70f0cfe 0x24123b9c74b0726 0x24c2814787831a 0x1114473478f8122))) (q (q (w 0x1f2622c88f68f6b 0x26523e7c14f1385 0x26d437247d78206 0x1d223f7c6df0dc6) (w 0x1d1a401c6e50262 0x1b8a433c6e30262 0x32c32248499092 0x21c6001868090d7)) (q (w 0x21c2351c7350d45 0xd3437248718e22 0x15ee30e857a90ef 0x220e324834d0ea1) (w 0x18ca17ec3b905f9 0xcfc385487790ee 0x2fc33248918c92 0x269426a40bf8c8a)))) (q (q (q (w 0x12aa457c70b0e12 0x18042f385ff08c6 0x239e452874e91c7 0x23b607e876b0cc1) (w 0x23bc022826f0f05 0x15c2022c3ef04e2 0x9be16282c7068e 0xcbc1a3c6890331)) (q (w 0x2416076899e91ff 0x101c419c76d1065 0x167c47183c0921f 0x18e424583930f1a) (w 0x238e32486470c8a 0x39a0cac0650329 0x4342f740b18162 0x24e616588629223))) (q (q (w 0x1c1a4a1c4450bfd 0x1b524c0c645067e 0x20a24cfc633067e 0x1a43ec482980d6) (w 0x268e1d989fe8fb3 0x1e224adc25b12b5 0x13cc326478989f6 0x26de1d989f28c9b)) (q (w 0x26620d8c2570361 0xf844d04999835a 0x10a61f184289343 0x3a070c0e1082d) (w 0x13bc1c4400f81aa 0x105e1d985868713 0x130a2c3c257131d 0xa240d844c389de))))) (q (q (q (q (w 0xa1e27b82868363 0x1a4a144c4f70d1d 0x266c0ad468f89da 0xe261d9838882b7) (w 0x1ba215ec4f10579 0x1e5a1d9c2450366 0x53c09c46938a7a 0x1d404387fe931f)) (q (w 0x164442389189387 0x219c0ba86208b23 0x21c4c549198262 0xf444798374938f) (w 0x26264c486d486eb 0x275e36b839b0ca5 0x27b641988a5128d 0xd961e683651299))) (q (q (w 0xb641e8849d06e9 0xd7e1af86e8893b 0x1b62473c9ed11cd 0x192236ac6d5067a) (w 0xcf438549ed8916 0x2c13349ef8e52 0x101c4e5400b87ea 0x99e35189ab095a)) (q (w 0x119a4f9c2cb09c1 0xcf439249f9924a 0x1b924fdc74d0e0e 0x100c1fc46d58daa) (w 0xcc416d8261090e 0x279436f4403865e 0x24324ffc6e70dc6 0x220c3b085e3080e)))) (q (q (q (w 0x2436473876d0eba 0x239a407c1e7101d 0x18b2471c8e303ce 0x1cc4434a0183ce) (w 0x11142334a05832e 0x1d5c3ac863d0c86 0xd143ae88830ec2 0x16b425484a7069a)) (q (w 0x243447185c70be2 0x13241dc876d0c02 0x854245838888cf 0x238c43b88831082) (w 0x27943e3438988ce 0x22144b244678b2e 0x1a423387619026 0x1be42b448138712))) (q (q (w 0x19603287608ad3 0xe2403288130b41 0x1fa435485fa80cb 0x1d8645389e713c6) (w 0x1b41978953110d 0x1a4437989249027 0x15a243bc9430992 0xf8c0a588770d3a)) (q (w 0x12a425381e508d2 0x1e240d083bb058a 0xd140b983b70f32 0x171c2ad802b0692) (w 0x1b43ff43bb8eda 0x1bc43f485708ad3 0x104c22585f30d1a 0x11ac1f08407128e)))))) (q (q (q (q (q (w 0xef41df817308da 0xac1a483450776 0x27ea1ddc76d0b8e 0x211c1dd89b11026) (w 0xcd41c483b91182 0x2674233406580ca 0xeee0b985d311da 0x4a4103808d1039)) (q (w 0x12ac1cf839d0cf2 0x1d044d8821509aa 0xeec34a86f50e9e 0xe244ff88e703c2) (w 0x1db42f885e30056 0xeee032852f0a22 0xcf4016806d11fd 0x1941c483bb066a))) (q (q (w 0xe4c3d484c280cb 0x334286861e8713 0x1921ddc173077e 0x1b41724065898e) (w 0x27404c85a485cb 0xefe04e85a0877b 0x7940f083e31275 0x25d416287570eb2)) (q (w 0x171c3cc85ad0f12 0x1db430083b70ab6 0x1df2233c40702e6 0xb1c2338345091a) (w 0xac233c1730a1a 0x143413185968a1b 0x98c40e862c8a1b 0x143628687598196)))) (q (q (q (w 0xb1c2b789450f11 0x156c108820f071e 0xedc45389c9070e 0x1cac378868d0eda) (w 0x1cae01584670dbe 0xcd419e832f0059 0x1e6439587128f33 0x119c2cb80390082)) (q (w 0xac032850d011a 0xe4172862c88cf 0xeee1dd802a8e57 0x1ea601c80690c59) (w 0x184c0b281c70409 0x744118853d0a22 0x3340b9890f0a5e 0x165c04b8660838f))) (q (q (w 0x1ea4062808d038e 0x119c01583bb0196 0x16820e3c0650a1a 0x25c3c543bb84c6) (w 0xe40208799114e 0x71c03285a10776 0x194066862280cb 0x15a43164065838e)) (q (w 0x3a403c81fa838f 0x71e0e3898b008e 0xeee03282630b89 0xb1c178819b04a1) (w 0x8f445383871196 0x174c0478a0b1346 0x1db42ad8213072a 0x8f2128c78d0b2a))))) (q (q (q (q (w 0x2742e241a5834a 0x119e1dd806505e3 0x1a6412880970ccd 0x1c6437287370dee) (w 0x119c1dd85c50e9a 0x334312425180ca 0x121a032c06504a2 0x64a06ac0d501ae)) (q (w 0x17fc24182e3054e 0x27bc4d2821b0b22 0x180441188c1115e 0x1bfc374876d0be2) (w 0x196440d852881af 0x28140e3421b8e36 0x9d4247819284a3 0xc7c0138963090e))) (q (q (w 0x1d143e383d705be 0xe3c1c887730e16 0x27242f683b30a8e 0x179c3c68589114e) (w 0x22a171c6011046 0x1c141c983d701ae 0xd141a489ef0e06 0x6d406bc2e3067a)) (q (w 0xb7c15c42e38772 0x7f426382e28573 0x35a128c4c904a2 0x10343b040d78772) (w 0x229433584ab03ca 0x156c30085e70916 0x131c38d42e38eda 0x120c20681928777)))) (q (q (q (w 0x122c335839d0956 0x6d445382a10776 0x9c38786eb03fa 0x180441185e707ae) (w 0x23042db876d0ab6 0xb9420141938e26 0xcd419e88410df6 0x18042d688230326)) (q (w 0x1c4c264871507ae 0x1e5a0c9c2510d02 0x1a6c12f425182e2 0x146445d805e8543) (w 0x6cc00482750ff2 0xecc1618547026e 0x6d414b8199004e 0x1e342c485e30ab6))) (q (q (w 0xf1c1e18391071e 0x194016876d0b32 0x98c0e342978326 0xd1c3cc4297852e) (w 0xa5c19e802d00ea 0x8541c442978326 0xac409142e58916 0x1e14160825304b6)) (q (w 0x19d417287c6868f 0x96416782a085cb 0x11d428982c08713 0x146c21c82910886) (w 0x16dc161813107ae 0x131446087750e2a 0x1c3c37582e30e36 0xcf436b87130cfe))))))) (q (q (q (q (q (q (w 0x134c0a4867885c7 0x85447e866b0956 0x178c2ad839d0916 0x229c152876d0be2) (w 0x9841a343b38eea 0xb4171802a8777 0xb8e0c9829700ca 0xd241cf81e50ecd)) (q (w 0x8f42698149068a 0x23f41d9866b0be6 0x19fc375848b042a 0xece3b685f10ab6) (w 0x100c3cf838906a9 0xda036c4c500da 0xf5c03686391082 0xecc38d84c50e2a))) (q (q (w 0x156c2f185ad1046 0x1c44032876d0c02 0xa5c36b82e30e26 0x10c46f40378326) (w 0x1b62f687c68087 0xee406b809b0435 0x2740e3409b83fa 0x132c01b81b50136)) (q (w 0x35e17286808137 0x35e06b809705f9 0x35c04dc4c90135 0x1040e340d7806e) (w 0xd34016872b0f32 0x26c01b80d7067a 0x35e0e387b08137 0xeec18f4193867a)))) (q (q (q (w 0x1dd416f85890586 0x19434080d70f1a 0xe444440d78326 0x26c262803701ae) (w 0x3340658608806f 0x26e3ac80368073 0x163206bc0cd0009 0x26c01b80d7012e)) (q (w 0x26e13185c5006f 0x154c11e890b0409 0x20340fb40d78ac6 0x79c49741938d72) (w 0xf2a0e3c4e7080e 0x235210dc41d0fa6 0x2114255826105b6 0x16ac2fe85e711ba))) (q (q (w 0xf5c27385f10bee 0xa5e24583b5080e 0x262c0e7806903f5 0x3a402380d901ba) (w 0x98c04e802c85c7 0x1ffa172c00d0f62 0xbf617280751116 0xd361a883570541)) (q (w 0xece3ce83e90855 0xd3616a83590699 0x9ac09182bb0765 0xfac23a4347868e) (w 0xd3410d43b387d2 0x86e20e82d50766 0x24d430780df105d 0x25443c1434d84e2))))) (q (q (q (q (w 0x21a4149878107b2 0x9c41a6835906ae 0xfbc20e88ef0f9a 0x21d21dcc2e505fa) (w 0x1d416688ef04e2 0xee417e83ef083a 0x496092890485fb 0x11e2172c2fd05c9)) (q (w 0x20bc47582b1020e 0xa6443441078f9a 0x48c22a886885fb 0x21641ab82fd0f9a) (w 0xf6408380448773 0xd5c39c825e820f 0x17941da43bb86b2 0x1cf439c873104ce))) (q (q (w 0x3d407780f30e6a 0x1cc420387b48807 0x1cf439c89a90e5a 0xabc475440d8e6a) (w 0x48a1a3c3470f9a 0x10ae15782bb0f9a 0x20e2135c26b0fa5 0x24c43a2446789ce)) (q (w 0x2f40fb450d8cc2 0x144e322874f0a2e 0x194a28dc0c10c11 0x19a407e8629125a) (w 0x2f4063860a81fb 0x111420384668a53 0x87c28b86630cc2 0x1782233c48b1056)))) (q (q (q (w 0x165c3e385a1052e 0xe341a384cb10ae 0xb9420e83cf020e 0x1b9442b85c4820f) (w 0x199c22286b7015a 0xf3c1a386970e9a 0x41c38c87510e92 0xecc20140ad883a)) (q (w 0xd6c1c6862f03ba 0x1b1c47583d1079e 0x139c056825b0e72 0x1072056c2e5083a) (w 0x12c2083c0ad044e 0x1abc0ee81030eee 0xf3c19a835b0c5e 0x1cd41eb840707a2))) (q (q (w 0x1cc4475821b0e5a 0x41c12d87390d8e 0xb9420e84e7015a 0x1c5c1cd8466815b) (w 0x188c06086650e9e 0x146c31441078cca 0x1adc06388208437 0xa5e32386250e86)) (q (w 0x2254313892b0c15 0x64c4078512868f 0x132429480fd0a1a 0x131431786970856) (w 0xf3c17282f9083a 0xbf43e68869066a 0x1b3a07ec41d06b6 0xb9417c80fd052e)))))) (q (q (q (q (q (w 0x107417e87cd06b6 0x15943b2861c81fb 0x774396884f0bd6 0xecc31f86a312f6) (w 0x3cc1f487390d8e 0x3f407a83e701de 0x10744de833506b6 0x1ec2056c0ad05ca)) (q (w 0x10741ba80fd8ffa 0x2b400682e50002 0x364023842c815b 0x10741ab83d08327) (w 0x132424e4297815a 0x10743d382970002 0x2b600680ad05ca 0x189214bc17f09fd))) (q (q (w 0x5fc0e34347868e 0xdd610f885e838f 0x2042201c0c70009 0x10ae07a80ef03f2) (w 0x1c1438383750e15 0x46c3f243758cae 0x12c64e2841b07fe 0x3427fc4c90001)) (q (w 0x5d43db450d85ca 0x1bec46b8909113a 0x225c18a87c50e0a 0xda414986170176) (w 0x174432b836d0c5e 0xd6400683cf0fbe 0x5d6056841d07a2 0x2b41e883590a19)))) (q (q (q (w 0x71a056c175083a 0x1d920bac0ad0586 0x2b4161817f0152 0x10741ad83cc8153) (w 0xb54083874c838f 0x1d22083c0ad083a 0x24bc4a380a908ce 0x14a4083834702fe)) (q (w 0xb0c17284e705f2 0x1e4056841d05aa 0xf64022840d0d2e 0xe3416882d50586) (w 0xaa2083c0ad083a 0x41c317806b057e 0x2502083c0ad083a 0x41c1d182a9857e))) (q (q (w 0x41e056841d0792 0x187431f80c702e9 0x21a41dd88ef0e6a 0xb5416683cd06a2) (w 0x41c20e81c7015a 0x195c45b88fa820f 0x107405482431132 0x2a600686fb0fbe)) (q (w 0x2a40bac4c70e15 0x43ee82cd03b2 0xb5444e870505ca 0x10743ef87db0c2e) (w 0x41c38480ad001a 0x23d446c40a9801a 0xd644ed8301061a 0x276c3ed83cd020f))))) (q (q (q (w 0xd6405682d505a2 0x1072121c41d0152 0x3043db430d8fee 0x227438286fb02fe) (w 0x2b420e861705aa 0x2a43ef830d0cae 0x40ba8243001a 0x2a6172800d0486)) (q (w 0x97a0bac21f052d 0xafc19542438e6a 0x3400087db0602 0x2b420e83c905ca) (w 0xa5c12e82a8852f 0x4056841d0792 0x1d9214bc2e5001a 0x11413385eb0aca))) (q (q (w 0x1b1c31f861d03ba 0x3d41f380ef01e6 0xd4443483bb0486 0xb342738297079a) (w 0x2b420e82d105aa 0x99e172800d0002 0x276c3ed81070801 0x34000826706b2)) (w 0x107416882d505ca 0x41e05484c9015a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,117660227911766),(1,1026919682631073939),(2,1196048),(5,59485062437019639940397353019881619527),(6,778327),(7,2028404386284037923462673126735878),(13,16616688715103144019930474951534026758),(14,136905372827849),(15,584378428230265306628943618204),(16,990904078744895636),(21,770094),(22,14362820694),(23,136904701657289),(24,111838108835818465202454612),(25,65289816507438526236926088),(26,972892429752672403),(27,74961887142610023899471966),(28,10201341985),(33,116010826260627),(34,1117024664487215319),(35,1384594),(36,1085492869623087313),(37,9187564041576979865757),(38,1121523315305160857),(40,3947873480190300905498),(41,5050916748228279694519476251222048),(48,2434136767347830231678982132613144),(50,74962256289190917616443486),(51,15200693644017212915800),(54,9297816592027631681568),(64,1135044010866049236),(65,14564352146),(67,12349530259),(68,2150183021712667094620374800023562),(69,4722803383716721328160),(77,74961887142624318020395102),(83,136904298651801),(84,1917023),(85,121508115734677),(86,1704031),(88,990895283725639820),(90,8117526762517462982796),(95,8855139800492855271457),(97,68915413320611903751069729),(103,1196067),(106,24830951459),(107,1059731987519132600452870570010),(108,1368210),(109,1400978),(110,1466514),(111,1859730),(112,911232676960712175905661231149),(113,14905419600110310195234),(114,15101264077),(115,1417362),(116,1482898),(123,194620672491619),(126,117660294783062),(131,16912679007),(133,127008761372854),(134,15436415143),(137,12618009843415447429145),(143,6040199215),(145,74962293209726508034818248),(146,1040455771220271273),(154,61479310120979048118855463603131711554),(155,1540281106246066198),(156,15704883371),(157,8633913996085943459883),(163,212523165492200682788326650029407069528578917757329434),(166,6715177846115918069792),(171,8265118744350733107257),(172,1121528813870096557),(173,1085489020795486384),(174,8707655931444491026493),(183,13577348635934796931113),(186,37783101309053563100700689),(197,67133518578305132504567109716080394274),(201,1117024664487215250),(202,828762948898070675),(204,1035930181158748306),(209,100066095489078),(210,940931148645387671458032295968),(212,2089335797133173826439968242941962),(216,138555176919241),(217,1540281106246066246),(226,1103507267864068296),(227,120960708714591),(230,792372905794208221731897073696),(237,11142099159290017587238),(239,11806492700365566509081),(251,4612231002364838346784),(269,85772107784216),(272,2515266397298923014271456770277404),(275,1139536065151500488),(276,9335151509361906786461),(289,1080980472493310064),(295,174242186203510611177307076387050650615840),(296,1360145915297783825),(298,9335174029561080512725),(305,12282183827),(308,846849518089057878094811643976),(309,9335079445721964536007),(310,139104932888801),(311,1010193227901060130431339872281),(315,132506252296263),(321,1135043453593067613),(322,126458401571015),(323,11806461172968749006865),(324,544987235649716256),(325,136904298659993),(326,14027128969),(329,1026942225639629000),(336,626472622171585122908642083016),(342,32040223946949318993838107),(345,1139547610225058000),(347,11585037196439035723823),(348,13651072556336153288754),(350,284361177655804617240852458975203653532041354454360098),(364,1117016417008984216),(369,16644497554),(370,1499231),(376,136351992471672),(378,112443752373287389384572978),(380,136351656902713),(382,8670996659068152242379),(385,16443400338),(391,972895731307430035),(396,75264229273503114548084790),(397,14351864145614343323654),(412,122408203798455938494070850),(416,4192710258614144095408718211193115768867061794),(422,15503917271),(423,626472924366146514227314466984),(426,1026940026482163865),(431,1540348726613663766),(434,1085492869623152793),(435,1121521666105114777),(439,76171514199764864455123160),(440,1117015867454570701),(442,940910601039015845912944279638),(444,1135044010865787060),(445,4722789852024097996817),(447,100065759141904),(449,127008023134391),(451,38689205319406831163146266),(452,76473708761179824573751496),(470,1139536064882999453),(473,16175112400),(474,14020088512500718198876),(475,508958438966288416),(476,614091105937177056826095231184),(477,8302012232500166361208),(478,12550627356),(479,131953945960560),(492,1917155),(493,1062978720112394410),(494,1441220604195176496),(513,9798164505),(522,1072111691360620170398830813226),(523,316941969902793790644660994070),(524,13282196226605859799080),(526,1835103),(532,307042983687456028022492430370),(533,136904567079064),(534,9150666051479267508390),(536,972895731106373779),(541,1139543212648169648),(547,153825742750172195952898288667683769876514),(551,2515288693821595256373964144181282),(552,1139547609419391129),(558,132506722246832),(559,76171219020335037466517712),(584,13429788193594314154028),(585,4722830405312002261039),(587,13724936103172250435636),(590,9150639026582163423384),(591,8560329705972183736487),(600,76171514199766513923932342),(607,1121523865061097589),(609,14020088509750865256508),(621,96723215973956398866620448),(623,139104395927753),(624,138544975421456),(625,9335174027911947329752),(628,28455207006),(639,129206979051606),(640,1666400589724663858),(641,14942159955973048975366),(642,14315123789751604543522),(643,15089887040847405711394),(644,38689574254271261716135983),(645,3449143),(647,2842939),(648,3547451),(650,3514641),(651,1135039057962598461),(652,3186967),(654,8486511180284925698087),(655,3186971),(657,123159664664662),(658,3514653),(659,2271889873848535090615370251567138),(660,10469253145),(661,14794739135668052885538),(662,487304290122605574901487157182466651111458),(663,28992077918),(664,229255959691314),(665,1044962122311057576),(666,1396148323836420118),(667,136349642858551),(668,4746653367379271061052676632870959),(669,576512432504389670),(670,3547439),(671,4722789854223926640666),(672,3383607),(673,19940691831599649017217128282678812719),(674,8412728724089906725062),(675,1693423836756484184),(676,12550643862),(677,3547447),(678,3350841),(679,3383611),(680,11806479189566281744401),(682,13208332681418425950255),(683,1121528813870317752),(684,1196099),(688,792357796324418884868403224608),(690,3547457),(691,4722789852024635015190),(693,3187043),(694,3187015),(695,14942313105852063088706),(696,15052993570294320398402),(697,2535548817784198423396314847182882),(698,4722789847626051567654),(699,72846340947973834312122568),(700,32040223946946570214768650),(701,98967590600720),(702,1117021362931564587),(703,3187027),(704,1196133),(705,4464621024276342235168),(706,3383639),(707,132506252288153),(708,3514711),(710,10469777441),(711,563003285842878538),(712,8458081755156015613655483637522514),(713,9298244509318241714379),(714,3514715),(715,15436234854),(717,136901546647641),(718,1400676665629884486),(719,3514721),(720,16107323504),(722,10470178844),(726,3449191),(727,1139536065151566024),(728,13318999609771288756258),(731,3416427),(732,35062833747485956266975279),(733,3481963),(735,13614057440758265421832),(738,16644194424),(740,138554572284028),(741,9150404814659709632569),(742,1121521666642092241),(743,11142297321521979711530),(744,1121521666642124957),(745,436900844861259805),(746,117570471193480834744139782),(747,563001634427650090),(752,15704670314),(755,3449209),(756,1121528813870309581),(758,563003285842886688),(759,837770698043064486),(761,563016480183779388),(762,13960298567),(765,576512433376854048),(766,3383667),(767,4722929496601989464156),(768,28186771550),(769,11585118278274758623261),(770,104575551798932480008347677),(771,37783396497502685851615326),(774,11806492700365767835677),(790,10201743384),(806,13577348635934797389872),(807,2535600816102142132265419658395682),(821,1441220608355901472),(822,14315123789751940145186),(824,100065826258998),(826,12483444794),(828,2454431560583041301546289728946210),(830,963869287847886934),(832,1196122),(834,15033581664),(836,126457998663827),(837,116561924391058),(839,4612194984015461744688),(841,1950117466483327023),(843,1026944424931295389),(847,1135006073687965820),(852,14905419600110645796898),(853,819708464736944157),(854,13651032017342168522807),(856,13651612981694099316791),(857,1666400589724794962),(858,1121528814071767238),(874,9150593984536695742522),(937,13429788191944845393964),(938,925745),(939,196819561537603),(941,125359158403281),(942,9150621011629736509529),(943,563001633689305117),(945,3088705),(948,1085494518957400233),(949,13872496542763753201752),(950,27717009502),(951,132506453704913),(952,4722911482202540408888),(954,4722803383716452892704),(956,3481959),(957,4722848424660931493926),(958,4464634545523806421080),(959,15200693644017212915768),(960,129206576586950),(962,128656820764870),(963,777520038636113978410867761199),(964,1441214006924009504),(965,1080949679992873053),(966,28723642462),(967,122407096840672632358789126),(968,1080949679992578107),(969,100617260548135),(970,123151745163311),(971,1360145915297792047),(972,7748470262960195641433),(973,1396182408629731366),(976,2629947),(977,75264524660127665212891353),(978,1121523864993988761),(979,123709018415257),(981,16175079640),(982,14429667481),(983,1058472370632261837),(984,14362493014),(985,132506252411081),(988,3416379),(989,123157785616442),(990,16913268865),(991,15033442394),(992,837768498281513018),(993,316950433268988321034756644893),(995,16912629884),(996,9335174030110903369933),(997,139103523578072),(998,127008023118026),(999,1026919682966642856),(1000,139103523578009),(1001,1139536065151606984),(1002,3481903),(1003,13208350699117684908079),(1004,12282159128),(1005,125359426797777),(1008,102816552280118),(1009,2629943),(1011,3449175),(1012,15089999657227509891106),(1013,12215009334),(1014,136905572950073),(1015,7626800101776549144912080545464376),(1016,1117010367546572857),(1017,1396148323769171990),(1018,3416445),(1020,14315123807345938333762),(1021,10336018579),(1022,12550611091),(1024,12550627418),(1025,9150639005135377129515),(1026,9335174030110500782264),(1027,16644833409),(1028,262474119589653374185372729350),(1029,138548934582331),(1032,16711983288),(1034,132505715417264),(1035,3481969),(1036,1085497266528559277),(1037,138553498763357),(1038,12282183833),(1039,11806492698715896414225),(1041,3449203),(1042,1711436585998450748),(1043,12416589996),(1044,14429642776),(1046,1035927975893524519),(1047,127008761372838),(1048,10537320595),(1049,4722911475605470642232),(1050,614091105752709613889171071176),(1051,1134992874514653275),(1053,1855553419247812640),(1054,123155704971322),(1055,119311374639250),(1057,2170465435547780508135207559380998),(1059,3416435),(1060,1080966169043017775),(1061,123155772489821),(1062,11806492734450561318944),(1064,1666385743700254775),(1065,136355885293748),(1066,15369437304),(1067,14429937811),(1068,132506252443864),(1069,1966129),(1070,16106528815),(1072,940909693458729988909940834361),(1073,13577366650333239574576),(1074,123709555384531),(1075,8855491099955487432747),(1076,1026944424662982860),(1077,1080947480969617441),(1078,1121521666642092236),(1079,1026944424528707788),(1080,98967590600794),(1081,136351858401432),(1084,100616455241875),(1085,136903694680169),(1086,14832787602),(1087,1085495067505270953),(1088,12349530278),(1091,126456119574678),(1094,15436538003),(1095,14429905042),(1096,9298122867041077305433),(1097,15100256345),(1101,126458066002103),(1103,106389641527148872540094481),(1104,136905573990569),(1105,14429642842),(1106,563016480183746616),(1107,4722803383716721393696),(1108,4722789871818260496410),(1109,563003285842837578),(1110,1441220603993653277),(1112,1396148323836420134),(1113,13356005721448725102666),(1114,1121528813870252208),(1115,1026944424662892697),(1116,132505110650929),(1117,931027632500442595834974175257),(1118,127008023134358),(1119,15436488871),(1120,27918336094),(1121,38690238350587407785787421),(1122,123616539322239865447612450),(1123,15200693646216236204092),(1124,9187577559523492823249),(1125,4722789854223926706202),(1126,4722789853673566847002),(1127,1135030815652741276),(1128,436900847076179993),(1129,6510297121),(1131,1035945575999684808),(1133,1035929081647349928),(1134,13208413754460270772294),(1136,1121523315976634537),(1138,1121523315976364201),(1139,5111781310923741751129993231663160),(1140,1121530463808970968),(1144,11806425144171730042905),(1145,15101239504),(1147,1121528814205984976),(1148,15369633904),(1150,563001634427633696),(1152,72846488431799447536992288),(1153,98967590600750),(1155,145657470096019569166547312004427082432546),(1157,100615380738099),(1160,8486340044604436807848),(1161,7708172398800220013483082117505053),(1162,136905372803239),(1163,12282159190),(1164,72544183090806216125177899),(1165,8634112172072069857480),(1166,1035927977034801206),(1167,1008905284121591904),(1168,114852675792873177769017395),(1169,1040450825363832978),(1171,1261591),(1172,221207),(1177,118761685926041),(1179,203424885522482),(1180,111225787599529899735777297),(1182,1121528813870399654),(1183,14228807831),(1184,118761685942470),(1185,38690238436166247341867100),(1188,1855553418979311648),(1189,101167351947411),(1190,1085492869623152852),(1191,11806479223655571611689),(1192,1085492869623152855),(1194,1121521666105204940),(1195,125359426830493),(1196,1135044011470029001),(1197,8892389116998885998797),(1198,11806492736649853075488),(1199,1441220604195110944),(1200,1139547610493149365),(1201,576524530555273298),(1203,1612416766616059942),(1204,1121523865061089449),(1205,9335174030111171870889),(1206,11879669928),(1207,1121521666642018461),(1208,10268893274),(1209,1228827),(1211,213862125977699),(1212,1026944424662507673),(1213,127558852821207),(1214,1121528814205984944),(1215,1035947225669828810),(1216,8855401009271242760281),(1217,8634112175920763240648),(1218,436900844592824345),(1219,14429692051),(1220,9150548933144977547322),(1221,12349530258),(1222,1117015867252736089),(1223,15704924331),(1224,1008925627905581208),(1225,14832787611),(1226,1612347497450889254),(1227,1121521666642018508),(1228,103916131229846),(1229,16175112368),(1230,12282208403),(1231,7896044216647773003834),(1232,297137347494716228791800496162),(1233,12765583798204147130397),(1234,1135024761962668118),(1235,8412728729038313152669),(1237,9298276004824792498293),(1238,124806650757288),(1239,1026919682631073959),(1241,1116978477884440669),(1242,113643749955257346237980728),(1243,106390084321065885076029457),(1244,12618117932005862875158),(1245,1139536065151606999),(1247,810742502202212376),(1248,1053941280395296874),(1249,14429913271),(1250,9187564043226314096808),(1251,1507511),(1253,1035926881885814886),(1254,9335137999114659856584),(1255,9150620988537844391975),(1256,233104854622302),(1257,11806492730052850343968),(1258,11437247068317056942099),(1259,837755300987248698),(1260,134705208270977),(1261,16711983320),(1262,91282533493058972573630511),(1263,96723363782084074471358512),(1264,16644964481),(1265,122408351372412926619615298),(1267,123315045737123898500644930),(1268,10537345171),(1269,238047489024042),(1270,1134990677102207000),(1271,9298167937122211668057),(1272,1914089222441812010),(1273,1134969235014656081),(1274,1121530463808970936),(1275,1121530462734844057),(1276,2329668603827925542803029412029136331589442111276283396130),(1278,1026944424662933657),(1280,83572682596409),(1281,1121528813669064924),(1283,4722789854223926747162),(1284,1445688469694636058),(1285,38689205319406831364472861),(1286,4612194976866287083552),(1289,891425031574052344718489354278),(1290,117653515935791),(1292,9335174032310597877969),(1293,503638508511075218679651362702857299361826)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521636,get4 s2521636 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521636 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xafc1968993038d 0x2b41ad806b0172 0xb9427f841d020e 0x2022006c00d0152) (w 0x131400640ad8496 0x14a410d400d8152 0x18cc05e86528153 0x71e006876c820f)) (q (w 0x86e27984eb0e9d 0x99e27584ed0e99 0x1c8c14bc0cd0c41 0x18ec063861a8553) (w 0x40c29d40398072 0xad441a42e5801a 0xc362138968856b 0x186218ac1e10a09))) (q (q (w 0x5cc11d432d8182 0xe8e1ab87d2868f 0xf2627884f70ea1 0x100630f81030c21) (w 0x1b32206c4f10b91 0x22a220ec7410206 0x109c23a4467801a 0xc7e006831e89cf)) (q (w 0xf0a1e3c00d078d 0x341c243c3801a 0xf1600683c4870b 0xc8a1e0c00d0781) (w 0x341904323801a 0xe2e006838a8643 0x229a286c00d0ebd 0x3444f4513801a)))) (q (q (q (w 0x14a600688a48a37 0x1f0a29dc00d0acd 0x343b84553801a 0x159e00686068ac7) (w 0x1802297c00d0a5d 0x344604569801a 0x1726006878c8b57 0x2332274c00d09d1)) (q (w 0x3448945e5801a 0x14e00680528bd7 0x9a2015c00d0055 0x3447e4269801a) (w 0x181e00687748c03 0x18122ebc00d0bad 0x343bd4605801a 0x18be00689628c1f))) (q (q (w 0x261233fc00d11a1 0x34045469b801a 0x1a8e006877c8117 0x17ca2ffc00d0bfd) (w 0x3446545f3801a 0xa2600682888d5f 0x142235bc00d13a1 0x343474509801a)) (q (w 0x1ae60068a0c8d1f 0x282a2fdc00d0bf5 0x342ba46eb801a 0x124e00684928aeb) (w 0x14fa1c3c00d070d 0x342e9453f801a 0x160e00685828ba7 0x281a1dbc00d076d))))) (q (q (q (q (w 0x34473470f801a 0x1cb600689428e57 0x230a3acc00d1065 0x341af475f801a) (w 0x1646006859086bf 0xdea01bc00d006d 0x34032437b801a 0x36006809a80cb)) (q (w 0x26e15d88f711ad 0x181215dc4f10e79 0x1816103850f8a1e 0x226a3b0c2d70f91) (w 0x1d9603a832f0602 0x11aa039c073061d 0x16642e383c50556 0x4440b042ab858a))) (q (q (w 0x141c3f481a4858b 0x116c40c41a593ce 0x1d9e24c88e8861f 0x55647b81551169) (w 0x1d4a3b6c45712f9 0x26823b8c13112be 0x14f40e647738232 0x83c11d41cd8aca)) (q (w 0x4bc28180e303a6 0x58c07d81010252 0x1dd62b2853d02ca 0x2161e680ab0109) (w 0x1792055c7f50b55 0x87c4e947778262 0x97c18484ba8ef7 0x108c1ff802f023a)))) (q (q (q (w 0x1df60a285068847 0x90411e810f0fd1 0x1e3616a81548f07 0xe2a3cec2df08cd) (w 0x1e8c474438b85be 0xabc04d479f8836 0xd8c1b48359129a 0xaec1e4886d05ae)) (q (w 0x10343d587bd081a 0x594015409b8f7a 0xb5e27e891e8577 0x14e2058c3af0161) (w 0x21c42b86c303ae 0xcc27e863b01ce 0xc3c0a984c50162 0x97c00882d70056))) (q (q (w 0x1dbc212842713b2 0x276c2608557097a 0x460b4809b100a 0xb5442c83b31375) (w 0x2162019c09b100e 0xb5a043c9db1376 0x2c622d84b913b2 0xebe04d801d084a)) (q (w 0x13f411c82130cb5 0xcc41380108473 0x1d9427e85388793 0x1394263802b098a) (w 0x7440b483c9061e 0x116423a84b50bd2 0x21c09083af04be 0x444ed876f0136)))))) (q (q (q (q (q (w 0x10944e640118066 0x1dbc008847b08f2 0x4604d803313b6 0x48627e84fb0e49) (w 0x1f6c1e5826b1281 0x444f089db0242 0x1f2c09040118136 0x26a135c09b04ba)) (q (w 0x1e5429c43af898a 0x1d40e8802b09fa 0xc3c11182bf0662 0x228404381ad05ae) (w 0x1d9c1d78499097a 0x26c008826b0066 0x1c8c2a186c28447 0xafe38e86ed0e42))) (q (q (w 0x3a416b43c989fa 0xb9c18084e508b6 0xcc24c88a1010e 0x14d2206c09b04d6) (w 0x1c8c36183d70b3a 0x1eea29cc4fd0e42 0x101404d8539098e 0x15425e81d10972)) (q (w 0xcbc195826100ea 0x1d9c1d78223081a 0x9ac01980870932 0x602008c09b0022) (w 0x12dc4e14033861e 0x4841a9876f08ea 0x3cc16b408786b2 0x142111c0f501de)))) (q (q (q (w 0x116423c81690466 0x1c8a028c09b0242 0x234028823389fa 0xabc16083270172) (w 0x60418784e50792 0x12cc21380870056 0x11642f4847908ea 0x128404d89550ede)) (q (w 0x88c090846106a6 0x26a028c01106b2 0x13140284087898e 0x26c1ac80870f76) (w 0x214c27240518022 0x107c0c080f1061e 0x97c22c847908ea 0xd5c1d982a10fa6))) (q (q (w 0x201c4f082d506a2 0x4604d801100a2 0x1464f087ab100d 0x1812121c4fb0485) (w 0x196c16f8213011e 0x13f4390426b89fa 0x1164212891a8543 0xc9e45a847908f6)) (q (w 0x1eba1a9c3d10241 0x743b7825f11ee 0xecc16a8222881b 0x14e623984b8883f) (w 0x8e2135c13104d5 0x4c43ca82070f42 0x196c060808f0056 0xb5c11484fd0c36))))) (q (q (q (q (w 0x1eec25e81d1035a 0x1efc23b8087084e 0xb3c12f84990a72 0x14420f82d30136) (w 0x232410682d50466 0xb4c167825f0932 0x81e04d8051083e 0x1eec1c683ad04d5)) (q (w 0x1264464808709ca 0xb4c04d82cf04be 0xac16a8233083e 0x1efc0088523040e) (w 0x26c262805105aa 0x8a6213887e840f 0xb5a11cc43b064d 0x9ae04d830f035a))) (q (q (w 0x12d427284c51305 0x8e4212841b08e2 0xc9c0588474864f 0x8a404d801104d6) (w 0x138a058c051040e 0x21643e9801d084a 0x26c028841f0162 0x8a627e86c28163)) (q (w 0x16e2135c4710981 0x1b0c0ea81d30852 0x24441e484fd0d06 0x126c16b813d0056) (w 0x131c25e87bb0912 0xabc1e582330542 0x109c262829b053a 0x7447b847511ae)))) (q (q (q (w 0x81c11c80b104d6 0x4404d84cd08c2 0xd4c00ec0510942 0x9743e5809a80a3) (w 0x14416882cd0486 0x48200ec01d0242 0x26c26f89e106d2 0x89c04d4051803a)) (q (w 0x201c16a841f00a2 0x235c3b0825e8163 0x27d2103c2d506c6 0x116412f8309104e) (w 0x235c11c88f702aa 0x74028841f0162 0x8a2113c09b0022 0x131c0f687bb1162))) (q (q (w 0x1392114c1d10136 0x8a416b845b02b2 0x6cc07c858b0a96 0x9841ec842307fe) (w 0xcd420d89f50d6a 0x1d6c3df80110a46 0xc2404d82cf098a 0x8a600e841f0ede)) (q (w 0xf24119c1d70d85 0x13f431d802b1222 0x5443dd8477096e 0x3ac22d84e5010e) (w 0x1284230809b01e2 0xafa135c01d0612 0x18ec01588db0466 0x21c0d587bb09fa))))))) (q (q (q (q (q (q (w 0x109c23782d709ca 0x1284230809b0976 0x7c40f682d6810f 0x131c3dd802b0792) (w 0x1184135808703a2 0xd9c262875b0942 0x8a43b78309059e 0x14420f8207044e)) (q (w 0x2c404d8011003a 0x2c61668242810f 0x96c15941ab8242 0x4841b181ab0486) (w 0x7404d808713c2 0x27ac2de408780a2 0xcc27241ab887a 0x8e423a84b3084e))) (q (q (w 0x4404d82cf08b2 0xe2414d4011803a 0x26c4f08739075e 0xce27b808700a2) (w 0x21b402882930021 0x7c60438033003a 0x216c0d584c710cd 0x1d1c1eb87470056)) (q (w 0x26c1d781f10e82 0x23e427d80870522 0xb5405841ab89f6 0x741b181ab0163) (w 0xa6a0d5c03300a2 0x88c14983af0022 0x7401981ab0242 0xa6a008c08700a2)))) (q (q (q (w 0x8a426288f708b2 0x21c04d88070242 0xb5447940118022 0x4400e836313c2) (w 0x4861e780108067 0xcc00880510161 0xe9c1d982428163 0x2c4090809b0526)) (q (w 0x14404380110066 0x25541424011803a 0xeac1e6401d8f0a 0x1463d985ae8067) (w 0x21e470896b07b1 0x1a2a04dc8c909c9 0x26b40018459005e 0x126c3b7815511ee))) (q (q (w 0x23a43b3808707da 0x2c60e38948805f 0x48623a84d90971 0x10dc13082910581) (w 0x16ac2d685b707e6 0x27044e583d70ad2 0x44221845b08a6 0x6ae0908427080a)) (q (w 0x32c0f8c7cb123d 0x7440f98241137e 0xfd408183191316 0x71c2b4855b0b5a) (w 0xc20280111206 0xc26285e107ae 0x32e23083b3084e 0x272a0f8c0cd03e1))))) (q (q (q (q (w 0x5a409084270196 0x39c065c1ab08f2 0x1a242188326840f 0x11e445f84c70bde) (w 0x1b7c24986ba8447 0x13a43ea822793ba 0x48410382230056 0x5a4065830f098a)) (q (w 0x131c00881ab08f2 0x6ae16f83848197 0x8e418882e701d1 0x97c23881af09ba) (w 0x12f41d9842508b2 0x6be09080cb0936 0x109c0d7818108f1 0xbc09080cb01e2))) (q (q (w 0x1b64306865a8197 0x26a078c08b0022 0xb4c3b783ad0932 0x6be0e3883a8243) (w 0xfb450c42078022 0xeb4061808a8447 0x22a114c011123e 0x7c41bd42338022)) (q (w 0x39c0088003000a 0x6b40fc80350007 0x7d401c403583a2 0x3c41c6801f0452) (w 0xd404d8121071a 0x12f4450847303a2 0x88c2ad88c90972 0xb541618011038e)))) (q (q (q (w 0x276c26282cf05a6 0xa00fc02b098e 0x22340cc400380de 0x131c0158003006b) (w 0x7b40e8830d13b6 0x32c111801f097a 0x31c1bd4003805e 0x11b40e385c6803f)) (q (w 0x26e16f8268805f 0x2c2078c5890645 0x14c42d541ad82e6 0x7e600885fa83e3) (w 0xd92114c0990059 0x18da121c5870d2e 0x185c01680c701fa 0x3f440e800084d3))) (q (q (w 0xe4c1e140fd8452 0x9ae07e86368453 0x231a142c5bb09d1 0xa8622284ed038e) (w 0x124a137c26f0789 0x131c00042bf8022 0x195c0eb826a85a7 0x1afc134850d0162)) (q (w 0xb5e16583c484d7 0x71a0d6c4fb0359 0x21ec234430f8022 0x12f424484d3045e) (w 0x4427f8705088a 0x17c42e387f103a2 0x1bea188c70b061e 0xcd41b686fd0452)))))) (q (q (q (q (q (w 0x44134870b0622 0x1afc0eb86370fe2 0x4263830f0b32 0x70402a85488623) (w 0x14bc456854b0cae 0xb4c38581c70ab6 0x1afc13480110622 0xe841ba43118002)) (q (w 0x19fa18cc6570e16 0xd2c1e3426f84de 0x5fc49c4323858e 0x9bc19181a4864f) (w 0x1a6c3c1817d02f2 0x111407e863703ae 0x1bfc169870b0632 0x1afc13486e90cf6))) (q (q (w 0x10bc008831108c2 0x3f62f885990ab6 0x87c161896f0cad 0x90411f88630fe2) (w 0x9a4385861702fe 0x171c2ad80110e02 0x426380fd0dfa 0x7e207ec011038e)) (q (w 0x13fc3824179841a 0x45c29340fd81fa 0x1fc40e3877e834b 0x6dc509426f8942) (w 0xb4e26483d8836f 0x9aa188c1dd0ac5 0x1c22135c47b02d2 0x195c1128121050e)))) (q (q (q (w 0x9a41c983950e16 0xb5437e86170e02 0x181c2ad86fb066a 0x9a400081c70116) (w 0x1bf416186a70d7e 0x48607e870705aa 0x1c1a112c9a504dd 0x1c2c09080fd04d6)) (q (w 0x32c1b3863684d7 0xa24058870903ae 0x1afc134826b08b2 0x11ec0b484750e02) (w 0x32e09080fd0e0e 0x101400084c70449 0x1c1c065841b0e12 0x71c2f1400181fa))) (q (q (w 0x1a9c24986be8197 0x1a9c0008703142a 0x2ac26b40018022 0x59c48c88488157) (w 0x49c1ed40fd82ca 0xcdc19d85708243 0x156c2f188ba824f 0x9ae09b86c0844b)) (q (w 0x14fa137c0110a25 0x7e218cc08f0426 0x56c1e743238426 0x486148812082b7) (w 0x17221a5c48b0aa5 0xd8e2c483538022 0x9ba1b2c0110ad1 0x85405543758d56))))) (q (q (q (q (w 0xe1624585fe8157 0x8f40bb817b0629 0xda41e84177847e 0xa16142843c82f7) (w 0x14d218ac1d90dc9 0xa121b4c55b0a82 0xeb609883a78022 0x16aa1d7c6ad0e19)) (q (w 0x107e42383c98022 0x1792211c0110a11 0x5cc0b04425831a 0x14d43f1895c82c3) (w 0x103622a840c8863 0x218a21dc33f0c11 0x173412a445382e6 0x260439242558fb6))) (q (q (w 0x11ee42d85fa88df 0x12f2249c1730e9d 0x182a041c0830606 0x9f43b94303843e) (w 0x4f609e87c08937 0xc2440a804906e5 0x266c4fa8557116a 0xc2604787188093)) (q (w 0x1f2c1e784df0fa5 0x1daa259c2d50766 0xcf41e144b5867a 0x12ee12c895a896f) (w 0x5ea1ddc3510775 0x7ac0ca417b85a2 0x7ae278895c832b 0xb5a26bc4fb13a5)))) (q (q (q (w 0x13bc11442d789f2 0xde27a80368453 0xaaa26cc4fb0ef5 0x13ac1a542ab89f2) (w 0x117e1d9845e8697 0xee2091c3b30245 0x94c15a43b385aa 0x2260698088856b)) (q (w 0x10c20d2c3e10349 0x13b439643b989e2 0x1376277875e8863 0x1caa271c1430ee1) (w 0x8bc15e421b8436 0x8fe008823e857b 0xad201bc4a1006d 0x13ac1c242b584b6))) (q (q (w 0x2ae27880aa870b 0x86a0f6c1ed069d 0x5ac0d2421b8942 0x22441c98638834b) (w 0xc4c1e383c5067e 0x18cc0f386e4869f 0xc5618a86ba89db 0x13be36681d90e99)) (q (w 0x1b9a278c1d903d5 0x13d64058653043e 0xf2a14fc29f0af1 0x1e7c3d1817b038a) (w 0x5ee20d82d50976 0x716183875b0aed 0x163432d80c10c35 0x12ee22a84e6860f)))))))) (q (q (q (q (q (q (q (w 0x80c00a813f0111 0x9ec0a34089840a 0x106c0e2836e827f 0xdbe0f989f6828f) (w 0x139e365884d0e91 0x1a6437b84470e91 0xf84203840b0812 0x2c2223c46d08d6)) (q (w 0x197c3e944f78022 0xd0c11244f98756 0x13ee0eb8638844b 0xfca176c03d05d9) (w 0x304312400b8016 0x19b40ed850489fb 0x27520edc1d303aa 0x4441fa44ff80b6))) (q (q (w 0x96420641118232 0xa042df846c881b 0xf5c36f427f84fe 0x247436542818dc2) (w 0x144e09885ce8a13 0x2712291c0110a5d 0x46e49e897d0236 0x1982293c2d510b9)) (q (w 0x2c2298c745043e 0x1ae439440b190b6 0x1d3a29cc6d90e4a 0x162419045438bae) (w 0x8f40b4815c8643 0x253c1a0415d8482 0x22c23280aa8683 0xbdc268408b8c02)))) (q (q (q (w 0x1fa42b884950ac6 0x71c2f8855b0476 0x71c2e384690822 0x79425489f888cb) (w 0x118c1c2449583c2 0xf060e385990782 0x197423187e909a5 0x1df2231c1190c96)) (q (w 0x12a6269846b0342 0x1134327819b0315 0x278c23184a9088a 0x12ac08c841113ce) (w 0x1954325865d0d46 0x178c2e3839d0916 0x15a441181c70be2 0xd2424a419b89e6))) (q (q (w 0x71c2e385f10336 0x13cc32a864b0cba 0x199a0cdc39d0916 0x1fa415044638a52) (w 0x15a4411803101ee 0x178c25689b50826 0x1fe42d3857f038e 0xcf41a489e713c6)) (q (w 0xe741cf819b08c6 0x1954325865d106e 0x199c24584cd09e6 0x6740c540318cb6) (w 0x12b44da84130c9e 0x1254226848b09e6 0x17c4411844b0ade 0x15a42f983850b8e))))) (q (q (q (q (w 0x1954325865d038e 0x62e245843109e6 0xd141a481c70bc6 0xc432d866709e6) (w 0x71c1e080668337 0x13cc32d80310336 0x1962018c6670916 0x16a407b862f05ba)) (q (w 0x684226864f0a0e 0x192c32e85f3070a 0x122c21884f30caa 0x13cc25784ab0232) (w 0x13cc065848b0d46 0x8bc23640678cce 0x13cc208827b095a 0x62c17788ce8197))) (q (q (w 0x17cc2e385e30196 0x13cc0338335038e 0xc4333848b099a 0xe5c1cc857080cf) (w 0x104420987e90cb2 0x192c32e84cf0ace 0xe5c32740cb8caa 0x14a425581e10cb2)) (q (w 0x32c26983cd066a 0x178c1c686550c96 0x19c27981c70be2 0xc6333848b0062) (w 0x19e1e789fd0799 0x12065c0970b89 0x32603888290192 0x4664d789ad1279)))) (q (q (q (w 0x62e3e386b90b41 0x111421c847d0bad 0x85415086b70b76 0x66c13e89068337) (w 0x1a3c23481d5054a 0x159435b881707ba 0x85415082fb0a5e 0x1a643aa84450156)) (q (w 0x118413387370dee 0x1aba0cdc6e50e92 0x74c0c281bf1252 0x99c297854b0336) (w 0x616372821508c2 0x1eaa0cdc3090ccd 0xa9c227415b82b6 0x99e0ee81c0833b))) (q (q (w 0x1baa150c1f30395 0xb343c042ef818a 0xbee20d845c859b 0x6be00884a5035d) (w 0x59a184c85d0f2d 0x20920b3c52f0a7a 0x1a8a050c0a30142 0x190432384c513da)) (q (w 0x21a419a82990f9a 0x2372051c3590c7e 0x13cc27487790bea 0x191c1a8863f0fb6) (w 0x50433c434586b2 0x12ac26984390342 0xbcc2f185f10b76 0xe1431781c709d2)))))) (q (q (q (q (q (w 0x110c24584eb0a52 0x18ac1c481230c92 0x191c14e863f0c6a 0xaa091c64107ae) (w 0x50c13a844702be 0xa141fa88dd086e 0x171c3bc85bb0016 0x13a4247848d0522)) (q (w 0x101c3518345038e 0xf5c091864509e6 0xcd4189863d0c82 0xa741ac864706ae) (w 0xd4431f87db10d2 0x2544022400b8c86 0x1f34157835907b2 0x21a41a887db0016))) (q (q (w 0xad41d9400b8c7e 0x48c05186448247 0x1f6c00582990f9a 0xd4431f886906b2) (w 0x28e41480b88017 0x28c3168041065d 0x7aa051c00b1052 0x15d2091c21510c2)) (q (w 0x1fe20a1c53f046a 0x1e1a142c38f0722 0x1b32157c235046e 0x2542179c64500b2) (w 0x1eaa028c0510746 0xb540ad4313866a 0xd2624f83fe868b 0x24821a8c8231435)))) (q (q (q (w 0x71c35784670be2 0x441a341c78022 0xbe008802e868f 0x122c317435782e6) (w 0x17fa1c2c01105be 0xe6600883990896 0x4540c681d30111 0xe764b384c08113)) (q (w 0x8ea120c0110481 0x441e3423b8022 0xe8e00883c2873f 0x12b21d9c0110955) (w 0x4423543c18022 0xf1e00884688787 0xf121fac01109a5 0x4426a43c58022))) (q (q (w 0x8f6008823c8823 0x14ea218c01108d9 0x442b144478022 0x113600884e88897) (w 0x77a227c0110bd5 0x4412741df8022 0x11760088606849f 0x18ba231c0110c1d)) (q (w 0x4435744698022 0x38600880e088d7 0x151a236c0110ae9 0x4440f447d8022) (w 0xe1e0088386892b 0x105a24fc0110a7d 0x443f744178022 0x12ae008870e8953))))) (q (q (q (q (w 0x1642256c0110eb1 0x441bd44af8022 0x196008806486f7 0x3206bc01101ad) (w 0x44172400d8022 0x119e008846685cb 0x732267c0110f39 0x443ba41cd8022)) (q (w 0x89e008822689a3 0x109200fc011003d 0x4430644258022 0x135600884da89a7) (w 0x12da0bbc01102ed 0x441a744b78022 0x7c600881f0869f 0x11ea26dc0110ac1))) (q (q (w 0x4418c447b8022 0x13a600887768633 0x9fa188c0110621 0x44273427f8022) (w 0x2c600880b089cf 0x1192045c0110115 0x440ae44658022 0xbbe00882ee82bb)) (q (w 0x48a0b3c01102cd 0x440a141238022 0x50e3aa82ba8023 0x58215dc7910dc5) (w 0x1b5c38b87150262 0x13ce187855a89d7 0x14be05c8097060d 0x8ca29dc50b06c9)))) (q (q (q (w 0x75c103453f8726 0x154e29d81c28a8f 0x22c2287c50f0c05 0xbe427b453b8a76) (w 0x158e0c684468ac3 0x159e22683d713e1 0x15a637084630dbd 0x62415b81a703e1)) (q (w 0x199a15bc5230a22 0x58a2bac7271346 0xac098871702e6 0x1b5c291853d0e2a) (w 0xaa2bbc4c5098e 0xf1a275c0f909d6 0x1e5a24dc3c30936 0x15e6291853d02e6))) (q (q (w 0x3b40f6457f8056 0x1b7c3eb86ba83db 0x634274458d8dc2 0x1b4417c85288b23) (w 0x23c267459d8d9e 0x16be10f85f28b57 0x18421bac33506e9 0x215c3f545b98176)) (q (w 0x194406283748b7b 0xbe42dc820686eb 0x1b0c1ac835b0146 0x1aec328821306ea) (w 0x30430845b98b7a 0xe2c00c85d48b7b 0x23c18c817708d6 0x1654187855b0426))))))) (q (q (q (q (q (q (w 0x131c35d417786a6 0xdb4367861102ee 0x16f435e866f0d8a 0x16240d981370012) (w 0x1b04000833506a6 0x19442dc83750d86 0x1ec00d80a482ef 0x23c26981df03c6)) (q (w 0x1b1426386bb0426 0x14842ad86bd0cde 0x6cc00485bd061e 0x5dc31880570ca2) (w 0x1b041a98589026e 0x18442dc8001066a 0x162419a826a8037 0x15e2dc800106a6))) (q (q (w 0x1b041cd8973099d 0x1b44328805700aa 0x6e2dc80010036 0x15e00d86c712f1) (w 0x96418581a30041 0xd8c09b407b8036 0xf3c03d87da814b 0x25bc2ce407b8d8e)) (q (w 0x15c03d875b0756 0x6e00d83350d8e 0x15c410888c509ed 0x123424781af094a) (w 0x1ee279823a80af 0xf320bbc5bd0ca1 0x184406686c30036 0x1a5c16887a68347)))) (q (q (q (w 0x5dc36380cd0d86 0x18420bbc1a30c22 0x5de0bb8631018e 0x68e00d86c712ad) (w 0x6be4b785cd12ad 0x199a0efc57d0405 0x30400241e389fa 0x9ae27c84e48477)) (q (w 0x7c2075c0eb1389 0x1a4c29142d185be 0x16d40db82f486eb 0x75429585070bb6) (w 0x5b429641b783a6 0x123e0388684891b 0xcd40bb82c308b9 0x53227cc01b0d86))) (q (q (w 0x6c361833502ee 0x106c1ec8348829b 0x1b4427c84c5116a 0xb2c30844fd829a) (w 0x1b0c22e84fd0d9a 0x13f60bb83350036 0x13f426286c70039 0x13e627c814d0da2)) (q (w 0xfbc04d810b0001 0x1af436282850ada 0x9bc1b287e707b2 0x5dc19a801b0d86) (w 0x644048820889fb 0x1464071805f025a 0x9d436582850ade 0x2940d984c50012))))) (q (q (q (q (w 0x7940f083550002 0x19bc36282f903ce 0xe3c22e86c70d7a 0x1ee41b287e70722) (w 0x131c35d86cf0792 0x9bc27c85ed0da2 0x5dc19a801b0d86 0x9f402b412d8d82)) (q (w 0x1b1409684ad0896 0xe4422e86bd0cde 0x1b4426386bb0d9e 0x1b0c13784f90bda) (w 0x1b040bb83350036 0x11ac0d3849680af 0x17c0c88091090a 0x15bc3fc85dd0a32))) (q (q (w 0x6cc1c7800904ea 0x117413780a505be 0x1b041b288230fce 0x128403c84c70d76) (w 0xcd4000837106e6 0x1b0c0bb86bd0d8a 0xa7412c82530036 0x13f202fc0570da2)) (q (w 0xb243668389098a 0xcd422e86110596 0x6c36186c702ee 0x4d203cc05704a6) (w 0xb241c7882306fa 0x11741378365074e 0x5dc35e86c50a12 0xf6409d810b0d96)))) (q (q (q (w 0x1b4414e84c50d42 0x1e419a86110942 0x15c368805f0d82 0x1b44263801b0d86) (w 0x24c212401b829a 0x17e02c853480af 0x1a1203cc1f50f81 0x286a048c005019a)) (q (w 0x10ec30d40938422 0x4d60eb837a825b 0x44a0a6c1d10481 0x76411e411385be) (w 0x3c60788352834f 0x2120d5c39b0355 0x2943884085851a 0x20419a888700aa))) (q (q (w 0xae41c281830e72 0xfa412e89cb07ae 0xd9441187110d3e 0x3bc07a80f30cfa) (w 0x12bc1c683cc847b 0x6cc19a89db1356 0xfa41f383fd04c2 0x3d407980ef0d3e)) (q (w 0xf243f3823d05be 0x3cc33e871106ca 0x1cc211ec0ef01ea 0x270a11ec23d0992) (w 0x20213ec34703a2 0x97412d87390776 0xe6c10f85f307d2 0x8f403a85490cbe)))))) (q (q (q (q (q (w 0x3cc07a80ef0d3e 0x15ea11ec4c70e22 0x3bc103825b818e 0xa3631f80f301ea) (w 0x3cc07780f504b5 0xdbc14642b98c7e 0xa3640881d107da 0x854109826b0e79)) (q (w 0xfac1f68257041a 0x8f436e828d04af 0xa364ce82e284d7 0x8ac2d5838d09c9) (w 0xfb4265828d0cbe 0x3cc33e871107d6 0x1b7413580f501de 0xfd2115c42f047a))) (q (q (w 0x156c1cb81890682 0x17cc0f885e70fea 0x1a1c1b283c9061e 0x266a164c2df0dde) (w 0xb2439a83418302 0x1cc4262869f1356 0x9ac39c82570456 0x3cc33e823d0dba)) (q (w 0x8ae38880ef01ea 0x95c01584f304f9 0xfa416a847484d7 0x5c42bd427d87d6) (w 0xb2607980ef01ea 0x1b74135827d0e69 0x172a115c23d0456 0x3bc07a81d11022)))) (q (q (q (w 0xdb44ed423d81e6 0x24a429a426b8856 0x152c11e82570956 0x95e11586c70a46) (w 0x1cc42948893095d 0x131c264869f1356 0xf2411e82570dba 0xb7c115826b0e72)) (q (w 0x3bc07a80f30cfa 0x95c36e423d8e22 0x9f61ad893284af 0xbac13e825b0c7d) (w 0xac164828910ae 0x3d4077825d04ae 0x9ac39c86c701e6 0xd02115c23d0456))) (q (q (w 0x1cc211ec0f301de 0x8f439a84c50afe 0x1eb401c42578dba 0xe4c0e3808b011a) (w 0x1a7c10a822b0e3e 0x3bc07986dd04ae 0x1c4411e873501ea 0x96e1c987108117)) (q (w 0x204442a89ab0969 0x19f4015834703a2 0xc3c2ad85e30116 0x1cd4115871f1396) (w 0x95c34f8215047a 0x1b7407980f501de 0x2341c981c68117 0x1ae415c881d0e22))))) (q (q (q (q (w 0x8ac38f802b0a66 0x1a7c10a823d0e6a 0x3cc07a80ef04ae 0x22c1f383e90dba) (w 0x5fc1e1408b898e 0x96c34f41c78596 0x3cc115871f0116 0x8ca045c0ef01ea)) (q (w 0x22c30e80cd0596 0x8ac38f823d0e6a 0x3be0d686e28117 0x1d42079c32905d9) (w 0xc0401040f593de 0x13841e2422b84b2 0x21f41e5423d8c36 0x1f6c17f886484af))) (q (q (w 0x20fc1e8425b8116 0xc9412b425d807a 0x96c12e825b007a 0x7260e881c884af) (w 0x96e49f82590535 0x228c45584c50f8d 0xb6c176825b091e 0x96e1488257007a)) (q (w 0xb0c010884b0465 0xc0416080b70d0a 0x3cc1758259060a 0x3ce12b803d04b6) (w 0x30c17483050455 0x1a1407980b70192 0x3a402380e704ae 0x118a01ec08b007a)))) (q (q (q (w 0x1fac2cb85e10206 0x30e045825e816f 0xd52064c08b0fa1 0x22c2a240f38116) (w 0x8ce04587da8457 0x21b212bc08b10d1 0x22c45b42598116 0x976045895484b7)) (q (w 0x253212fc08b12a1 0x22c3ad426b8116 0xa6e04582b28523 0x1dba159c08b06cd) (w 0x22c14942b98116 0xb0604585d08527 0xbf2164c08b12dd 0x22c4d342e98116))) (q (q (w 0xbb6045869685d7 0x90a00ec08b0039 0x22c43742438116 0xc0604587ce85fb) (w 0x952182c08b135d 0x22c13642558116 0x71604581c484db 0x10320bdc08b02f5)) (q (w 0x22c0a343258116 0x4660458118828f 0x280a033c08b00cd 0x22c02843298116) (w 0xd06045899680a3 0x6ba025c08b0095 0x164133408b8116 0x92412586b2835f))))))))) (q (q (q (q (q (q (q (q (w 0xaa133c3651046 0x1b4c1258247075a 0x11e415880f286ab 0xd32079c34d0f9a) (w 0x1bb21b3c5e904ba 0x23a43d586f7067a 0x42c374831f066a 0xd4c23485890912)) (q (w 0x924125824507b2 0x257a1b8c42f036a 0x22610a81eb0112 0x107c124824b10a1) (w 0xdcc26486d286e7 0xdc61b886f306fb 0x11321b9c3730da5 0x1e941af43898ef2))) (q (q (w 0xfe41f981bb080a 0x1bdc31a83650b5a 0x92c12281d903ae 0x6ee0e883710de2) (w 0x1f9c0dd80cd0481 0x11dc0b485230aca 0x11d416a86ed0c2a 0xd942d683f3080a)) (q (w 0x16ec21b8443048a 0xdf4379824b089a 0x6ee12383710de2 0x16ec45984c70df1) (w 0x1bd41258247089a 0x132437941bb8376 0x1f431a41bb8376 0x6ee0dd837280fb)))) (q (q (q (w 0x121a123c3590699 0xdc60c1835f883e 0x48a12bc2cd04ad 0x25c2ac4123866a) (w 0x6ec35e80750172 0x9141b1831e859b 0xb3437483638492 0x1a41b882a086e7)) (q (w 0xcf419f86f70c6a 0x1af4124824b06e6 0x1bb416686e90376 0x924125835e859b) (w 0xa841b8c18306bf 0xcfc37b863500d2 0x6ec35e8363067a 0x1be426386d286c7))) (q (q (w 0x744103821f0426 0x1ba403a83710396 0xb3432a80c506c6 0xb3637681bb0d7a) (w 0x3c6124824501e1 0x18d21b1c37b0c29 0x129c03f86f706de 0x1624244831f06c6)) (q (w 0x914078835308d2 0x1af416682490496 0x67c0d243638376 0x11a427b81ad095a) (w 0x1bdc31a81e706be 0xd3419a835906b6 0x19dc12583630dd2 0xfbc166824d0492))))) (q (q (q (q (w 0x93607c8164834b 0x1bd403a8173039e 0xb340dd86bd00a2 0x1014161835680a3) (w 0x23a425c83d10dea 0x1be413386f706b2 0x60c244853d00a2 0x92c1af84690a46)) (q (w 0xd52028c2cd0492 0x1be426286f3098e 0xdbc03e41cf84ce 0x3c42c48489063e) (w 0x73c37b835308d2 0xb34124824b048a 0x1ba40d281bb0d7a 0x1f32028c6a500a2))) (q (q (w 0x1d43c9407d85d2 0xd940c185ad07f2 0x1bc4125824506be 0x3c60dd86bd00a2) (w 0x128c20284b90ded 0x16b418f8757066a 0x11a41b285890912 0x924125824506a6)) (q (w 0x3c437480510de2 0x29424487ec80a3 0x1f1a078c1f1088e 0x27cc3a7418380e2) (w 0x16641cf85ed04de 0xb2c09641a5861e 0x16640d2834f08de 0x5b4214412d861e)))) (q (q (q (w 0x134a0a4c14902e6 0x31c24a41a5817a 0x1d3427886e28377 0x81a0e7c74f0d9a) (w 0xc3c2ad84d709de 0x9261eb8746848b 0xbb2125c36909a5 0x167c06b426786d6)) (q (w 0x1e2c06287990746 0x1d3415d86650dc6 0x9f42d58706859b 0x1c9433286e30e2e) (w 0x25c01f82a1059a 0x1fec0468041077e 0x3243a742e980c6 0xb3439282e90736))) (q (q (w 0x23403187170542 0x19941df8041007e 0x12aa01fc7fb012e 0x1b8c01f86cd0576) (w 0x1fec04683bf012e 0x1e2c05f83a2807f 0x2fe0eb81ba812f 0x188c05d81d70495)) (q (w 0xb6c49b40bb8d9a 0xa6a0ddc8bd0216 0x180c392874f04aa 0x1d344c38665012e) (w 0x22c40e1807f03ba 0x191401581bb083a 0xc3c2cc818d007e 0x211c29185110a96)))))) (q (q (q (q (q (w 0x1fe38b86cd0792 0x10c31181d1003d 0x1fc015888d117a 0x11aa03fc03f0c8a) (w 0xaec04781a51216 0xc3c2ad81fd0cca 0x1c5c01f8645133a 0x199417980ba812f)) (q (w 0x191404b807f0e0e 0xaa03fc831007e 0xfc3228623017e 0x1bc366830f0ab6) (w 0x215c371407f80fe 0x131c3a7409780fe 0x1b8c38b886b0bda 0x25c237872500fe))) (q (q (w 0x40c0d74097807e 0x1fc26386e28177 0x151c13186cc834b 0xfc32281a50a2e) (w 0x2f403f86e3013a 0x696332803f0c8a 0xcd43a682c10799 0x191438b80a51372)) (q (w 0x1c43838055007e 0x6941a985890a92 0xfe03f86e3012e 0x8ca033c26700cd) (w 0x1fe1e883cd074a 0x144421406780ce 0x2960288338812f 0x15ba0d2c0510a05)))) (q (q (q (w 0x1443fc41af80a2 0x92e028831a8377 0x6a2127c051049d 0x14400741a980a2) (w 0x95602882bc801f 0x1342131c0510f1d 0x144030426780a2 0x49e028812680c3)) (q (w 0x119209fc051027d 0x1442b9429b80a2 0x14602882848543 0xd32025c04b0651) (w 0x64427442859246 0x1b8427887488323 0x6ea15dc74b0d96 0xe244ca41bb8496))) (q (q (w 0xd4c23f8320857b 0x77402c8311088e 0x8740f285048583 0x156c33581f909ee) (w 0x5410242cd861e 0x282411f40158406 0x14d4118820285d3 0xd94291850b0a22)) (q (w 0xe4c20b42f3831a 0xc6e1f884828623 0x127c094812f001d 0x3e2918511040a) (w 0x199218fc51d0aa5 0x14ea018c6690062 0xdd436c43218206 0x1cdc00743298e46))))) (q (q (q (q (w 0xce60ec823103aa 0xd5618389870121 0x2a1abc0c70c25 0x261c1e9835b0806) (w 0xd6c054400b8752 0x2c17e435987a2 0x2143d6400b86b2 0x31c051882906b6)) (q (w 0x261c00280e9008e 0x10413e400b8016 0x2a403580b9013e 0x1d42005c3550016) (w 0xfc2d0406b830a 0x12ac1188562810b 0x6161fd84408147 0x215c2a484031051))) (q (q (w 0x8ec2d2427d8016 0x2e005885704fa 0xcac0e882610739 0x8ee02a803d0382) (w 0x6fa13ec2ad1155 0x45416241bf8a96 0xab60e88206822b 0x7da162c2150a8d)) (q (w 0xbe422342fd842a 0x1b5c18886e686ab 0x26c2b680508623 0x11742c481b304ea) (w 0x1b62028c35304de 0x17b4373409b8622 0x22213ac6d70daa 0xf243dc830f0ab6)))) (q (q (q (w 0x2840d540898d72 0xc4616f834a8143 0xd321a5c47d0e6d 0x1b9a03ec2d500fa) (w 0xd6637283150a52 0xeca1adc0d9105d 0x5a4202895f0ec6 0xd7e245847908ea)) (q (w 0x179c4af88b90765 0xfd42fc85f70aca 0x122c10a835f0886 0xcf41a6802c86bf) (w 0x9c412b4363866a 0xf8c1e34257869a 0x58434a436987c2 0x764035436b81a2))) (q (q (w 0x13c059406b89de 0x10e424883a6809f 0x170c2ef82f503fe 0x208c10782110a0e) (w 0x43c15e40b386ca 0x81c27b80b3022e 0x52c0ce410f87ae 0x794117864d0862)) (q (w 0x17020a5c40703c2 0x52c0d6419d835e 0x126406141e1876e 0x5f60be8240857b) (w 0x90636b853f0dcd 0x25620bec1d502f9 0x175c3a242f586ba 0xd6e06f835a86bb))))))) (q (q (q (q (q (q (w 0xbfc15c80f306ed 0x3ce1a68815117a 0xa5e3cb82970651 0x1d3c16f839b0a1d) (w 0x18ca17fc7170cca 0x99404b42c18582 0x102c0c7818702ce 0x40c2c681c30ad2)) (q (w 0x1b8435d86df0db6 0x9961b285ad0a16 0x1ab2147c28f08bd 0x1b8a056c05d015a) (w 0x1b5c30986e7136e 0xadc1c0820886df 0x62629185110312 0x38c0d482630321))) (q (q (w 0x10f422482950312 0x19bc36285090ace 0x41407f83c90b6e 0x77402f40ff8d92) (w 0x1d7202fc7190c72 0x121a082c335069a 0x166c208419181ee 0x17c41d0821709ba)) (q (w 0x113c31c41dd861e 0x44c38d42098c52 0x4144c641138c92 0x22c418d83c0820b) (w 0xbb210bc18d0916 0x97e12f82eb0f66 0xa5616a83250681 0xade4c482c10dc9)))) (q (q (q (w 0x37c0c942c1805a 0x14a40dc813681bf 0xb4407b85a7014a 0x1b5c24583850732) (w 0x162437186e70dca 0x2c13440a586a6 0x3c616f80f08327 0x6e621082bd0979)) (q (w 0x612072c36d01c9 0x714149822b08aa 0xf3c3d5858704b6 0x38a0c2c2d511e6) (w 0x130c389422b84c6 0x1fd42f3848b042e 0x15742af85410bfa 0x9a627882150ab6))) (q (q (w 0x76437383210e89 0xb461bd8612857b 0x131401582bd04d2 0x179c10b426983b2) (w 0x156c2af85410bfa 0x1b64390872909e2 0x85e26281d904d2 0x3a100c20105c9)) (q (w 0x174100801103fe 0x152c207879b0382 0x1d140818523095a 0x7640c986e70e76) (w 0x9a60ec85288023 0x42007c201001d 0x64c19e84c504d2 0xc1a008c2170056))))) (q (q (q (q (w 0x4401c868513d2 0x6d426a4011842e 0x806187855b042a 0x6f402e816d001d) (w 0x148c2a581c100f6 0x3c11b82be801f 0xac4e782010326 0x1cdc3a88743042a)) (q (w 0x6d426280110dca 0x184c0f586268023 0x764144817f0403 0x156c26281b5039e) (w 0xdec10041cf861e 0xc3c2ad802b03b2 0xad41d84201898a 0x85e16a83cf11e6))) (q (q (w 0x9a6373848b0951 0x40c18b85010e89 0x9a4458818d0a6a 0x152c18785e30436) (w 0x7641b288230a46 0x8040c984c50056 0x18cc12182168437 0x86c26280111162)) (q (w 0x152c05d810303b2 0x8040c9802b0a46 0x1ec0b8861e8177 0x2ec36f8745042a) (w 0x2ee01584c503b2 0x13fc125805d0fe5 0xd1c097819303b6 0xac4e781610d72)))) (q (q (q (w 0x152c2628751042a 0xc3c291855b0a7a 0x1cdc34c86e5036a 0x1352100c0bb0e9a) (w 0x90c0f1421b842a 0x86c0c9800f0a6e 0x156c2628751042a 0x6d401589cf061e)) (q (w 0x2ec3a187370dca 0x592007c0110402 0xafc36f40118206 0x443468a1a8177) (w 0x68405d818d0422 0x5cc1db817d035a 0x148c29e830f0ab6 0x120a008c3651046))) (q (q (w 0x286a100c3e507be 0x844458820f01f6 0xafc36f868d031a 0xafa07dc173068e) (w 0x5fc309426982e6 0x5cc05d417f89ee 0xafc50d40bb8dc6 0x74c10180d30252)) (q (w 0x5cc07d823103aa 0x12fa07dc18d0402 0xb6c1fb81f1080a 0x154198832f04c2) (w 0x16b4291854b0386 0xad61b081f186ca 0x80425086b90021 0xaf60c683651046)))))) (q (q (q (q (q (w 0xaf43a7821508f5 0x3c21780bb098a 0x33430942db8056 0x2ec01540cd8db2) (w 0x156c07d874e8177 0x148c288854b061e 0x64207dc3651046 0x141412585a905c2)) (q (w 0x40c08081918a0e 0x111c0e181d503a6 0x34c094808d124e 0x8542eb84ab002a) (w 0x2ec0c6820101f6 0xd942a585111046 0xb6c0c9802b0a46 0x131400784a1085e))) (q (q (w 0xb6e145863281f7 0xbae0fc806709e9 0x13fc02e80150495 0x20b2176c1db0386) (w 0xc5e08080e304c6 0x184a090c4430241 0x20218dc6530182 0x98417383f7080a)) (q (w 0x8ec198832f0cea 0xd942d685230a96 0x133c19b827c8103 0xcd4040800105be) (w 0x9041c985ed04f6 0x1b9c01581030dae 0x6d436d86d90dbe 0x20600784c5085e)))) (q (q (q (w 0x174125812f00ad 0x192415a800109fe 0x70c0ed81d103ae 0x1d1438d81031162) (w 0x152c29e81b50d3a 0x208c0c682010a46 0x77404a405786ca 0x48c2f640958e1a)) (q (w 0xc3c2f8855b0726 0x1c840ab81f08247 0x17400080950246 0x70c28f80290496) (w 0x54069815f0a0a 0x5b40e881d30956 0x7ac10a85d702d6 0x80401580570c02))) (q (q (w 0x6d42628081031a 0x14442a5830f0ab6 0x3c1b288230a46 0x267c02c809a8053) (w 0x1b640da80010c66 0x75c02c81be8103 0x25608986490b16 0x1b64373858f0dad)) (q (w 0x22ac09080aa8137 0x64c16f818d0bae 0x33402b88d30726 0x3c014802b098a) (w 0x12ac494831e8157 0x63402b80ab042a 0xa401584c5019a 0xa52014c1b5001e))))) (q (q (q (q (w 0x5c430940ab8016 0x44e37386530a1a 0x822090c36d0f55 0x17c42888595058a) (w 0x484187852306a6 0x1314045811300ae 0x3ec01480ab0056 0x1641dc400f801e)) (q (w 0x5c415f402983ae 0x16619e805080af 0x1b8c0da831502fd 0x10bc26280a48157) (w 0xcb432c40a587de 0x74c108835081f7 0x1ae41db836503aa 0x1a6439b874d035a))) (q (q (w 0x10bc055818d039e 0x2ae015800f07de 0x234235823504cd 0x22c410080d10172) (w 0x152c411805500b6 0x64c2918365088e 0x2940074113831a 0x29636d80ab0326)) (q (w 0x152c288878707b9 0x2920abc2150aca 0x2ac01581d90226 0x6941708486814b) (w 0x70c2b5810101ee 0x4a449380e30a0a 0x11ac1018015011a 0x74c2a585111046)))) (q (q (q (w 0x148c1b2823103aa 0x1a6439b818d0226 0x2ac0c980a50dca 0xac00783ef085e) (w 0x13c41438626814b 0x154431240ab898a 0xc5416841bf8ea2 0x1d420e7c02b036a)) (q (w 0x156c055821b098a 0xac0da81cf061e 0x153c00a80ac8157 0x55c2ad805b0bb2) (w 0x8540c681eb0772 0x77612a83c4839f 0x2c36a84c506b1 0x17408081c283d7))) (q (q (w 0x8260ec811283e3 0x540c8c1290321 0x8542eb81d503a6 0x82434c87510226) (w 0x144441181f10402 0x10bc29183650a96 0x7ac262818d0326 0xac00783ef036a)) (q (w 0x28437341eb8156 0x17c42ca86d70ca6 0xc3c1a98243098a 0x64c00580a50582) (w 0x2860f580ab0dca 0x76419c82430335 0x152c0f881130a6e 0x64c052802b0a46)))))))) (q (q (q (q (q (q (q (w 0x2840c681eb0156 0x17c40ee823e8143 0x8aa052c55b0b32 0x7c410182050252) (w 0x1302055c5410a9e 0xf1a094c2b30372 0x25439441b982e6 0x23449380f0812b)) (q (w 0x14fc165861281e3 0x131437186e70dae 0x1c5c044871a83bb 0x6341b288230402) (w 0x5f40e9809283d7 0x1d3c049c1ad076e 0x48c0c682010d3a 0xd942ad882303d6))) (q (q (w 0x12841f7842f061e 0x75405580a483d7 0xcdc0e7833b03a6 0xe4c10a818d049e) (w 0x14e40f581dc814b 0x2ae26280a1001e 0x80c00a80d30321 0x44c11881d303aa)) (q (w 0x144441181f10402 0x64c29183650a96 0x2ac0668191831a 0x2ae00783ef085e) (w 0x13403c41cf8056 0x131404082b30aae 0x2840e78367064a 0xe4c0294079801e)))) (q (q (q (w 0x1340fa811883ab 0x29208cc2b30aae 0x18e431d863d0c56 0x63408c80950052) (w 0xd9c19280790002 0x13141f7842f036a 0xac00780a1039e 0xfbc217819080f3)) (q (w 0x3c0158079019a 0x7442b2815c80f3 0xacc1e285570b46 0x1b9c36b80810726) (w 0xc9422b84c50db2 0x54c0aa82c306ce 0x2840e7876d029e 0x532040c079001e))) (q (q (w 0xacc2ec85570aca 0x63438d80950d62 0x18e4027881a812b 0x17f41d7805303aa) (w 0x257c174855b011a 0x20404a82150052 0x54c000814707aa 0x6c415c80eb02d2)) (q (w 0x1db40ac8367064a 0x2840da81cf02aa 0xa603c84c5001e 0x51c01c80b5060d) (w 0x5640d882b902a6 0xac05581550eda 0x1e4262800f0142 0x74416d40298052))))) (q (q (q (q (w 0x284014817f0a8e 0x1314371808b09ea 0x13d2027c0a10052 0x14e37183b70116) (w 0x22c27a83b705fd 0x1314015804f031a 0x28401482470002 0xc6a027c1b5001e)) (q (w 0x64401540798116 0xfbc217804f00f2 0x5ec00780a10052 0x3e01480a1001e) (w 0x77a014c2490e81 0x1444187855b034e 0x13e0c6800f0a46 0x2c03c80c9056d))) (q (q (w 0x443a340798326 0x2ec411818d0402 0x1d1c2c183650056 0x22c2008c00f0056) (w 0x108c0818513045e 0xc5c0b04081831a 0x844040874102fa 0x1644211836b041e)) (q (w 0x63410080110262 0xc3c2ad81b50176 0x208c291854b0a7a 0x46266802b06ca) (w 0x25c243819f08d1 0x17402d8161063a 0x99408185550816 0xa042c686e10dc6)))) (q (q (q (w 0x14f40da86db0dbe 0xd9441185ad0a46 0x1cfa04ac02b001e 0xac007874704d2) (w 0x164449482f2812f 0x25404b80a18262 0x4601580110326 0x6d43a382bd0575)) (q (w 0xac007830f0ab6 0xd7204ac0bb0022 0x25e0c681310102 0x85408182ed0325) (w 0x1d2c39f809502ae 0x63410080970d22 0x208c01580110176 0xd9429e854b0a22))) (q (q (w 0x332008c00f0a46 0x20c4340407980f2 0x64c02f80fb12e2 0x111c0ec85c480bf) (w 0x63405c892700c6 0x16c21a80ac812b 0x1094051838b0032 0x35435683530b2a)) (q (w 0xd94411819305be 0x249c04a83548033 0x6d402f8019011a 0x16e0c685230a96) (w 0x16c2bb80f10031 0x441f78079031a 0x34c1b540198326 0x13409e850680b7)))))) (q (q (q (q (q (w 0x14419a812708a2 0xfbc08580010dae 0x4a414e86db0ce6 0x1b8c3c4831503a2) (w 0x1b62026c30f0ab6 0x744094804d01ca 0x156c3718789062a 0x87424d404d861e)) (q (w 0x134373805f888a 0x160c47881d30c66 0x5cc0be8789076e 0x6d433986e10dc6) (w 0x156c00883ef07b2 0x3c015830f0b8e 0x1d1c0b984e6809b 0x1d3442e828880f3))) (q (q (w 0x156c0da80790af2 0x24c3a34079861e 0x634100830f0ab6 0x14f402d83651046) (w 0x98c2bb40938a46 0x5f40b080e30202 0x208c100830f0ab6 0x148c29e805b06ca)) (q (w 0x84410785910262 0x24c042818d0846 0x13341f780790942 0x134007802b0022) (w 0x1d1c044874a8023 0xd94411818d0402 0x404131871a80f3 0x1d3c0be816101c6)))) (q (q (q (w 0x108c2eb820f0422 0x16c03c81310b22 0x1340c682010022 0x148c29e830f0ab6) (w 0x3c01583651046 0x148c29e82968023 0x42026c173001e 0x33400840198032)) (q (w 0x41c1b683d080f3 0xa9414d40898592 0x1b9418a83b502de 0x111416180790112) (w 0x1b8c373817308a6 0x171c0da86db0dc2 0x64008830f0be2 0x3c291853d00b6))) (q (q (w 0x4c42a140798056 0x6400882a9009a 0x1e40c6802b001e 0x75c1458642809b) (w 0x6d44ef81d100d6 0x64007830f0ab6 0x44050804d00f2 0x1e4157802b00f2)) (q (w 0x148c2a585110022 0x1ae43a540118056 0x30433140198e8e 0x31c324404d8c42) (w 0x98c30c406b8c4e 0x4040af80e3084a 0x634458820101a2 0x152c1bd8613041e))))) (q (q (q (q (w 0x5ac1b288230a46 0x81c015828902da 0x944312407983b2 0x1d2437285230a7a) (w 0x3c03c802b0113 0x25608980cc8127 0x76408980cd0125 0x1b9204bc02b0126)) (q (w 0x24c15480970142 0x2ba049c02b001e 0xeac019826b0616 0x834109808d0cce) (w 0x44049804f0b22 0x3c03c87490dca 0xd5c31940338056 0xaa027c31b0486))) (q (q (w 0xcc03cc04f0226 0x25e0ec80110126 0x13c04b80a10e91 0x3c01580930066) (w 0x61c11040338022 0x24e2d88418809f 0x6f40a2816d009d 0x148c2a5820709ee)) (q (w 0x4ac0b585ce809f 0x13c10c848c812f 0xa040db820709ee 0x1284266801108c2) (w 0x16b408186db0ce6 0x14f404b83651046 0x1b8436f80330a46 0x974024404f801e)))) (q (q (q (w 0x1164043811d0252 0xffc08d89c50692 0x21e1ec80498836 0x3c0da802b009e) (w 0x1c4a027c0330022 0x57c354842504c6 0x3440818101041e 0x152c458820709ee)) (q (w 0x208c0c682010a46 0x25e027802b06ca 0xafc125822f0029 0xad4000805d09fe) (w 0x70c348864303b6 0x14f40da81030102 0x80429185110a96 0x7441b28823031a))) (q (q (w 0x8bc3cb401583ae 0x25c00a873f0846 0x148c29e800f031a 0x21c0158033009e) (w 0xcc008800f036a 0x3c0da8086802b 0x52019c0110066 0x254015404f819a)) (q (w 0x108c015405d802a 0x13c0c6805d0462 0x1e400a800f0552 0xaa008c0150022) (w 0x14f40088237044e 0x5400781b50a46 0x3e00784cb0066 0x1b02008c9d70be5))))))) (q (q (q (w 0x1cc061401580a2 0x1b62019c2f504ba 0xc4432d404f84ea 0x17639387290e1a) (w 0x9140d685c70295 0x1b3c362866f061e 0x1aec0bb86cd0d72 0xac00786c9001e)) (q (w 0x1ae40f04073885e 0x79c3ec81cc80f3 0x21e01381a88103 0x1cdc3a185c5025e) (w 0x6840a080810dca 0x2c423d816502c6 0x1cc291853d10ba 0x26e42e240818056))) (q (w 0x15403787d90d02 0xd4c2c48193006a 0x1b2a039c08100e6 0x3c35d86cd0af2) (w 0x256039802b0103 0x1b843a380790e7d 0x16c18785c70e5e 0x3cc5230a7a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14362787926),(1,139104932995288),(2,1196048),(5,1761313),(6,1117019163707261025),(7,1523767),(8,6862891425689420398650),(10,450641005598064305397352022048),(12,76171182126777609472040992),(13,14564114486),(14,9187532517478562922700),(15,30789479899153),(16,990904078744895636),(20,1080992568865325155),(21,46),(22,14362820694),(23,62129386946608),(24,1135043461646614556),(25,76171514199756066751176851),(26,126456320942230),(27,126456119107681),(28,15033630753),(30,1728663),(31,16107331696),(33,116010826260627),(34,1117024664487215319),(35,1384594),(36,9335174030110903517366),(37,136905372737693),(38,128653330300961),(39,76171477229706174701977632),(40,30831298185886983405625376),(41,623997044287553236770501287968),(43,56628540203025),(44,36573769629546864442007584),(45,166042362306595),(46,76171477229674282825211963),(47,500916415729224516758209576173961057009698),(48,297135835857889432578000748568),(50,1117024664419754081),(51,15100780697),(53,138548666662945),(54,9297816592027631681568),(57,1117024664755683514),(60,594281949503769997722951999520),(61,4026990640),(62,1085496718316544215),(63,15101264029),(64,1080992565913108527),(65,136903359135890),(66,1966192),(67,363985505079339905285601157130),(68,1117021362931564591),(69,16711950493),(72,15033581601),(73,2434166482744992814041768730624034),(74,1117024664419778742),(77,9298167921726565466170),(83,136904298651801),(84,10470228001),(88,16106586144),(89,492749472769620044640452281518257154097186),(91,8634112154475721965615),(95,1441182120482643985),(100,16980385945),(101,136349979205752),(103,1196067),(107,129361814882669232803545114),(108,1368210),(109,1400978),(110,1466514),(111,136355549864082),(112,111234457600773039487164461),(115,1417362),(116,1482898),(119,8855274856800871374880),(121,74962293187205210490405014),(122,9298276029016866521177),(123,194620672491619),(126,11142914413086481178662),(127,318542514434555572788670377964458587013159),(130,1117015863091576921),(131,837755302798901281),(133,127008761372854),(134,15436415143),(135,492749472769620044640562970988798953144352),(136,1612345298024603689),(138,1360118426701742121),(143,6040199215),(144,136905372737689),(145,9187041551993199353888),(146,1040455771220271273),(147,15052993577442018517068),(150,5111761499046819718849916157222944),(154,247723820176318481),(155,1540281106246066198),(156,15704883371),(157,8633913996085943459883),(159,3166841946426044148029137236295895989476368410),(161,20267802662),(164,37480722140563735369343010),(170,1121528813870252205),(172,1121528813870096557),(173,132506252345520),(176,1360149213027319846),(179,3154460710),(186,37783101309053563100700689),(187,12214255649),(188,12683968544),(189,1121528814138876129),(193,138552894742652),(194,8892389116449129840793),(196,32342123319915156764745770),(197,9298239957328491569184),(201,704545),(202,100617461899411),(204,1035930181158748306),(205,1116978477548396571),(206,1643868845209387080),(209,123707273224246),(210,1823976541990764550),(212,255045873156951779398740230154),(213,12765709898994048802842),(214,62126165450784),(215,1824012830304206920),(217,1540281106246066246),(220,1657386792527921199),(221,247613398103517339262421909510),(223,96723363845142165835866144),(226,1085495068377948360),(227,1657386792527863825),(228,100617260679225),(230,15975704609030874193952),(241,136349911810081),(246,9335174029561080242357),(251,4612231002364838346784),(252,4026925088),(259,4026990624),(267,9298276038363789926556),(273,1139547611366039761),(274,124528251687765581783891993),(276,12987070831177367224352),(281,15101231313),(284,9335174030109762519216),(286,12987642858148292984848),(287,175925887369248),(289,132506251927705),(290,9150666024530091565088),(294,166037463367727),(295,2150187987074937018954758542868512),(299,129208120254679),(300,136904298930380),(301,123709622419609),(303,132506252402845),(310,16980582625),(311,53332488683552),(315,132506252296263),(319,34155438284886500071178257),(321,1135043453593067613),(322,127008022642834),(326,16644497565),(327,76171219020328989414260937),(328,14832836817),(329,121510599155912),(335,32040223946949318993838090),(336,309515236545922659105659748386),(341,15200626076826045120544),(342,12415631392),(351,56628540211247),(358,117270416733627991049125920),(361,1859771),(363,12987016787981905428497),(364,1117016417008984216),(369,16644497554),(370,56628540203050),(373,9298172425330621808672),(375,53332421509149),(376,136351992471672),(380,136351656902713),(381,1121528813870391472),(382,4612231002364771237920),(384,98967926169768),(385,85770296074256),(386,98967590600871),(387,15033663521),(388,1360219036042354735),(390,1121528812863414441),(391,413),(392,4612231004015917752349),(393,16175079513),(396,50031738830877),(401,32438814507037),(402,1121528814138736845),(403,13577366650333239713809),(404,8634085135073625374767),(418,16175079600),(421,206724829847640),(422,15503917271),(423,106394769969700992501547040),(425,428),(429,15503909010),(431,72845455040332550730375200),(433,1040433776624935001),(434,420),(435,136905372786903),(436,202317723639856),(439,106394770366066688648495136),(444,1135044010865787060),(445,30789479956497),(447,100065759141904),(449,127008023134391),(450,563016480452206679),(451,436899196801646618),(465,1585320401323098144),(467,58830449360938),(475,62126433886240),(478,12550627356),(479,131953945960560),(484,416),(492,1917155),(493,1062978720112394410),(512,1035927973007777808),(522,1072111691360620170398830813226),(534,9150666051479267508390),(553,13577366650333239574575),(558,53332220182560),(561,58830784872486),(563,50583642456090),(566,26391433527334),(573,16106618912),(585,1135039055814598703),(590,9150639026582163423384),(600,76171514199766513923932342),(601,16980517089),(603,12987052816778924843040),(605,9187564045424129581225),(615,50583642497050),(617,1441184320109936669),(618,11807033199941285961760),(619,1441214007192444960),(620,11806479219253095694365),(621,96723363809133159824875552),(623,139104395927753),(625,7383589410300383433029353218596896),(629,11142914413086482161754),(630,1116994972370288697),(634,138550948626493),(635,3758489632),(637,83568923975735),(643,15089887040847405711394),(650,3514641),(653,12987016787981636993041),(654,8486511180284925698087),(657,432),(658,3514653),(659,123709084278831),(660,68727597629496),(663,123155369844769),(664,1135033560404377661),(668,76171182081785596146475040),(670,3547439),(671,563003285842821152),(677,3547447),(678,3350841),(688,1116992773346951200),(690,3547457),(691,59380809392170),(698,856729468851143229779579912251),(699,16980508762),(700,62129588101167),(704,1196133),(705,544997681010171936),(706,3383639),(708,3514711),(713,9298244509318241714379),(714,3514715),(715,15436234854),(719,3514721),(720,16107323504),(726,3449191),(727,68727597662237),(731,3416427),(738,16644194424),(745,53330273763357),(752,15704670314),(758,563003285842886688),(759,837770698043064486),(768,68723436552224),(790,10201743384),(824,100065826258998),(826,12483444794),(832,1196122),(834,15033581664),(845,53330005327897),(852,14905419600110645796898),(860,563012079788089376),(937,13429788191944845393964),(948,1085494518957400233),(962,128656820764870),(964,1441214006924009504),(966,1121528813870391469),(970,123151745163311),(971,1360145915297792047),(973,1396182408629731366),(981,16175079640),(983,1058472370632261837),(984,14362493014),(995,16912629884),(1003,13208350699117684908079),(1004,12282159128),(1008,102816552280118),(1013,12215009334),(1022,12550611091),(1024,12550627418),(1025,9150639005135377129515),(1037,138553498763357),(1038,12282183833),(1041,3449203),(1043,12416589996),(1054,123155704971322),(1061,123155772489821),(1070,16106528815),(1075,8855491099955487432747),(1080,98967590600794),(1081,136351858401432),(1084,100616455241875),(1088,12349530278),(1091,126456119574678),(1095,14429905042),(1114,1121528813870252208),(1117,931027632500442595834974175257),(1118,127008023134358),(1119,15436488871),(1131,1035945575999684808),(1138,1121523315976364201),(1152,72846488431799447536992288),(1162,136905372803239),(1163,12282159190),(1182,1121528813870399654),(1189,101167351947411),(1196,1135044011470029001),(1200,1139547610493149365),(1206,11879669928),(1211,213862125977699),(1213,127558852821207),(1215,1035947225669828810),(1221,12349530258),(1222,1117015867252736089),(1223,15704924331),(1224,1008925627905581208),(1228,103916131229846),(1230,12282208403),(1241,1116978477884440669),(1248,1053941280395296874),(1251,1507511),(1253,1035926881885814886),(1269,238047489024042),(1280,83572682596409)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521636 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1b6c36f80870ce9 0x6840a087970266 0x200c058847b00f2 0x1cc07e885d02c6) (w 0x1e601585230a7a 0x136026899d0bc1 0x19d4060899d0ca5 0x14f402683090c26)) (q (w 0x1cc04a80790a46 0x4fc1d140738056 0x134c1ca808f05de 0x167c29282130ba6) (w 0x1e6187855b06a6 0x58c0b2812f0351 0x5c41078211004e 0x14f430884d50fd6))) (q (q (w 0x1aec18785230ab6 0xac00786c90d8a 0x23e26286d0810f 0xdec0b882eb09d9) (w 0xdc36c84b30c26 0x21c039802b0dca 0x32c03c8666812b 0x3439b86990e32)) (q (w 0x3604a8087006e 0x1a140b8806f0399 0x89431640978c36 0x90c12f899d005a) (w 0x25c25982d5042e 0x1cc291830f001a 0x12cc0df802b010e 0x156c04a800d012e)))) (q (q (q (w 0x1cc015830f0a46 0x1e54194400d810e 0x26742598216810f 0x1cc01b86750db2) (w 0x1b94006800f02ee 0x17144ce8666812b 0x14ba01bc037018a 0x171204bc68500de)) (q (w 0x267410a807b1402 0x96c0b4821700d6 0x1eac1a284b30f5e 0x25401b809705aa) (w 0x340bb800b00e6 0xa3c149406b801e 0x1eac25983cf12fe 0x1ac01b809705aa))) (q (q (w 0x1cc006800b02ee 0xa9c271400d801e 0x120c25281b9005e 0x7fc2d485c301ee) (w 0x14f441181630a0e 0x8440f2855b0b8e 0xc3c2918365041e 0xde0b983b7035a)) (q (w 0x23a035c9eb0a45 0x341b186c10bda 0x3c361800f0d9e 0xa1402080b880e7) (w 0x1060068075117a 0x1c6c127828d1035 0x131421783ef0d3a 0x341b18041005a))))) (q (q (q (q (w 0x7444e3408f80e6 0x104027808f05fa 0x1cc0068363098a 0x2564ce8684811f) (w 0x13c016808f00ba 0x17603984c50082 0x35a047c0cb1039 0x15d40cd80978b2a)) (q (w 0x93c0828069011e 0x1d4414182df042a 0x17438c86990e4e 0xfbc020802d009e) (w 0x3403984c5085e 0xd3400a802c8083 0xd8c36283ef0036 0x1b0c00786cf001a))) (q (q (w 0xd2c0284015801e 0xb429e85e309d6 0x1142168523061e 0x1041ec812507de) (w 0x1160068363002a 0x10c23981d11201 0xccc14280f308e2 0x10e138807512f6)) (q (w 0x93c1ca828d0cc5 0xf641f78043005a 0x3400a804506c6 0x13e02087150d22) (w 0x116c23c816902c5 0x4c4340819510e2 0xb402886d70c72 0x4941f780431176)))) (q (q (q (w 0x14f42b2804507b2 0x117416180410a46 0x13c18785e30696 0x341b180150056) (w 0xac04480410996 0x25432d40438082 0x1c8c098870d0632 0x10401580430db2)) (q (w 0x15e43924015802a 0x5a40ad40418e46 0xedc366832305aa 0x1aec0d186510426) (w 0x10e00a802b001e 0x5cc1c289770599 0x1b6c37186e70dae 0x1cec01b40458ce6))) (q (q (w 0x11404286b90d3a 0xfbc0158257005a 0x3400a84c5085e 0x6140f78300806f) (w 0x1160ca89c7068a 0x1b9c18984ed03ed 0xc44314404f802a 0x6ca02ec6490c72)) (q (w 0x161421f871b04ee 0xd0c112890106be 0x13d4027805d03ce 0xb41718045133a) (w 0x131401b82d500fa 0xde0068043002a 0x3e4291853d01f9 0xf64092802b085a)))))) (q (q (q (q (q (w 0x10e021800d006e 0xdc027c4b30995 0x6aa01bc0150086 0x2674333819b012e) (w 0x85438c85c500de 0x131412b8751005a 0x1b3c00686e5002a 0xdc044800f006e)) (q (w 0x267406f40158056 0x10e1468306806f 0x4627a80110dcd 0x1ec04f81d11295) (w 0x21402e8173103a 0x64c0158011017a 0x131401b84f50062 0x34007801502ee))) (q (q (w 0x66c4d984ce8063 0xc437287190ea2 0x5dc2628193006e 0xc60068015001e) (w 0x271c0228873104d 0x10c018834505c6 0x3400a800f02ee 0x4406481068063)) (q (w 0x5dc00680370086 0x1992008c00f002a 0x134098831902c2 0x10b407c84eb0022) (w 0x3401b83d9024a 0xc401585230a7a 0x78c007801502ee 0x3c00a8177006e)))) (q (q (q (w 0x10c018804f001a 0x36007801502ee 0x12c2008c6b90da1 0x5600d83d90006) (w 0x1392018c1a100bd 0x116c0aa81590446 0x13141b74037860a 0x17bc07c80fc8087)) (q (w 0x148c29e81ed008b 0x184a026c02b001a 0x1b8402686e7064e 0xc3c2cf85c70086) (w 0x1b6407781d106a6 0xac00786bb0dc6 0xe3c204819c8087 0x71c16b802f0ea6))) (q (q (w 0xaac10886270596 0x124c38d874509ae 0xd4c2cf873b0e9e 0xac18785c70ab6) (w 0xbc42e8600805f 0xac21780430a72 0x3fc360402f898a 0x4ec365817308da)) (q (w 0x136015800f0d9a 0x7b40d681d10089 0xac291853d009a 0x52420a4045801a) (w 0xa8c0c481d10166 0x159c1d3810f0222 0x1c5c43387470052 0x16c02287330e82))))) (q (q (q (q (w 0xf2429e85ad0b6e 0xac250852306ca 0x34021802f009a 0xc2400c4029899a) (w 0xbc01585230a7a 0x1b3200cc0290086 0x4600786bb0022 0x6b2014c02b098a)) (q (w 0xac4c585a103a2 0x5cc0e6402f8052 0x10e037803f0a46 0xa6014802b005e) (w 0x1d4a017c02b0102 0x120407081150866 0x16cc2e081e90372 0x6bc2a684050912))) (q (q (w 0xcfc09384c1097a 0x14419a833b066e 0x20c1c1802d05be 0xaac1b481d10342) (w 0x3c0b981ad076e 0x171c1f784a10056 0x208c291853d061e 0x13342d0800d06ca)) (q (w 0x6600c802f0aee 0xac00c80410db1 0x62c33a40198052 0x148a00cc02b0032) (w 0xa60b9806f039a 0x6401f802f0056 0x3400d80028033 0x48c360402f801e)))) (q (q (q (w 0x1b4400786bb001a 0x3c361800f005e 0xcdc14f402f8032 0x25b41ed40418676) (w 0x115416784bb08f2 0x1d40cc80330532 0xce00684c506ce 0x17b429f80170081)) (q (w 0x1b5c04d8393099e 0x131421786db0dce 0x640178033005a 0x1e44ce8668802f) (w 0x1a7439d871b0f8e 0x48c08f8600805b 0x3401784c5005a 0x180200bc0170056))) (q (q (w 0x1b6426287290f2a 0xd200bc02b002e 0x7cc440402d80ea 0x8e400e88bf1322) (w 0x5c016845d0586 0x340178003066a 0x71401b402d8032 0x106c49e88e512c2)) (q (w 0xc26f83d9005a 0x5c006802f0032 0xc00b84ca8007 0xe00b802b010e) (w 0x3200bc26d0019 0xc00b802b00a6 0xc00b818a8033 0x4402180190056))))))) (q (q (q (q (q (q (w 0x460158003002e 0xc007801b0f55 0xab444040178022 0xc9412c830d021a) (w 0x12c262803309ea 0xc008800d002e 0x5e0018011009e 0xf6400a88e50301)) (q (w 0x22d40bd878d001e 0x3400b800305aa 0x267404840038022 0x29c0544011860e) (w 0x3c0bb80110116 0x732001c00d0006 0xa006c07510ba 0x1324001400f83fa))) (q (q (w 0x5604c80028023 0xa00bc09d0005 0x82c0014019898e 0xb60cb80028037) (w 0xa017c7fd0005 0x3c33840339002 0xde3f08002806b 0xa007c00f1079)) (q (w 0xef4001404185e2 0x1161df80028087 0x8fa001c2d30005 0x68c32886d1043e) (w 0x61c0e981bc8097 0x45c0958092809b 0x692027c2bf05ca 0x1e6c0e0818f0012)))) (q (q (q (w 0x5cc354804f03b2 0x152c29e804d02ca 0x9e40b381330a46 0x118c1b285ad0fae) (w 0x3d409b40098206 0xa8425b404d8e36 0x6e416380310826 0x5cc2298789076e)) (q (w 0x148c2b283530b3e 0x13e222830f0b8e 0x6b41db85c70061 0x3b41bc4031861e) (w 0x1464408915021a 0x1c9c38c82290ea1 0xcc177804280a7 0x13c4e0405d801e))) (q (q (w 0x11c07380cf0022 0x168434287c701d2 0xd6c000802b0b02 0x42a027c01907de) (w 0x13ec36040038006 0x17e0178001025a 0x17c39480310e45 0x16c0b984f70022)) (q (w 0xfc00185230a7a 0xfbc250802b009e 0x136431440038032 0x136c0eb86490c8a) (w 0x36c06e801a8063 0x11ec02dc20d009f 0x1c00981ba80bf 0x94011827f05ee))))) (q (q (q (q (w 0xaac16582d70a36 0x50c1b4851d0802 0x167c29e85c701a6 0x148c187806b0a2a) (w 0xfc013885d06a6 0xe02f80030056 0x9bc16e869b00c1 0xe1c0b982c7099e)) (q (w 0x1742c0884b08ce 0x3c01b8033008a 0xc00b8015011a 0x16a001c02b0942) (w 0x1e01583b70052 0x1ec2007c003010a 0x212c4478013899e 0x23400a80170066))) (q (q (w 0x242001c003001e 0x3e05c803900c6 0x5418340238006 0xe0018023004b) (w 0xfc0b9802f0ac1 0xac122820d009e 0x160c02240238006 0xac0118041006e)) (q (w 0x1e00380238006 0x1c1c03283ef00b1 0x1ccc392874d0e2e 0xac2918007001a) (w 0xb8a003c0230006 0xc0118007002e 0x1e012800e8007 0x12425840038006)))) (q (q (q (w 0x3e4cc801a801b 0x8e36180bf0c75 0xf640858261016d 0x60a012c0710056) (w 0xcd434086850bda 0x4400c80250656 0x9605c803d00e2 0xd400280570b2d)) (q (w 0x54400d402780ee 0x109c23c898f0302 0x1e1446b85930562 0xd3c011823c8037) (w 0x6e139801a8047 0x6c129801d12b1 0x18c01d80230586 0xf64015800d004e))) (q (q (w 0x148c2b283530b3e 0xc01280190002 0x16c26a40038022 0xc29185650056) (w 0xbe42948052801b 0x1340068063131a 0x167c2c480550006 0x64012800106a6)) (q (w 0x13c0b881788003 0x2e2001c02b000a 0xcfc03640018002 0x1f6400c86850d02) (w 0x2e4000806f122e 0x2400885e08003 0x39c067835b1396 0xdc2c0804701d2)))))) (q (q (q (q (w 0x223c00080170056 0x4a004c001002e 0x5c00480331096 0x1c000808d002a) (w 0x81c18186268003 0x260e8800786f6 0x3642e80310095 0x14f40e8824d1101)) (q (w 0x4e42e852309ee 0x14c2004c00900a1 0x5c402581f9057e 0x3400384b106fe) (w 0x41ec802b0116 0x4429185650032 0x2174293815a800f 0xac003856102d2))) (q (q (w 0x1da40c040078002 0x4c00482fb0f1a 0x22c015801907b2 0x4e400740098002) (w 0x221c084887303f6 0xb403788790396 0x4400380090006 0x1c0178002800f)) (q (w 0x8418582328007 0x1fc16c849d0522 0x2c00080a90116 0x13a001c0110006) (w 0x19c07380e9045a 0x400c8003005e 0x140e4801e8007 0x12003c0d90c5a)))) (q (q (w 0x5c31687eb026a 0xc00a80a90056 0x2406e80068013 0x1e00180170056) (w 0x1782004c39b0b5d 0x4400282c302ea 0xdb409083d1008a 0x32400b87c70736)) (q (w 0x400380330086 0x243e340058006 0xcc02180c9002e 0x400380050082) (w 0x6 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h31 h32 h55 h57 h59 h61 h71 h79 h80 h95 h96 h97 h103 h109 h119 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u72 := (R u103 (R u79 (R u71 Z335 71) 79) 103)
  have u69 := (R u103 (R u79 (R u71 Z341 71) 79) 103)
  have u67 := (R u103 (R u79 (R u71 Z344 71) 79) 103)
  have u87 := (R u103 (R u79 (R u71 Z346 71) 79) 103)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u103 (R u79 Z2428 79) 103) 127)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have good : Claims4 f s2521636 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1464,(R (R Z2645 u119 119) u123 123),Z3883⟩,⟨Z588,(R u34 Z1814 34),(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z3998 u109 109)⟩,⟨Z934,(R u98 Z2148 98),Z3318,Z4117⟩,⟨(R (R (R Z1229 u72 72) u87 87) u96 96),Z2294,Z3704,(R (R (R Z1229 u72 72) u87 87) u96 96)⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z1525,Z2681,(R Z3913 u72 72)⟩,⟨Z674,(R u34 Z1910 34),Z3071,(R Z4017 u87 87)⟩,⟨(R u82 Z1007 82),(R Z2193 u59 59),Z3451,Z4135⟩,⟨(R u18 Z1299 18),Z2345,Z3763,(R u18 Z1299 18)⟩⟩,⟨⟨(R u65 Z450 65),(R u32 (R Z1631 u31 31) 32),(R Z2749 u119 119),Z3934⟩,⟨(R u32 Z791 32),(R (R (R u103 Z2005 103) u111 111) u119 119),(R (R Z3122 u123 123) u128 128),(R Z4040 u109 109)⟩,⟨(R u18 Z1081 18),Z2231,Z3572,Z4154⟩,⟨(R (R Z1366 u31 31) u59 59),Z2456,Z3816,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R Z534 u15 15),Z1746,Z2859,Z3955⟩,⟨(R u18 Z890 18),(R u57 Z2080 57),(R u125 Z3213 125),Z4060⟩,⟨(R (R Z1151 u31 31) u55 55),Z2259,Z3617,(R (R Z1151 u31 31) u55 55)⟩,⟨(R u32 Z1407 32),(R u34 (R u18 Z2557 18) 34),Z3854,(R u32 Z1407 32)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1473 u31 31) u61 61),Z2653,(R Z3895 u72 72)⟩,⟨(R Z616 u80 80),(R u98 Z1836 98),Z2965,Z4003⟩,⟨Z952,(R u98 Z2157 98),Z3331,Z4122⟩,⟨(R u57 Z1242 57),(R Z2301 u61 61),Z3722,(R u57 Z1242 57)⟩⟩,⟨⟨(R u1 Z417 1),Z1546,Z2696,Z3918⟩,⟨Z695,(R u34 Z1918 34),Z3091,(R (R Z4024 u87 87) u109 109)⟩,⟨Z1025,Z2211,Z3489,Z4140⟩,⟨(R u82 Z1316 82),Z2370,Z3774,(R u82 Z1316 82)⟩⟩,⟨⟨Z472,(R u34 (R u1 Z1668 1) 34),Z2757,Z3939⟩,⟨Z795,Z2029,(R u127 (R u125 Z3165 125) 127),Z4044⟩,⟨(R u18 Z1089 18),Z2240,Z3578,Z4160⟩,⟨(R (R Z1389 u95 95) u123 123),Z2472,Z3827,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u79 Z544 79),(R Z1769 u39 39),(R Z2881 u55 55),Z3960⟩,⟨(R u82 Z903 82),(R (R Z2114 u97 97) u121 121),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4081⟩,⟨Z1182,Z2266,Z3632,Z1182⟩,⟨Z1418,(R u98 (R u82 Z2583 82) 98),Z3861,Z1418⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u32 Z1502 32),Z2664,(R Z3901 u72 72)⟩,⟨Z637,Z1852,(R u57 Z2972 57),Z4007⟩,⟨(R u18 Z972 18),Z2166,Z3339,(R Z4126 u109 109)⟩,⟨(R u57 Z1254 57),Z2331,Z3735,(R u57 Z1254 57)⟩⟩,⟨⟨(R u1 Z426 1),(R u32 Z1618 32),Z2706,Z3923⟩,⟨(R Z721 u80 80),(R u98 Z1937 98),(R Z3096 u59 59),(R Z4028 u87 87)⟩,⟨Z1038,(R (R Z2221 u111 111) u123 123),Z3496,Z4144⟩,⟨(R u82 Z1329 82),(R Z2380 u109 109),Z3794,(R u82 Z1329 82)⟩⟩,⟨⟨(R Z509 u66 66),(R u34 (R Z1729 u2 2) 34),Z2779,Z3944⟩,⟨(R u18 (R u1 Z833 1) 18),(R u103 Z2042 103),(R Z3198 u61 61),Z4049⟩,⟨(R u82 Z1113 82),Z2250,Z3591,Z4167⟩,⟨Z1394,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3832,Z1394⟩⟩,⟨⟨(R u79 Z551 79),(R u103 Z1789 103),Z2898,Z3984⟩,⟨(R u82 Z910 82),(R u34 Z2119 34),(R u63 (R u32 Z3268 32) 63),Z4091⟩,⟨(R u32 Z1190 32),Z2270,Z3641,(R u32 Z1190 32)⟩,⟨Z1429,Z2598,Z3873,Z1429⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R u32 Z1512 32),Z2673,(R (R Z3908 u72 72) u109 109)⟩,⟨(R u79 Z647 79),(R u103 Z1881 103),Z3003,Z4013⟩,⟨(R u18 Z985 18),Z2177,Z3422,(R Z4131 u109 109)⟩,⟨(R Z1286 u121 121),Z2337,Z3758,(R Z1286 u121 121)⟩⟩,⟨⟨(R u65 Z443 65),(R u32 (R Z1627 u31 31) 32),(R (R Z2722 u55 55) u61 61),(R Z3930 u109 109)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u98 Z1944 98),(R (R Z3118 u123 123) u128 128),(R Z4033 u87 87)⟩,⟨(R (R Z1072 u69 69) u87 87),Z2226,Z3539,Z4150⟩,⟨Z1344,Z2435,Z3805,Z1344⟩⟩,⟨⟨Z522,(R u98 Z1739 98),Z2793,(R Z3951 u109 109)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2054,(R u125 Z3208 125),Z4056⟩,⟨(R u82 Z1120 82),Z2255,Z3613,(R u82 Z1120 82)⟩,⟨(R u32 Z1401 32),Z2511,Z3841,(R u32 Z1401 32)⟩⟩,⟨⟨Z565,(R u34 Z1802 34),(R (R Z2909 u119 119) u128 128),Z3991⟩,⟨Z917,(R u34 Z2132 34),(R u63 Z3272 63),Z4101⟩,⟨(R u32 Z1197 32),Z2277,Z3661,(R u32 Z1197 32)⟩,⟨(R Z1441 u96 96),(R (R Z2620 u55 55) u59 59),Z3879,(R Z1441 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z1469 u31 31) u61 61),(R (R Z2646 u119 119) u123 123),Z3884⟩,⟨Z590,(R u98 Z1826 98),(R (R (R u57 Z2934 57) u59 59) u61 61),Z3999⟩,⟨Z935,(R u98 Z2151 98),Z3325,Z4118⟩,⟨Z1235,(R Z2297 u61 61),Z3706,Z1235⟩⟩,⟨⟨(R Z377 u7 7),Z1535,Z2682,(R Z3914 u72 72)⟩,⟨Z675,(R u34 Z1911 34),Z3085,(R Z4018 u87 87)⟩,⟨(R u82 Z1009 82),(R Z2196 u59 59),Z3452,Z4136⟩,⟨(R u18 Z1302 18),Z2367,Z3764,(R u18 Z1302 18)⟩⟩,⟨⟨(R u65 Z452 65),(R u32 Z1632 32),Z2753,Z3935⟩,⟨Z792,Z2011,(R Z3123 u128 128),Z4041⟩,⟨(R u18 Z1083 18),Z2233,Z3574,Z4156⟩,⟨(R (R Z1367 u31 31) u59 59),Z2458,Z3817,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u79 Z539 79),Z1754,Z2871,Z3956⟩,⟨(R u18 (R Z900 u2 2) 18),(R u57 Z2083 57),Z3220,Z4061⟩,⟨(R (R (R Z1153 u7 7) u31 31) u55 55),Z2261,Z3618,(R (R (R Z1153 u7 7) u31 31) u55 55)⟩,⟨(R u32 Z1411 32),(R u34 (R u18 Z2560 18) 34),Z3858,(R u32 Z1411 32)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1494 u95 95),Z2654,(R Z3896 u72 72)⟩,⟨(R Z617 u80 80),(R u98 Z1837 98),(R u57 Z2966 57),Z4004⟩,⟨(R (R Z964 u67 67) u87 87),(R u98 Z2158 98),Z3333,Z4123⟩,⟨Z1247,(R Z2302 u61 61),Z3724,Z1247⟩⟩,⟨⟨(R u1 Z420 1),(R Z1547 u96 96),Z2697,Z3920⟩,⟨Z704,(R u34 Z1922 34),(R Z3092 u59 59),(R Z4025 u87 87)⟩,⟨Z1027,(R (R Z2217 u111 111) u123 123),Z3491,Z4141⟩,⟨(R u82 Z1319 82),Z2371,Z3784,(R u82 Z1319 82)⟩⟩,⟨⟨(R Z483 u2 2),(R u34 (R u1 Z1669 1) 34),Z2767,Z3941⟩,⟨(R u32 Z796 32),Z2031,(R u125 (R (R Z3175 u109 109) u121 121) 125),Z4045⟩,⟨(R u18 Z1094 18),Z2241,Z3579,Z4161⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2482 u111 111) u128 128),Z3829,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u79 Z545 79),(R u103 Z1777 103),(R Z2883 u55 55),(R Z3981 u87 87)⟩,⟨(R u82 Z906 82),(R (R (R Z2115 u97 97) u109 109) u121 121),(R u63 Z3265 63),(R Z4083 u109 109)⟩,⟨(R u32 Z1184 32),Z2267,Z3633,(R u32 Z1184 32)⟩,⟨Z1423,(R u98 (R u82 Z2586 82) 98),Z3864,Z1423⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R u32 Z1503 32),Z2665,(R Z3902 u72 72)⟩,⟨Z638,Z1860,(R u57 Z2975 57),Z4008⟩,⟨(R u18 Z974 18),Z2170,Z3341,(R Z4127 u109 109)⟩,⟨Z1256,Z2332,Z3737,Z1256⟩⟩,⟨⟨(R u65 Z434 65),(R u32 Z1619 32),Z2707,Z3924⟩,⟨Z722,(R u98 Z1938 98),Z3111,(R Z4029 u87 87)⟩,⟨Z1039,(R (R Z2222 u111 111) u123 123),Z3521,Z4145⟩,⟨(R u82 Z1334 82),(R u63 Z2385 63),Z3799,(R u82 Z1334 82)⟩⟩,⟨⟨(R Z510 u66 66),(R u98 Z1735 98),Z2781,Z3945⟩,⟨(R u18 (R u1 Z836 1) 18),(R u103 Z2043 103),(R Z3199 u61 61),Z4051⟩,⟨(R u82 Z1114 82),Z2252,Z3595,(R u82 Z1114 82)⟩,⟨(R u32 Z1395 32),(R (R Z2487 u80 80) u128 128),Z3833,(R u32 Z1395 32)⟩⟩,⟨⟨Z554,(R (R Z1796 u67 67) u97 97),Z2904,Z3985⟩,⟨(R u82 Z912 82),(R u34 Z2122 34),(R u63 Z3269 63),Z4093⟩,⟨(R u32 Z1191 32),Z2271,Z3642,(R u32 Z1191 32)⟩,⟨Z1430,(R (R Z2615 u55 55) u59 59),Z3874,Z1430⟩⟩⟩,⟨⟨⟨Z249,(R u32 Z1513 32),Z2678,(R Z3909 u72 72)⟩,⟨Z650,(R (R (R Z1903 u69 69) u97 97) u109 109),Z3004,Z4014⟩,⟨(R u82 Z997 82),Z2183,Z3428,(R Z4132 u109 109)⟩,⟨(R u18 Z1290 18),Z2339,Z3759,(R u18 Z1290 18)⟩⟩,⟨⟨(R u65 Z446 65),(R u32 (R Z1628 u31 31) 32),(R (R Z2724 u55 55) u61 61),Z3931⟩,⟨Z788,(R u98 Z1948 98),(R (R Z3119 u123 123) u128 128),Z4034⟩,⟨(R (R Z1075 u69 69) u87 87),Z2228,Z3540,Z4151⟩,⟨Z1349,Z2446,Z3806,Z1349⟩⟩,⟨⟨Z528,(R u98 Z1740 98),Z2794,Z3952⟩,⟨(R u82 (R u65 Z862 65) 82),Z2064,(R u125 Z3209 125),Z4057⟩,⟨(R u82 Z1121 82),Z2256,Z3614,(R u82 Z1121 82)⟩,⟨Z1403,(R (R Z2538 u97 97) u121 121),Z3847,Z1403⟩⟩,⟨⟨Z568,(R u34 Z1810 34),(R (R Z2910 u119 119) u128 128),Z3995⟩,⟨Z922,(R u34 Z2134 34),(R u63 (R u32 Z3273 32) 63),(R Z4114 u109 109)⟩,⟨(R u32 Z1199 32),Z2280,Z3665,(R u32 Z1199 32)⟩,⟨(R Z1446 u96 96),Z2623,Z3880,(R Z1446 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R Z1470 u31 31) u61 61),Z2647,Z3885⟩,⟨(R Z613 u80 80),(R u98 Z1827 98),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4000⟩,⟨Z936,(R u98 Z2152 98),Z3327,Z4119⟩,⟨Z1236,(R Z2299 u61 61),Z3716,Z1236⟩⟩,⟨⟨(R Z378 u7 7),Z1536,Z2690,(R Z3916 u72 72)⟩,⟨Z692,(R u34 Z1916 34),Z3086,(R Z4020 u87 87)⟩,⟨(R u82 Z1011 82),Z2200,Z3456,Z4137⟩,⟨(R u18 Z1303 18),Z2368,Z3765,(R u18 Z1303 18)⟩⟩,⟨⟨Z455,(R u34 (R u1 Z1663 1) 34),Z2755,Z3936⟩,⟨(R u32 Z793 32),Z2025,(R u127 (R u125 Z3152 125) 127),Z4042⟩,⟨(R u18 Z1087 18),Z2235,Z3575,Z4157⟩,⟨Z1375,Z2459,Z3823,Z1375⟩⟩,⟨⟨Z541,Z1766,Z2875,Z3957⟩,⟨(R u82 Z901 82),Z2086,(R Z3229 u128 128),Z4063⟩,⟨(R (R (R Z1154 u7 7) u31 31) u55 55),Z2262,Z3619,(R (R (R Z1154 u7 7) u31 31) u55 55)⟩,⟨(R u32 Z1412 32),(R u34 (R u18 Z2561 18) 34),Z3859,(R u32 Z1412 32)⟩⟩⟩,⟨⟨⟨Z146,Z1500,Z2655,(R Z3899 u72 72)⟩,⟨Z618,(R u98 Z1838 98),(R u57 Z2968 57),Z4005⟩,⟨(R (R Z966 u67 67) u87 87),(R u98 Z2160 98),Z3335,(R Z4124 u109 109)⟩,⟨(R u57 Z1248 57),Z2329,Z3726,(R u57 Z1248 57)⟩⟩,⟨⟨(R u1 Z421 1),(R Z1552 u96 96),Z2699,Z3921⟩,⟨(R Z719 u80 80),(R u34 Z1924 34),(R Z3093 u59 59),(R Z4026 u87 87)⟩,⟨Z1032,(R Z2218 u111 111),Z3493,Z4142⟩,⟨(R u82 Z1325 82),Z2374,Z3787,(R u82 Z1325 82)⟩⟩,⟨⟨Z492,(R u34 Z1714 34),Z2768,Z3942⟩,⟨(R u32 Z797 32),(R u103 Z2039 103),Z3177,Z4046⟩,⟨(R u18 Z1095 18),Z2242,Z3587,Z4163⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3830,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z548,(R u103 Z1778 103),(R Z2884 u55 55),(R Z3982 u87 87)⟩,⟨(R u82 Z907 82),(R (R (R Z2116 u97 97) u109 109) u121 121),(R u63 Z3266 63),Z4085⟩,⟨(R u32 Z1187 32),Z2268,Z3637,(R u32 Z1187 32)⟩,⟨Z1424,(R u98 (R u82 Z2587 82) 98),Z3866,Z1424⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u32 Z1504 32),Z2670,(R Z3904 u72 72)⟩,⟨(R Z640 u15 15),Z1872,Z2977,Z4009⟩,⟨(R u18 Z981 18),Z2171,Z3397,(R Z4128 u109 109)⟩,⟨Z1264,Z2333,Z3739,Z1264⟩⟩,⟨⟨(R u65 Z437 65),(R u32 Z1620 32),Z2719,Z3926⟩,⟨(R Z723 u80 80),(R u98 Z1942 98),Z3112,(R Z4030 u87 87)⟩,⟨Z1043,Z2223,Z3536,Z4146⟩,⟨Z1341,(R u63 Z2388 63),Z3800,Z1341⟩⟩,⟨⟨Z512,(R u98 Z1736 98),Z2782,Z3947⟩,⟨(R u18 (R u1 Z838 1) 18),(R u103 Z2045 103),(R Z3200 u61 61),Z4054⟩,⟨(R u82 Z1115 82),Z2253,Z3596,(R u82 Z1115 82)⟩,⟨(R u32 Z1399 32),Z2488,Z3835,(R u32 Z1399 32)⟩⟩,⟨⟨(R u79 Z557 79),(R u34 Z1800 34),(R (R Z2906 u119 119) u128 128),Z3986⟩,⟨(R u82 Z914 82),(R u34 Z2125 34),(R u63 Z3270 63),Z4095⟩,⟨Z1192,Z2273,Z3644,Z1192⟩,⟨Z1436,(R (R Z2616 u55 55) u59 59),Z3875,Z1436⟩⟩⟩,⟨⟨⟨Z261,(R u32 Z1515 32),Z2679,(R Z3911 u72 72)⟩,⟨(R u79 Z656 79),Z1905,(R Z3015 u121 121),Z4015⟩,⟨(R u82 Z998 82),Z2185,Z3437,Z4133⟩,⟨(R u18 Z1293 18),Z2341,Z3760,(R u18 Z1293 18)⟩⟩,⟨⟨(R u65 Z447 65),(R u32 (R Z1629 u31 31) 32),(R (R Z2726 u55 55) u61 61),Z3932⟩,⟨(R u32 Z789 32),(R u103 Z1985 103),(R (R Z3120 u123 123) u128 128),Z4036⟩,⟨Z1076,Z2229,Z3543,Z4152⟩,⟨(R (R Z1363 u31 31) u59 59),Z2448,Z3809,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z532,(R u98 Z1742 98),Z2802,Z3953⟩,⟨(R u82 (R u65 Z864 65) 82),(R u57 Z2070 57),(R u125 Z3211 125),Z4058⟩,⟨Z1126,Z2257,Z3615,Z1126⟩,⟨Z1404,(R (R Z2539 u97 97) u121 121),Z3848,Z1404⟩⟩,⟨⟨Z572,(R u34 Z1811 34),(R u57 Z2921 57),Z3996⟩,⟨Z923,(R u34 Z2137 34),(R u63 (R u32 Z3274 32) 63),Z4115⟩,⟨(R u32 Z1200 32),Z2281,Z3670,(R u32 Z1200 32)⟩,⟨Z1447,(R (R Z2641 u119 119) u123 123),Z3881,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z1471 u31 31) u61 61),Z2652,Z3886⟩,⟨(R Z614 u80 80),(R u98 Z1828 98),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4002⟩,⟨Z937,(R u98 Z2154 98),Z3328,Z4120⟩,⟨(R u57 Z1239 57),(R Z2300 u61 61),Z3719,(R u57 Z1239 57)⟩⟩,⟨⟨Z406,Z1545,Z2691,(R Z3917 u72 72)⟩,⟨Z694,(R u34 Z1917 34),Z3087,(R Z4023 u87 87)⟩,⟨Z1023,Z2205,Z3488,Z4139⟩,⟨(R u18 Z1306 18),Z2369,Z3773,(R u18 Z1306 18)⟩⟩,⟨⟨Z460,(R u34 (R u1 Z1666 1) 34),Z2756,Z3938⟩,⟨(R u32 Z794 32),Z2028,(R u127 (R u125 Z3154 125) 127),Z4043⟩,⟨(R u18 Z1088 18),Z2236,Z3577,Z4158⟩,⟨(R Z1388 u95 95),Z2460,Z3826,(R Z1388 u95 95)⟩⟩,⟨⟨Z542,(R Z1768 u39 39),(R Z2880 u55 55),Z3959⟩,⟨(R u82 Z902 82),Z2094,(R u63 Z3235 63),Z4064⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2265,Z3620,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩,⟨(R u32 Z1413 32),(R u98 (R u82 Z2577 82) 98),Z3860,(R u32 Z1413 32)⟩⟩⟩,⟨⟨⟨Z159,(R u32 Z1501 32),Z2656,(R (R Z3900 u72 72) u87 87)⟩,⟨Z628,(R u98 Z1839 98),(R u57 Z2969 57),Z4006⟩,⟨(R u18 Z971 18),(R u98 Z2161 98),Z3337,(R Z4125 u109 109)⟩,⟨(R u57 Z1251 57),Z2330,Z3733,(R u57 Z1251 57)⟩⟩,⟨⟨(R u1 Z423 1),(R u32 Z1617 32),Z2700,(R Z3922 u87 87)⟩,⟨(R Z720 u80 80),(R u98 Z1936 98),(R Z3094 u59 59),(R Z4027 u87 87)⟩,⟨Z1037,(R (R Z2219 u111 111) u123 123),Z3495,Z4143⟩,⟨(R u82 Z1328 82),Z2375,Z3789,(R u82 Z1328 82)⟩⟩,⟨⟨Z498,(R u34 Z1719 34),Z2778,(R Z3943 u87 87)⟩,⟨Z830,(R u103 Z2040 103),Z3197,Z4048⟩,⟨(R u82 Z1103 82),Z2247,Z3589,Z4164⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3831,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u79 Z550 79),Z1780,Z2897,Z3983⟩,⟨(R u82 Z909 82),Z2117,(R u63 Z3267 63),Z4088⟩,⟨Z1189,Z2269,Z3639,Z1189⟩,⟨Z1428,Z2594,Z3868,Z1428⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1510,Z2671,(R Z3907 u72 72)⟩,⟨(R u79 Z645 79),(R Z1875 u39 39),Z2991,Z4010⟩,⟨(R u18 Z983 18),Z2174,Z3415,(R Z4129 u109 109)⟩,⟨Z1273,Z2335,Z3756,Z1273⟩⟩,⟨⟨(R u65 Z441 65),(R u32 Z1623 32),(R (R Z2721 u55 55) u61 61),Z3929⟩,⟨(R u79 (R u71 Z761 71) 79),(R u98 Z1943 98),Z3117,(R Z4032 u87 87)⟩,⟨Z1046,Z2224,Z3538,Z4149⟩,⟨Z1343,(R u63 Z2394 63),Z3803,Z1343⟩⟩,⟨⟨Z516,(R u98 Z1737 98),Z2783,Z3950⟩,⟨(R u18 (R u1 Z840 1) 18),Z2051,(R Z3201 u61 61),(R Z4055 u109 109)⟩,⟨(R u82 Z1119 82),Z2254,Z3602,(R u82 Z1119 82)⟩,⟨(R u32 Z1400 32),(R u57 Z2499 57),Z3837,(R u32 Z1400 32)⟩⟩,⟨⟨(R Z562 u67 67),(R u34 Z1801 34),(R (R Z2907 u119 119) u128 128),Z3989⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z2128 34),(R u63 (R u32 Z3271 32) 63),Z4099⟩,⟨(R u32 Z1196 32),Z2275,Z3651,(R u32 Z1196 32)⟩,⟨Z1440,(R (R Z2619 u55 55) u59 59),Z3876,Z1440⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),(R u32 Z1516 32),Z2680,(R Z3912 u72 72)⟩,⟨(R (R Z669 u69 69) u109 109),(R u34 Z1906 34),(R Z3016 u121 121),Z4016⟩,⟨(R u82 Z1000 82),(R Z2191 u59 59),Z3441,Z4134⟩,⟨(R u18 Z1297 18),Z2343,Z3762,(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z449 65),(R u32 (R Z1630 u31 31) 32),(R u125 Z2734 125),Z3933⟩,⟨Z790,(R u103 (R u71 Z1991 71) 103),(R Z3121 u123 123),Z4039⟩,⟨(R u18 Z1077 18),Z2230,Z3561,Z4153⟩,⟨(R (R Z1364 u31 31) u59 59),Z2453,Z3813,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R Z533 u15 15),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2804,Z3954⟩,⟨(R u82 (R u65 Z866 65) 82),(R u57 Z2076 57),(R u125 Z3212 125),Z4059⟩,⟨Z1130,Z2258,Z3616,Z1130⟩,⟨(R u32 Z1406 32),(R u34 (R u18 Z2551 18) 34),Z3849,(R u32 Z1406 32)⟩⟩,⟨⟨Z575,(R u34 Z1813 34),(R u57 Z2922 57),(R Z3997 u109 109)⟩,⟨Z924,(R u98 Z2145 98),Z3317,Z4116⟩,⟨(R u32 Z1202 32),Z2289,Z3697,(R u32 Z1202 32)⟩,⟨Z1452,(R (R Z2642 u119 119) u123 123),Z3882,Z1452⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
