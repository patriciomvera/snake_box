import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2539076 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 128656685744206) (lf 155659) (lf 155659)) (lf 1080961228892078224) (lf 12765570287955624935450) (lf 3424537)) (node (lf 5570453523) (lf 1126003273486450842) (lf 893029) (lf 3391835)) (node (lf 352291) (lf 58829979639883) (lf 9224444023324234498250) (lf 3473791)) (node (lf 102815948431499) (lf 62127843418129) (lf 1126034063570518194) (lf 15033720928))) (node (node (node (lf 10403029131) (lf 131956428636256) (lf 10403029131) (lf 10403029131)) (lf 4094074931) (lf 6510321755) (lf 3309867)) (node (lf 50031738707987) (lf 103916332548252) (lf 131407143526599) (lf 3408231)) (node (lf 1876141) (lf 1053955576194228362) (lf 1080994218402152620) (lf 126453501706256)) (node (lf 7315365933) (lf 132505178579089) (lf 136905641074869) (lf 11677491246))) (node (node (node (lf 918828892453732493) (lf 136354877866086) (lf 918828892453732493) (lf 918828892453732493)) (lf 31339772796967) (lf 1008927827197329564) (lf 3359035)) (node (lf 85837127663781805736280084) (lf 630857) (lf 108807751456828358694338600) (lf 3375473)) (node (lf 1384489) (lf 15906611405) (lf 62129722695729) (lf 15704342552)) (node (lf 1360113478899384334) (lf 16309248211) (lf 136905574121656) (lf 827446))) (node (node (lf 13892968591) (lf 8120639513) (lf 15101296800) (lf 3260741)) (node (lf 18143888220177) (lf 126457663258823) (lf 59930564976683) (lf 3408249)) (node (lf 15637881001) (lf 131405532717199) (lf 1085497268139327664) (lf 128653330300956)) (node (lf 62125695688721) (lf 1098999269653364884) (lf 3129438) (lf 133053390143546)))) (node (node (node (node (lf 4765048839) (lf 123159932829786) (lf 4765048839) (lf 4765048839)) (lf 63225878454323) (lf 138003542139091) (lf 3490077)) (node (lf 12080873621) (lf 4094124085) (lf 1941733) (lf 3318163)) (node (lf 1400995) (lf 99740291233316286277107722) (lf 9224435015574619766954) (lf 85771570872336)) (node (lf 129204361715851) (lf 62128917192721) (lf 2007157) (lf 15435874339))) (node (node (node (lf 11476787339) (lf 15436914790) (lf 11476787339) (lf 11476787339)) (lf 7852236853) (lf 6510321741) (lf 3457327)) (node (lf 10537361547) (lf 4094042145) (lf 1044962122311188646) (lf 3539303)) (node (lf 30239724216359) (lf 6241755211) (lf 16175194343) (lf 136349106503696)) (node (lf 15906218155) (lf 132506252353681) (lf 2039929) (lf 11677769774))) (node (node (node (lf 43433863553039) (lf 133057014022256) (lf 43433863553039) (lf 43433863553039)) (lf 170428060852262) (lf 6510338139) (lf 3522875)) (node (lf 121506840682637) (lf 1876169) (lf 132506789404841) (lf 3482023)) (node (lf 3825606697) (lf 44535523139655) (lf 1657386792527921200) (lf 10469269532)) (node (lf 792729753094504590) (lf 6241820755) (lf 16846250203) (lf 16107044918))) (node (node (lf 44533509398541) (lf 1531963) (lf 1859683) (lf 3162443)) (node (lf 6509830173) (lf 7047028807) (lf 1630362445917274154) (lf 3219847)) (node (lf 32438747504683) (lf 1071971074416623758) (lf 64329148424243) (lf 11677319203)) (node (lf 7583703081) (lf 53332287332377) (lf 3187075) (lf 15033172035)))) (node (node (node (node (lf 1138699) (lf 128657491050586) (lf 1138699) (lf 1138699)) (lf 63225878437907) (lf 1126020867820241098) (lf 3227941)) (node (lf 10330428900450345582600) (lf 4094124085) (lf 57731273482279) (lf 3473761)) (node (lf 10773348927599370633250) (lf 129207314784459) (lf 7315742797) (lf 9664118800)) (node (lf 8633859947400709554314) (lf 123709085573321) (lf 7852679253) (lf 16107044899))) (node (node (node (lf 13624500363) (lf 16108003440) (lf 13624500363) (lf 13624500363)) (lf 12148170901) (lf 123709890978005) (lf 3162419)) (node (lf 120407060603019) (lf 175925887434784) (lf 66528037642343) (lf 3359083)) (node (lf 30239724199943) (lf 5436448781) (lf 16040943823) (lf 442392)) (node (lf 12684992653) (lf 1728595) (lf 1693419988130267192) (lf 131953073193006))) (node (node (lf 96216999387275) (lf 3825655849) (lf 53332555735073) (lf 3440961)) (node (lf 8117414157133615939732) (lf 125358554317000) (lf 136905372803241) (lf 3391859)) (node (lf 89464347826477860678582280) (lf 12322848423588720623630) (lf 132507192074417) (lf 102265050841116)) (node (lf 1071952929991475342) (lf 5973385237) (lf 7852630109) (lf 113262180548666))) (node (node (lf 114910844559501) (lf 1414163272303001642) (lf 106994141370980030466244642) (lf 3457359)) (node (lf 6509830161) (lf 14027399367) (lf 138004616011979) (lf 3441021)) (node (lf 58827831894059) (lf 62127843434573) (lf 1666395090623021106) (lf 12482723875)) (node (lf 132503030849705) (lf 66526963769369) (lf 3326211) (lf 16107044931)))) (node (node (node (node (lf 2885902347) (lf 15033213024) (lf 2885902347) (lf 2885902347)) (lf 133052988022946) (lf 1126020317460381850) (lf 3424553)) (node (lf 50029725442067) (lf 499741) (lf 1612345298024710182) (lf 3162467)) (node (lf 1417385) (lf 129206509461643) (lf 110016382146554406048989228) (lf 119856431841296)) (node (lf 4094009387) (lf 123709085573265) (lf 112434528969722038816768052) (lf 16643981347))) (node (node (node (lf 24740957921293) (lf 16644874360) (lf 24740957921293) (lf 24740957921293)) (lf 16443187381) (lf 121510733389981) (lf 3424567)) (node (lf 14698373275) (lf 581699) (lf 66527500754985) (lf 3506539)) (node (lf 127005338443943) (lf 15906480331) (lf 16040714415) (lf 15033171992)) (node (lf 26941189349415) (lf 12470512450370236071954) (lf 136905574121656) (lf 548918))) (node (node (lf 113811198713999) (lf 3825639449) (lf 12986944728738332016672) (lf 3547567)) (node (lf 1319055) (lf 12027628456416746422278) (lf 9150634525732254580904) (lf 3309941)) (node (lf 15637749927) (lf 114912858300559) (lf 1085498367919587536) (lf 123155772080156)) (node (lf 3288719401) (lf 14295916693) (lf 208914994790492) (lf 15369453626))) (node (node (lf 7674638247921714299016) (lf 103916399648939) (lf 1089999767986790562) (lf 3277139)) (node (lf 123705863938193) (lf 14027399305) (lf 131407411765419) (lf 3359103)) (node (lf 90068884532266470469812234) (lf 53331750412305) (lf 134706483585203) (lf 13825761358)) (node (lf 797232803100295312) (lf 52233044189259) (lf 3514795) (lf 123159127523406))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131955220676686) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1466419) (lf 12765561280206010400794) (lf 3244315)) (node (lf 1220629) (lf 1126003273486385306) (lf 958565) (lf 3473755)) (node (lf 417827) (lf 58829174300683) (lf 9224444023324234498218) (lf 3506559)) (node (lf 129204227498123) (lf 62128917192777) (lf 1126034063570387122) (lf 1876003))) (node (node (node (lf 11476770955) (lf 133055940280416) (lf 11476770955) (lf 11476770955)) (lf 4094107701) (lf 53332555816989) (lf 3359023)) (node (lf 50031738707979) (lf 103916332482716) (lf 127008828350631) (lf 3424615)) (node (lf 1876149) (lf 1053962173263995018) (lf 1067481769849749676) (lf 128652524994576)) (node (lf 11879686315) (lf 132506252353737) (lf 1117027414004498644) (lf 113261375242286))) (node (node (node (lf 1171471) (lf 131957099724906) (lf 1171471) (lf 1171471)) (lf 1396146674501828646) (lf 1008927827197264028) (lf 3391803)) (node (lf 85837127663781805736280076) (lf 11953940565911115726914) (lf 108807751488355205353373736) (lf 3408241)) (node (lf 3288670247) (lf 14832738445) (lf 62129722499121) (lf 16107044888)) (node (lf 1360112928808026126) (lf 133055538430163) (lf 16846315755) (lf 1876022))) (node (node (lf 927837190414786698) (lf 12416614568) (lf 123709823778976) (lf 3293509)) (node (lf 2214830105) (lf 1646665) (lf 58830516477995) (lf 3424633)) (node (lf 15637749897) (lf 1071971074416656582) (lf 1990771) (lf 131951865233436)) (node (lf 3288702993) (lf 1728711) (lf 2056431) (lf 136351925076026)))) (node (node (node (node (lf 22541666230281) (lf 14630559834) (lf 22541666230281) (lf 22541666230281)) (lf 32439284424723) (lf 121510733439131) (lf 3522845)) (node (lf 14228357269) (lf 4094124077) (lf 2007269) (lf 3375457)) (node (lf 1466531) (lf 120410416455883) (lf 9224444022773874507946) (lf 9663963152)) (node (lf 129205167022219) (lf 123709085573325) (lf 8121131123) (lf 15436374118))) (node (node (node (lf 13624270987) (lf 15704342629) (lf 13624270987) (lf 13624270987)) (lf 93091568025198314593337364) (lf 6510321693) (lf 3506479)) (node (lf 12550643867) (lf 3825606689) (lf 1071984270166769830) (lf 3211625)) (node (lf 56628003282983) (lf 7315497035) (lf 16175194319) (lf 10469212184)) (node (lf 12685025453) (lf 8265082710607389065360) (lf 66528306077785) (lf 15369355310))) (node (node (node (lf 43433863536651) (lf 136355548954736) (lf 43433863536651) (lf 43433863536651)) (lf 170427993702438) (lf 6510338127) (lf 3350935)) (node (lf 121508719763613) (lf 1745101) (lf 136904835915977) (lf 3506545)) (node (lf 7046832169) (lf 43435743043599) (lf 1657386792527724592) (lf 10940022812)) (node (lf 1071953480082866342) (lf 7852433491) (lf 16846250171) (lf 16241279030))) (node (node (lf 82209907429036952849072136) (lf 33539064487979) (lf 63229100089443) (lf 3244363)) (node (lf 2214797329) (lf 5973352521) (lf 1630361895557480490) (lf 3375485)) (node (lf 58827026571307) (lf 1071970524325265550) (lf 1666395641519816786) (lf 11678277678)) (node (lf 7583703057) (lf 66526426865689) (lf 3219847) (lf 1876035)))) (node (node (node (node (lf 1812062219) (lf 131956025983066) (lf 1812062219) (lf 1812062219)) (lf 92487031301390908245950482) (lf 990912328639266970) (lf 3260709)) (node (lf 10330573028833030774804) (lf 4094124061) (lf 1612345848116297798) (lf 3490145)) (node (lf 1384611) (lf 120410282221707) (lf 7315742765) (lf 102264245534736)) (node (lf 8633913990596238000266) (lf 132505178595529) (lf 7852679221) (lf 16107462768))) (node (node (node (lf 7453250302387237781643) (lf 16241279077) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 16443154611) (lf 123709890977997) (lf 3391797)) (node (lf 120409073885339) (lf 175925887369248) (lf 62129454243913) (lf 3391851)) (node (lf 56628540203047) (lf 7315628109) (lf 16040943791) (lf 12482723864)) (node (lf 15906349229) (lf 63228026200147) (lf 1693419988130136120) (lf 133052584837166))) (node (node (lf 113809185431691) (lf 3825655833) (lf 12986944728738600517712) (lf 3473729)) (node (lf 8117414157133615939724) (lf 1630279) (lf 132506789159081) (lf 3424627)) (node (lf 11879653543) (lf 12322848423588720590862) (lf 132507057856721) (lf 10469531676)) (node (lf 1450033) (lf 7852499029) (lf 7852630077) (lf 119859250413626))) (node (node (lf 114910844690577) (lf 1414163272303001626) (lf 133606435250403) (lf 3490127)) (node (lf 10805813393) (lf 15638012103) (lf 138004616011947) (lf 3473789)) (node (lf 58827831861259) (lf 53331750412361) (lf 138005152948435) (lf 12483584058)) (node (lf 132503030849681) (lf 66526426767385) (lf 3350935) (lf 16241279043)))) (node (node (node (node (lf 5033385995) (lf 15369764960) (lf 5033385995) (lf 5033385995)) (lf 133053390676130) (lf 1810525) (lf 3457321)) (node (lf 32437539397643) (lf 103916399665309) (lf 128108608643271) (lf 3309923)) (node (lf 1482921) (lf 129207314768011) (lf 132507057873101) (lf 123154966773776)) (node (lf 4094042157) (lf 132505178595473) (lf 136905641320661) (lf 16644333688))) (node (node (node (lf 95117487743115) (lf 128658296356966) (lf 95117487743115) (lf 95117487743115)) (lf 12685058197) (lf 123709890928797) (lf 3473719)) (node (lf 120409073868939) (lf 614467) (lf 66528037642313) (lf 3539307)) (node (lf 95668787273890) (lf 13758980237) (lf 8855513644349823500462) (lf 827416)) (node (lf 25841409253391) (lf 14698586323) (lf 16712106168) (lf 13825065014))) (node (node (lf 11745222795) (lf 8120639541) (lf 12986944727638820388896) (lf 3178821)) (node (lf 1269903) (lf 13893181639) (lf 9150666052578913616040) (lf 3342709)) (node (lf 12416589993) (lf 131405666967751) (lf 1085498367919587504) (lf 10469810204)) (node (lf 26941189333009) (lf 16443482325) (lf 208914994790460) (lf 126456320278586))) (node (node (lf 7674638256168252833928) (lf 138001394393259) (lf 1876069) (lf 3342675)) (node (lf 123156108116112) (lf 15638012041) (lf 138004481728715) (lf 3383707)) (node (lf 102816082665643) (lf 62127843434513) (lf 138005018599635) (lf 14630469667)) (node (lf 1080961229026328744) (lf 51133398278219) (lf 3547567) (lf 13825253454))))) (node (node (node (node (node (lf 1335435) (lf 133054732320846) (lf 1335435) (lf 1335435)) (lf 32439284441139) (lf 12765570287405265141786) (lf 3293467)) (node (lf 15944596496403) (lf 1126002723126591642) (lf 1876195) (lf 3490139)) (node (lf 811043) (lf 99739700883462732043010058) (lf 8781713157805590528170) (lf 3539327)) (node (lf 102816082649227) (lf 53331750363153) (lf 1099011914909499570) (lf 1335397))) (node (node (node (lf 13624254603) (lf 136354475212896) (lf 13624254603) (lf 13624254603)) (lf 3825639445) (lf 6241869853) (lf 3408175)) (node (lf 10404224881745549475850) (lf 103915929829532) (lf 1071984270166999238) (lf 3457383)) (node (lf 1026919682631073954) (lf 1679437) (lf 1080994217999302828) (lf 131951059927056)) (node (lf 12684992683) (lf 123709085524113) (lf 1103514964915290292) (lf 119858445107246))) (node (node (node (lf 25839664226311) (lf 133056611369066) (lf 25839664226311) (lf 25839664226311)) (lf 1396146674501828646) (lf 995415378645057692) (lf 3440955)) (node (lf 121506840682651) (lf 1679561) (lf 136905372803303) (lf 3441009)) (node (lf 3825541159) (lf 15906480269) (lf 62129454063665) (lf 16241279000)) (node (lf 97318524510375) (lf 1744981) (lf 16846315739) (lf 15435874358))) (node (node (lf 44531361898509) (lf 16644513972) (lf 15101198496) (lf 3342661)) (node (lf 53328528777241) (lf 5436416071) (lf 1630362445917470794) (lf 3449251)) (node (lf 8560118009301034123400) (lf 936862535504150670) (lf 64329148555347) (lf 133051376877596)) (node (lf 7583703085) (lf 1720518) (lf 2048238) (lf 13825065027)))) (node (node (node (node (lf 13422952585) (lf 15369715802) (lf 13422952585) (lf 13422952585)) (lf 63225878470707) (lf 120410684874907) (lf 3178789)) (node (lf 14228553877) (lf 4094124061) (lf 1892455) (lf 3408225)) (node (lf 1859747) (lf 129206509478091) (lf 1941613) (lf 10939924496)) (node (lf 6862972516324592599178) (lf 132505178595533) (lf 66528306159701) (lf 15704342563))) (node (node (node (lf 11476885643) (lf 15705350250) (lf 11476885643) (lf 11476885643)) (lf 12416622771) (lf 6241820701) (lf 3522863)) (node (lf 14698127515) (lf 1441184869865881632) (lf 1071983720075411622) (lf 3309929)) (node (lf 30239321546759) (lf 6241787981) (lf 16175194287) (lf 1335320)) (node (lf 11879686285) (lf 8855378520966094717072) (lf 66527500640313) (lf 126455514972206))) (node (node (node (lf 43433863536647) (lf 136355683172466) (lf 43433863536647) (lf 43433863536647)) (lf 1515577) (lf 6376087631) (lf 3375425)) (node (lf 121508719730829) (lf 1876173) (lf 136904835915945) (lf 3539313)) (node (lf 7046897705) (lf 12322848423588720623686) (lf 1657386792259289136) (lf 95667980976156)) (node (lf 1071953480082866318) (lf 6241853525) (lf 16846119099) (lf 16643981366))) (node (node (lf 114910844559503) (lf 33539064422427) (lf 106993846205060452603936802) (lf 3293515)) (node (lf 53328528744465) (lf 7047094345) (lf 131407546245347) (lf 3391869)) (node (lf 58827831877675) (lf 1712209) (lf 1666395641519816754) (lf 442403)) (node (lf 91882494582086001678942224) (lf 66526963769417) (lf 3227907) (lf 15435874371)))) (node (node (node (node (lf 2885804043) (lf 133055537627226) (lf 2885804043) (lf 2885804043)) (lf 133603213615283) (lf 1126020867820241050) (lf 3309861)) (node (lf 1269787) (lf 499765) (lf 1612345848116297766) (lf 3514795)) (node (lf 1417379) (lf 129207314800843) (lf 7584194637) (lf 9664225296)) (node (lf 1417261) (lf 114912858284177) (lf 8121131093) (lf 16241279011))) (node (node (node (lf 1155085) (lf 16242221170) (lf 1155085) (lf 1155085)) (lf 12685090997) (lf 123709890977949) (lf 3359031)) (node (lf 12550627467) (lf 175925618933792) (lf 62129454243881) (lf 3441003)) (node (lf 56628003266567) (lf 14027432139) (lf 16040911055) (lf 13825064984)) (node (lf 15906218125) (lf 63228026183699) (lf 1693419987324829752) (lf 136351119769646))) (node (node (lf 11745239183) (lf 8120639543) (lf 12986944728738600517664) (lf 3506497)) (node (lf 8117414155484147122316) (lf 56630151028807) (lf 136904835670185) (lf 3539315)) (node (lf 12416524455) (lf 12322848423038629232654) (lf 132507057856689) (lf 113260167282716)) (node (lf 3288719405) (lf 14832804051) (lf 7852499005) (lf 123157785346106))) (node (node (lf 6493974569610265067656) (lf 1414163272302936090) (lf 1053968771944571042) (lf 3539279)) (node (lf 15100813469) (lf 13490512009) (lf 131407411962059) (lf 3506557)) (node (lf 90067113590792198824411146) (lf 62127843434569) (lf 134706483716307) (lf 1335363)) (node (lf 132503030833297) (lf 12691900403601361141784) (lf 3449251) (lf 16643981379)))) (node (node (node (node (lf 5033517067) (lf 126458870415456) (lf 5033517067) (lf 5033517067)) (lf 1482805) (lf 53332555817045) (lf 3162411)) (node (lf 50029725442059) (lf 103916399599773) (lf 131407277777095) (lf 3342691)) (node (lf 1876137) (lf 1053962173398221003) (lf 132507057873069) (lf 9664503824)) (node (lf 3288702989) (lf 132506252353741) (lf 136905641320629) (lf 11677384750))) (node (node (node (lf 112709673787531) (lf 131956831289446) (lf 112709673787531) (lf 112709673787531)) (lf 16443220149) (lf 123709890863261) (lf 3506487)) (node (lf 981886983818403978) (lf 680003) (lf 66528037642281) (lf 3309933)) (node (lf 126455112851618) (lf 14832771277) (lf 1974385) (lf 1875992)) (node (lf 1360113478899417126) (lf 16309199059) (lf 136905574121656) (lf 14630469686))) (node (node (lf 13892706443) (lf 3825541145) (lf 123709890896033) (lf 3195205)) (node (lf 10738679950) (lf 15503794375) (lf 1925227) (lf 3252619)) (node (lf 15637815465) (lf 114912858267791) (lf 1085498367919390896) (lf 15369207836)) (node (lf 3288719377) (lf 14832803989) (lf 208914994659388) (lf 128655343566906))) (node (node (lf 3422773267) (lf 846779546229620890) (lf 827491) (lf 3211609)) (node (lf 1335331) (lf 1663051) (lf 129207851638955) (lf 3408255)) (node (lf 96218878664843) (lf 62128917192781) (lf 133605898215603) (lf 14631067738)) (node (lf 1080961229026328720) (lf 12765570287955625001034) (lf 3383707) (lf 15369617486))))) (node (node (node (node (node (lf 1327242) (lf 136353267253326) (lf 1327242) (lf 1327242)) (lf 63225610018867) (lf 121510733439179) (lf 3391773)) (node (lf 29139004497941) (lf 1548349) (lf 1908965) (lf 3539291)) (node (lf 1368227) (lf 99740291179273090748661770) (lf 9224444023324234301610) (lf 9663873040)) (node (lf 129205167055019) (lf 62127843385361) (lf 1126033512673722546) (lf 1876131))) (node (node (node (lf 10403045515) (lf 15435874405) (lf 10403045515) (lf 10403045515)) (lf 7852204085) (lf 6510321749) (lf 3440943)) (node (lf 10404368996933625331722) (lf 4094107697) (lf 1071984270166999206) (lf 3506535)) (node (lf 1368103) (lf 5436448843) (lf 16175194347) (lf 133050571571216)) (node (lf 11611234445) (lf 132505178546321) (lf 1117027413064843444) (lf 123156980039726))) (node (node (node (lf 43431850270727) (lf 136355146301546) (lf 43431850270727) (lf 43431850270727)) (lf 170428060852274) (lf 1008927826794610844) (lf 3506491)) (node (lf 121508719730843) (lf 1745097) (lf 132506789404873) (lf 3457393)) (node (lf 7046766631) (lf 1695823) (lf 1657386792527921232) (lf 16643981336)) (node (lf 97318524510351) (lf 5973385299) (lf 16846315707) (lf 15704342582))) (node (node (lf 44532435656719) (lf 16644513960) (lf 123709823778976) (lf 3211591)) (node (lf 2214830097) (lf 5973286983) (lf 1630362445917470762) (lf 3187075)) (node (lf 1400875) (lf 1071971074416656526) (lf 64329148555315) (lf 136349911810076)) (node (lf 3288670225) (lf 66526963769429) (lf 3162371) (lf 14630469699)))) (node (node (node (node (lf 13423149193) (lf 126458467762266) (lf 13423149193) (lf 13423149193)) (lf 63225610002451) (lf 138003407790235) (lf 3195173)) (node (lf 48932092846089) (lf 499771) (lf 57731273482311) (lf 3440993)) (node (lf 434221) (lf 113813212455051) (lf 7584194667) (lf 95667175669776)) (node (lf 8633913991695816810658) (lf 114912858316945) (lf 66528306159669) (lf 15704809578))) (node (node (node (lf 13624369291) (lf 16107044965) (lf 13624369291) (lf 13624369291)) (lf 12685058227) (lf 6241755165) (lf 3211569)) (node (lf 102814874558603) (lf 175925887434800) (lf 1908841) (lf 3342697)) (node (lf 56628540153895) (lf 7315529805) (lf 16040943847) (lf 11677319192)) (node (lf 15906250925) (lf 8855446076609772716176) (lf 1693419988130267224) (lf 128654538260526))) (node (node (lf 9731956875) (lf 3825655861) (lf 1843297) (lf 3408193)) (node (lf 8117288054694580748428) (lf 1876181) (lf 136905372803273) (lf 3359091)) (node (lf 7046766601) (lf 12322785372643846045710) (lf 132507192074449) (lf 10469425180)) (node (lf 1071953480082833550) (lf 7852466261) (lf 1130536563082215610) (lf 12482797626))) (node (node (lf 114909770817677) (lf 32439015923739) (lf 106994141352965631956762658) (lf 3359055)) (node (lf 6509830169) (lf 7047159881) (lf 138004616012003) (lf 3416479)) (node (lf 32438747488267) (lf 53331750412365) (lf 1666395641519685682) (lf 1335350)) (node (lf 132503030849709) (lf 53332287234073) (lf 3293443) (lf 15704342595)))) (node (node (node (node (lf 5033287691) (lf 136354072559706) (lf 5033287691) (lf 5033287691)) (lf 102266662445218) (lf 1126020867820175514) (lf 3326245)) (node (lf 32437539397651) (lf 499757) (lf 1612345848116068390) (lf 3539297)) (node (lf 1482915) (lf 120410416439435) (lf 7584194605) (lf 113259361976336)) (node (lf 3288703019) (lf 132506252353743) (lf 8121131061) (lf 16241680498))) (node (node (node (lf 15944059559947) (lf 16643981413) (lf 15944059559947) (lf 15944059559947)) (lf 12416622741) (lf 121510733455517) (lf 3408183)) (node (lf 14698111115) (lf 1441184869865881632) (lf 66527500755017) (lf 3457387)) (node (lf 56628540137479) (lf 14832738507) (lf 16040911023) (lf 14630469656)) (node (lf 1433647) (lf 12470404363979179180050) (lf 16712106216) (lf 12482723894))) (node (node (lf 13892722831) (lf 66524279136281) (lf 12986944728738600452128) (lf 3522881)) (node (lf 1319067) (lf 56630151012359) (lf 8855486620552901755048) (lf 3277173)) (node (lf 11342766217) (lf 114912858300615) (lf 132506789224625) (lf 119857237147676)) (node (lf 26941189365777) (lf 16443416787) (lf 7315628093) (lf 12483076154))) (node (node (lf 7674566190327676371080) (lf 1414162721943142426) (lf 1089997568963535010) (lf 3162451)) (node (lf 15100813457) (lf 15638077641) (lf 131407411962027) (lf 3539325)) (node (lf 90068884478223274941366282) (lf 62128917192783) (lf 134706483716275) (lf 13825064995)) (node (lf 132503030800529) (lf 1794139) (lf 3482023) (lf 119860592590926)))) (node (node (node (node (lf 9597722763) (lf 128657893703776) (lf 9597722763) (lf 9597722763)) (lf 3825639475) (lf 53332555817037) (lf 3244331)) (node (lf 50031738724379) (lf 103916332548268) (lf 128108608413863) (lf 3359079)) (node (lf 1482925) (lf 981897982156300426) (lf 132507057627309) (lf 15369109520)) (node (lf 7315267629) (lf 123709085556881) (lf 134706483601589) (lf 102266258800686))) (node (node (node (lf 918828891648401546) (lf 133056342933606) (lf 918828891648401546) (lf 918828891648401546)) (lf 9002857885867424759956) (lf 1008927827197329612) (lf 3522871)) (node (lf 1286173) (lf 811075) (lf 108807456308923179341512744) (lf 3285391)) (node (lf 126455515504802) (lf 15906513101) (lf 62129722695761) (lf 15435874328)) (node (lf 1360113478899417102) (lf 133605361361107) (lf 16712007864) (lf 15033172022))) (node (node (lf 113811198697611) (lf 8120639529) (lf 15101296848) (lf 3227973)) (node (lf 1318945) (lf 15503843527) (lf 59930565173291) (lf 3375481)) (node (lf 12416524425) (lf 131405666967695) (lf 1085498367650955440) (lf 126454307012636)) (node (lf 7583703087) (lf 16443416725) (lf 208914457788476) (lf 131953878499386))) (node (node (lf 5570256915) (lf 1126003273486450858) (lf 860261) (lf 3359067)) (node (lf 319523) (lf 58829979623499) (lf 138004481532075) (lf 3441023)) (node (lf 129204361732267) (lf 53331750395921) (lf 1126034063570518226) (lf 15033172003)) (node (lf 1080961229026295952) (lf 12765570287955625000986) (lf 3490065) (lf 126457662455886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c3a427c3c107c9 0xd32428c1eb03be 0x124a429c3770896 0x125242ac2b9057e) (w 0xd9a42bc0ff020a 0x153242cc36b05e2 0x1bec34f485b90a2 0x189a42fc64d10bb)) (q (w 0x12c441248618dca 0xfc439f4863903a 0x219e37d864c90cb 0x212c41083f10e85) (w 0x195e2fd865690d3 0x219642088651039 0x1b8a435c0950501 0x21be328886d8dca))) (q (q (w 0x21c637186e50d89 0x1292439c1eb0569 0x1bec311487588e6 0x1b8c372868e90ef) (w 0x21e62d984590dc7 0x178243dc4b10b5d 0x1a2a43ec5fd0df2 0x1bec37c487f8df6)) (q (w 0x220e2f0868b1103 0x1bec320488588b2 0x198c34486148c83 0x222616188878222) (w 0x1264445c5f70d49 0x220644086de911b 0x219c311488f8bc2 0x224618a84108c47)))) (q (q (q (w 0x1042449c15909b5 0x1bec36048958782 0xe3c1ca82d0912f 0x226618782d0871f) (w 0x7422ffc6950bfd 0x4cc0de489b830e 0x227e0ef82b4913b 0x17e4381c7030bc1)) (q (w 0x228e14687629143 0x6fa42dc4b110b5 0x16b42a648a582e2 0x229e08580068b5b) (w 0x18c2454c39906d1 0x444109860d0dce 0x18c612a82448427 0x178c1c6830f06c5))) (q (q (w 0x22b614782ae9157 0x151c34fc8970d3d 0x22be28784b1092e 0x12c42da88710a91) (w 0xe3416848b18a1e 0x22d617882e11167 0x204c29681ef0ab5 0x21aa45bc50d0a1e)) (q (w 0x8b410b486b850e 0x22ee320864c9173 0x179245ec4c50b7d 0x1bbc34648bf8b92) (w 0xe5c23248c18dda 0x17ac33e83f49187 0x17ae29c85e487eb 0x1a33ec06101b9))))) (q (q (q (q (w 0x23163ce876f00b6 0x1a4a463c5fd0dd5 0x232e32a88c98d2a 0x1b2433848cd88ae) (w 0x1192467c7010ce3 0x1a5433948d18746 0x18e2315c62b0ce7 0x1bbc32748d38bea)) (q (w 0x235e15988d58dda 0x1a2c46cc6fb0cfd 0x17e62fc864691b7 0x1a1246ec6ef0c85) (w 0x1df400345f98bf2 0x237e46c86ea8efb 0x1a470c8cd0565 0x1dcc00347818f02))) (q (q (w 0xb42471c0a90ee7 0xb7c1b148e58722 0x239621988e491cf 0x17d437fc6ff0bc1) (w 0x1e9403087f691d3 0x1df402e87f691d7 0x23be2fb862891db 0x1fe2478c6530382)) (q (w 0xb42479c78100ba 0x1e1c00348f58716 0x203247bc2d10f0f 0x18d247cc81b0892) (w 0x21bc2d948fb8df6 0x23fe47d864c91fb 0x1dbc00349018492 0x241636487009207)))) (q (q (q (w 0x704314c5e10c52 0x18b62fd862c920f 0x1bb2484c5370bc9 0x564092490b8dde) (w 0x243e12a8824921b 0x17406e49118f7e 0x73248ac0b51227 0x196c161491780c2)) (q (w 0x4442f986169233 0xb0c11288868be7 0x185e2e685e4844b 0x372443c317082d) (w 0x1674486491b80b6 0x41c2dd85bf0916 0x12142458580921b 0x247e1f1836a923b))) (q (q (w 0x24863c084490ef9 0x248e3d381850f01 0x249605c80b50ef9 0x249e2e581870a0d) (w 0x9cc494c8dd0c6d 0x231c337492b8496 0x24be37d866e925b 0x1bbc34049318d16)) (q (w 0x24ce16d83688d03 0x24d609c84c90955 0x16ea430c8610c71 0xfd432e4937849a) (w 0xc5c20843f58586 0xacc43386f89273 0x24f614c893b8bc2 0x24fe3ed828d0ebd)))))) (q (q (q (q (q (w 0x1d324a0c18503a1 0xa643b049438532 0x251e2588496928b 0x1a34fc69f0a99) (w 0x1de4003476b8ed6 0x2526235881e8ef3 0x252e242848b0afd 0x17c4a6c1850399)) (q (w 0x156c17b84d8929f 0x122c2dc49518aba 0x17dc3634953890e 0x1d64212880892ab) (w 0x122419f852492af 0xb1c16583ae92b3 0x25762c585b292b7 0x1b7c358c6fb0d61))) (q (q (w 0x151c43885b492bf 0xa4c0b8827490e3 0x99c08d826492c3 0x99e0ee82b484cb) (w 0x258e0ee88f10569 0x1b3a369c6e50da5 0x17ec36a49658df6 0x259e0ad81f88dab)) (q (w 0x15c09989630e31 0x112c22487f711d6 0x235415848eb8086 0xa644b5c5dd12d3) (w 0x1ef4099880e92db 0x25c6099896292df 0x1baa4b9c8d50bb9 0x1bbc31b49758d62)))) (q (q (q (w 0x231c36749778da2 0x834149856d0bba 0x231e24485228d9f 0x21c628784b110e1) (w 0x1764370c90b0dc1 0x193415849798b62 0x25f645d827292f7 0x1134404497f8562)) (q (w 0x1b9c2f349818ff2 0x444001860d1307 0x1b4637786d0930b 0x261e2b68977048d) (w 0x92a4c4c1710385 0xaca4c5c56d12ee 0xa3c4c6c1bf0c46 0x179c001498f83ba))) (q (q (w 0xfc422d45e78bd2 0x264646e86a08bd3 0x15ba4c9c90b0d85 0x24a412549958b16) (w 0x265e0d181929253 0x189632186ef0c49 0x1d1a321c3d5088d 0x9d24ccc25304aa)) (q (w 0x266e15888bb9176 0x5c43da499d851e 0x9543ce499f8fc6 0x208c22588049343) (w 0x1efc22587ba9347 0x20942258806934b 0x26a605c8414934f 0x2604224844b0fed))))) (q (q (q (q (w 0x26ae09982489303 0x9da4d6c39305a1 0x4cc0e149af841a 0x17ee2fd86489363) (w 0x1262324c50d0bbd 0x121423b49b38266 0x19043754477821a 0x26de2fb863a936b)) (q (w 0x26e610682850fa9 0xbc28549bb8406 0xc541b549bd805a 0xa4015850a937f) (w 0x270e12a82b49383 0x19ba4e2c4b10b69 0x17dc329466f912e 0x25fe146897e912f))) (q (q (w 0xad444bc8970d8d 0x2726106897e938f 0x91a4e5c20d0ae1 0x273e15889cd91fe) (w 0x73235bc6c90d6d 0x7324e8c1a50356 0x26dc35249d382a6 0x27561068272936f)) (q (w 0x18dc359c6ef0d65 0x1e04225877893af 0x276e2fd827093b3 0x1dbc4d2805d000d) (w 0x1f4422587d48edf 0x23cc22488ec93bb 0x1f52476c981068e 0x15624efc7d30892)))) (q (q (q (w 0x112440749e18a1a 0x112440849e3903a 0x112c3ff49e5903e 0x9544d349e7903a) (w 0x19de373867693d3 0x1b9c33449eb8cb6 0xc1616183050cb6 0x1194334c43111c9)) (q (w 0xe5c22f48e588c2 0x27be030876a93db 0x27c63d881dd0e49 0x27c24f9c1b703be) (w 0x143c2ef49f190a2 0x17141e0841893eb 0x27e6287854a93ef 0xdaa351c6e50d45))) (q (q (w 0x239a4fdc53505be 0x10cc16848e78a6a 0x18429c836693fb 0x18fc36a857093ff) (w 0xd8a36ac24b08d6 0x47c1004a0185b6 0x125426f85489407 0x57426c44df837a)) (q (w 0x6f2502c5590aba 0x28261248a0790c2 0x282e2ef89930a91 0x1692506c3d505a1) (w 0x283e2db85bf0472 0x7f24fec43113f9 0x1b3a0fec1ff0232 0x178c48f41ff8b16))))))) (q (q (q (q (q (q (w 0xd5c1f246cf8826 0x28460ad8262923f 0x284e24b89b70491 0x285625785890b6d) (w 0x93450bc4af0b7d 0x189c35284de9433 0x17f42fa85f70d82 0x92431a86390c76)) (q (w 0x137e09982570962 0x135a2fac22d04c5 0x17de2db85bb02c2 0x8040ad815d0b7d) (w 0x189e0e781d102fa 0x74226fc1e109bd 0x1adc2744a1b8312 0x23d61c888f4943b))) (q (q (w 0x287e29c806106d5 0x1a510c5cb0a01 0x1134406472d8e5a 0x1bac2ef4a238ffa) (w 0x3c03b4a258bfa 0xc4c1865a944f 0x14cc23a465b8586 0x82c4c249838a6e)) (q (w 0x1a7c24a4a29840a 0x205a34fc4b10266 0x1182515c807089a 0x44c0034a2d87aa) (w 0x1df422687788227 0x28c61d182d0945f 0x28ce2db848b141d 0x1eea51ac04f01b9)))) (q (q (q (w 0x1cda51bc7bd089a 0x160251cc735089a 0xcf42304a3b88d2 0x4cc3d94a3d88ca) (w 0x91c124820d107e 0xad432685fd0c6a 0x1c5c0ee87a28bfb 0x92a51fc9f10a56)) (q (w 0x1cba503c133140e 0x1cfa520c79d04a6 0x92c52082530266 0x10942ef4a43848e) (w 0x3dc06e4a458a1e 0xa92524c04f148f 0x121423a4a4b847a 0x2004225881e88eb))) (q (q (w 0x1e8c22587a6949b 0x11041658442949f 0x110e34a86ca8883 0x1054365c3db0afd) (w 0x13542db4a51877e 0x16dc0b085ba89ab 0x91c47f82b494a7 0x106419b841491ff)) (q (w 0x295e251847694ab 0x22062f088810b65 0x220c22a4a598b16 0x297634086fc94b7) (w 0x108452fc5e107fa 0xbc42554a618892 0xbc1904a6385ee 0xac2532c4150822))))) (q (q (q (q (w 0x23f41584a678532 0x148e1a0852291fb 0x28961fe8a250cfd 0x2e420c84fd0509) (w 0x29a628784e489fb 0x57c535c2f5001d 0x29be262855e94db 0x74c538c4af0abd)) (q (w 0x29ce13082b50b6a 0x148a518c39d1461 0x29d62af8559035e 0x1ea53bc5c70bc9) (w 0x10842004a79801e 0x274e4e981d094f7 0x9c1b34a7d8a72 0x214415a4a7f805e))) (q (q (w 0x110e22186929503 0x12d4349c1e90a91 0x198c34486150222 0xf3c11482970586) (w 0x1b0437585d90bbe 0x12cc1c185469507 0x1a4e25e8692950b 0x1e92543c0ad01b9)) (q (w 0x23a431c4a898782 0xdcc22c4639848e 0x2a2e1f8845491d3 0x296a546c6fd0bc1) (w 0x108452d4a8f8856 0x1bb437786fc9523 0x176437ec5e10ddb 0x199633282c29527)))) (q (q (q (w 0x179254ac6eb0bb5 0x2a662988a978b86 0x1a9254dc5310bc9 0x124c352c5e1120a) (w 0x2a763d884b1120b 0x177a31ac87f0c69 0xdb422b487f91aa 0x2a862a985b6953f)) (q (w 0x177a551c28f0f3d 0x229a376c5e10dda 0x10943a64aa58316 0x2aa62fd8704954f) (w 0xf9213bc5e104ee 0x2ab654c8aab85c2 0x372557c65714cd 0x196431f4ab181be))) (q (q (w 0x2ace149874c8c7f 0x9ca55ac0ef14b5 0x14bc2f24ab78526 0x2ab62e18aad1573) (w 0x2a4a55dc63f0495 0x15c3874abd8b12 0x2b061bb854a957f 0x17da561c88308a5)) (q (w 0x223c43d4ac58f56 0x16042bc8ac4958f 0x170c55e85e509da 0x11242108aad0a1a) (w 0x2af61de82d089db 0x1b24380c7010bc1 0x2b162a386c78d8e 0x112429887a306ee)))))) (q (q (q (q (q (w 0x12c428685c30bca 0x1ec43d384ed0f6a 0x146c55e44ed8f5a 0x2a2455687ab09da) (w 0xcfc22f44ed955a 0xef41688a898682 0x13b63d58aad09da 0x124a447c88f0b69)) (q (w 0x5542df4abd8962 0x2a5a564c4cd094e 0x13b62768acb8a5e 0x176232fc65f0585) (w 0x12b2566c5471326 0x16da449c4a51126 0xf5c2db4acf898a 0x2b4e345845695a3))) (q (q (w 0x2b5622f843d1285 0x118456bc0f51285 0x135a56acad5067a 0x16242ee4ad982b2) (w 0x119c07c870e95b7 0xb0a56ec36d06f6 0x11a42bf46638cc6 0x161c11985a695bf)) (q (w 0x38c1584ae18afe 0x149c54b4ae384c2 0x2afe0788abe95cb 0xb0a573c5270bc9) (w 0x1a5434249eb93d6 0x2bae05d841895d3 0x19fa554caa90bc1 0x12bc249467f90ce)))) (q (q (q (w 0x2b1e56387b090cf 0x1eb254eca9d0f59 0x149c5024ac7958e 0x2bbe1cb8a0495db) (w 0x140c2808031063d 0x2aa6554827295e3 0x2bce3d68abd0f61 0xffa57ac88308ad)) (q (w 0x29741ff4af7812a 0x2be604f8a5d8bc2 0x156257dc2df07c9 0xef45564afd898a) (w 0x1a16450868495ff 0x1134450c09514b9 0x1e7a580c7a30f4a 0x2c041428af995f2))) (q (q (w 0x1e8c3d2844d0e9a 0x10f420d83b10b86 0x2bfc16884330a62 0x2ab42be84f70f56) (w 0x1bec360885a9603 0xdb41cf85e10df2 0x1e8c3d2844d08be 0x1eb429387b10a62)) (q (w 0x2c043d58aff05a2 0x1ed257fcaad0782 0x1eac2ba8aff0bee 0x178257fc527155a) (w 0x117a467c34d119e 0x2c0e19b8b01866a 0x2b54582c9a10561 0x178437c86fb0c9a))))) (q (q (q (q (w 0xcf4583c46501be 0xb442bc85f70f6a 0x1772584c7ab077a 0x1be437d86eb15aa) (w 0xb4420d8b0b8bc2 0x16042c487ab077a 0x1e8c3d2844d1612 0x170c55685270a62)) (q (w 0x94c15a4aff95fe 0x2144397879d1613 0x178437c86fb0c9a 0x11841cf80df0df3) (w 0x113429387b108be 0x2bfc29887a30f4a 0x2ab43d583bd05a2 0x216a37dcaad0782))) (q (q (w 0x11d257fc36d0732 0x41c09d4475821a 0x4fe083813e8277 0x16922d1c48b0b45) (w 0x43423c45a58916 0x866085821888f3 0x63a0c6c1090319 0x4240c9418f8212)) (q (w 0x64608481908327 0x86a09ec1070279 0x42c10b421b8216 0x169e24585a6842f) (w 0x136a26bc48709ad 0x122429244db890e 0x148624485208a4b 0x22e226cc48709b1)))) (q (q (q (w 0x1744f7410b8216 0x265e08489969173 0x5da4c1c10d1305 0x11fc25f41778202) (w 0xc2615d8308897f 0x5e2183c2bb060d 0x11fc26041798202 0x130e23f84c28983)) (q (w 0x14622ccc4830b31 0xaf41db45198902 0xee615e83b8876f 0xb620bac10102e9) (w 0x41423742d98572 0x11b6082846c88df 0x253a238c10508e1 0x16c50d494f8a72))) (q (q (w 0x286e2248a7a93df 0x84a528c5c514a1 0x172c27e42138206 0x29ee2248a9089fb) (w 0xa313c05b0c4d 0x17c400145ef8bde 0xe2f680028be3 0x4422f6c60d0221)) (q (w 0x1844088460d8c1e 0x184630981108c1f 0x542088c6150221 0x18640a846138c36) (w 0x8ae319822a82a3 0xb0a30ac65d0585 0x1c142f042c38cc2 0x181e37786068bc3)))))))) (q (q (q (q (q (q (q (w 0x1802115c6ef0455 0x1b940a846018dca 0x184e364861282a3 0x182a304c6950c11) (w 0x1b9c34c460b8cb2 0x186e373861c8c33 0x1852306c6e90c19 0x1b7400146158dd2)) (q (w 0x183e36e860e8007 0x184230ec6dd0cbd 0x1afc16146118d7e 0x181634486048587) (w 0x17ba319c6890cd9 0x1a2433145ef8d12 0x17c632585f08cb3 0x1a083c107000d))) (q (q (w 0x4340034117822e 0x3f607e8006821b 0x1a084c109000d 0x1dd40034115822a) (w 0x19763c280068c97 0x1a32fc78b000d 0x1e4c00346618f2e 0x19b63a580068cc7)) (q (w 0x1a344c79b000d 0x1c3400346958f1e 0x160028124800f 0x11b2092c2bf08dd) (w 0xafc238446d857e 0x49623e812488df 0x11ba236c47d08d9 0x121423c446f88fa)))) (q (q (q (w 0x11e6242898288e3 0x224234cc53313dd 0x1bec54b46bf8b92 0xd9c014876a8d93) (w 0x1b2656586c88dbb 0x117c1f2835b1555 0x1b2423a857f07b6 0x143c2a346e58bc6)) (q (w 0x1b243d784b10dcf 0xb441de86e48dd3 0x13642af46e58f56 0x1bbe46381af0232) (w 0x27c55b46fb940a 0x1ec42868aee8e0b 0x19043758a450bbe 0x1d3404f829304e6))) (q (q (w 0x1c363d5841b0876 0xf8411880f50111 0x1b243d7870d08c2 0x42c2dd40898406) (w 0x1eac1688aab0112 0x1e7c2c286e50f4a 0x1b2423a857f0b8e 0x8c64d085b08113)) (q (w 0x143c2a386c510da 0x2aac4f687b10962 0xf6c3da845f06da 0x1eb404485890b36) (w 0x1b243d787ab05a2 0x2263d582d1077a 0x10445328317114d 0x17141df84310b0e))))) (q (q (q (q (w 0x11d43d582d10112 0x1445340898d92 0xe7437487b08d8b 0x3641b346e586da) (w 0x1dac1c5830f0dd3 0xaca386caab147a 0x1c323a5c28f13e2 0x22423a857f0bc6)) (q (w 0x1b94583470d8d92 0xd92372c70112aa 0x22e422f833707c6 0x1b9422687a30716) (w 0x1dd614682b08dcb 0x1eb43d286e50111 0x27c3a646e58e1a 0x1e1620d843d07fe))) (q (q (w 0x297a372c6e50f69 0x14ac3d1878b8602 0xe7422f841b0bca 0x22e429583668f1f) (w 0xec43c7844d0f46 0x1e3e1ce845f066e 0x9d420184e10bbd 0x193c32088d91216)) (q (w 0xa4c04f82b30c9a 0x171c2ae879f03a6 0x10f43a6878f0bc6 0xe7422f841b0682) (w 0x1eac51e85f701be 0xec436487af0112 0x1b963d286e50e1a 0x2222386c3410ab9)))) (q (q (q (w 0xe2c555478f85d6 0xe2c29d479388be 0x98415a4797873a 0x22460e982b28f37) (w 0x260e25b84b91111 0x1bdc31f8a430f39 0x1b2423a85870406 0x27bc14c85dc93df)) (q (w 0x162420d843d0e9a 0x2243c980890dca 0x113437487a293df 0xa4c2ee86eb10fa) (w 0xcdc21e833d0e9a 0x28f43c987a50836 0x178c37285890112 0x1e4e4f785c70f3e))) (q (q (w 0x106c21e8ab30bb9 0x290e016819093df 0x64252fc1a50549 0x2a461428281034a) (w 0x1792559c87d0c99 0xffa3cbc45f0f2e 0x1bac34085dd10d6 0x1e9455bc87d151a)) (q (w 0xaca577c41b0762 0x179437b8a3f0cae 0x113456a80f70bba 0x28f406f87a515de) (w 0x28fc1594aef8836 0x3dc45c8367160f 0x23643c2844d0f46 0xa4c37b86eb0cae)))))) (q (q (q (q (q (w 0x1d34577879f13de 0x1e9419b843d067a 0x1e1651e80df0762 0x13a24f7c6c70a95) (w 0x1e143cb4aef84da 0x15cc2c486c90112 0x1b9637287930af2 0x1e162f2852b1555)) (q (w 0x10cc2e28b010821 0x22437287938782 0x1b2e1ea86ca8113 0x1b962c083d70b0d) (w 0x1004021809501b9 0x1c0c3388ae906a2 0x17923cbc3010e02 0xac1914b018a52))) (q (q (w 0x2c3e1b48363161b 0x2c461f284a10bc9 0x1b2a589cafb0f45 0x231a58ac3d51622) (w 0x2c5e2ac855f035e 0x1ec453486b70e01 0x7ac2a54b198f5e 0x233a58ec6c11637)) (q (w 0xc04467c3e505a6 0xdb43d18a650f4a 0xb440448b1508be 0x2bec36487af0f56) (w 0x1eac16883bd0112 0xef453287a4963f 0x2bea590c7a3089a 0x2c7c5908b23877a)))) (q (q (q (w 0xb4404486c9162a 0x21442a54b158f56 0x17ca58fc36d0732 0x1943874b21852e) (w 0x119406f80c301ee 0xb4c1a6835506da 0x1a0c305867107ca 0xa4c04f84010d0e)) (q (w 0x106c21d83d50e9a 0x1002032c3010f3e 0x109404f85df11be 0xb4c44948df8526) (w 0x2c643398469069a 0x2b3a592c7ab0e06 0xef44674b278b36 0x33a467c45f06da))) (q (q (w 0x2ca605480dd003e 0x1e8c1808065119d 0x1eac16886c90f5e 0x2c542e287a50b8e) (w 0xa3c44b82b280cb 0xe644288b1f119f 0x2245918064963f 0x2c4a032c7ab05a2)) (q (w 0x1941de8b13889a 0x22458a85c50f4a 0x2b7a032c7ab05a2 0x25542a54adf8762) (w 0x2144379837b162b 0x2b5407b85df0e1e 0x3d45538ad5947a 0x143c56a4aa7947a))))) (q (q (q (q (w 0x2c043d84ad58836 0x143c5534b2b95aa 0x2cac22f839d0f62 0x1b243d780650112) (w 0x117c19b88e6954f 0x21fc1594b2b8716 0x2cae59587a2965b 0x2a9e0328089154e)) (q (w 0x33c069823b0119 0xe7c07c84628477 0xa40c84b2f887a 0x2cce4c985da9663) (w 0x179259acab30569 0x239c3d14b378a6a 0x34a59cc2fd0602 0x21bc2da4b3b812a))) (q (q (w 0x15640e984af056a 0x143b5486f8aba 0x2cfe1d88582967b 0x5b44444b418406) (w 0x28ee1018a3a9687 0x1b2459ccb390f5d 0x1bb25a2c33d0112 0x1bb63d787b10a1e)) (q (w 0x10025a2cb4500c9 0x27c20d8b450d0a 0x171c3cf843d0e9a 0x2c925a2caa700ca) (w 0xe741c587a30602 0x1ebc032808906da 0x117c55385e30d92 0x28f40324b25968a)))) (q (q (q (w 0xc0446f874d01ea 0xe2c3d887a30a1e 0x1e7c36487af073a 0x2d160328aa70b8e) (w 0x2cb25a3c4c514e9 0x15642af850d03a6 0x143c46f4b2d898a 0x10f45a3874d0f62)) (q (w 0x1ec25a4c7af0f56 0x2d2422f4b4b8a1e 0x1e7c5928b451672 0x1b2455385e30b8e) (w 0x2252364c0650112 0xcd421988958b8a 0x27be28789ee954f 0x1943648aa70f49))) (q (q (w 0x1e94219845e954f 0x1b2655380650d92 0x1042553c3b10829 0x11345954b25866a) (w 0xc4c3b54b2b8f4a 0xf045a2c4111673 0x1b2459585c50866 0xd4a032c08900ca)) (q (w 0xd32044c04705ae 0x242c35046c985a6 0x11ac2878af30bb2 0xb4c2f285310f5e) (w 0xf5420d8aab07ca 0xb4403287b30b16 0x2bce3d887ad0f56 0x1e12595c52b0bc9))))))) (q (q (q (q (q (q (w 0x1ed4579878587aa 0xd32579c7ab05a2 0x143c18085d9125a 0x24b455c87ae925b) (w 0x2bec1f287a305a6 0x162c3d8836d0836 0x1e9457983d50f6a 0x1ecc3d582d10862)) (q (w 0x195c582492d80ca 0x37c4a185dd0dee 0x1ed420d858b08ca 0x10ec49680650f66) (w 0x1e92496c7ab05a2 0x2c044964b059626 0x10c41ea8af3160a 0x17da496c7ab05a2))) (q (q (w 0x24b43d582d107b6 0x143c1808a2495e7 0xf9424e85e49627 0xf6c1ea8af30b6e) (w 0x2bce49687ab05a2 0xf6c5798acf0f09 0x1e1649687ab05a2 0x1572496cab30561)) (q (w 0x2bce0e985df0a1a 0x2d26546893d1216 0xa4c5a6c6fd0bb9 0x172c3cf4b4f8f3e) (w 0x1764149850f0f5e 0x1ec437e8b518bba 0x1943d987b50b16 0x12c41184b538836)))) (q (q (q (w 0x21b45a98b050f5a 0x106c3d88b510de2 0x10c421d874d07aa 0x1ecc3da858b0f0a) (w 0x1bc63d582d100ca 0x2c5c291811909b1 0x13c43744b51940a 0xe5c502846516a2)) (q (w 0x1e142f183d51556 0x1ba637887ab05a2 0x1e5a5a7c58b169d 0x1e5e20d836d08ba) (w 0x12bc43e86df0461 0x172c3d78797162e 0x1ba457d87a3169e 0x10ec3a683d50836))) (q (q (w 0x1e142f184310f4a 0x1943d987b50b16 0x8c637887ab05a2 0x2d4445c84f106cd) (w 0x2c145558397140a 0x10c41ea86f10462 0x1e142f187ab05a2 0x1bdc32b82b68463)) (q (w 0x1c142b483fe856f 0x237434084f18bba 0xa4c43e8a8d0dd6 0x1bc63cf86e9813e) (w 0x19be2a3866f0699 0xdec23280f70e1d 0x143c180866f06da 0x1e8c37885cb0f5e))))) (q (q (q (q (w 0x1eac3d885f715f6 0x12bc3a680650f66 0x1e5e1f282d30b6e 0x1c145a7c5690bb9) (w 0x193432786411216 0x1e7c57c82930562 0x119406f824d0b96 0x1ebc235890495f3)) (q (w 0x1eb4555839715f2 0xf941698797159e 0x10ec3a683d50836 0x1943d984310f4a) (w 0x8c42db84af0b76 0x1eac168878507b6 0x8d413e85ce8f2f 0x98c18c8031045a))) (q (q (w 0x22e43b580d706ce 0x2aac2fb839708ca 0x294c2dd8797160a 0xf6c3c285e30462) (w 0xb44032843107aa 0x235c2ee42318f56 0x162c21282990f0b 0x1b2636483e48f2f)) (q (w 0x1492482c0e70f2d 0x2c162858af98352 0x3e44284b518a02 0x2d56118846096a7) (w 0x1ab25abc5890ad5 0x196435e4b598cb2 0x2c0455545198a32 0x183435584be8d7b)))) (q (q (q (w 0x193456b82b096b7 0x1cbc13080df10fa 0x1daa56bc7b516aa 0x257c5344b5d8056) (w 0x257e2c5846b10f6 0x1daa5afc3bb1555 0x2d862088415005e 0x1eac1688b638776)) (q (w 0x214413089c696cb 0x37c07b872f15fe 0x27b43d8846108be 0x1eb24e3c44d0f46) (w 0x11343d189c7166e 0xb4456b8b630f4a 0x2bfe3da82310f56 0x1ec458fc50f163d))) (q (q (w 0x14544444b6793da 0x2dc3b54b698a2e 0x224c27d847096d7 0x1eb445c82df06d6) (w 0x11343d189c713da 0x8c43d580650f4a 0x2b5c57f85e30f6a 0x273610689cc938f)) (q (w 0x1d344d0879d14ce 0x17343cf80df01ea 0x1ed457f8b55138e 0x2aaa4e3c0650f66) (w 0x153c2db8ad787ae 0x117c2f283ad0a52 0x2b4257fc7ab05a2 0x3dc57f4ad18a9e)))))) (q (q (q (q (q (w 0x2bfe5aa89c70462 0x8c422f80f70759 0xdb443e8b1c96ab 0x143c22f83990e1e) (w 0x27b43d88a9b0f5e 0x2d4257fc23115fe 0x2d542304b1d862a 0x131456b4b518462)) (q (w 0xac412685bf0b76 0x37c43e864d051e 0x8c43d582d108c2 0x2b5e3cf8b51138e) (w 0x9345a8c5890b75 0x2db65338b558bba 0x3d43a684250532 0x37c43e864d0dd6))) (q (q (w 0x2dbe4e3823108c2 0x24ea5b8c5891599 0x27c2784b73851e 0x225c2a644f1884a) (w 0x2b5a5bbc2b516eb 0x2bfc5b787a50b9a 0x17343d7879f16ce 0x37c5b787a50b92)) (q (w 0x8c457f846108be 0x2bfe09d84a695af 0x11c45b3c4c51592 0xeec2f185c91556) (w 0x3dc3d283ad16c6 0x118403287a3089a 0x2dbe3d582d108be 0x235e14c88d71489)))) (q (q (q (w 0x25542ee8a150a99 0xacc32786531216 0x29163a68943084a 0x29125bacb750565) (w 0x37c3d280f510a2 0x117c1cc836d08c2 0x1e7a522c9ed0f62 0x17242e687af163e)) (q (w 0x117c23080df16ca 0x2dbc52289ed0f62 0x8c611889c715ae 0x162c5854a45947a) (w 0x1943d982310836 0x21443cd872e95af 0x178432b879b81be 0x8c41cf839d0f62))) (q (q (w 0x1ed456b845f0f6a 0x3e43cd4a45948a 0x1e5e0e987968f37 0x2b5e16983b107c9) (w 0x1eac59e4b0b87fa 0x2cf6585834c963f 0x15aa1dcc9eb0771 0xddc5614b6587f6)) (q (w 0x16bc0a684be9587 0xec43c54b6f9102 0xff25bccaab0f5e 0xbf41fe4b7b8762) (w 0x14bc1d88b7d8a02 0x2c7a5bfcaad08e6 0x3bc3974b8183ea 0x2e1607782b09707))))) (q (q (q (q (w 0x12f42a681490b61 0x2e2628785d8970f 0xf925c5cb0b10a5 0x2e3e16e8b8d8786) (w 0xb7429484c70949 0x2e4e1f8872e9723 0x12bc4f04b958f6a 0x2e662898110972f)) (q (w 0x12925cdc5cb0bc9 0xb145784b9d85ba 0x2e862398b90973f 0x2e8e17982f10ab1) (w 0x2e962ae82f70ab5 0x21d25d3c1d30569 0x2e7c5bf48758a5e 0xfdc2e1852f08e6))) (q (q (w 0x2e7e5c18a5a96ff 0x11cc5704b95972a 0x11cc2804ba98b86 0x2e562108b949757) (w 0x1aac37f886d16dd 0x2d7420b46ab8c2a 0x66c2ed4b6f81ba 0x87c08885170a96)) (q (w 0x196434d846d0ada 0x29645c385af0976 0x1bfc43686d30b16 0x1c044aa8a8d1216) (w 0xaae1558a58970f 0x15b42b58081076d 0xf045d08aac8103 0x146c18885009743)))) (q (q (q (w 0x105c058876a8623 0xdcc5c18458975b 0x1e843d4858b0d56 0x123429e87031192) (w 0x2e845a28a64975f 0x2ebc3d985c50782 0x1e9420d87b5068e 0x2d162138429172a)) (q (w 0xa5c2ed819f0565 0x1ea4228825b0222 0x5c18444518ed2 0x11ac00bc353069a) (w 0x19dc2288081091e 0x187432c89190cd6 0x162c2d784b9096e 0x195c3d087a914b2))) (q (q (w 0x1bfc43686d30bc2 0x1c0c3398a8d1216 0x2d82184c4270852 0x106c228c5c50782) (w 0xddc18486aa891f 0x10a43d087a906e6 0x1eb225bc58b084e 0x1ecc3da8b450612)) (q (w 0xc265ca87a5091e 0x2e1c28782ab0a95 0x116418487b110f6 0x123c3d9858b096e) (w 0x1e843d48429084e 0x2e543d287b50ed2 0x1c0c46486ff10da 0x1392155c70112aa))))))))) (q (q (q (q (q (q (q (q (w 0xaaa184c3330652 0x1aba155c7b51726 0x2c422344b78be6 0xb741f2461d93ee) (w 0xaae1558b9e8d57 0x115243dc8c108a9 0x2025a2c2b11196 0xb1c30e49eb93d6)) (q (w 0xf04556831b058a 0x1ed45c982aa8c3b 0x2d862c58b888557 0x2e1e25682f3094d) (w 0x11cc5d5833715e1 0x2e861178218972b 0x2ec61428baf8506 0xad25d9c0af0505))) (q (q (w 0x97c4564bb58c9a 0xbf45bd4bb783d2 0x2bbe577840096f7 0x2b8a5dcc50d0ac1) (w 0x2b8e397874d1286 0x152c43a850f0f5d 0xbc442d88510f5a 0x1941b683a505ee)) (q (w 0x97c0f482ae90b7 0x17742cb859516d2 0x1e6c5714bbb8bbe 0xdc428a854695c7) (w 0xe8c1ce8230977b 0x2b8c2304bbf88be 0x178432b8bbf0f62 0x2f063da82ab0f4e)))) (q (q (q (w 0x106c21a89431699 0x162c15587a71782 0x2e325e1c7b50f66 0x29125e2c2c705e2) (w 0xb1c5c74a4591a2 0x74c2578bb8971f 0x242c15a85b10bb2 0x1bfc546865710da)) (q (w 0x117439782610bc2 0xaac3d38a4501be 0x106c3da87b30b16 0x271c5e28464948b) (w 0x2b8c2ee8943087a 0x178454686571216 0x2f0420d8a450f62 0x1ed43d9858b1786))) (q (q (w 0x216a4e3c2ab0f4e 0x23443d884650d8e 0x1e9c4e380650f6a 0x2acc53346c78556) (w 0x10d43a689a110b7 0x2f0436380df0f6a 0x2c5a4d0c2ab0f4e 0x131e1628529098e)) (q (w 0x2684522c0f50889 0x271c03282c7058a 0xaac3d38bc10d8e 0x1b1e1d8856e8557) (w 0x26861bd81eb0a99 0xb424e3c5f30db5 0x2ae2571c439086e 0xd0457c4bb98b92))))) (q (q (q (q (w 0x16e257cc5010a16 0x17745e0c24d0b12 0x1a3432b890b0562 0x2cb41b684570d2e) (w 0x183c30f8176965b 0x2f1e2e48ae69787 0x172420b831b0ed5 0x13145964bc996d6)) (q (w 0x1ec41bb8af4965b 0x2f2420d85c915ce 0x3b43874bc98f4e 0x3743b5872f009e) (w 0x2f365b58bcb81be 0x2f263d287a71792 0x109c2148b590981 0x115c22c814b05de))) (q (q (w 0x255446485470a96 0xddc28787010e06 0x1ea42468b010f62 0x1ebc15585a90f42) (w 0x2f3e2e884e496b3 0x19dc20b808105fa 0x109c3a68919015a 0x1e943d087a90856)) (q (w 0x1acc37f86d308d6 0x2f461b78373151a 0x2dbe05680f316dd 0x2a34485894316d9) (w 0x2f4e3a685e10cae 0xde43878bd116de 0x15aa5b7c2ab0f4a 0x105c1d882fd179e)))) (q (q (q (w 0x10ac3a680ad082a 0x2f3c5b78456979f 0x1c0c36986b31192 0x1eb423586ff151a) (w 0x2d663d787a516b2 0x2dbe06e804f0ed5 0x1c3c215874d01e6 0x3cc5e94bcf86f2)) (q (w 0x1c3c1558bcf16de 0xa4c5a44bcf86f2 0x2f3c056874d0856 0x2d261b683770f62) (w 0x2ca420983d90475 0xd4403182fd003e 0xd1c06e8b6f0086 0x9642f9401f815a))) (q (q (w 0xac4332814903c6 0x1cbc14783ef0566 0x1d3400f80f30e1e 0x116421584270852) (w 0x232432b8b4908ae 0x1c0438185e10ce2 0x2d642f185cd0f3e 0x1ecc3b487a10f52)) (q (w 0x7e5e487a70f4a 0x8ee3a680ad1795 0x7a594c04301b9 0x7e3d387a5179a) (w 0x1ec45a3c529168d 0x2d263d5836d06ee 0x232422b8b6b179d 0x2d6620d8bcd0e06)))))) (q (q (q (q (q (w 0x7a5b5c24d0569 0x7e3d287a716b2 0x15640ad8b810755 0x9342dc4b598ab6) (w 0xc462e483109793 0x2e725e6c4cf05a1 0xf6c5074b9d8996 0x2f462628acf179f)) (q (w 0x283a5b5c1d316d5 0x2aaa5e9c2c7099e 0x132c5074bd5941a 0xbf420386c897af) (w 0x2f660ad8b1e8d93 0x2e9e1268ba71749 0xac25b3c52916cd 0x2ce45d64bdb851e))) (q (q (w 0x2f7614782b29673 0x2f7e25481550275 0x12bc26785470f61 0x2f8e297847697c3) (w 0x3dc3a688511279 0x283a428c0df01ea 0x11825f2c2c705ee 0x7c5df87b110a2)) (q (w 0x119442887b097cf 0x8c43d58be517a6 0x7c3d28be70866 0x150c2ef401f8556) (w 0x1bac14c893d10a3 0x5d25f3c0df10fa 0x15aa5f4c5ed0c36 0x115a5f5c6ff0da6)))) (q (q (q (w 0x2fbe1bb8bed9706 0x21f43458ae70f62 0x2fc63d3801f0842 0x151a5f9c4af092d) (w 0x1a444aa85d9142a 0x16925fac68d1216 0x2b2458f4bf7847a 0xb2c5ac84ef0a3a)) (q (w 0x2b3c50785bf0b42 0x13be2f187ab098a 0x115c5e580a90ed5 0x21f4374868b0e9a) (w 0x7c3d98b1f8842 0x2e3c27787b106ee 0x7c1fb82ab068e 0x2fc42e5879f0f4e))) (q (q (w 0xffc04a8b6e89df 0x2f4c0798aab0762 0xddc1bc87b10e1e 0xaac1a387ab163e) (w 0x1ba43a6870315d2 0x13bc00f84210f66 0x1e9c5f885cb0f3e 0x2c7e3458bec89df)) (q (w 0x2dbe16382cb0461 0x119c56e8be70e99 0x14341a0833f0a8e 0xb82233c87d0d82) (w 0x1d3256ec2f3098a 0x2f9e51e842501ea 0x1ba43a68b2f0e95 0x119c3268a210f3e))))) (q (q (q (q (w 0x37c25787b310fa 0xd1c56e87b1147a 0x14bc24d8be71606 0x1eac50782f30462) (w 0xaac5b783f7171a 0x1532233c01f09de 0x46c2d2474b919e 0x119c467c5f709ae)) (q (w 0x283c5c682f315ba 0x7c1fb83470f56 0x119e2778b6f0556 0xddc28785651599) (w 0x1e2c18087b11632 0x1ebc3d9801f0842 0x64288865a89df 0x13ac27282d705aa))) (q (q (w 0x13143d6846b0926 0x1a8c3598a1b09de 0x2a341d983b515d2 0x1ea43c587030dfe) (w 0x1ecc15587690f42 0x7c21087af0602 0x14a455542d7895e 0x143428787b116b2)) (q (w 0xb2c2c485a10bb2 0x283c2db85bf058e 0x1e2c43e83b10dd6 0x1ebc15583470f56) (w 0x1e9c16b801f0842 0xdb433742d788ce 0x2b545c6845f05a6 0x12bc26287b10a1e)))) (q (q (q (w 0x1eac5eb8a0f0462 0x119c3d7830107ee 0xb5c5b782ab003e 0x13be1698b8c876b) (w 0x13bc24984af1465 0x1eb423586ff0d46 0x1ebc3d983f7076a 0x2dbc155801f08ce)) (q (w 0xbcc1f2401f85ae 0x179216bc3c1155a 0x23645c543b58a76 0x143c5b84467925e) (w 0x131424d87b10afe 0x12bc1798aab1692 0xf9420d87af068e 0x2b5619e82d08cdf))) (q (q (w 0x1b9a56ec2dd168e 0xdb44f046e786ee 0x1a2c37584530bb2 0x14a42c4887d0842) (w 0x2b0c3d884c5159e 0x27863d384210556 0x151c3d7850d16fd 0x1b0457483770dce)) (q (w 0x131443e87030f62 0x7c1558347095e 0xd32597c7a70842 0x1fc1dc837305ce) (w 0x1e2c2888a1b078e 0x14345bf87af0602 0x2ba42db85890bb2 0x21f438186eb0ce6))))))) (q (q (q (q (q (q (w 0x158c1a387a10f52 0x1e9c21082ab003e 0x2aaa4f0cb2f13c2 0x18e43ce4b2f8762) (w 0x9342c18b498406 0x2f2a5acc01f0b86 0x2d641d883ff012a 0xddc37384570f5e)) (q (w 0x1a2c3d384210f62 0x1c0c574887d0d82 0x2d6615585bb095e 0x11a4249834917d9) (w 0xec41fe82fd0a02 0x170c2938aad09da 0xd1c5ac84cf16f2 0x1e9c21082ab003e))) (q (q (w 0x1c0c574887d0d16 0x27843d686ff0d46 0xaa422b4b59895e 0x2df25b8c3770a9a) (w 0x149c55683b10aea 0x133c5bc8b7d8b86 0x17742868b710f62 0xd1c5ac85890bb2)) (q (w 0x1e9c21082ab003e 0x21f437586c10d16 0x12bc4f0870315d2 0x10843458bee93c3) (w 0x2e9a5acc87d0f4e 0x10845be85271706 0xb9c1dc4b71803e 0xb9e229834d078e)))) (q (q (q (w 0x1584387815b1701 0x1fc173836d06f2 0xc043c585111436 0x2d643d88b710f5e) (w 0x16242ce85d90a1a 0x2ba44f085b70b7e 0x193434586eb0ce6 0x1e843d4887d0e06)) (q (w 0x1084155801f0ac6 0xb5c33742e78f4e 0xb5e1e084510b8a 0x114430ec61d0ed5) (w 0x19be00f82e70f4a 0x11d44f0cb490b0d 0x1ebc28787b115ba 0x166c12685d90cde))) (q (q (w 0xb5c2db85bf0b12 0x1eac22883c107ca 0x1e942e287a70556 0x21f4375801f05ce) (w 0x7c17387a5091e 0x157c28e8bd885af 0x1112173c5270ab2 0x153422f846516a6)) (q (w 0x2dbc1fb887d0d82 0x19417b84af058a 0x1e92247c01f05ae 0xbcc247866f909e) (w 0x123e00f82d700ca 0x117c23280f90889 0xbdc1628b6f07ee 0x1c3c00f82d700ca))))) (q (q (q (q (w 0xbcc337848f06f6 0x123e00f82d700ca 0x19be239852f1739 0xffc04a82811545) (w 0x1e941f283b10af2 0x1774143870315d2 0x170c2c4887d0dd6 0x29142324aa3803e)) (q (w 0x2dbc55182f108be 0x176428787af058a 0x16dc2c4887d0dd6 0xb5c00f8065091e) (w 0x250c4b54a458556 0x1d34149879e9547 0x106421a876b0176 0x17141e084510d92))) (q (q (w 0x1c0c37586730bba 0x16dc2c48a4510fa 0xaac00f82d7091e 0x37c07c8aa288a3) (w 0xdb41bd870f08ca 0x9342db858908a2 0xaac16b848f0b7e 0x123e06f8a8088a3)) (q (w 0x2782364c0f505ad 0x1114126801f0782 0x11d45df88d10d92 0xb9c58b84c70bc6) (w 0x133c2db85bf0b3a 0x1eac22887b11462 0x7c03282c516de 0x117a228c2ab05ae)))) (q (q (q (w 0xb5c00f806505ee 0x11841d2848e8d93 0x93443e864d08be 0x114420d86c90b7e) (w 0xaac00f82d700ca 0x114420d8bbf0f62 0xa4c278401f85ae 0x15c07980dc8557)) (q (w 0x8ee072823a85af 0x114629a82df0949 0xc12247c05701b9 0x139c2c88305803a) (w 0x6a40c644f18bb2 0x1eb423584928d93 0xd8c47389e185a6 0x2bec4f083e4948b))) (q (q (w 0x291417e8a610762 0x1e8c45c836693c3 0xc643b54a81803e 0x1ebc00f87a31502) (w 0x7c3d189e11547 0x1ecc37f86a3095e 0x2b760a1888893c3 0xc9c0cc85910b26)) (q (w 0x17642a48a850a8e 0x143c58c849509ce 0x1eb43d886ed08d6 0x14c429a852b0f5e) (w 0x1bac35186b313c2 0x21f437f8a8d0d82 0x1e8c3b487a10f52 0x278625787b3003e)))))) (q (q (q (q (q (w 0x18ba5a4c5a10b75 0x2a8a0f6c1ed0c1a 0x14342ac87b10a1e 0x162443e86eb0bb2) (w 0x1eba306c9e10b6e 0x1834298852b1696 0x1e8c43e86eb0bb2 0x27842db8589003e)) (q (w 0x18be2a282b48c1b 0x2c7a4f0c3d705a1 0x1e9c306836d10fa 0x2a8e029876a8c1b) (w 0x8ec1858a9f1489 0xb44257868b0d46 0x114443e86ff0e5e 0x22fc3d78471173a))) (q (q (w 0x1ecc3d58afb0776 0x1e9c00f87a30a6a 0x16da11dc60d0f4a 0x14c445f4a9f85ee) (w 0x176458b8b4a963f 0x16dc50785890596 0x1daa5a5c7af0f56 0x2d2a5a9ca45062e)) (q (w 0x1ecc3d78b53095e 0x2c6428784f09697 0x1bac00f87a10f52 0x1ebc54686b310fa) (w 0xdf41c184f18f62 0xdb45a5852b0f62 0x1a2c37586a317da 0x1ebc235887d0dfe)))) (q (q (q (w 0x1e9400f87a3163e 0xc9c5f04b4b8f66 0x8ec5a587ac96a7 0xda211dc7a70c1a) (w 0xb7c473860d96ba 0x162c14785dc9697 0x2a3448585cb0f3e 0x7c3d185310bca)) (q (w 0x2d6611d87b50f66 0x2d7616382db1719 0x2d2a5b8c02906cd 0x2de600f87a30a62) (w 0x2d2a460c8c10bb9 0x2df600f87a30a6a 0x1a3c436858b0b5d 0x1ecc3da87a708a6))) (q (q (w 0x2df411d836d095e 0x1e8c5ac847108a2 0x1ed43d38b93003e 0x162c2ee45af8476) (w 0x2df617b88928d1f 0xb62371c6e308a9 0x125430a80090cce 0x12c41c1837d0b1a)) (q (w 0x1ea43d88a9d158e 0x1a8c3d6801f0f42 0x18341b1458d8dfe 0xbf455f83668c1b) (w 0xb6c502850d09ca 0x163429587ab0c1a 0x7c3d18a5b08a6 0x1acc43e868b08d6))))) (q (q (q (q (w 0x2e4c3da87ad151a 0x114a2c6c7b30f6a 0x1a2c2c6836d1726 0x16363d787b510fa) (w 0x1632306c6150ccd 0x8ec3d38b590b5e 0x7940f485f28477 0x12e409784948b1b)) (q (w 0x87e10f82128973 0x16622d7c2db1559 0x1e9a30ac6590db2 0x2df45bc4667973e) (w 0x14d43d5847310ea 0x1b6600f87a305be 0x18761e0861d0d7d 0x14d45fa836d1695))) (q (q (w 0x1ebc287801f0f46 0xdb45f646bf8b86 0x1ec435f85351696 0x1e8c59b801f0f46) (w 0x185235fc7b5003e 0x176457783cf05fe 0x1bac57486b3150a 0x1c0c54682910d82)) (q (w 0x1ebc28786ed10fa 0x17142e1879f0f4a 0x158c3d087a90b8e 0x2a7635f87ad0f62) (w 0x18524e3c9c70b31 0xdf4556c229079e 0x2fd454285df0bb2 0x1ea429887af0a1e)))) (q (q (q (w 0x1a444aa87b50f42 0x1e8c2f2868d1216 0x1eb43d88563003e 0x8ec3338a9d0d7e) (w 0xc641b346918f4e 0x14c4551876b153b 0x2a8e1b683890e1e 0x2afe1de859b0afd)) (q (w 0x2ab62ef8aad0bb1 0x115a2d7c5af07c9 0xffc04a8aa31796 0x1c0c57485af0762) (w 0x7c3d1861d0f4a 0x18763d8823b0f4e 0x66c30846918d22 0x151c2a586d7096a))) (q (q (w 0xf3c114837d0b32 0x1bac54285d9155a 0x143c43e86ed0d82 0x1afc3d686910f5e) (w 0x1e9c3b487a10f52 0x199c3d8823b0ac6 0x1b042d585468c23 0x143c37e887d0bb2)) (q (w 0x1ec436c87af0d23 0x1e8c29a8b4b06da 0x187235fc5a9003e 0xdf4541461d9106) (w 0x143c43e86c10a8e 0x1e843d4861d0f5e 0x1eb425883ed0ed2 0x1e9c11d86670d7e)))))))) (q (q (q (q (q (q (q (w 0x1562308c6110f62 0x1741b3461d8672 0xe344d64667861e 0x2bec2ba84508d7f) (w 0x1daa36bc4c5159e 0x199e295838d0cce 0xb441c984cf162d 0xe3436e46d98a56)) (q (w 0x1eac27682d10a0e 0x16bc1de85c30a56 0x1b761c98a0089db 0x16dc2df859d05cd) (w 0x133c18c84ec85cf 0xef435f82e70ed6 0x1e8a173c7ab0b5e 0x42a276c01f0cce))) (q (q (w 0x2afc2dd85850b8e 0x13b436c83bd0b36 0x1b5c17384750f56 0x8ec00f87a30f6a) (w 0x56c2af42e78c22 0x239c586836889db 0xbc06e45af85be 0xef435f466786d6)) (q (w 0x14ac3d58afb1696 0x2bbc17e8a808daf 0xdb4502850d0bbe 0x1e8c29587ab08ae) (w 0x1acc34085a9003e 0xb6c58746d9951a 0x115c36c836d058a 0x21f434586eb1706)))) (q (q (q (w 0x170c3cf87a50f5e 0x1b5c29585c70b8a 0x1e8a36bc01f0f46 0x1b5e36b801f1656) (w 0x2c5a36cc3390ddd 0x1b64502461d8c3a 0x8ec36b87a68db3 0x283211dc2e70c22)) (q (w 0x2a1418242e7866e 0x2c64359895509ce 0x1ea42358a8d0e02 0x1ec4287801f0f42) (w 0xc545d643058f5e 0xbdc59c82d08c23 0x14d42288b631696 0x184423883050f5a))) (q (q (w 0x10a4213841b0f56 0x10843d2842b0e9a 0x7c3d187a70476 0x8344e743058f66) (w 0x290436bc28f0c23 0x1bbe2e6879f0f3a 0x1eca0b9c17309d5 0x8ec21087a50dde)) (q (w 0xe4c49946ef8f4e 0xeec29582d11172 0xc2c20a87ab060a 0x1d3405686ef082e) (w 0x7c3d1841b0856 0x1e9c11d84210f4a 0xf040568414860b 0x1714215874d0836))))) (q (q (q (q (w 0x8ec21087a5060a 0x18bc2da423b8f4e 0x2324436864d08b2 0xc1638186ff10fa) (w 0x8ee3d38b830475 0x1e8c5b788f508c9 0x23f2185c7ab003e 0x229c140462f8b16)) (q (w 0x3d4185823a8ddf 0x12bc507430b8476 0x1ebc5b08a450f6a 0x1e7c351890b1442) (w 0x1ec437486ff151a 0x2a243a687a5084a 0xcdc473856308ee 0x23d422f830b088a))) (q (q (w 0x1e8c11d87ab16de 0x288437846e9803e 0x239c2b18477084a 0x1eac11d8b6f11ea) (w 0x2912378c01f0f46 0x12bc37887af0d4a 0x1e943a686e90ab2 0xc2c22283371512)) (q (w 0x1eac5b788f508be 0x1a9611d801f0f46 0xf922fcc5f904e9 0x23d416d8363080e) (w 0x1eac00f87a316de 0x1ba611d84330462 0x1eac5b788f508be 0x8ec352801f0f46)))) (q (q (q (w 0x23d4222845e8d4b 0x1eac00f87a316de 0x1ecc03282c50616 0x117c374823b0d4a) (w 0x1e8c3d58b6f11ea 0x2b72185c23b003e 0x8a40cc859105ca 0x151c24984950a92)) (q (w 0x106c25786ed0bb2 0xbfc273845f1466 0x1a8c359890b12aa 0x1bfc54687011632) (w 0x1e843d487b308d6 0x8ec5b788f50ed2 0x143c29a87ad0f56 0x14ac3d885310f5e))) (q (q (w 0xb9600f87a30616 0x37c22280f90df1 0x194162846508be 0x8ec5b788f505ca) (w 0xc2c29587b10f56 0xb963d2801f0f46 0x162c5b08b651631 0x1e9429587b108d6)) (q (w 0x2a3448586ff0da6 0x14d43d682e50f6a 0x7c3d185310f5e 0x1e6c22242ff8616) (w 0x194162846508be 0x178432b82ff0f66 0x2dbc47a82e50f6a 0x14ac3d887ab0476)))))) (q (q (q (q (q (w 0xb9600f87a30616 0xb8c5198b5309e1 0x10cc5b082310f6a 0x242c4aa845f0836) (w 0x11ac54687011632 0x8ec5b788f50f66 0x143c29a87ad0f56 0x14ac3d885310f5e)) (q (w 0xfdc00f87a30616 0xb6c1f242ff85ca 0xbfc032830b8782 0x7c3d1823b05ca) (w 0x8ee1ea8aaa803f 0x283a172c5fb04e9 0x59c27342ff8b8a 0x165c2ca8b6889e3))) (q (q (w 0x1ba604f83fe8d4b 0x1bb62f6861b02f1 0x89227ec4fd0b0d 0x5240ce833107a2) (w 0x1f320cec0c30182 0x61c142422584c2 0x10844668bdc8663 0x1bc61f8873087a3)) (q (w 0x11cc28546f98f9a 0x220e55988ac8f37 0x2da2499c2930bbd 0x240a500c4bb097a) (w 0x21fc5ee4a0d8152 0x291628a854a90ff 0x27e2540c18b0509 0x9845a24897912e)))) (q (q (q (w 0xa541584a8387e2 0x89c2ee425b84b6 0x17b2551c2950562 0x2f7255fc1d503b2) (w 0xb4245dc28f1176 0x117c563c43d0876 0x2bbe2e38b0095bb 0xa2614482590561)) (q (w 0x2c360ea81d90221 0x29ac53681630b7d 0x2c6605c841894db 0xa0c59cc22f0509) (w 0x1f0c0028902968b 0x2d4e14c874e9697 0x7cc0e64b59887a 0x3c40ee83d096c7))) (q (q (w 0x2de62ab81ce96cb 0xdaa5bec1ef0399 0x4f40e84b7f80be 0x265c0e84b8194fa) (w 0x162c4604997839e 0x157427985e49183 0x2e2e07a80dc9707 0x1841b44b938156)) (q (w 0x2e9e19a8322973f 0x236e22a88db07f9 0xc7a5d6c0b51205 0x2efe28585030672) (w 0x29e242fc85f0929 0x1ee03d816305f6 0x2c1253cc1590279 0x1602582cbab08e6))))) (q (q (q (q (w 0x17625d5c2150b3a 0x2b7c5344bcb8b56 0x3440d8803e95bf 0x27c4b0403f819e) (w 0x25844da89f4819f 0x10341f241b18526 0x2f3e5e785b6936b 0xb42467c8cf141d)) (q (w 0xb144674bd797ca 0x8cc10c4bd797ae 0x19ae307866a97b3 0x9225f0c50d0a95) (w 0x1624126856b12ee 0x1f524bbc5b70b7e 0x26dc24c4be78c2e 0x4640f78950936f))) (q (q (w 0x162c12b898697db 0x16dc445886697df 0x261c12385890c76 0x261e149875890cf) (w 0x10de20d84370bba 0x27d2575c5cd15d5 0x6e42734bf18dd6 0x222c35b8549092a)) (q (w 0x18b40df4bf592aa 0xd8c36e88b297f3 0x2fee12989709167 0x1bcc4aa81eb13f1) (w 0x2ff61bd86f393ea 0x2ffe02d806113b1 0x2604600c0b713b1 0x206c57189869807)))) (q (q (q (w 0x94c4e749879302 0x301611782a4939f 0x37c4e74c078356 0x17144d1820d0e72) (w 0x273a604c9a51302 0xa3c6044c0b851a 0x2ffc60180dd0bca 0x273a5f3c98117ce)) (q (w 0x94c47f4c098406 0x303648082b491ff 0x253c0e881d3024e 0x1ce43c0892304a6) (w 0x2f9c5ff81b70f7e 0x1e02491c7d501be 0x1f5406e8c0f816a 0x248e5ff89231823))) (q (q (w 0x106420b83d515a9 0x304e03980fa95ab 0x11ac2db8bef1049 0x1efc40e8a79041a) (w 0x304c0e782df0e72 0xcf4571844707b6 0x207c41183e30826 0xbc456a85c90b8a)) (q (w 0x2dc50f89ff01ba 0x2ffc40d8781062e 0x64a609c92317ce 0x265c5c0813d0232) (w 0x15fc1198216982b 0xb460a4c178b0e 0x2e9c1b44c159702 0x144c2ed4ba7943e))))))) (q (q (q (q (q (q (w 0x16142f685890516 0x81410588230bce 0x4bc09b8203041a 0x23ec4858249048e) (w 0x94c15a864d0c9e 0xb7c1f189e308ea 0x207c06e8a1f01be 0x1a640e9802d0062)) (q (w 0x20643f481cf03a2 0x443df87390efe 0x2f9c4918c130f02 0x19345ed469997fe) (w 0x1dfe129824911f6 0x1ce405480dd01be 0x2ffc49187810f7e 0xac2609c699024e))) (q (q (w 0xa3412989019202 0x1efc39c80df1833 0x304c3ac8699024e 0xb7c5c046999246) (w 0x374017802d143e 0x2f9c3c086991247 0x300406e469997fe 0x16c4ec4be79302)) (q (w 0x2ffa600cbe717ff 0x218c5094bff8a72 0x4f40aa85bf121e 0x26e44114863824e) (w 0x23ec12382030b0e 0x74c12982b50c9a 0x106401888630392 0xb4c17083e305e6)))) (q (q (q (w 0x14dc4f384790bc6 0x300406f852d1042 0x276405b89a50e72 0x1a6429c8bff1302) (w 0x18dc129824685c3 0x26ec431c5710da2 0x11ac4d287390bc6 0x14dc4f38533149a)) (q (w 0x218a4dcc6990a72 0x26e40c287d5041a 0xf944d183b108d6 0x293429b89e7109e) (w 0x2dc4d287390a66 0x1a6429c898113b2 0xf042c342e185c2 0x15fc11985868d33))) (q (q (w 0x85c2c349b98782 0x27a210bc3c11372 0x91c2b6824d16a2 0x29a2509c8d30da6) (w 0x14b4401841905fa 0x1de405b8a130d6a 0x14cc526846b1302 0x112c2f1853713ce)) (q (w 0xec44314a1385c2 0x293423587351426 0x112c29b89e70a66 0x6145d8486385c2) (w 0x1f4410688629427 0x178c3bc80b71426 0x268c4c082e10896 0x74c47f873490c7))))) (q (q (q (q (w 0x37c170844b039e 0x300410680d91802 0x1de2431c8631346 0x1f4405c85cd1426) (w 0x2604170844b10c6 0x229c27e832090c7 0x13f62e280b914aa 0x6ac0658a4b0afd)) (q (w 0x7440e4828308f2 0x105427e802b030a 0x17141e080b913ee 0x85c23c81d08357) (w 0x27642e2802b0062 0x300443181ab13ee 0x225c5ee41ab9302 0x37c1c484fd83d6))) (q (q (w 0x300c08381aa90c7 0x269c4f4895c9497 0x213c251847492bb 0x25725ffc5c5042e) (w 0x2aaa4aec9a707e2 0xeec58b83e5093e 0x304e4c082d10756 0xb2c17f84c514f1)) (q (w 0x17944ae8bd31826 0x83412588fb0dbe 0x1ff42968bff1346 0x1cd40d581271302) (w 0xb8422587d11806 0xbfc431880285ff 0x112c3e88c010e2e 0x1d5217fca4d05c2)))) (q (q (q (w 0x218e06f80f31832 0xbfa5ffc52d0399 0x49c39a87d110c6 0x112c6008c030356) (w 0x32402042ff85c2 0x105c0198341035e 0xc6c0c48507039a 0x218c17f85330b92)) (q (w 0x49c60089810fa2 0x292c02d87350356 0x6ae170844b1806 0xa0c1018287139d) (w 0x17340c282ff850a 0x300c52587350356 0x37c4c082e10896 0x23fa0d5c9a51802))) (q (q (w 0x1cf43e187d9041a 0x104c07d8ae3106a 0x1cc0c289f707c6 0x14e40e781d103a6) (w 0xbc403080dd01be 0x6ac18b8a1f13fe 0x24064cc890090c7 0x1f143e4826110e1)) (q (w 0x1f3437c87c70e62 0x1f8c45787de90e3 0x2404147893f0fba 0x2b8c5e7855b10e2) (w 0x5f40e2811d0a46 0x4f457584130312 0xb7c1f18b8114f2 0x37406f853913ee)))))) (q (q (w 0xbc41b682d300c2 0x49c18b8a1f13fe 0x218e0d582e110c6 0x21c6084810703a1) (w 0x6ac29c806110c6 0x218c05b887090c7 0x218e0d5853900c2 0xc409e82df143d)) (w 0x1840e781cd02aa 0x8af8a72 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(2,1026919682631073931),(3,9664806928),(11,6775141880085588885621298107613254),(15,11677712430),(31,544755278406032920444406988938),(50,1094498417932353582),(61,8597119583838905966732),(64,111838108835827811588194388),(68,100949106390483070995275783),(103,11585037213481465929757),(126,1130531),(131,1368202),(132,1400970),(133,12483764403),(134,1859722),(136,14905419600110310195234),(137,1384586),(138,1417354),(139,1482890),(146,194621209362531),(157,11678318759),(158,15436415143),(159,15436464295),(168,127243279689435022388150280),(185,13355924648406880313355),(186,10994520702001000833034),(187,10994736874783114616842),(188,10994736881380184383498),(198,837765199746654346),(199,1053944579064430763),(200,1053937981860438154),(201,1053944578930204810),(206,212523165492200682788326650029407069528578917757329434),(213,123159128170591),(216,34156102421708652494954522),(246,2271877479334687806636249575604240),(254,131953275027600),(255,36574249235882830708793373),(265,282280554095039643588122443794),(267,1126033512673796282),(268,16241819827),(269,16241868979),(271,282280554205729115229634494482),(274,136343267491865),(277,126034796609696959604080660),(280,1013422079767593006),(285,1035949424625959112),(301,175929981050912),(306,2031801),(307,1441182670238515217),(315,423370803921633306),(324,1441184319908610073),(341,940939013525358918276846411805),(347,1715904447135481888),(353,14794739153262386675778),(363,113809990828177),(364,1468216364308684806),(368,123157047148639),(370,1950091627960025114),(371,1026942225236975816),(383,75564763573894493531013145),(386,36574175444404037701009440),(387,12175328513094859710474),(388,1630361895557636173),(389,133605361311945),(392,8892402629447102718157),(408,9224430485583491883162),(455,1026937277300465809),(474,9224453029423641903278),(475,1522266157712302098),(476,282280555201983913344918634514),(488,29319919523412165397970976),(506,297135835857880420980431011864),(539,940902137857234714160907681851),(544,123160135155868),(545,3023201),(552,127558852821199),(563,1022572628183219959589130330186),(566,194620672491619),(567,194621209395299),(568,16242262243),(570,15705358563),(571,16242229475),(572,16040878255),(583,113810192154769),(603,13318999609771288756258),(604,13208413748962376736809),(607,13282160193960348811304),(608,13282196222757367775272),(609,13282196226605859799080),(611,1085496168560591049),(618,136905573867689),(619,1080992019110232232),(620,1117020816129196200),(621,1117024664621220008),(623,299615645609533272574960803857),(630,8892402627796627038377),(631,133055538430023),(632,1630397080600928354),(638,4169446089802912104465),(652,2271899778577775247328590166507564),(656,131957302050988),(657,1067481769849888940),(658,131957301805228),(710,15089945614031377539106),(716,13724918087124272185396),(721,136355885498580),(722,134706416484532),(723,136355885252788),(726,111225640025567413313937456),(727,71939720383748306615525580),(752,3539038),(755,14351864145614343323654),(756,106389936675052951844421657),(757,16778911919),(758,14315123789751604543522),(759,14942159955973048975366),(760,15089733908562725388294),(761,15089887040847405711394),(762,12416606376),(763,9187577558973267345608),(764,1562782060006162458),(765,3547451),(766,599232498668484575047677509664),(767,3514641),(768,3449113),(770,3318043),(771,3416349),(772,3514653),(773,3547421),(774,12064621030353373036610),(775,14647165183078376472610),(776,4243021385370190667808),(777,128452205509049651562856456),(778,2434178864865468816033824912195636),(779,15973703867),(780,3187043),(781,3186987),(782,8892402628897749467339),(785,2629935),(786,2580783),(787,75264487780118976433094795),(788,2482270),(789,2744623),(790,3547439),(791,4464630028177397710880),(792,1396182408629731366),(793,3318091),(794,2892087),(796,51680805052466),(799,3547447),(800,3383611),(801,1008927826727501980),(804,208923114831932),(805,1130563),(811,3547457),(812,14942313105852063088706),(813,2028448957264014187361744988487686),(814,1130597),(815,15436169318),(816,16241475698),(817,16107257968),(818,15052993570294320398402),(819,8781582533071001993355),(820,8412728729038447321295),(821,12212194965348715659298),(822,10470113308),(823,1121529913650503881),(824,3481935),(825,3514703),(827,3187027),(830,113811198836890),(831,2842945),(832,3416411),(834,2842718),(836,16644128888),(839,1711434386572542012),(840,36574175489440034243420240),(841,1657391190910009385),(842,15704604778),(844,1126033512673796274),(847,299615645461936815731579945007),(849,3449191),(850,2454461274167221145002836253540386),(853,15503868105),(856,3383659),(857,3416427),(859,3481963),(862,1126032412088320200),(863,1085492868750647503),(866,1026919683100868776),(867,1666447868389384242),(868,1067455377946534026),(869,1126033512673812693),(871,75868212734612544320389262),(872,3416435),(873,3449203),(874,34760565381068207904145446),(875,517946396499173408),(876,5030634340744270197681624243069128),(878,1085498365973184713),(880,3121529),(881,13909281932424078098464),(882,1126033512673747122),(883,13577312603838975057999),(884,104575551798932480008347677),(886,2150183023526277184971203076702218),(887,1126003273486254218),(888,66526963769398),(889,4169446096401391386641),(892,136345952133174),(893,5030634340744270197681624243077320),(894,3121246),(895,3440734),(896,3473502),(897,3506270),(898,1414180314733232157),(902,8892402621749313249456),(918,1130520),(933,4169432579004030124064),(949,11678072878),(951,123154899656758),(953,12483379258),(954,1441184320109936669),(956,13825556558),(958,14630862938),(959,265742617135022105),(960,15033516128),(962,522468138336780320),(963,1876106),(965,3948026620722459328591),(967,16617155289764583561958767352223170594),(969,133605764063437),(971,6530692400876118867997),(973,75566829915520065695465642),(1063,16309248198),(1064,14020034453360123281457),(1065,12322934001327489499206),(1066,196819561537603),(1067,196819561537571),(1068,1071970524325290126),(1069,51680804864029),(1070,3383655),(1071,1445712661903589414),(1072,2548015),(1073,123160000585823),(1074,1117019166458298457),(1075,616528899981903967922852126770),(1076,1117024664016519257),(1077,1126002723125698587),(1078,3449209),(1079,596759038729620380977033838624),(1080,130853628919946),(1081,1441214006923886609),(1082,1094503917638443206),(1083,3383599),(1084,299616551934922587820161171488),(1085,14056855885013754511392),(1086,3383390),(1087,3984911084076289884192),(1088,544999332895195192),(1089,51681006387248),(1090,436900846807679008),(1091,9224362949183213355147),(1092,2028448957264014187371642338213922),(1093,3481959),(1094,1914086473058533414),(1095,544992735825428536),(1096,175933739204640),(1097,614090803816416130059610947782),(1098,133605428519114),(1099,1445717609974202416),(1100,8412670174545636294795),(1101,8781708627814261244046),(1102,11142297321521979711530),(1103,1441214006924009504),(1104,698109625463693394),(1105,1080949679992578107),(1106,11142315338119512449038),(1107,1466506),(1108,8781663602814647148686),(1109,9261351006325603614859),(1110,175925820325936),(1111,932346839503855755),(1112,36574175489444981777039408),(1113,72846562308897770688823494),(1114,8892366596800853450951),(1115,70125741106289679358845018),(1116,13892706350),(1117,265738769112760346),(1118,136905372786872),(1119,15973834971),(1120,1589837196633538620),(1121,132506252337312),(1122,9597009966),(1123,130307833036972),(1124,3514721),(1125,2892097),(1126,11843246596168608251936),(1127,75264561576132711257112776),(1128,132506252288160),(1129,3449143),(1130,3121473),(1131,4169446095849487859741),(1132,3383643),(1133,240188780772735502628699062304),(1134,3416379),(1135,3984920108318981578781),(1136,29319919527915765092450336),(1137,102265118744634),(1138,1026944424797135008),(1139,127007553347786),(1140,106389051217824415813804064),(1141,539785080026943203427597344800),(1142,123159933214815),(1143,3481903),(1144,1445681871819423758),(1145,123154899664974),(1146,1026944424327389391),(1147,116561924391050),(1148,125909115551839),(1149,3383607),(1150,4464634531777025081376),(1151,247725470517559321),(1152,1116925696628015136),(1153,1130550),(1154,4464630029825859624977),(1155,423364756406321166),(1156,16779108527),(1157,3416445),(1158,1121529910227468455),(1159,1117015859333111863),(1160,136354475016249),(1161,113810192154763),(1162,113812004143243),(1163,1071970522580246698),(1164,14315123807345938333762),(1165,96218006110347),(1166,137455262802098),(1167,115462748365003),(1168,123159933173855),(1169,8781582520426618273931),(1170,12550627418),(1171,8781713157803979792559),(1172,173176772771878),(1173,2213875031463086571546),(1174,51681073496096),(1175,3383631),(1176,2892111),(1177,1711427238203187229),(1178,8892402627246200053929),(1179,16712106041),(1180,9224362949183415115915),(1181,51681073430560),(1182,51680267993117),(1183,1035930179346415677),(1184,8781492448434473517195),(1185,95667981099054),(1186,128653330300989),(1187,13208413754460270542886),(1188,8634085096041432768608),(1189,137455262802130),(1190,8781492448984833310859),(1191,932347939015483531),(1192,614091106047893552814687125672),(1193,16711983288),(1194,3481969),(1195,1008926173768187997),(1196,131957301846188),(1197,1080987070167130256),(1198,7626800096939960102965408405315609),(1199,36574249303445074409619530),(1200,11585037195888474431514),(1201,2066247026330824744974),(1202,3383667),(1203,833263249520951440),(1204,209460992081952),(1205,522468138336845856),(1206,522468138068213789),(1207,1035947767102824487),(1208,31131906138136776894717966),(1209,176479401639996),(1210,3121515),(1211,75264192078228706078154790),(1212,4464634542775094444088),(1213,226503422312480),(1214,1445688469694595098),(1215,2176968029766798254106),(1216,123159933730911),(1217,20106703344301110340738612848971055138),(1218,2028404384168011861222355525255174),(1219,554663938352343402493453508667),(1220,11142315338119445266446),(1221,4280162592937524740134),(1222,2213825487468602064910),(1223,2176927492972105310222),(1224,2941243),(1225,3121521),(1226,1666398390298755122),(1227,71939720181062681064751242),(1228,16643465271),(1229,2213875032012305465370),(1230,265743167159271450),(1231,9150422825756194070571),(1232,1657386792259280913),(1233,1089994268951330911),(1234,123159127515190),(1235,1117015866715603039),(1236,1126020867820241083),(1237,1396172513092231215),(1238,8892357580805304344780),(1239,11585073224686030372890),(1240,11142297321521912561678),(1241,13208332681418425950255),(1242,120410147963035),(1243,1400676115538296870),(1244,1126033512673796277),(1245,619037725761175159315569762355),(1246,9224444022773874122891),(1247,8781708645408595034254),(1248,9224444022773874024587),(1249,1441218404903419936),(1250,13872496541113814548536),(1251,2434178864865468816020628893401122),(1252,34758794281953104350126106),(1253,13651108582383788974135),(1254,1445718706264408119),(1255,270246217567698969),(1256,1071960626908471438),(1257,1071952929991499918),(1258,11585073225236054728730),(1259,2974007),(1260,123159127867487),(1261,1950091627960090666),(1262,1008919578711679034),(1263,1008926175781445690),(1264,1103507267192979656),(1265,1035951074228093023),(1266,1053965472737607775),(1267,1035951073422786655),(1268,9150593980132542062647),(1269,61479147849322818512665291973406031938),(1270,132506252443855),(1271,508965588073840688),(1272,131953073455153),(1273,131951059410991),(1274,1711429987989159996),(1275,133605361270938),(1276,1657386792460615728),(1277,127007486197902),(1278,1026944424931451080),(1279,114363102478511),(1280,2454451369437833468400015279292450),(1281,1080963428250878096),(1282,614091106047893552814687387848),(1283,3800277004654685315114),(1284,2066283060626408685606),(1285,4169450606598893830192),(1286,10537361462),(1287,1121529363693338836),(1288,12416614577),(1289,9224462010780681977995),(1290,16711065705),(1291,16711614569),(1292,16710967353),(1293,1558298803491651610),(1294,1914089222441615402),(1295,113813011087535),(1296,8781713157805590528187),(1297,125908712800351),(1298,32644465531862044113453116),(1299,62871522074282908965781644),(1300,16616688732438838669006218255830958086),(1301,1117012568180719711),(1302,123709354041504),(1303,119860592984159),(1304,1085492869623087313),(1305,136905439903956),(1306,87971266175115),(1307,119860592631862),(1308,119860592631832),(1309,1126034063569477683),(1310,15101173920),(1311,1076455978117480497),(1312,11677409326),(1313,1053937981860438171),(1314,1657386790648651824),(1315,123705394077838),(1316,123705394077835),(1318,1053965471932301407),(1319,1008919577906372654),(1320,1094498968963555482),(1321,16712106153),(1322,1126020317460406426),(1323,133056142303399),(1324,544998783139381304),(1325,436900847076180000),(1326,423388948615282714),(1327,103915929821340),(1328,53332421525578),(1329,1071983718934585510),(1330,75566497793053148128592076),(1331,175925618802717),(1332,1630365194696540234),(1333,13356040329),(1334,16711737481),(1335,9187564047074940551344),(1336,1085498366040080489),(1337,7626978365444732941555844298047513),(1338,72846562335930364978766032),(1339,16309403835),(1340,15638249639),(1341,53332421574688),(1342,932341341543014542),(1343,1071971074416271499),(1344,9224430485583491711115),(1345,36573585135081778722373657),(1346,13577312604388663763017),(1347,120407261945998),(1348,15906644173),(1349,106389936675054052161355801),(1350,3407966),(1351,436900846807285789),(1352,75566497644411818020651146),(1353,63778922938460),(1354,226507180834876),(1355,16309403883),(1356,16309379279),(1357,16779141327),(1358,8781708639361280622731),(1359,136905573933257),(1360,1121530463809020113),(1361,1711543786435682336),(1362,129205167087787),(1363,1126020867819782227),(1364,423371354281492506),(1365,126457931743432),(1366,63140763971218915807341201539184787522),(1367,238048025772061),(1368,10335928353),(1369,2629726),(1370,436900847076179993),(1371,619026543492320480844076245074),(1372,16779141351),(1373,238047958810662),(1374,13208413754460270772294),(1375,14315123789751940145186),(1376,13577312604388260962352),(1377,4169401061505434845263),(1378,508966138500857936),(1379,1026944424931295389),(1380,1121527164602957993),(1381,16309379303),(1382,4280153591239116816464),(1383,136905574195431),(1384,9187564047623488430289),(1385,15200554017583746646048),(1386,75566276427615165891543194),(1387,680007),(1388,8855486620552901755047),(1389,208923651702844),(1390,1026944424058880157),(1391,896344155309446778159685591114),(1392,75567014405474952301674706),(1393,1026942225773822109),(1394,16309428459),(1395,16779190507),(1396,3514715),(1397,986403780672577675),(1398,614091105974102072920221810888),(1399,133606837903547),(1400,619041959436878880848242917580),(1401,114856845266004366298939441),(1402,436900847076114464),(1403,12765845008632473411666),(1404,75566719235055623102767306),(1405,15503868111),(1406,9187564047075276284112),(1407,8781695141208057561256),(1408,16779190503),(1409,15101173963),(1410,619043470741740867471944548554),(1411,96722883896543072376815648),(1412,1441182120549810201),(1413,12765570287955624935495),(1414,14905419600110645796898),(1415,71939720325196013834436806),(1416,137454457479378),(1417,279806791112572900514021892156),(1418,1914091971287842864),(1419,8892402628897749467340),(1420,1126020317460381883),(1421,1657386792527724561),(1422,619042563973575664457735594188),(1423,15772377295),(1424,15089887045795744907298),(1425,133606166667471),(1426,9224362949183415132365),(1427,1121529914053157077),(1428,10738679823),(1429,16779190479),(1430,5050916750347810588588703731908640),(1431,126457663258707),(1432,1053937981860438159),(1433,202867680837692),(1434,51680804995104),(1435,16779108559),(1436,9224223320000834125978),(1437,8117414157133615824923),(1438,856755455959823238822544138314),(1439,1126034063570124883),(1440,1126034063569346611),(1441,145657470096019569166547312004427082432546),(1442,1126002723327918234),(1443,75264524655623515829674192),(1444,136903493353653),(1445,98967590600758),(1446,63777983397948),(1447,14020043460559512240179),(1448,16711614581),(1449,10469482550),(1450,1711504753772953657),(1451,1666466560019808338),(1452,1013431425951047734),(1453,2271889873848535090615370251567138),(1454,133055538389193),(1455,1035948325114331336),(1456,14020070494803673833564),(1457,8892402596457995182222),(1458,29319919523412165397962769),(1459,1121528813870399662),(1460,2292182186367447838471540521107490),(1461,175934277034016),(1462,114859759901043834487046173),(1463,123709353738286),(1464,8781587041621250498699),(1465,51681006321696),(1466,4169432579004097232928),(1467,4169432579003828797472),(1468,72846562331414117410455694),(1469,12766097270135124099163),(1470,8892402596458196713614),(1471,8781582535272575656075),(1472,8781686120811240702094),(1473,8892402629445894406315),(1474,1441205211099496473),(1475,1071983720075436198),(1476,1711431637659377756),(1477,123705595478158),(1478,133055538430150),(1479,133056410894537),(1480,132506655146185),(1481,123707608768654),(1482,5071204111711804489546561457176782),(1483,1085498366039531625),(1484,122105529653225754527596578),(1485,15973834939),(1486,1121527164602958025),(1487,1071971074416623791),(1488,16241893555),(1489,1085498367919333575),(1490,1085498367919333552),(1491,589330188904001236782330003594),(1492,74962366992199753001500882),(1493,9224493566767821971637),(1494,12550627382),(1495,9224462010780950544538),(1496,1126032960300335258),(1497,9224218816400468451467),(1498,226503153811488),(1499,1441218408795824169),(1500,15772475611),(1501,63144820470472317848695823777978089506),(1502,1657386792259280973),(1503,619041959399944855905325367434),(1504,136904767873081),(1505,2150183021712667094620374800023562),(1506,133055538405577),(1507,16175161563),(1508,136905574121529),(1509,14020070490954846142553),(1510,9187564044325960188108),(1511,1121529363693338845),(1512,9187568552323835527389),(1513,1121529364297318601),(1514,8486529216131295183048),(1515,75264561576132711257112785),(1516,16443654323),(1517,175925820325920),(1518,175925820260384),(1519,8560329705973257543854),(1520,1657454962584191024),(1521,133056947904739),(1522,1121529363424747721),(1523,1008919576967233631),(1524,2028384577127457100133599765872650),(1525,522480785271013458),(1526,614091106047893552814687117485),(1527,4464630033674620256281),(1528,1855545176065015868),(1529,1612416766616059942),(1530,1052283189531956009201350492207),(1531,134706416484541),(1532,1950085030084952078),(1533,31131869208611585649680398),(1534,4169446096401324277777),(1535,1085464278964977806),(1537,123159128006751),(1538,103915862720668),(1539,103915862761628),(1540,806177322339401753),(1541,2176963526167170883609),(1542,252231818924048416),(1543,123157852938336),(1544,1008894286991458362),(1546,589330189346723087954289582222),(1547,1126033512673722554),(1548,2176963519570101116953)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539076,get4 s2539076 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539076 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd9c16f80311701 0x176a525c53906d2 0x4dc2f7828f1732 0x16141248589025e) (w 0x193c40a88fb1216 0x814106820b0c9a 0x94c47f82b50406 0x1cdc3f3877b1016)) (q (w 0x1f4c4f180110f7a 0x62423a8811030a 0x2e040188a1f07c6 0x6ac3be853900c2) (w 0x37c170844910c6 0x94c6064b9983a6 0xc40e881271803 0x74c5cc82df143e))) (q (q (w 0x1ef439b853900c2 0xb8422488630efa 0x1cda5ccc0df0356 0x1f4c06f87bd0efe) (w 0x18429c81cf024e 0x6ac3be8b99129e 0x1dfe170844910c6 0x253e23589b70495)) (q (w 0x218c3be877f1245 0x11240d580610a72 0x17433341ab85c2 0xb7c29a877d05c3) (w 0x56409d46679302 0x30323bfc4a5095a 0x3bc39b48638266 0x26de12987369247)))) (q (q (q (w 0x2a43e98c190ead 0x3743be89250e6e 0x4cc4db892311d6 0x278c0d587a51012) (w 0x189413a46678cce 0x199e33387bc8c4b 0x14d416f82e10f01 0x23ae33384491302)) (q (w 0x1d645ccc0e31831 0x1ce43df80a90266 0x23b406e8c110f02 0x6ac33384490f4e) (w 0x21ca333c8eb13c6 0x3ac43148eb81d6 0x1e02476c25303ba 0xd1c4794c11816e))) (q (q (w 0x30463338c1101ba 0x8344dd85cd0fa9 0x77407589a311fe 0xac014871b13ee) (w 0x269439c89d9009e 0x199c6088be71806 0x14024ddc1ab0f4e 0x26ba364c50b0d92)) (q (w 0x92a494c20d1252 0x218609989b110c2 0x3c43968bfb0edd 0x26ec45c80070cbe) (w 0x14d402b805d0086 0x83414287d0935f 0x27dc47f89a30406 0xac01480ef147e))))) (q (q (q (q (w 0x1de43b78735009e 0x26ec22589af0356 0x26be2f280db0cce 0x12b24d8c1dd11fd) (w 0x135c2dc4c0385be 0xd9c1788ad49823 0x2dc06e4c1386d6 0xdac4da80dc9837)) (q (w 0x834149892a936b 0x25405c866d0ee6 0x198460ec0dd150e 0xf8c32f85870266) (w 0x43448189b505be 0x19824dacc1b114e 0x1dcc10b81711252 0x197c04a80b90266))) (q (q (w 0x14c429a80dd0d2a 0x1dac481810d136a 0xa3c4e749299836 0x6ac4948be6936b) (w 0x298a494c9af0cce 0xb7c3bf49af824e 0x834430865f183f 0x10c2f181ab0ede)) (q (w 0x5c42e28661021a 0x1dcc45c85c90d2a 0x199c49485cd00ba 0x1c5c07689b490c3) (w 0x1dbc39a804f041a 0x21843e889a30ef2 0x17142e689bb0896 0x197a3b7c6671252)))) (q (q (q (w 0x198416f8c1d0266 0x103c3b5836b1206 0x1dbc5f380dd016e 0x199c49485e30b8a) (w 0x264424c440f8356 0x85e2e282168ccf 0x1e9a3b7c1df0379 0x22ea430c1ab03be)) (q (w 0x11ac2b5492982e2 0x26ee06b840e9323 0x15225f3c5311735 0x16ec25785891666) (w 0x37c6064b338b7e 0x1efc0998861081e 0x1ce412981ab0f4e 0x254c41c48618f7e))) (q (q (w 0x1cdc0998c00983b 0x37c0d587a503be 0x30864308449081e 0xb6615c860d05b1) (w 0x255408885170a95 0x4dc09786530bde 0x21cc3d98207041e 0x27dc47f82531802)) (q (w 0x1dac008831703d6 0x37c3d487a10ed2 0x4cc0f08c00841f 0x37c0d58389041e) (w 0x77c600420f881e 0x1da606f860d8266 0x27d4142818b0f5d 0x193c3cf890b0b9a)))))) (q (q (q (q (q (w 0x1ecc5338203041a 0x250c4fb8253139e 0x1dac07983170e9a 0x6ac10787690e1e) (w 0x1422107c40f01be 0x59c3a0850d0b92 0x242c0de89f50bbe 0xacc326864f10ee)) (q (w 0x80c503470f83be 0x1734141828102ce 0x1c3c143828f0e66 0x27dc23b813303be) (w 0x83c396872f062e 0x123420780df0356 0x1b3e3678416841f 0xc5c39687690ed5))) (q (q (w 0x6ac107841b0d9e 0x30844dd8861081e 0xb6c19e83ae841f 0x22c2387c36b06ce) (w 0x2f3a3b4c3f104c2 0xad43298bf5095e 0x1f2c235850f0f86 0x1ea60ef87690f9a)) (q (w 0xf8c1dd8bd706c9 0x1edc1478b329163 0x1ea412688b115d6 0x14f40ef87690f9a) (w 0x1b3c4fb87c3091a 0x143c22487bd062e 0x240c3988b1f0f8e 0x11243de840f01be)))) (q (q (q (w 0x83c0d5879d10c2 0x11ac4bb420f9376 0x15be368856e8ed3 0x6f234fc1e10d3d) (w 0x112438c47a98c5a 0x112439b48618e36 0x11243d248b18e72 0x83412247a78f4e)) (q (w 0x184e005861292ef 0x121424384511051 0x1dfc18b810c939f 0x281e29a82df13f6) (w 0x1f6c0ef82530bf9 0x37c1b583e315d6 0x27dc39f87ad0f8a 0x6ac503865f062e))) (q (q (w 0x2f5e4dd840f041e 0x93412b85bf1081 0x78406f85fc9843 0x80c47f4c238f5a) (w 0x3ec06f80cb0502 0x7846108c230fb6 0x2b5417b83950e42 0x178c20c83e306ca)) (q (w 0xc5c4fb86cf17ae 0x197c3e287ad0e7e 0x26ec20781ab140e 0x2c221cac20f139e) (w 0x1aec32b8b0983be 0x29dc4ef817109d6 0x103c45882fd01be 0xc6423889e508d2))))) (q (q (q (q (w 0x14d416f877f1242 0xe544f189fb0356 0x11243de420f841e 0x6ac3d34bd78f7e) (w 0xe545eb820f0f4f 0x20842248812841f 0x188e31181bc872b 0x308641184491029)) (q (w 0x243e4878449102d 0x14ac1b488ab1359 0xb4418783669157 0x22ac16f82db116a) (w 0x11f44c248ab8a56 0x94c12449ad857e 0x3096354863f1847 0xb7c4f18133092e))) (q (q (w 0x22c43d38bd705a6 0xef42e74c27895e 0x309c1b583e50632 0x14ac2f288ab04d2) (w 0x23e410783951242 0x11ac6128494984f 0x308460f89e30266 0x172c2e389e508e2)) (q (w 0x6ac2578c2713be 0x179445887a717ae 0x309610783950a56 0x93412b85bf121d) (w 0x205c2248824921f 0x21840ee81bc984f 0x2c5c4ef839b02e2 0x27942358c210b8e)))) (q (q (q (w 0x21824f2c52b0f4e 0xc641b3839b11da 0x4cc29585e513ca 0x222c24c88618f4e) (w 0x4cc124863b11de 0x2bec1f289e305a6 0x22ac16587a707ae 0xe54490852b0bca)) (q (w 0x309448788f9041e 0x3082476cbd71162 0x30ae54c8c298b16 0x4cc4f182df0955) (w 0x11c23d3c7a7024e 0x2bec60f8319077a 0x30a42b54c2d93f6 0xf941d883bd1842))) (q (q (w 0xb2c4f2849905a6 0x23bc47685b7184e 0x18dc368863b1116 0x309448787a70492) (w 0x30b44f18bd71162 0x248447c85e51156 0x6ac10783950a56 0x834430898a93cb)) (q (w 0x2f9c6158c2113be 0x30b44f189e51532 0x1e9c124863b11de 0x243c47685b7184e) (w 0x22c45eb81ab184a 0x14ac2f288ab0596 0x23e410783951242 0x116c31a8248872b))))))) (q (q (q (q (q (q (w 0x1da4425886904ae 0xd941b68ad505ee 0x212420d83b107c6 0xc5c4fb86cf0832) (w 0x198c3a188430266 0x1f24418883d0f62 0x281c2f2852b1042 0x37c4dd820f163e)) (q (w 0x116e1ca81ab081e 0x1f7c5718c190ec5 0x103c06f88310e86 0xe5436785cd041e) (w 0x178c1b582db1376 0x199c138463588b6 0x267c149846b041a 0x10da333c847109a))) (q (q (w 0x242c2f488230b16 0x92431e86371192 0x106c20780df04ae 0x18f63338840886f) (w 0xa4c0b8820d04e1 0x125c3d6883b107e 0x18ec31b888b11ba 0x16dc12684af0492)) (q (w 0x219a31ec63d0b76 0x834333c5bb049a 0x1d943b0876708d6 0x6ac21b863d0ebe) (w 0x16ec3f1443787b6 0x232412485e9049a 0x126435486a70c7e 0x1f6c3f087dd08d6)))) (q (q (q (w 0x2b8c1ed84370faa 0x106c20780df116a 0xca21bc36d05a6 0xb3c0c784470192) (w 0x32620781ab0242 0x1cac23581ff0c79 0x1cfc39987450e82 0x2c7c5038635086e)) (q (w 0x106c2e285cd0356 0xb441ed8ae305a6 0xdac16d8367067a 0xe54367845b0bc6) (w 0x8244c241ff9376 0x75c0ed804500fa 0x6f40e1896104e2 0x1264354862d0bf6))) (q (q (w 0x5c423582930e22 0x1edc3e5874f0736 0x1e743e487c50f8e 0x7fc3b687b90f82) (w 0x4416985c5140e 0xd9c19e80c915c6 0x6ac1078b1f0b9a 0xb6c1ca89bb0d9e)) (q (w 0x11622d85e306d6 0x1f410485131309 0x1acc4b0827109ce 0x5c435486a10bf6) (w 0x23042f441d78526 0x124c2578bcf0f9a 0x4ac235829303ae 0x1edc3e5874f026a))))) (q (q (q (q (w 0x1e743e287310f8e 0x6ac3df87b90f82 0x3fc20d840f01be 0x2fbc33387b48257) (w 0x1ebc3d9846b041a 0x210209ac1330e5e 0x234c2f48247126e 0x9c432386451192)) (q (w 0x1d7c0b8820d0526 0x1eb439f883b107e 0x37c0d58135103a 0x4cc3ed4135881e) (w 0x4ac09a879f03af 0x2b8c16883db008a 0x2c7c50380110192 0x106c2e285cd0356))) (q (q (w 0xdb41b582db05a6 0x116c2f18367067a 0x1164dd83950d9e 0x1e1c32f813303fd) (w 0x281c022876b1206 0x92a022c1ab072a 0x11ac10684eb13ae 0x1dcc33081710266)) (q (w 0x1dac48186950cbe 0x171402282fd062e 0x281c58f845b0b9a 0x206a022c1ab072a) (w 0x213a064c7fd0896 0xf6c095c2d105ba 0x27a412382030b06 0x295420a89a50192)))) (q (q (q (w 0x103c06b80451302 0x160c08585bc826b 0x126c16e82d107b6 0x1aec31f8135109e) (w 0x85c234847509d6 0xbf452a84150192 0x6ac527817104d2 0x35c20c831b149a)) (q (w 0x1144c089d9081e 0x1cd42258738826b 0x9c428788a283b7 0x18dc35b88dd09d2) (w 0xf6c49b82470c76 0xb741688ae316ce 0x6ac52781711302 0xf944d289a3041a))) (q (q (w 0x253a0ffc0450192 0xb4c0ff89e70266 0x8340d58a4f07ca 0x7fe02289a51346) (w 0x279c355895d130d 0x1b7c275827108d6 0x18dc47d86b711ba 0x7fc4f482470c76)) (q (w 0x4d44d18471041a 0x26940d58a4f02e2 0xbf452a841503b6 0x35c20c831b149a) (w 0x1144c089d9081e 0x4d417f89dc826b 0x260406f84190062 0x27644d2840f01ae)))))) (q (q (q (q (q (w 0x15ba09ac04503b6 0x7fe12386370b16 0x12a426589a713d2 0x268c1f183b1134a) (w 0x32416883c108e2 0x1144c081350776 0x83e09986d48193 0x14a416285bb09b5)) (q (w 0x279c3bf84a90192 0x62c5268471041e 0x8b4119813b0506 0x80c10c811b045e) (w 0x103c06b81ab149e 0xf8c1d889d9134a 0x260409a83c11346 0x23ec4bd40c9808a))) (q (q (w 0x83e143840f01be 0x162c34786e10b61 0x92409384a9095e 0xa1c4d389e9041e) (w 0x8d4131422f8836 0x279a119c5bb14a6 0x27a4117820f1356 0x2fdc11981ab149e)) (q (w 0x62c0188471082e 0x35c06482850502 0xf8c4ec89a5081e 0x4d41e089a30776) (w 0x26d2064c0451302 0x6ae106840f01be 0xf044d180c913ba 0x76c4d28981026a)))) (q (q (q (w 0x8344da40c9808a 0x17140d589a2826b 0x260406485cd13ba 0x11602289a503b6) (w 0x11602280d9081d 0xa0a064c58b0b61 0x5c44c741ab8b9a 0x83e0ee8bdc83b7)) (q (w 0xda2117c1331039 0x14ac1c98b1705e6 0xe4e26284a685ff 0x9c21cac36d14e1) (w 0x23d2148c2050522 0x2052207c4650876 0x118402244378b16 0x15be1068c0a88b7))) (q (q (w 0xde01b80391309 0xe604c80850181 0x15622f4c46b0ad9 0xce42854635899e) (w 0xdec2a646378a06 0x4cc31481c28c77 0x191609989068c7b 0x1d62117c22f0f7d)) (q (w 0xf042bf46478532 0x1a8621584548ccf 0x1112353c11b1821 0x31622f8465018a) (w 0x160452985f50b75 0x1aa60ef85488beb 0x178235dc2f70b79 0x1b5614786cf93b6))))) (q (q (q (q (w 0x5d60ba85ef0c41 0x188641a80050cc1 0x1b863ec80050ee5 0x1da605c85cd0509) (w 0x7340e485370279 0x72c01381068ed7 0x171c10c479f839a 0xa0a3d3c28304fa)) (q (w 0x1e7c14147ad816a 0x109415b89f48f5f 0x1e7a15bc29901ce 0x2fb23d8c52d03de) (w 0x14b40e548618a5a 0x157c19f88c690cf 0x16c08b48a38ab6 0x219c0be81089157))) (q (q (w 0x1b8c2d948b183de 0x1b8e23984a68b67 0x22d621584210ead 0x23b60bd89d10505) (w 0x200a47cc5cd082d 0x1f52483c3790712 0xfc4395490f981e 0xfc439b49218ece)) (q (w 0x28c42af4937902e 0x25762108456929f 0x4924b0c92f06a1 0xd32092c5f30d3a) (w 0x16c00349818602 0x2954190498780aa 0x614084498b8832 0x14cc2e58bbe931f)))) (q (q (q (w 0x6ae05c81aa9347 0x21124d2c58b1009 0x162c39349a78b16 0x3740148282936b) (w 0x14a423a49bb816a 0x28f422249d18a4e 0x11ac3e249d788c2 0x1bbe4dd86ee93b3)) (q (w 0x268a4ddc90b0c91 0x14cc44d49a3830e 0x276e2c48b3e9137 0x277616282c70889) (w 0x11824abc8b512ad 0xdb423249df93ba 0x279620d846093c7 0x172c2e38471094d))) (q (q (w 0xe7c1d282d093cf 0x27a62998b7c873f 0x141c28285c308ed 0xb1c56c85be940f) (w 0x1e3a526c5bb0b4a 0x66c0a48223065a 0x15242ed85d90a8e 0xc6c05884168f1f)) (q (w 0x278e06f89e2949f 0x115a1d5c2cb0755 0x12c42a44a7186ee 0xb1c51884c695ab) (w 0x1314294855a898f 0x2cfe02181cc95b3 0x15742b0852909b1 0x2efe369857096cf)))))))) (q (q (q (q (q (q (q (w 0x2f5e22780451569 0x17925f6ca3108bd 0xc042004bef8a5a 0xe9e1d382d0981f) (w 0x304623083db13ad 0x2b1260cc5891699 0x13342534ac58a1e 0x309626582d09843)) (q (w 0x309e1cc805906cd 0xa86150811f0545 0xa8e07782531669 0x2236235888d0e01) (w 0xf92614c2f709b5 0x155c5ff4c2b8812 0xeb226bc2f709ae 0x117c5ffc2c70596))) (q (q (w 0x2aaa616cbcf141e 0x72a617c3e505e6 0x19ac1834c318052 0x19ae02f8a4a860f) (w 0x17d2525cc31039d 0x5640e74c318b86 0x6144384c3382ba 0xb1417f4c3583a2)) (q (w 0x4f40c2811285ff 0x17942e78c351702 0xf4261ac53900c2 0x13444514c3781d2) (w 0xf9417985be9873 0x253602d894c9877 0xa041418185114d 0x1f241bb87ba987b)))) (q (q (q (w 0x310621a8460987f 0x20c1018589047d 0x242c06082730bba 0x310e149860711ba) (w 0xc42291c4890a45 0x14cc49343118a4e 0x2bf62948afc924f 0x1a62613c539184d)) (q (w 0x14a449a46998b8a 0x2eae2e38baa926b 0x279a4f4c17f13d1 0x14d460149e78bc6) (w 0x2f4e1648bd29807 0x2b824d6c1051359 0x172458e4ae19296 0xee615e83b8963b))) (q (q (w 0x2e0230ac4830c29 0x170c5824b818a72 0x5d60808174960b 0x307a2b7c0e30add) (w 0x38c6054c1f8a6a 0x26c607589b09817 0x30e25b2c44916c9 0x170c5ca4c398232)) (q (w 0x2da62408b68972b 0x2e0a1e8c44907a1 0x11fc5004b838a4e 0x1a9624086a49403) (w 0x30da4c1c47f1305 0x14e460a4c378892 0x2cb62948b2c982b 0x26e236ec52b0db9))))) (q (q (q (q (w 0x112c53849b98b8a 0x2c762988b1c94e3 0x2c122d7c5350b5d 0x4844304b058a5e) (w 0x2b0e2258ac290c3 0x2e523c5c44d0f15 0x3bc5414b958a5e 0xade0f582b69507)) (q (w 0x1602622c28d1275 0x1252372c6e50b4e 0xc546094c4788d6 0x312e24f8a789893) (w 0x72c52581a90325 0x313e16288c6989b 0x2bc2628c335063d 0x314e24282cd0912))) (q (q (w 0x315624384890ab5 0x1e7a627cc4f09b1 0x2e1c26d479f805a 0x2a406e4b87894e) (w 0x179262cc05b18af 0x1641b44c5b8b8a 0x1404018818c98bb 0x12dc2604c5f8a06)) (q (w 0x130626285b8896f 0x16e638d837b0ff1 0x18de28186370a49 0x318641c80050d11) (w 0x1612631c30109d5 0x14b45cd4c658b12 0xbee17d800e98cf 0xb625cdc5271735)))) (q (q (q (w 0x162c41a42d987d6 0x162c3104c699072 0x31ae63480050d12 0x31b624280050219) (w 0x20122d2c3d70b49 0x2122637c72706f6 0x6645f44c718b16 0x31d629985e498e7)) (q (w 0x31de3e5858b0f99 0x233a63ccb030645 0x12c42d84c7b87b6 0x61c29987ae98fb) (w 0x21c01b4c7f8b96 0xde06180c1010a 0x27e2060c31b15d5 0x2d8a4c9c9f51326))) (q (q (w 0x2f8c2844c818a5a 0x172c55c4be38a0e 0x3216257863a9907 0x140a643c2f70b7d) (w 0x228a644c637035e 0x1bf43474c4f989e 0xffc4ed85dc9917 0x21f457486eb13b7)) (q (w 0x230422a4c8d8e06 0x323e10682469183 0xd8c1b4802b0e59 0xb401889f69923) (w 0x189631281be9927 0x143c14c81df1415 0x14e43a1872f0962 0xf5457d4a0b8a56)))))) (q (q (q (q (q (w 0x3256022873d11ea 0x324264bc05d0e59 0x325664a853505be 0xd9264cc4650089) (w 0xf9464dc40701b2 0xb4416d8c99193b 0x11439e84310866 0x327e0f588d69933)) (q (w 0x217424982d31921 0x1cbc0ee82b30c9a 0x11ac5e784af186a 0x325439f873d0ac6) (w 0x1d0c29584dd0532 0x1cac07b8707193e 0x1cdc23280df01ea 0x16ea61ac0451932))) (q (q (w 0x1ccc2c48bab04c6 0x190448580cf0bba 0x774159864d0c9e 0x19ac1914c918532) (w 0x324439789ff066e 0x30d453a84d10e8a 0x11d464f87430a56 0x325420d873d09ba)) (q (w 0x1c1c07a872b01be 0x1cdc022846501ee 0xc643964c359932 0x242c32485049923) (w 0x83c4c6864f02ce 0xd9c397804303ba 0x11dc3998c9113fe 0x1d042988a9917ce)))) (q (q (q (w 0x1cac3838299186a 0x119406f80f501ee 0x192664a80450836 0x324461acc9706cd) (w 0x327c3834c918a62 0x1b6406f80f70e86 0x27745058c3508ca 0x325439f873d0e56)) (q (w 0x1143a38c910e82 0x106c64c87370c92 0x282e07a84648c93 0x2dd2324c0450c92) (w 0x2dd6073829903d6 0x17dc39587470962 0x1d0c1ed843b0e0e 0xe441cb88f50732))) (q (q (w 0x325439f864906da 0x25aa324c0450e7a 0x39c61ac2991332 0x30b439887470b16) (w 0xbdc21a872b0836 0x1d141cf87070746 0x10c416882f1109e 0x28e4022873d0866)) (q (w 0x37c61a4c2d8c92 0x1d1c2c58465186b 0xdec5ba4c91808a 0x2f4c2578743192b) (w 0x29243838c91141e 0xf043a287310e5a 0xb4421a872b0816 0x28e42198c2d0862))))) (q (q (q (q (w 0x192439a80450e7a 0x37c4b64c918836 0x16fc2328589049a 0x11e43974c978b6e) (w 0x4cc62d85c50cce 0x162c14c89010e8a 0x119406f8c350b12 0x1cc464b8747008a)) (q (w 0xf9416e82f30e7e 0x1cac1688c2d1922 0x28e421a84310866 0x106c39e80450c92) (w 0x192647882ae88f3 0x23c639e80050e59 0x30b63fe80050ef1 0x30d63ff81330f75))) (q (q (w 0x2022648c46b101d 0x2bfa64bc7f90602 0x327e2628c998a52 0x1f1a650c0491009) (w 0x296a651c7b702e2 0x1f543998ca587e2 0x32943a24ca7808a 0x1df2652c0451046)) (q (w 0x32a633687810846 0x1a655c0050f01 0x206c6554cad800a 0x20a4002865e9957) (w 0x6fc3158350995f 0x1ea63d485e08c57 0x32c63e681331081 0x213a659c529094d)))) (q (q (q (w 0xbc442742f385e6 0x229c18b8c2e996b 0x1b2c42785830936 0x27dc17982d107b6) (w 0xf042e2841514aa 0x12542c48a3a85e7 0x234c35185b10c62 0x59c0de4a3b90da)) (q (w 0x32e60ef82b2996f 0x4421a2c3450a49 0x121c2db4525844e 0x4cc41d4cbb8916) (w 0x32f60e088a50f8e 0x32fe3e38a990f95 0x2d8a59ac2551669 0x17e42004b6380aa))) (q (q (w 0x330621386588bf3 0x2c82661c2611709 0x163436d4b21852a 0x5e600a8178998b) (w 0x1992428c85115e9 0x1662213c429084e 0x702662c227198a 0x23a20bcc1bd02f2)) (q (w 0x10a466048e987da 0x331e09484be9983 0x4962c585970249 0xb5a5e5cbcb08a5) (w 0x3d43774cc98156 0x15406e4ccb8156 0x333e0c481cc999b 0x28d2668c6b709cd))))))) (q (q (q (q (q (q (w 0xc5c0834cd38152 0x27ae4b289ea99ab 0x14c66bc31706cd 0x336e0e98b7299b3) (w 0x228a610c1391841 0x1c0266ecad90352 0x178266fc50f19a2 0x74c45642e585ca)) (q (w 0x146c186850699c3 0x33961cc846499c7 0x1184673c43b073d 0x1b6c2cc4ce988ca) (w 0x177c270840099d7 0x242c34089da99db 0x25761c4895c93b7 0x11b2677c39f08c9))) (q (q (w 0x16243634cf18d3a 0x253e267894e8d8f 0x130a679c42315e9 0x130e24a849905d2) (w 0x28a23cdc5c30f35 0x5a40b781310252 0x5be1f6845282d3 0x1b3a229c4210bb9)) (q (w 0xea423246cf82e2 0x33de293855c99eb 0x33e607b83a908c5 0x142c4e0802d1825) (w 0x33ee0f9855c9383 0x33f60d181af0a0d 0x15742af851f1799 0xe861d083a68a3f)))) (q (q (q (w 0x5c413843a78a3e 0x9c403e821e8a3f 0x64c433421f84ea 0x1abc2614bcd9496) (w 0x77c5b944c38be6 0x285650a85da8d5f 0x1d92312c1710c49 0x7744e14cff8b16)) (q (w 0x2ece0c28bb29387 0xa12255c2d30955 0xad252fc28114be 0x17c53e4d0183ce) (w 0x340e14c875494fb 0x30c62bc857d1861 0x241c38b83770e49 0x10841bc87f6920f))) (q (q (w 0x1c1a682c45508b2 0x2d32683c71104a6 0x7dc2af4b4d8842 0x1cc2684c39b09a2) (w 0x12aa112c999044a 0x77c49d44ab824e 0x343600281089a17 0x343e0fa81f70d89)) (q (w 0x26360ee80491319 0x29c2560c1df1581 0x1c62221cac10886 0x2acc1334ac18842) (w 0x344614c87629567 0x232e53888cb113d 0x2c32689c1df1325 0x1e2c3f74d158cb2))))) (q (q (q (q (w 0x2d9268bc2bd0fce 0x2aa25b2c71106f2 0x27c3aa4d198406 0xc9c2004d1b8fee) (w 0x107c5468af50d02 0xac444f8d109a3b 0x348659084269a3f 0x1c42691c2990ecd)) (q (w 0x267c4234d2583ba 0x349e1468708933f 0x2cd2694c2ed0c29 0x8345544d2b83be) (w 0xc30180a49a5b 0x19fc1fe400380fe 0x180e1808760814b 0x34be07480f10e11))) (q (q (w 0x5ba698c4690931 0x143c401416f86e6 0x9544034d339002 0x9546304d358f76) (w 0x143364b4b9696 0x34de002866298c3 0x202c3bd87e71111 0x20bc3f888889a73)) (q (w 0x6cc45148898f22 0x10844084d3b8ab6 0x34fe37b85dc9a7b 0x17be05080a30bdd) (w 0x211a566c50f1599 0x350641d884318fa 0x1f6c3ef8c7d0fc5 0x8f611e858098fb)))) (q (q (q (w 0x211c3b380cf102d 0x5c442140cf8fc6 0x26ec2ae4d438fbe 0x351609381649377) (w 0x1d0a6a3c31b0225 0x143be4d4981de 0x34de4188d369a97 0x353639a83f1100d)) (q (w 0x352a6a7c3771109 0xfc43f14d4b901a 0x354e1f887069aa3 0x115c6a683790e52) (w 0x1c7c6564d5588aa 0x23c40728c60995b 0x35466a887329aaf 0x35526acc42b0ea9))) (q (q (w 0x12438c4d5b8842 0x7840e04d5d8fee 0x357e40987191aba 0x355c47880e50eb9) (w 0x355e69985de81cb 0x356c56089371a09 0xcf421f4d059aaa 0xee01d80789aab)) (q (w 0x1c9a6adc0b10825 0x239a6b0c80506f2 0x224c6148b8f19aa 0x123416f89cf08a2) (w 0xde44b04893970e 0xf5c5c649618d16 0x41a614c2df15f6 0x12c44474cd5800a)))))) (q (q (q (q (q (w 0x359626488a29ac7 0x15326b3c1710f51 0x12c45624d698d82 0x210c63885e89ad7) (w 0x143c4d345e99092 0x35b61c489f8934f 0x142a6b7c50f1525 0x1d74630450b8212)) (q (w 0x1c241c4876298c3 0x35ce4fa88129ae3 0x306a489c0a91225 0x1244034c1b809e) (w 0x32843934d758e52 0x58e0b182fa9943 0x199a17dc1b50689 0x121c17943458b8a))) (q (q (w 0x199e297879a85e7 0x2d8a263c2c9098d 0x11344c0479b8a5a 0x2d8e2988ce29303) (w 0x334a671c52b1a11 0x112c4744cd381e6 0x2576224895c91d3 0x2f924a8cc5512a1)) (q (w 0x11fc25b4be58592 0x2fa60808be8896f 0x1462639c10118e5 0x41409245198902) (w 0x253e163894e824b 0x28a20b4c10302d1 0x4841d34a298206 0x29364a98a4c874f)))) (q (q (q (w 0x15fa01bc0e1006d 0x26fa684c4730b86 0x14e45cf49bf8a62 0x5be225816e973f) (w 0x492225c44d181d 0x7d41d341258906 0x11262248b4c874f 0xeaa5a6c37906a1)) (q (w 0x17a441e43ab858e 0x6a468645e99096 0x2aa404f8760981f 0x143c40f4d778d9e) (w 0x189614986249af3 0x1f726bdccd30f01 0x10943a84d7d93f2 0x6cc31b4d7f8fa6))) (q (q (w 0x1b3c6bb88109b03 0x1e3e3c785b09aef 0x33fa627cc4f12a1 0x10dc2ef85db084a) (w 0x14cc54b4d838bb6 0x361e1c386589b0b 0x228c62781591799 0xdb466b8694979b)) (q (w 0x18ec2a6850f1a66 0x361a31dc4b115aa 0x24843ac4cd78702 0x362610185849b0f) (w 0x14cc50381c706cd 0x9cc5a086e8838f 0x11925a0c64111b2 0x2aaa6c5c9df196a))))) (q (q (q (q (w 0x14cc45f4d8d8782 0x300c0ac88929b1f 0xb420acc53508a2 0x10943fb46ab8d56) (w 0x10cc26382d09127 0x2b82263c5c90862 0x59c1384d918d96 0x3656043822a9b27)) (q (w 0x333a6cbc8ab18ad 0x42431b4ccf80a2 0x366607787328c6f 0x1f7c3a1828f1985) (w 0xd9c0d789589987 0xc6402f81cd140e 0x114a0d7c5330312 0x1f8243dc42110f6))) (q (q (w 0x1ea26cdc2b1051e 0x19b26cec28302ce 0x188c1594d9f8156 0x368613087448c47) (w 0x368e18a85310d91 0xa126d2c53906d5 0x10844284da78212 0x21f43758b73051e)) (q (w 0x333e2998cce90a3 0x352a6d4c0b50d11 0xc45b84dab83de 0x1460288c8096e3) (w 0x3402640c52b06d5 0x774452425f84be 0x1b92680c7410e0e 0x36b60868117114e)))) (q (q (q (w 0xb1416683391409 0xc7a587cb0f06c6 0x3bc383431f86b2 0x11ac6314daf81e2) (w 0x36ce365843e9b63 0x3366295839b19b1 0x194c4858a1517e9 0xa6428782b30c9e)) (q (w 0x11250ac46b03be 0x2fb446748e591ca 0x74c5bb4bf5808a 0x32840ed87269b6b) (w 0x1d42650c7e1108a 0x16d26dbc28f0532 0x2174436849305b2 0xe041c3864d0ca2))) (q (q (w 0x12c40f58b7710e6 0x11343ff42d984c2 0x11344014381901e 0x113438c43879026) (w 0x269422684369b73 0x147e147851e886f 0x21c26ddc96d0ea1 0x105a6dec53900c2)) (q (w 0xa3c4b54dbf8626 0x23d41b14dc19b76 0x371601583689b87 0x1141de83e31b85) (w 0x12c41308b769b87 0x37262cd85f69b8f 0xac44398d270e25 0x119407a89dc9a4f))))))))) (q (q (q (q (q (q (q (q (w 0x1bac3c74dcb88be 0x1ad4358886d0d82 0x12c44af8a6907d6 0x264235ac46b0a1e) (w 0x21744b28abd15ae 0x10423c7c46b0dd6 0x1e3c5b0491f923e 0xc4e18984108f1f)) (q (w 0x3702208c58b0f1d 0x3ac4da478f84c2 0x12c41308dc70b62 0x16c40f589b492bf) (w 0x257e258826112be 0x233a443c0b7110d 0x121c30e499187ae 0x121c37d46d98db2))) (q (q (w 0x28141a086fb962e 0x2c3e2958b0f05b6 0x1e3a01dc1f50075 0x12242ac41f58b16) (w 0x2dc6df4b61890e 0x370614c88fc9b7f 0x29d26e6c45f0089 0x373e2e48409185e)) (q (w 0x37463e8844d0fa5 0x2a726e9cb5f1461 0x4346014a9d80ba 0xda40158dd5820e) (w 0xc4e1898a649baf 0x3766226837b0e31 0x376e3d1844d0f49 0x1d5a6dccdb90e2d)))) (q (q (q (w 0x1c226eec755089a 0x131c5804ddf94ce 0x273c59188f49bc3 0x25a42ed4de3891a) (w 0x2c965928a6492d3 0x218a0ffc20d03fd 0x371c3e2486384aa 0x37526f2c7c90e62)) (q (w 0x2c926f3c8e70632 0x17141e08dcd123e 0x16bc1878dd4923f 0x80c6324de991ce) (w 0x1e72632c2470b62 0x1d3c3e287c7142a 0x28563e487cb0f9a 0xb426f5c9d118b5))) (q (q (w 0x17141e0894b0616 0x20b42588acc9bdb 0x20c441c8c691052 0x239c19b85ae959b) (w 0xb9c57c4b0f961e 0x2be62e186cb15c2 0x17da63dcc7b0bed 0x37be1ea83db15f6)) (q (w 0x1c440edc1db0f6d 0x3dc06f88c50f8e 0x1e726f8c043008a 0x37c3e3871103b6) (w 0x1240edc04501ee 0x3dc3dd87110f3a 0xdec27e4df3808a 0x1f1c38887b71beb))))) (q (q (q (q (w 0x23f26fbc7c90f76 0x3d406f8c711a22 0x1243124df9808a 0x1f1c388879d0f6e) (w 0x371a312c7bb0e9e 0x1c4439881eb06f6 0x1f243dd87cd0f8a 0x37ee02280f701be)) (q (w 0x20fc3af89c90fb5 0x37f602280f501be 0x18c26e0c4371b81 0x224a318c2030266) (w 0x224e2a585df1bb2 0x2c526ffc0b90ddd 0x26d4329837b03d6 0x2c5647e82b1134a))) (q (q (w 0x23f2700c0e70e0d 0x31a43ae829901c6 0x381622688109c07 0x381e1c38d330a1e) (w 0x2002704cd170fc9 0x269c58a4e059c0a 0x3dc06f829911fa 0x37e66fc8e0b808a)) (q (w 0x143c23680811089 0x24644b486190cee 0x383623f85ab0962 0x269c2c58c6f0a8d) (w 0x1fbc70649a78b62 0x23ac1bd889698df 0x1c24395876103d6 0x1052706c7630eaa)))) (q (q (q (w 0x38c39e4e0f81ae 0xd1414c8c6912d6 0xb44242848b0eba 0x106c2198431086a) (w 0x384611280451b9a 0x16ac4d289a11369 0x3dc06f8b1512d2 0x37c2324b15808a)) (q (w 0x2da41038d949c27 0x12f43f3877b102a 0x16c41f583f3084a 0xa6421b8dc10bba) (w 0x1944436864f1216 0x81e51b825514ce 0x12e409386e30701 0x2c23784db02a2))) (q (q (w 0x335c5b4869b0282 0x28042da8b7507e6 0x28dc12a87e50eee 0x143c240886d03d6) (w 0x16542b18e07070e 0x280225cca2b0b2e 0x11344d087e70ef6 0x28ac2ca85970972)) (q (w 0x138420144b9870e 0xe468d899d0772 0x120c3fb88010fa2 0x181c32688d912d6) (w 0x299c327890b0bbe 0x179a01ccddd0532 0x352c62180970136 0x4a4096806503de)))))) (q (q (q (q (q (w 0x144c088800b02a2 0x11343bd88110fa6 0x11448c86590072 0x120c3288e09146e) (w 0x242c2ef8e0712d6 0x377414c8a670c9e 0x12bc26483f303a6 0x21bc502855d0542)) (q (w 0x9942f185c70ab2 0x10dc07b8db908f2 0x25ac2cb85950b16 0x38142888e070a1a) (w 0x299c327890b0bbe 0x28dc12a846501be 0xa646e6841b1456 0x288c0228add1bba))) (q (q (w 0x25e2f280399c22 0x376c1c086310b01 0x28dc296852913a2 0x177c7038039012e) (w 0x162421b88fb1216 0x299c4b5864d0c9e 0x2b7406f8ddd0532 0x28dc12a804508ca)) (q (w 0x106c7088a231456 0x184c5b440399b9a 0x215c42a8ddb186a 0x12c429983f31bb2) (w 0x12e40f589c51b8e 0x2e541c08aed070e 0x21b44aa85df0a1a 0x16542cb885d1216)))) (q (q (q (w 0x193432786510ca6 0x299c4b584791b72 0x95423280df01ee 0xa6420d8a2b146e) (w 0x1146e68ac71bba 0xe601c8e111446 0x10dc4b580e31471 0x2b1c6ee82990072)) (q (w 0x28ac12a8dcd0836 0x1147088a371446 0xb2c1df8a648073 0x75c0e040978b8a) (w 0xd9c02181db197a 0x5464ff85e30b8e 0x35042ec850f1a21 0x11411280f50bba))) (q (q (w 0x1c4415b87c883af 0x1ef43e381db8e9e 0x16242c08203048e 0x242c436815103ae) (w 0x193c328887711f6 0x1944f882b50c9a 0x2c3c47389ff08ea 0x106c01c82cd066e)) (q (w 0x89407b80f501be 0x76c65f4151808a 0x19ac4f888ff0f7a 0x2c3c2c288a70406) (w 0x11d416783d507b6 0x8940a885af088a 0x37c07a80f708f2 0x5462b18039008a))))) (q (q (q (q (w 0x75e07180eb0e11 0x546022815108c9 0x37c0edc22514cd 0x20c42958b608807) (w 0x20b43ae871f056e 0x54422f44b9901a 0xadc40a4151808a 0x162c4da8c71108a)) (q (w 0x12c44bc44bd99fe 0x34443b0875f0a1e 0x12f625e896b0532 0x11c420d8b0f02b2) (w 0x89407b80f501be 0xe4022845f008a 0x546022846502a2 0xadc4258b0f08bd))) (q (q (w 0x3dc3b387291332 0x205c01c804501ea 0x11940a888470f9a 0x266425c4151808a) (w 0x1f0c02280f501ee 0xe4022815108ca 0xb6409b8c0082a3 0x3dc39e871f03d6)) (q (w 0x1f0c23d804501be 0x204c21284bc85b3 0x1d8c39280e70ec6 0x136e700872a8973) (w 0x16be39280eb0e85 0x1b822daca990071 0x44c3368be70ade 0x2a743308903022e)))) (q (q (q (w 0x119423c80f50a62 0x360a309c04508be 0x25b438446318532 0x454309469b936a) (w 0x16d4309c531153a 0x18da01cc03902a2 0x384401c4151822a 0x41c0898b868073)) (q (w 0x201422688148b6b 0x1146e58038889b 0x263468d82748c6f 0x3032371c28d02e2) (w 0x21be3e687b51962 0x25e616e8c2b0bc9 0x20f441d893f17f9 0x177249fc7ff0e42))) (q (q (w 0x18ec4e2cd1118e2 0x193c329890b12aa 0x15bc3ef463b856a 0xa644c94a019092) (w 0x18ec403884706f6 0x3d470680df03d6 0x18ee022822501ee 0x18ec54ec69b0e51)) (q (w 0x383406c893f1402 0x17142e68dcf1bee 0x3dc07a80df0592 0x25e423c841b044a) (w 0xe431b804508be 0xa642c5896a8c77 0x25e62c587b2927f 0x25c231dc63b0bc9))))))) (q (q (q (q (q (q (w 0x22fc31d4b0f8092 0x7ac6e3463b8c6e 0x5460868150917f 0x18ee022863b08c9) (w 0x2dc23a84f513ed 0x213c6d68ae105ba 0x2e1e2f182c70782 0x37c3aa89a512d9)) (q (w 0x20fa4d2c04501ea 0x25e62c58979161e 0xa644a18b0f0ebd 0x37c34d897912d6) (w 0x250e02280f701ea 0x37c3a78c7712d9 0x250a4bcc04501ea 0x2682587c52d0a52))) (q (q (w 0x194c2d58c7112aa 0xa642018df912d6 0x26944bc8b0f1c1a 0x3d406f82250d36) (w 0x2e1c20d804501ee 0x18dc31d804508be 0x250c4d245ab8072 0x14bc29385331bf6)) (q (w 0x2e1c20d82250b56 0x18dc31d804508be 0x35d44b845ab8072 0x14b429487b51082) (w 0x3dc39487cd01be 0x14bc420469b808a 0x26845b48847096a 0x177c34d884b13ea)))) (q (q (q (w 0x16442c9890b12aa 0x100c4b5864f0ca6 0x213439487670532 0x16ac40387990fea) (w 0xb8c22f841b170e 0x18ec01c82250c6e 0x11407b80f501be 0x117a25ac04508ca)) (q (w 0x326c22f4591880e 0xb6c022863707ca 0x1142328039096a 0x12d614c89f48073) (w 0x381a2d5c29912d1 0x18de2868acf172a 0x82c09781371309 0x21c400888ff1802))) (q (q (w 0x215442b821d0906 0x16dc257864d10ba 0x259c455838103a6 0x277451185f70aba) (w 0x193c48585df0a1a 0x98c07b811f0562 0x25ac2c485bb14a6 0x94c06f845f0836)) (q (w 0x377414c8a371472 0x144c01c804501ea 0x170c2e38e051ba2 0x242c2ef86370bca) (w 0x25ac2c482b10c9e 0x28e412980df0836 0x3d46ee8299146e 0x18ee01c804508be))))) (q (q (q (q (w 0x18ec4e885e30b01 0x98c11686370bee 0x16242ef85bb14a6 0x2774327896b1216) (w 0x94c22f82b10836 0x377451c8a370532 0x11407a80df1446 0x6ac60b46378072)) (q (w 0x44c15284751926 0x167413181191a8e 0x30ec06b85b713ee 0x3d41e08aab185e) (w 0x10c465d812b0b8a 0x25aa31dc0450866 0x16dc126869b8b12 0x250e06f87b58b7e))) (q (q (w 0x11431b863b08bd 0x42c2c246378072 0x18ee2cd83bd0b76 0x37c40038bfb0cbd) (w 0xd9c032804300ba 0x18ec2228b0313fe 0x3d44ee80f701be 0x18dc6f4847508f2)) (q (w 0x29dc54c80450072 0x2e243b049858c6e 0x193c14c8d111216 0x3d406f82b512d6) (w 0x235c3e449a5808a 0x94c3de87c70e9e 0x106c07a80df134a 0x17dc2c4804508f2)))) (q (q (q (w 0x14d42988539147e 0xd1c07b89850a56 0x32ec07a89dd0c6e 0x11422f8039008a) (w 0x10c42198dec91af 0x143c5994433808a 0x1f1c3a787c90532 0x3d44d2824d04a6)) (q (w 0x10cc46b4985808a 0x10ce022845f0c6e 0x11ac24983d509dd 0x381c5e883811556) (w 0x2f3c257844d1c0a 0x15bc6e844ef9446 0x177c277844d0b96 0x106c14c864f1216))) (q (q (w 0x3774533864d10ba 0x18de4ee8a3704a6 0x179429785270bed 0x242c2ef84ef0c6e) (w 0x1934327858910ba 0x277414c8a6712d6 0x3774511841b01be 0x11e451b825301ea)) (q (w 0x268439144ef808a 0x3dc14c89f51aae 0x194c4858955008a 0x37dc5008d270c9e) (w 0x3d407b8e0d01be 0x2fdc1194637808a 0x37dc129863691af 0x10242f2853b187a)))))) (q (q (q (q (q (w 0x2f4c2658c2f01ae 0x106c07b80df13fa 0x32ec5e784af08f2 0x114277843111ae) (w 0x1f444d087de8c6f 0x26843e449a58e26 0x2692587c7bb0e22 0x23fc2fe82030502)) (q (w 0xad43298955161e 0x32543e445fd93e2 0x94c3dd874f0e22 0x179406b85330bfa) (w 0x37c4fe8bd30996 0x12bc23c80f701ea 0x10c446b8cbb179e 0x13bc31b85c9008a))) (q (q (w 0x11422f84330072 0x27fc3358c7889df 0x259c2ae45fd808a 0x177c131850d023e) (w 0x193c2c4890b0b76 0xe414c8a6712d6 0x11420d80f701be 0x99a31bc4ef0a56)) (q (w 0x1d34235813310be 0x1c243b087650ebe 0x3dc07a80df0c6e 0x2f3c2688bd1095e) (w 0x11421980391976 0x1d3431b874e8e9b 0x32ec5e784d101ea 0x18de02284330072)))) (q (q (q (w 0x162414c81dd0f09 0x94c2dd874f0e22 0x17f431b824d1482 0x106c07b80f501be) (w 0x11401c84ef08f2 0x17f621984ef0c26 0x17f463d8de71bd1 0x32ec277843316ba)) (q (w 0xb6c64e44338072 0x32ec21984ef13fa 0x1f7a01cc039008a 0x10ce3a887dd096a) (w 0x131465981531871 0xe422f44ef993e 0xe60228465008a 0x49c2518d891255))) (q (q (w 0x173c6e881d10526 0x16c04a80b5005a 0x117451b89091236 0x2aac1ed8ac71bba) (w 0xb441ea8a2f07ca 0xe419e8a23008a 0x26744c68d1a8bfb 0x38140b88ddd0526)) (q (w 0x3845158a3704ae 0xe402283a91b72 0x25b2309cddd1472 0x184c6e88a77086e) (w 0x106c1d48db901c2 0x28e412b8ac71bba 0x288c0228a2b146e 0x3862fe8ddb0072))))) (q (q (q (q (w 0x25405a81b11ba1 0x3841d683871492 0x2b1c6ee841b1c0a 0xcf45118045145e) (w 0x3862fe8ddb0072 0x5c41c089af1411 0xe8c1c384df03c2 0xe402283a51b72)) (q (w 0x362a0d8ca3704ae 0x6c46ed805b18ae 0x29dc6e88a2f1472 0x117470280e1178a) (w 0x3865158039008a 0x14dc1c38d131bb5 0xf5414c8aab0a52 0xdb456382d11bba))) (q (q (w 0xcf4022841b1446 0x225c47541b18072 0x36e40f58a3909bf 0x6c41d183a5070e) (w 0x38141b680e104aa 0x28ac01c8045146e 0xe41b688be81c3 0x1b0c48584b48363)) (q (w 0x12bc1c38e070a8e 0xf6c55585b7159e 0x2b1c1688ddd07aa 0x106c5118e0506da) (w 0x38401c833d008a 0x176446a88ea8a8f 0x9342c48a391c0e 0x321c1c38db90b6e)))) (q (q (q (w 0x151c1d183a505ee 0xe4022841b01c2 0xfcc0058d3881c3 0x24c04885110a26) (w 0x11a404f808309ce 0x32cc4ce859f047e 0x7c42ab8167000a 0x8140e781d11162)) (q (w 0x2e6460581270406 0x37441508a2f01b2 0x28dc1de8a771556 0x28c41e283a91b72) (w 0x377406f80391446 0x14b40228a3901ea 0x4440a38c0c8017 0x74c0f88d4b043a))) (q (q (w 0x1dec45b855b0cb2 0xfcc21284af0fce 0x143424085110a26 0x18c46e0868f0b62) (w 0x14b4005844d086e 0x288c51883c5146e 0xa6451c80df0072 0x2e02280f51bba)) (q (w 0x20e1de8aef1555 0x258c4b886ad198d 0xfcc3f38d5d0cb2 0x24142d884810a22) (w 0x113421b86311b82 0x7743718dd10106 0x21b4300800b1bb6 0x194432086b11216)))))))) (q (q (q (q (q (q (w 0x28ac201864d0c9e 0xf141d48db90a7a 0x37c01c8a231462 0x99451c80f51bba) (w 0x118451b80451332 0x7ac26f400b808a 0x28e46dc89990107 0xe41b6804501ee)) (q (w 0xdb40414093946e 0x24c22d40838072 0x3814070800b070e 0x137e07185aa8017) (w 0x2c9c288c3bd1555 0x168413185be8a8f 0x14a45678ac9098a 0x376c5258a2e8b3f))) (q (q (w 0x155c24a81270266 0xf5c2db84af0a9e 0x167c1c08aab08d6 0x28c42a38471089a) (w 0x20c326838710ba 0x288c702803914ce 0x36e407a8ddd01be 0x28e4230825301ee)) (q (w 0x28dc07080450016 0xe1c04984608017 0x381402280390746 0x28e2049c00b01c2) (w 0x24c643824d0106 0xe8c1d283871b72 0xe40228e050016 0x273c1738dc28017)))) (q (q (q (w 0xe44246853515f6 0x1f22049c039008a 0x30545b780831362 0x171c1ae820301ba) (w 0xf6c36583e50b0a 0x11741cb88f507aa 0x24c23a8039008a 0x273c0d8883081c3)) (q (w 0xe5c07580e11072 0x3861128039008a 0x1c242c282991811 0x2b1c1ea83db03ae) (w 0xe64388871f11ea 0x153e01c80450722 0x210c2d5c1b11075 0x153c07580e1108e))) (q (q (w 0x11d401c8045072e 0xf6c2c240938126 0x24c00540e187aa 0xe5c25c884a8127) (w 0xe4022800b0732 0x20c25e88468973 0x8940eb84b9153a 0x1140058399072e)) (q (w 0x2b3456384bd8072 0xdb4049847102b2 0x11420d8391072e 0x24e23c800b0072) (w 0x153e0228de30071 0x4dc0978607006d 0x2404212809f0c9e 0x204c41e87df0806))))) (q (q (q (q (w 0x20bc3b187251a22 0x37c3e487910fe2 0x211a01bc04501ea 0x4be11280830b56) (w 0x1ca439084b118c9 0x23ec436812f0e22 0xdc693864d0ca2 0xe5c06f80f514ee)) (q (w 0xe4022800b0732 0xd6c22d822508ea 0xe447a83bd07ca 0x2c2a78093008a) (w 0x1c7c12b8082806f 0x20e43e1882d1062 0x2c1cc8397006e 0x2dda01bc039008a))) (q (q (w 0x7ac22d85ab81be 0x1c1c3a182250962 0xe5c1b687470e7e 0x153c01c80450732) (w 0xde049800b006e 0x4bc38c84250e11 0x37c07a84b9097a 0xe4022800b0732)) (q (w 0x244c25c44bd844a 0x11400583970cc6 0x3ac09744b98072 0x10441fc86b4825f) (w 0x1c7439389b50e42 0x1c2c38a87230e32 0x5641cc812f0e52 0x2c1cb803708e2)))) (q (q (q (w 0x12f425c8039008a 0xdc2388159044a 0xe4022800b072e 0x1d0c4cc82b6806f) (w 0x1cdc3a087310e0e 0xe641cb80f50e56 0x118401c80450016 0xde0498045006e)) (q (w 0x1d7c3ed809f1bf9 0x24e02280f5101e 0x198a097c09f1391 0x2b1c23043f9816a) (w 0xe41b6869e8823 0xc413e8a008973 0x153c4fd822d01ae 0x294c11985f704c6))) (q (q (w 0x94c4b685890b76 0x3d43b18743084a 0x1743e4839101be 0xe465d83970cc6) (w 0x32ec6f744bd808a 0x118425e88128bfb 0xe4465d88f50bfa 0xdc0058039072e)) (q (w 0x9346da44bd808a 0x12942dd88af095e 0x37542388c29183e 0xdb429a82df0a9e) (w 0x23d42fe846101be 0xe41cb83911976 0x12f401b80450016 0x94c14c872a8a9f)))))) (q (q (q (q (q (w 0x1b3432b88730566 0x7ac01c836d13f2 0x1d8421289848c27 0x7ac30987411022) (w 0x17f423080f501be 0x153c2fb8589097a 0x32ec47a83970722 0xe40058037008a)) (q (w 0x143c12984de8c63 0x18c439187070e12 0x17f423080f50732 0x17dc2c484bd11ea) (w 0xe5c65d83910a9e 0x11401b80390016 0x18c60c28b80897b 0x173c25e8a151206))) (q (q (w 0x372407a80df0b52 0x17f42f2846101b2 0x17dc1eb83e506b6 0x23d41cb83910a9e) (w 0x2c01b80451976 0x2b1c22d400b8072 0x11401c839101ea 0x184406487e2806f)) (q (w 0x7442578b6f1942 0x1944093886d1966 0x37c14c84031202 0x11c4294822501ee) (w 0xe4022845d012e 0x1b5c3b240c98016 0x3d406f80c90ea2 0x11422e8097044a)))) (q (q (q (w 0x242064c00b0072 0x11c0a785e7010a 0xd3c2d8821d0222 0x180400286591232) (w 0x144c1f9892f10da 0x10bc326865103de 0x7344e984df11fa 0x31dc4bc82990806)) (q (w 0x1f34398874f1be6 0x1ee43b687c10f76 0xc8401880110192 0x35c06c841305fa) (w 0x2c941f285cd05a6 0x14a41e283bb012e 0x37c1b6839d1462 0x2c01c845d01ea))) (q (q (w 0x36b2042c045044a 0x11742e283c10626 0x2460058039008a 0x32625f81471201) (w 0x16c421786590d5a 0x31c44e283f307d6 0x1944485886d1bf2 0x34443a184030c9e)) (q (w 0x212c3f8882f0ec6 0x3d406f80850f92 0x114048848d044a 0x17343088712810b) (w 0x137c2eb83bb164a 0x26d454e87091462 0x1ca438387270e4a 0x37c04880850e22))))) (q (q (q (q (w 0xe422e80f701ea 0x21602282250016 0xe402283a31ba5 0x193421789ea828f) (w 0x11ac1f983eb12da 0x20f46fc8c710806 0x20bc3b187431092 0x2140a3884b0fe2)) (q (w 0x3d406f800b07ee 0x2160488045044a 0x2c942e686110fb9 0x1d8451882990776) (w 0x2143e388451086 0xe422e80f501be 0x24402282250016 0x20423580c8810b))) (q (q (w 0x21b435686790b62 0xfcc32c82c312ca 0x10b4217864d0ca2 0x25b414c84031c06) (w 0x20d4634875d0e7a 0x1fac41c87c3105a 0x894048808508f6 0xfdc02280df01ea)) (q (w 0x27f459240858016 0x1142e28cb50782 0x1182048c00b0072 0xe402283a313fa) (w 0x51e073896c8193 0x10d41cf87630e4a 0xe4022841b0862 0x954638845b029f)))) (q (q (q (w 0x24406487c91096 0x1d72064c0850016 0x11420d8435028e 0xea4634871f08c2) (w 0x4844188b4b068a 0x48c242811d0916 0xe402280850192 0xbc41f240858016)) (q (w 0x211427e87e08193 0x10b463741478e4e 0x1a3c25d85150a1e 0xfdc4d38e0b162a) (w 0x383414c80df0016 0x14f402280f701ea 0x211c3098728869f 0xdb46fb8147069e))) (q (q (w 0x19344b280df0072 0x1944436864f1216 0x3834201865312aa 0x11407b80f5044a) (w 0x2e84142434f8a7a 0xcd419080310356 0xd3c05c85cd082e 0x2c01c804508ba)) (w 0x321810a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,205517995937372217347250667526),(2,1026919682631073931),(3,9664806928),(5,15705260127),(11,6775141880085588885621298107613254),(15,11677712430),(27,125358218387551),(28,1704031),(29,72845455256518530608226440),(31,544755278406032920444406988938),(34,1835103),(40,1085463728873414795),(50,1094498417932353582),(61,8597119583838905966732),(64,111838108835827811588194388),(65,4169446098049047928849),(66,1117021364273676383),(68,100949106390483070995275783),(72,1094503367613988959),(73,4908912642395095600450019858513975),(75,8966171583096624423118),(82,11843233084270147420234),(96,1058466323049701515),(98,8302016734450257854619),(100,14094573769),(103,777501306706093033125370069039),(112,1094498969097773234),(114,6641602578040792817697),(126,1130531),(131,1368202),(132,1400970),(133,12483764403),(134,1859722),(136,14905419600110310195234),(137,1384586),(138,1417354),(139,1482890),(146,4464639043075850993704),(149,8966158076695788814540),(151,34759974887085171942883357),(154,517946396431876121),(157,11678318759),(158,15436415143),(159,15436464295),(163,599233708037408885303937728544),(167,594280135783147798491745214520),(168,1126031864211792010),(172,9150675063626660593871),(177,1908873),(180,247607957310063223079140941863),(183,12987052816778924777545),(185,13355924648406880313355),(186,163425616307353245215308726278),(187,10994736874783114616842),(188,747805852612901954708832616486),(198,837765199746654346),(199,1053944579064430763),(200,1053937981860438154),(201,1053944578930204810),(206,212523165492200682788326650029407069528578917757329434),(213,120409141239978),(215,8855495627750747005067),(216,36574175471426181462695953),(227,584378731421040985658298343599),(235,85771570913305),(237,175938503704605),(246,2271877479334687806636249575604240),(250,56220806541230037008646169),(254,131953275027600),(255,4464630024878795718711),(259,40213568947855171580567705111926906905),(263,1441184319505956881),(265,282280554095039643588122443794),(267,133605831172282),(268,16241819827),(269,16241868979),(271,52174511276858908223245567086349860904),(274,2031673),(277,126034796609696959604080660),(279,1035951066040360999),(280,1013422079767593006),(281,16712106173),(285,1035949424625959112),(286,9224466535821725835442),(301,175929981050912),(303,1441218403963764753),(306,2031801),(307,1441182670238515217),(315,423370803921633306),(324,1441184319908610073),(328,1414162722278776874),(336,12685099164),(337,436900844592824345),(341,940939013525358918276846411805),(347,4169446095850024706065),(353,14794739153262386675778),(363,113809990828177),(364,567025201721564683955111452750),(368,1071970524056518795),(370,423371354281426970),(371,1026942225236975816),(377,133606300934298),(381,16108069005),(383,1085496166949920910),(386,36574175444404037701009440),(387,17614299378252118969355661541422415882),(388,1630361895557636173),(389,133605361311945),(392,1085496717980950733),(393,75566497793053148128592011),(399,8043721780623295242378),(400,9150675060326447456351),(408,9224430485583491883162),(418,134156727894235),(448,1035947774887903327),(451,1080983771161690207),(455,1026937277300465809),(457,9187564047074940698790),(458,1085498363892015185),(463,1026944424327389329),(464,1085492868750647441),(467,9187564047073665196177),(469,1008923428546789520),(474,9224453029423641903278),(475,1522266157712302098),(476,34458075586179676921987090),(488,3579078221850168655904),(506,297135835857880420980431011864),(508,131953945960560),(519,8412728729037641613469),(520,1026944423521681565),(531,15052993577442286829634),(537,114856808354489730037678138),(539,8929206029652008542303),(544,123160135155868),(545,34156139337732942140399648),(548,63778184716348),(549,12765628834750780792858),(550,1089990970416447583),(552,127558852821199),(553,1711431636585504828),(557,14765260895),(563,1022572628183219959589130330186),(566,194620672491619),(567,194621209395299),(568,16242262243),(570,15705358563),(571,16242229475),(572,14831837208),(583,113810192154769),(597,1071984270165729319),(602,1711429987989159965),(603,297137347494716228791800496162),(604,299615645461936823977917145105),(608,1121530463808970936),(609,487304290122605574901487157182466651111458),(611,75868987551918382066147547),(618,136905573867689),(619,70428415436174596618125454),(620,1117020816129196200),(621,85771570913304),(623,522476934161211417),(630,8892402627796627038377),(631,75264524673639563807965358),(632,1630397080600928354),(638,4169446089802912104465),(645,9224444022773874507914),(648,1094501167584100552),(652,277331515939597768003812868140),(655,1414189110826254383),(656,131957302050988),(657,130307833176236),(658,122105824769582096451960866),(675,9187573055922254758088),(695,517946396431851545),(710,15089945614031377539106),(712,1013430326843277515),(716,13724918087124272185396),(719,1121528813870399701),(721,136355885498580),(722,134706416476340),(723,136355885252788),(725,5940360555672342298672),(726,111225640025567413313937456),(727,131951059927073),(729,299616551934922590019721297952),(730,9150666055327894225034),(732,8265069165717538734161),(752,3539038),(755,14351864145614343323654),(756,916150591401302634678472015922),(757,16778911919),(758,14315123789751604543522),(759,122407096840672632358789126),(760,15089733908562725388294),(761,15089887040847405711394),(762,1126036812416835810),(763,9187577558973267345608),(764,232760536037143348928926007322),(765,3547451),(766,9187559534128256377032),(767,3514641),(769,8633778838071021232156),(770,3318043),(771,3416349),(772,3514653),(773,3547421),(774,4169428061659701968921),(775,14647165183078376472610),(776,4243021385370190667808),(778,297140974714950986839901093940),(779,15973703867),(780,3187043),(781,3186987),(782,8892402628897749467339),(784,1089970077414260850),(785,2213825487468602114080),(786,4746593934772147237535533119176730),(787,75264487780118976433094795),(788,2482270),(789,232756908816962640674497576974),(790,3547439),(791,4464630028177397710880),(792,8486434621845341847691),(793,3318091),(794,9187564047075276095689),(796,51680805052466),(797,1121529913046376634),(798,3800452647788864684046),(799,3547447),(800,3383611),(801,1008927826727501980),(802,3800452647788931833870),(803,123155772080189),(804,2213861516815712436238),(805,1130563),(811,3547457),(812,14942313105852063088706),(813,2028448957264014187361744988487686),(814,1130597),(815,15436169318),(816,16241475698),(817,16107257968),(818,15052993570294320398402),(819,1094503917571096746),(820,8412728729038447321295),(821,114363102257291),(822,10470113308),(823,1121529913650503881),(824,3481935),(825,3514703),(827,3187027),(830,113811198836890),(831,2842945),(832,3416411),(834,2842718),(836,16644128888),(839,1711434386572542012),(840,36574175489440034243420240),(841,1657391190910009385),(842,15704604778),(844,133605831172274),(845,1103432490267639840),(848,12986944728738331623453),(849,3449191),(850,299616854756740847033538379810),(851,75264635363109004216041653),(852,1657386792527921199),(853,1040456872476950732),(855,508958438899179552),(856,3383659),(857,3416427),(859,3481963),(861,1121530461661241528),(862,1126032412088320200),(863,1085492868750647503),(866,1026919683100868776),(867,1666466566462398514),(868,619041959399944847107890200714),(869,1126033512673812693),(871,3948026603128125538351),(872,3416435),(873,3449203),(874,51681006338090),(876,614091106047884545614090428616),(878,132505044336841),(880,837768498281513018),(882,9224489063168194543794),(883,13577312603838975057999),(884,104575551798932480008347677),(886,2150183023526277184971203076702218),(887,1126003273486303386),(888,66526963769398),(889,4169446096401391386641),(892,136345952133174),(893,614091106047884545614090436808),(894,3121246),(895,3440734),(896,3473502),(897,3506270),(898,1414180314733232157),(902,8892402621749313249456),(903,594283158208386356740013293710),(918,1130520),(933,4169432579004030124064),(948,120409074057386),(949,792729753094520974),(951,1360149213027319846),(953,12483379258),(954,1441184320109936669),(956,13825556558),(958,14630862938),(959,1071983720075411630),(960,15033516128),(963,1876106),(965,481935743771099215),(967,56220806541230586764460057),(969,133605764063437),(971,6530692400876118867997),(973,132502896590993),(975,1071953480082743435),(979,846779546363838618),(980,423364756406353958),(982,1126003273486385291),(983,75566645222872955261149354),(984,1085463729074946203),(986,1121523856738582560),(1063,16309248198),(1064,4169401061505367498784),(1065,12322934001327489499206),(1066,196819561537603),(1067,196819561537571),(1068,1071970524325290126),(1069,51680804864029),(1072,9150670557827942441133),(1073,4464575966839122026528),(1074,1117019166458298457),(1075,1085464278964977830),(1076,1117024664016519257),(1077,1126002723125698587),(1078,3449209),(1079,74961887102073224844148768),(1080,130853628919946),(1082,1094503917638443206),(1083,3383599),(1084,299616551934922587820161171488),(1085,35062427860562944377454624),(1086,3383390),(1087,3984911084076289884192),(1088,544999332895195192),(1089,51681006387248),(1090,436900846807679008),(1091,1126020867820216459),(1092,594245071879327059109264850984),(1093,3481959),(1094,4243233078744483151910),(1095,544992735825428536),(1096,175933739204640),(1097,517290346629707939012231664243119030140957),(1098,133605428519114),(1100,8412670174545636294795),(1101,1058448728514674830),(1102,11142297321521979711530),(1103,1441214006924009504),(1104,698109625463693394),(1105,8892402628897749205164),(1106,11142315338119512449038),(1107,1466506),(1108,8781663602814647148686),(1109,12148138127),(1110,175925820325936),(1111,932346839503855755),(1113,72846562308897770688823494),(1114,119857237205085),(1116,13892706350),(1117,265738769112760346),(1118,136905372786872),(1120,299616249703467686362427654176),(1121,132506252337312),(1122,9597009966),(1123,130307833036972),(1124,3514721),(1125,34155733486838174024327200),(1126,11843246596168608251936),(1127,75264561576132711257112776),(1128,132506252288160),(1129,3449143),(1130,3121473),(1132,3383643),(1133,240188780772735502628699062304),(1134,3416379),(1135,3984920108318981578781),(1136,29319919527915765092450336),(1137,102265118744634),(1138,1026941125456560223),(1139,127007553347786),(1140,12987052816778052313120),(1142,75566645218362758362513550),(1143,3481903),(1144,98967590600728),(1145,123154899664974),(1146,1026944424327389391),(1147,116561924391050),(1148,990912328102273178),(1149,3383607),(1151,247725470517559321),(1153,1130550),(1155,1080977169931051089),(1156,16779108527),(1157,3416445),(1158,1121529910227468455),(1159,123155704971322),(1160,136354475016249),(1162,113812004143243),(1163,1071970522580246698),(1164,14315123807345938333762),(1165,96218006110347),(1166,137455262802098),(1167,1094503367077224543),(1168,1116978476005138460),(1169,119853277724705),(1170,12550627418),(1171,1062978718233223343),(1172,3947868970543292350490),(1174,51681073496096),(1175,3383631),(1176,2892111),(1177,1711427238203187229),(1178,1085494517078286505),(1179,1117012560865607769),(1180,9224362949183415115915),(1181,51681073430560),(1182,51680267993117),(1183,4464630030376152334365),(1184,8781492448434473517195),(1185,1121523861369356348),(1186,128653330300989),(1187,13208413754460270542886),(1188,8634085096041432768608),(1189,137455262802130),(1190,1071959527463968907),(1191,75264524673636264870224048),(1192,74962293218737005958398120),(1193,16711983288),(1194,3481969),(1195,123159933321309),(1196,131957301846188),(1197,1080987070167130256),(1198,12987016787981838319633),(1199,931004054867899942701793673241),(1200,106691282672723124969152526),(1201,2066247026330824744974),(1202,3383667),(1203,833263249520951440),(1204,522476934429868064),(1205,522468138336845856),(1206,522468138068213789),(1207,1035947767102824487),(1209,176479401639996),(1210,3121515),(1211,11437499272096421175334),(1213,226503422312480),(1214,1445688469694595098),(1215,2176968029766798254106),(1216,12322906976431257542726),(1217,2454431560583041301546289728946210),(1219,11745222672),(1220,11142315338119445266446),(1221,75566497788544600430035082),(1222,2914855805465093472273),(1223,12550791339),(1224,616568195199875894981846261960),(1225,4169446096401391386672),(1226,1666398390298755122),(1227,71939720181062681064751242),(1228,16643465271),(1229,2213875032012305465370),(1230,265743167159271450),(1231,9150639005139001606187),(1232,1657386792259280913),(1233,71032730812578761746538634),(1236,1126020867820241083),(1237,1396172513092231215),(1238,29922832695026112912244742),(1241,13208332681418425950255),(1243,119852807692343),(1244,133605831172277),(1245,126039409097439691802378300),(1246,9224444022773874122891),(1247,1058466322848465038),(1248,5071191731404422082588666576322699),(1249,11806461172968749006865),(1251,2434178864865468816020628893401122),(1253,13651108582383788974135),(1254,1445718706264408119),(1255,15369625702),(1256,16175194339),(1257,1071952929991499918),(1258,11585073225236054728730),(1259,1013429777154179228),(1260,1035891143395270710),(1261,8458383848191200262791364927258650),(1262,121510666248348),(1263,1013429776415981724),(1264,1103507267192979656),(1265,15100157985),(1266,15100805213),(1267,1130531065322496166),(1268,1085496714558021774),(1270,132506252443855),(1271,508965588073840688),(1272,131953073455153),(1273,131951059410991),(1274,1711429987989159996),(1275,133605361270938),(1276,1657386792460615728),(1277,127007486197902),(1278,1026944424931451080),(1279,114363102478511),(1280,73148867361571552687792153),(1281,1080963428250878096),(1282,614091106047893552814687387848),(1283,8781713157805858963626),(1285,15101198493),(1286,10537361462),(1287,1121529363693338836),(1288,12416614577),(1289,9224462010780681977995),(1291,16711614569),(1292,16710967353),(1293,1558298803491651610),(1294,1914089222441615402),(1295,113813011087535),(1296,8781713157805590528187),(1297,125908712800351),(1298,32644465531862044113453116),(1299,62871522074282908965781644),(1300,2028404386284037923462673126735878),(1301,1117012568180719711),(1302,123709354041504),(1304,1085492869623087313),(1305,136905439903956),(1306,87971266175115),(1307,119860592631862),(1308,119860592631832),(1309,8539513486603704060704792282325030),(1310,15101173920),(1311,1076455978117480497),(1313,1053937981860438171),(1314,1657386790648651824),(1315,123705394077838),(1316,123705394077835),(1317,1071953480082833547),(1318,75264561576132708304060583),(1319,9224430503728185057419),(1320,1094498968963555482),(1321,16712106153),(1322,1126020317460406426),(1323,133056142303399),(1324,544998783139381304),(1325,436900847076180000),(1326,423388948615282714),(1327,9224214308953087246490),(1328,53332421525578),(1329,1071983718934585510),(1330,75566497793053148128592076),(1331,175925618802717),(1332,1630365194696540234),(1333,13356040329),(1334,16711737481),(1335,9187564047074940551344),(1336,12987016787981905813536),(1337,7626978365444732941555844298047513),(1338,72846562335930364978766032),(1339,16309403835),(1340,15638249639),(1341,53332421574688),(1342,932341341543014539),(1343,1071971074416271499),(1344,9224430485583491711115),(1345,4464548966684787441689),(1346,13577312604388663763017),(1347,120407261945998),(1348,15906644173),(1349,106389936675054052161355801),(1350,3407966),(1351,436900846807285789),(1352,75566497644411818020651146),(1353,63778922938460),(1354,226507180834876),(1355,16309403883),(1356,16309379279),(1357,16779141327),(1358,614091405253668021340050030608),(1359,136905573933257),(1360,1121530463809020113),(1361,1711543786435682336),(1362,129205167087787),(1363,1126020867819782227),(1364,423371354281492506),(1365,126457931743432),(1366,63140763971218915807341201539184787522),(1367,238048025772061),(1368,10335928353),(1369,423369154452783121),(1370,436900847076179993),(1371,619026543492320480844076245074),(1372,16779141351),(1373,238047958810662),(1374,13208413754460270772294),(1375,14315123789751940145186),(1376,981863890114289680),(1377,508960090381549647),(1378,508965588745044048),(1379,1026944424931295389),(1380,1121527164602957993),(1381,16309379303),(1383,136905574195431),(1384,9187564047623488430289),(1385,15200554017583746646048),(1386,13577348635934797389872),(1387,680007),(1388,1121528814205984944),(1389,208923651702844),(1390,1026944424058880157),(1391,896344155309446778159685591114),(1392,9224489063168194805970),(1393,1026942225773822109),(1394,16309428459),(1395,16779190507),(1396,3514715),(1397,986403780672577675),(1398,614091105974102072920221810888),(1399,133606837903547),(1400,619041959436878880848242917580),(1401,114856845266004366298939441),(1402,436900847076114464),(1403,12765845008632473411666),(1404,5030639293109037845480627448291528),(1405,15503868111),(1406,1121528814205984976),(1407,8781695141208057561256),(1408,16779190503),(1409,15101173963),(1410,8966198612941531087050),(1411,96722883896543072376815648),(1412,11806425144171730042905),(1413,12765570287955624935495),(1414,14905419600110645796898),(1415,13577884615420161097782),(1416,137454457479378),(1417,279806791112572900514021892156),(1419,8892402628897749467340),(1420,1126020317460381883),(1421,1657386792527724561),(1422,8855495625552529318092),(1423,15772377295),(1424,1842027227269890082),(1425,133606166667471),(1427,1121529914053157077),(1428,10738679823),(1429,16779190479),(1430,616566985867583821208428707872),(1431,126457663258707),(1432,1053937981860438159),(1434,544987235649716256),(1435,16779108559),(1436,9224223320000834125978),(1437,8117414157133615824923),(1438,856755455959823238822544138314),(1439,1071953480082866191),(1440,562188013477768230825774745418548696555546),(1441,145657470096019569166547312004427082432546),(1442,1126002723327918234),(1443,75264524655623515829674192),(1444,136903493353653),(1445,1116991675178483769),(1446,100948885029553636389298190),(1447,14020043460559512240179),(1448,16711614581),(1449,10469482550),(1450,1711504753772953657),(1451,1666466560019808338),(1452,1013431425951047734),(1453,2271889873848535090615370251567138),(1454,133055538389193),(1455,1035948325114331336),(1456,132507124932816),(1457,9224457533571481575594),(1458,43524908584347950702313519),(1459,74962293209714411527602344),(1460,279807395206457740615961870370),(1461,175934277034016),(1462,114859759901043834487046173),(1464,1071971074416402571),(1465,51681006321696),(1466,508963937866457105),(1467,4169432579003828797472),(1468,72846562331414117410455694),(1469,12766097270135124099163),(1470,8892402596458196713614),(1471,8781582535272575656075),(1472,1035941725494132878),(1473,1085496716772638891),(1474,1441205211099496473),(1477,123705595478158),(1478,133055538430150),(1479,133056410894537),(1480,132506655146185),(1481,123707608768654),(1482,73450951463264434129682638),(1483,1085498366039531625),(1485,16175161531),(1486,1121527164602958025),(1487,114363102445743),(1488,16241893555),(1489,1085498367919333575),(1490,1085498367919333552),(1491,589330188904001236782330003594),(1492,74962366992199753001500882),(1493,1121529913046163637),(1494,12550627382),(1495,9224462010780950544538),(1496,1126032960300335258),(1497,9224218816400803995787),(1498,226503153811488),(1499,1441218408795824169),(1500,15772475611),(1501,63144820470472317848695823777978089506),(1502,1657386792259280973),(1503,1896078671618916402),(1504,136904767873081),(1505,2150183021712667094620374800023562),(1506,133055538405577),(1507,16175161563),(1508,136905574121529),(1509,7708187195749282681807231766986832),(1510,5030634340744270197658532351172780),(1511,1121529363693338845),(1512,9187568552323835527389),(1513,136905439977673),(1514,8486529216131295183048),(1515,53332488683545),(1516,16443654323),(1517,175925820325920),(1518,175925820260384),(1519,8560329705973257543854),(1520,1657454962584191024),(1521,9224462037722743783594),(1522,136905439715529),(1523,15772278971),(1524,247605539200129040543652315146),(1525,522480785271013458),(1526,1085492869623152852),(1527,16779190447),(1528,1855545176065015868),(1529,1612416766616059942),(1530,616567288062735277546775576671),(1532,1950085030084952078),(1535,1080981022584717456),(1536,247724370334842905),(1537,127008761307302),(1538,103915862720668),(1539,103915862761628),(1543,1067478468093370536),(1544,1103505618394939548),(1545,619041959141658907628417532046),(1546,70730646882077102306451598),(1547,1126033512673722554),(1548,134696483389500),(1549,120407261847691),(1550,15369437304),(1551,127008761307310),(1552,9187550532427431927977),(1553,170427993604121),(1554,9187528014429429596364),(1555,1013423729169260689),(1558,927840490828922958),(1559,128108541395150),(1560,1121529913650340019),(1561,1071984816164249742),(1562,1035941169227751463),(1563,3579078221850168655901),(1564,9187564047075141615785),(1566,1126003273486426266),(1567,1080977166776803382),(1568,123709756276893),(1570,423370803787333661),(1571,13208386729564038815782),(1572,619041959399953863654402900110),(1573,15637995687),(1574,71939831077705953421156518),(1575,614091106047884545611942690984),(1576,981899631557959818),(1577,9224444022774075965646),(1578,132507124932784),(1579,87971467477131),(1580,96218006134923),(1581,16309403867),(1582,8781587041620982096017),(1583,619041959436878880846095171756),(1584,810742502202245148),(1585,13355924648408021327914),(1587,132506923262127),(1588,136355684065397),(1589,9150675030637351862389),(1590,124806650757288),(1592,1090003059340124272),(1593,247606446115881703097323814922),(1594,16779141295),(1597,75264561576132711257186504),(1598,931005871798895159290219675704),(1599,1058449279075877039),(1600,1085481323207377038),(1601,15772475579),(1602,13577853039091116277777),(1603,136903225057464),(1604,75566719235055623102406826),(1605,544998783139414076),(1606,619043468453696005361140989978),(1607,1396179110363332663),(1608,8486484121854260568154),(1609,133605361016971),(1611,8265123242997524987979),(1612,8892375605650314870952),(1617,1053944571010342955),(1618,8929233004520058617888),(1619,8264979081079198007328),(1620,1008926173768532061),(1621,1008905284121591904),(1622,810742502202146832),(1623,1035926881885814886),(1626,133605361328329),(1627,1360181098931675174),(1628,1441214007192444960),(1629,2040037),(1630,91282533492991351870316558),(1631,113807104753718),(1632,14942313113000029519938),(1633,11806997173347384426593),(1634,2434178864865948503441732438204450),(1636,113812004118673),(1637,1126023614518747293),(1638,96218006110353),(1639,1058442681200550027),(1640,1914089222441812010),(1641,10537279627),(1642,1026919682631073959),(1644,1085487920612253835),(1645,97313087774752),(1646,616566986126455307264943587499),(1647,508965588342390826),(1648,175933739196472),(1649,1121528812259319953),(1650,123708950970513),(1651,8412728729037775806609),(1652,1026944420837302417),(1653,15053083660431359901748),(1654,7708172336237054321208571025776666),(1655,1026944424326987921),(1656,224307486441571),(1657,3579091738697773875229),(1658,132506251952273),(1659,1085497268340654256),(1660,132506252443793),(1661,8892402629995650211985),(1662,9224444022772263690413),(1664,91282533105681783849156622),(1665,113260167282749),(1666,871584749101432057369765593120),(1667,9664143376),(1668,1099011915513651410),(1669,508958438966288416),(1670,1026919682631098536),(1671,8892357563211104788625),(1672,131951865233469),(1674,2028448957264014187371642673815586),(1675,1053962165746786371),(1676,806196014372839450),(1677,8043708243427744768027),(1678,3579091738697572548634),(1679,11806997156850347401248),(1680,247617327739620402908436430882),(1681,136349911810109),(1682,79168461479983),(1683,96720928460606468220452896),(1684,2434178864865653283477311055216692),(1685,4464621024276342235168),(1686,4243174508307478405146),(1687,85771571437601),(1688,1612413468081176614),(1689,1080992567254687822),(1690,136353266909241),(1691,1080962878159519856),(1692,539769061058762446553242501160),(1693,8892402628897749311664),(1694,1053962166686457949),(1695,237502296981564),(1697,8855491099955487432747),(1698,8560118009301033877543),(1700,131948912320545),(1701,981883686357368922),(1702,1117005963795832910),(1703,4169401061505166336032),(1704,1116994968679555130),(1705,648584873305120784),(1706,1008927827197329617),(1707,114856808354500720858873916),(1708,927827291655610446),(1709,8117553796212875042955),(1710,8043708236831480209423),(1711,747788327321254800621033611302),(1712,8929151952371149709393),(1713,4464621029226762141752),(1714,72846562335929811732889769),(1715,3948026602577631502374),(1716,1855545175863590960),(1717,4464621031426389426256),(1718,13577312603838504894481),(1719,522479686363365468),(1720,8855139796093801996316),(1721,114856808282388700995469372),(1723,579421830598534488294473220143),(1724,1053965465691201632),(1725,123155839590496),(1726,111229809318504038610190384),(1727,981886983817895994),(1728,619042563973584676605262274730),(1729,114856882069391935814860860),(1730,16309379247),(1731,1117015863359905820),(1734,1094501167986753736),(1735,15772377263),(1736,9224489063168194879698),(1737,1414224295265525810),(1739,815247750560194699),(1740,102261091418145),(1741,11807006180546168946720),(1742,619026846055987914611028779046),(1743,102814740201500),(1744,133049028067385),(1745,619041052373507220360624717962),(1746,932356186829086862),(1747,1126002723126460554),(1748,136351992471672),(1749,72845824222942796591726682),(1750,137455598461066),(1751,9664471073),(1752,109412029908202684592807978),(1753,75566829861470822182109388),(1755,12483526717),(1756,981897978128883728),(1757,56220806518699392206569504),(1758,13892968586),(1759,1126020867820200075),(1760,4908882928204976918504677908414493),(1762,8781587041621317828747),(1764,75264598469620858676224200),(1768,981897980947456058),(1770,15503843466),(1771,8781690624962771640518),(1773,981897980142149678),(1774,981897978934190108),(1775,11806618847884578390032),(1776,8892371100401353335003),(1778,72544035224131195877326880),(1781,133606837870811),(1786,4169446089253156290577),(1787,72544183180948034036351008),(1789,74962256289203564214738998),(1791,1126020315983863968),(1798,72544183180931541361950748),(1799,1126020867820241057),(1801,15101198369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539076 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c9c42280830e89 0x20c2c58846869f 0x38341a78a9d12da 0xe7c23c822503ae) (w 0x11420d8431086a 0x21429e800b0072 0x244190845b0122 0x3dc60d87868107)) (q (w 0xb2416683ad008a 0xe4042853d0106 0x19a402240838016 0x35c47240858072) (w 0xeec1f283570826 0x1141c8838b05a2 0x2c042c0850072 0x2e460a40918106))) (q (q (w 0x12e43d5806101ba 0x1144414846b05b2 0x20c438f83450c42 0x121c41c87c3105a) (w 0x121408e848b0242 0xe5c1cc80910246 0xe40228083068e 0x32d45f240838016)) (q (w 0x11465d803913fa 0xeb42cf82d08123 0x2aac06b84131606 0x3dc65d80850072) (w 0xb66022809108c2 0x198c6df85cd1401 0x3d43e487630e86 0x32ec51882d108c2)))) (q (q (q (w 0xe45f282d90776 0x2c048891f08e2 0x1c4a190c0450106 0x1caa09ac707026a) (w 0x4d40f58b751802 0x12b40a38df7024e 0xf8c20b85e30b9a 0x37c042836d01ae)) (q (w 0x233c23080f701ea 0x12bc16883351462 0x2f9416c83bb141e 0x11465d84710072) (w 0x20c0058091123e 0xa64379400b8642 0x21641882d08107 0x170204bc9fd012d))) (q (q (w 0x3424555413584c6 0xf6c3c78437028f 0x28c456381d707aa 0x106c00583a30752) (w 0xb665118039008a 0x11141ea83db028d 0x11422e800b13be 0xe020a3c039067a)) (q (w 0x36e443a80eb0362 0x2b1c1d282f705e2 0x2c01c8045028e 0x339c6dc43219446) (w 0x25ac07180eb1bba 0xb641c38321086e 0x106c01c8045051e 0x28dc12b8dd11446))))) (q (q (q (q (w 0x32d44fe42d99456 0xd6e0228039069f 0xd6c242848b0689 0x212c638814e86b7) (w 0xe402284311462 0x30040de879c829f 0x34340fe8165024e 0x42411f891b0306)) (q (w 0x2f8c10d808b02ce 0x11741f2840b080e 0xbdc518800b0b92 0x75c4fe82f905e2) (w 0x10d401c8431073e 0x25545f08479008a 0x193432981eb10ee 0x53c0eb8d27153a))) (q (q (w 0x106c01c836d073e 0xa84132822508f2 0x11421885a3086a 0x1d74071878e829f) (w 0xd6c0a7883918d2 0x11e416c84350836 0x3ac34d414f808a 0x94c1478db90b6e)) (q (w 0x51c56383a505ee 0x288c02280390836 0x15bc6ee4165946e 0x11345e28ac70307) (w 0x288c51b8dd102ca 0x53c0488039008a 0x2ae41c0409188f2 0xe451883870362)))) (q (q (q (w 0x28ac00585c31446 0x3dc6dc8ddd01c6 0x1af45ff414f808a 0x3dc0a782c7077a) (w 0x2c2e18039008a 0x11820a7c04508c2 0x1140a7816581ea 0x28dc0c1844c829f)) (q (w 0x53c02281651ba2 0x8aa0a7c0911472 0x2b22043c087040a 0x12cc1c0852f08e6) (w 0x98c0a080871a72 0x10942e8842d0b3a 0x145c4a185bf0b6e 0x7ac44984af148a))) (q (q (w 0x2c01c836d16ea 0x3dc6dc80f51bba 0x2554327890b008a 0xa3c06f82b10ca6) (w 0x21e51b8a3904a6 0xe1c1d185471461 0x288c01c8045010e 0x21c308844c810f)) (q (w 0x118406f8253051e 0x28e451b8dd1029e 0x36b2043c091008a 0x2c2e488950636) (w 0x21220a7c0870122 0x11451887c903fe 0x2ee400541658072 0x257c0ff883e8307)))))) (q (q (q (q (q (w 0x21b407b836d02ca 0x37c14782b10ca2 0x383c0c183bb0762 0x2c2e480450072) (w 0x25dc248857082cb 0x1d9c4258b75041a 0x5944208729109a 0xeec51881831bf6)) (q (w 0x17241b68e0f0762 0x53c04880870016 0x11401c80f701ea 0xac4326896511f6) (w 0x59611280df051e 0x20423684910491 0x24642d886190cee 0x23ec4b2886d0666))) (q (q (w 0x36ec4b483eb07e6 0x162c317864d0ca2 0x1d443f0829914ce 0x1f8c3db87d70f9e) (w 0xfdc00584dd02ca 0x37c112814f010e 0x114230804501ea 0x37c30841658122)) (q (w 0x20d423087c3051e 0x11411281650fb2 0x26520b2c091029e 0x25fc4b28095154e) (w 0x3d4158872b0c9a 0x894147846101be 0x1d1c00585c9008a 0x1ccc3a28731041a)))) (q (q (q (w 0x244043814f02ca 0xf047078460829f 0x244022800b0b92 0xeec5fa4165810e) (w 0x11845f28e0f0306 0x11400585c90072 0x21c0a781651976 0x149c1c340878122)) (q (w 0x246005832114ee 0x12c40ef85ab08c1 0x149c29983871bb6 0x1145658a770702) (w 0x95c005803906da 0x2d4524414f946e 0x28ac048814e82cb 0x3632048c0871472))) (q (q (w 0x2b2c0a7c039196a 0x8ea048c0910016 0x2f142f282d10a5e 0xe419e8a230016) (w 0x2020c1c00b0b96 0x149c33c8af108d2 0x1f9c1618965073a 0x1094199864d070e)) (q (w 0xfcc2868481040e 0x137c4b68a6707d6 0x37c07a8ddd1b82 0x2c01c804508c2) (w 0x10dc51b8257089a 0x172c51c8a2b0306 0x60e048800b010e 0x2e84142818b0211))))) (q (q (q (q (w 0x37fc0d8c00b0b96 0x2e401c804508ba 0x6aa0ffc00b0b96 0x2e42f284f90362) (w 0x172c20b800b0b96 0x60c0ff80b90016 0x1922048c0870122 0x2e4c3778043050e)) (q (w 0x11422e81470156 0x51e00585cb0072 0x258c4a184251ab9 0x37746dc84af0532) (w 0x37c07a80f716ee 0x77c099814708c2 0xe041c38ddb04a6 0xe41b68a39146e))) (q (q (w 0x14cc2e58ae71572 0x114048808714ee 0x172c55c814f0016 0x2aaa0a3c00b010e) (w 0x2f9457385f71322 0x2c55c8cbb0072 0x21c2e58091028e 0x2a6400540878016)) (q (w 0x1f6c3f68a288123 0x4cc0988129104e 0x4a60eb88ff1802 0x21ba048c091010d) (w 0x8940eb81291bca 0x8c44ac89f3032a 0xb400881af140e 0xd741ab80dd017a)))) (q (q (q (w 0x2b1c1ea8afb07ca 0x2c298836d11ea 0xe441cc83970716 0xe4022845d010e) (w 0x315c47b412988f2 0xb3c4eb8b8d06ba 0xe441c5845d0252 0x21c0488039008a)) (q (w 0x13ec02e89fa8253 0xe5c00581591baa 0x7d2098c039008a 0x1984344866d084a) (w 0x218c04941478efa 0x8c44f8886f1bca 0xe2c005836d035e 0x21c1c88399072e))) (q (q (w 0x89406f80910072 0x51c396414f808a 0x3d406f8091029e 0x2440438131008a) (w 0x4a6022812908c2 0x4a40438a9b0015 0x1cb4129812e8253 0x1dcc33089030cda)) (q (w 0x4cc049412f8efa 0x1d3c04f899c8127 0x6f404987bd0f6e 0x37c15a864d10ee) (w 0xcc17d8a068127 0x1f243a587b68263 0x1d0a0a3c03906da 0x51c12987330e96))))))) (q (q (q (q (q (q (w 0x24c12685bf095e 0x27c406b813102ce 0xc644fd81af0462 0x116c06f812f00ba) (w 0x32ec47a80370bfa 0x2c298836d0252 0xe441cc83970716 0x24401c8045010e)) (q (w 0x27f44438150806f 0xdc2e48b1d090a 0xe5c1c5800b0a62 0xe402280870722) (w 0x2c5f38086806f 0x267c45d400b806e 0x119201bcb350fc6 0x264c69b403981ae))) (q (q (w 0xe8c1d2828f13e2 0x21c408b81150d2a 0x36c47b87730226 0x106c05e843b06da) (w 0x1c143a74045867a 0x190412187bd0f6e 0x80c15a864d11f6 0x7440028127047e)) (q (w 0x9c01687b113a6 0x1892043c0a90542 0x2a404a8087006e 0x17e201bc00b0752) (w 0x1c4c1808171051e 0x77438b87230e32 0x2c0e981cd003e 0x2460eb84da810f)))) (q (q (q (w 0x106c1d48087006e 0x9c01680a9012a 0x1f1a01bc22504ca 0x267c0b88093966a) (w 0x38425181d1003e 0xa3c13982750406 0x193c320890b0866 0x178c20d82b50c9a)) (q (w 0x4a600585c70b86 0x1f7c6888d4305c9 0x74c0e6801f03be 0x25f4157412f8016) (w 0x38c3a84131851e 0x4a444181478e66 0xf941128037025e 0xb3c1ea83dd1556))) (q (q (w 0x9c4ee89d71822 0x178c02280a9005a 0x117404a85c70b86 0x21f201bc00b0072) (w 0x20ac0b440458016 0x234c0b882490fde 0x2c37f82e51aee 0x16dc2b983e48253)) (q (w 0x18ea097c2f705e2 0x37242db83e50936 0xb4460883d50a8e 0xdc65d812f158e) (w 0x171c01c845d067a 0x7c0438928806f 0x19b44388695013e 0x3643be87730212))))) (q (q (q (q (w 0x170c2f1800b01be 0x38201cc0f70b8e 0x275c043c8a7021a 0x1a2201cc41b0072) (w 0x34dc097865f1ad6 0x1a5447b8a3114c6 0x44c0838117022a 0x10f4232836d0f0e)) (q (w 0x178c01c80f50876 0x364a01cc00b0b86 0x38611f80330406 0x11140458343066e) (w 0xc7402080e08117 0x1404582cb07ba 0xc72020cc3303de 0x68c019408b866e))) (q (q (w 0x57402081f9035a 0x242c2ef850d0aba 0x1624326864f0c82 0x106c147896b0562) (w 0x1065b08a750116 0x894020885b0ea1 0x117406f85c30bc6 0x2c13285c70542)) (q (w 0x2c147892c8083 0x1d4415b87de81c3 0x4be3e987dd0e26 0x364112804101c2) (w 0x37c52485c70b86 0x229404980ce8083 0xab432688770c82 0x1f8a049c00b051e)))) (q (q (q (w 0x2c04987b7166a 0x33e0058b728127 0x74c067893d0ea1 0x151c2228a890aba) (w 0x117406f89dd0bc6 0x171c01b80390082 0x6b4100414f8016 0x54601981cd13a6)) (q (w 0x180a0aecd731021 0x242c0ae83fd013e 0xac4326864f11b2 0x127c68d83e50762) (w 0x4f42ce85b71336 0x5f4486815504c6 0xa3c313815102ce 0xd406141518016))) (q (q (w 0x59c0b880330ec2 0x1d8a01ac28f1336 0x57404f876113ea 0x193c303890b006a) (w 0x54403289f1115a 0x29240978a49051e 0x1c1c6fa8732806b 0x94c3a087350e86)) (q (w 0x106c0a78df7006a 0x170c04585c70bc6 0x10406f89dd1492 0xd606c80370072) (w 0x1c64384809f0251 0x39c39540418e22 0x8940ee809303ae 0x1c4c14780408127)))))) (q (q (q (q (q (w 0x1942a382250126 0x275c48d83ad0086 0xd42328a3d01ba 0x29242e385c313ba) (w 0x18aa01ac0370072 0x1f640e9830102e2 0x315440687fd105a 0x106005836d1462)) (q (w 0x6fc65e8d7d1a85 0x1c044aa88ef13e6 0x15ec252800b003e 0xeb417b82f107ca) (w 0x10c1b6801f0082 0x315c21e84651236 0x292401a80f50876 0x170c2f180370072))) (q (q (w 0x1e2a01ac00b0b8e 0x2cd441240378762 0x19544648d050f7e 0x193a01cc00b17ba) (w 0xe415881d31376 0xe62f1828f044a 0x207c391837907a1 0x1572049c78b0083)) (q (w 0xf5421f834119b6 0xe45a384cf1556 0x178c20d8b6114ea 0xd422080f30b86) (w 0x355201cc00b01be 0x110407980390756 0x33842ae4039806a 0x2894343850d0cae)))) (q (q (q (w 0x2c14785e307fa 0x1bac57988ac8253 0x21f414785e30c9a 0x2c20d812f844a) (w 0x365c0838996829f 0x98c08f81f91156 0x10fc2dd83410aba 0x134461783d50ae6)) (q (w 0x11042e3814f168e 0x2d8453a8039006a 0x4ba01cc5c30bc6 0x30d46b3412f8016) (w 0x4a20a7c00b1002 0x53c34a877d0602 0x15743cd81d3003e 0x16ec1a08193049a))) (q (q (w 0xf542b9843f074e 0x4bc5a38c2f0762 0x2d8453a803919a6 0x171c2e185e30836) (w 0xe600580350882 0x10fc1d58cd3010d 0xd42208039067a 0x236458589808073)) (q (w 0x21e0058301125e 0x4a600580df08ad 0x1fe440188510fed 0x16e427e412f8016) (w 0x2b4a0a8c8210e36 0x5444838169810e 0x7ac02041518016 0x1060a888430e46))))) (q (q (q (q (w 0x1c64409890709f9 0x10602088091022 0xddc53880870d15 0x1df433187810d2a) (w 0x106097804119a6 0x4be3fc80f10e2d 0x1c6c14785b90de5 0x1c920a8c821103e)) (q (w 0x1bac14780f113ea 0x65607887188307 0x1c8a0c1c0870305 0x241c0ca818301e2) (w 0x2fc2097c12f02a2 0x1a541bb828f010e 0x1de43be86630f02 0x106c020812f19a6))) (q (q (w 0xd401c84410b86 0x10600581688073 0x102043ccd30ee5 0x21a020c37901e2) (w 0x106c02087130b8e 0x1f743e887d30882 0xe401a87d50b86 0x74c06740358b8e)) (q (w 0x10604a844a8073 0x21e225800b0d09 0x2c04f82930bf1 0x112c13689f4825f) (w 0x1adc57486eb09d2 0x143c380870310fa 0x1d020a8c3010016 0xa3c0ae416981de)))) (q (q (q (w 0x6560058a5a8307 0xb920d1c0490c55 0x1794296801f02e2 0x2c68d828f1002) (w 0x3d446841ad806a 0x346464641af958e 0x1b2c22241b18016 0x7d65ca84730682)) (q (w 0x1ff40d78ae70359 0x263438441ad806a 0xa3c1808171025e 0x1c8c1308ab283ff) (w 0x3dc0ff88470e82 0x1b2c00f89d701be 0x106c2f289d10a5a 0x263438c42018016))) (q (q (w 0x275c0b880df01ee 0x274429686cb003e 0x80440885e50016 0x19fc1074201851e) (w 0x7fc3b087230dd2 0xa3c4c641ff8016 0x7fc408871902e2 0x37c07b8aab0762)) (q (w 0x151c51889d7168e 0x6b420d82011976 0x277401a8bef003e 0xdc4a541ff8016) (w 0x6bc4068201905a 0xd40d6841b03fe 0x17920d6c03515ce 0x334c3bc41ff806a)))))))) (q (q (q (q (q (q (q (w 0x10fa103c441147e 0x53a115c2c5058e 0x7c2f28529040e 0x2c0d6803517de) (w 0x7743c58722829f 0x5c44c640938126 0xec404988110e32 0x3cc0ff85291556)) (q (w 0x6b411584410836 0xd45f7801f029e 0x7a118c00b051e 0x158403d800b0126) (w 0x1ee5f780cf03a6 0x263438c8cd30ef9 0xd0c03d881102e2 0x10fc1d8833d0682))) (q (q (w 0x274429486cb1556 0x110420d823103fe 0x7c0a781ad0456 0x2c147803517de) (w 0x1e2c0b4881e80f7 0x14a455583b10127 0x6b4115841b03fe 0x20220a7c07b029e)) (q (w 0x6b403d814f1246 0x1244b0845680f7 0x1c6a0a7c00b06f2 0x6b66d7873901d6) (w 0x1ec118c52703fd 0x90e01a8bee80f7 0x18f2132c28f0361 0xd046d942ad8016)))) (q (q (q (w 0x1852161cb9508e6 0xf3c1b783731546 0x29ec57a86571216 0x2c2f08a8d0892) (w 0xbe619e870c85b3 0x2bb217dc4691b21 0x355a18dc33d0682 0x8945ed431d851e)) (q (w 0xc8600585e10cae 0xd5e3b181510ec1 0x22b40a881eb0e45 0x178432b82250b5e) (w 0x544416435b8016 0x11941d2839f010a 0x10ec19080df06b6 0x99404f8357087a))) (q (q (w 0x2a34485831d006a 0x216005841b00f6 0x2c4a0a8c94b0d55 0x242400f42658016) (w 0x2b1c1718bba86b7 0x21437e818286bb 0x216005807b0836 0xe062878d491041)) (q (w 0x210c423816f1775 0x177c240881f0f1a 0x2084661884a870f 0xa3c2ef83870a1e) (w 0x242c464831d1a2e 0x178454687030cae 0x21420d800b04d2 0x27c0d8408580f6))))) (q (q (q (q (w 0x1a4456143878526 0x1d521c5c00b06ee 0xe1c32b890b06ba 0x1fec20d85e1151a) (w 0xa3c3fe87770fca 0xd7640188070016 0x1464195832f1679 0x1f2412a88ad033e)) (q (w 0x177c2ee82e30b2a 0x1fc43b1828f158e 0x2141ae84dd1062 0x195c20d8035070e) (w 0x2a3448586810bc2 0x2c03d87030ce6 0x1d3c09b89ac8657 0x165c16a8493092e))) (q (q (w 0x12c405180a10a2e 0x6c42ef85dd1776 0x1d4c1478bb70ebe 0xd740fa875b0e92) (w 0x106c01a8387010a 0x2a3448585e10cae 0xcac03d86ff0d46 0xb8c5b440a18016)) (q (w 0x20a43f68789158e 0x1a742378abc874f 0x21545dd85f305aa 0x2edc1d384b110ae) (w 0x2e5428b84810836 0x177428685970b2a 0x13742b1841b0bbe 0x2a3448585e10cae)))) (q (q (q (w 0xe9e00586ff0d46 0x2c5d48b7b1609 0xd7414783a687d7 0xcac03d8035010a) (w 0xe9423240a18142 0x14921d3c0f50657 0x224456814d0bde 0x1ca40f5837b1342)) (q (w 0xfac28b8841074e 0x10f40d885df0bba 0x1d9c563828f0876 0x1e643fa88371096) (w 0x19cc36080a11072 0xe1c32b86811216 0x1784546870310fa 0x1ec042835d0836))) (q (q (w 0x2082050c00b006a 0xc1a1aec2691986 0x5bc35243078eee 0x251a1f9c81d0f12) (w 0xb542f787bf026e 0x215c352811102de 0xaec18383f30962 0x28c55583b107fa)) (q (w 0x145428b85970902 0x17741ae8bb70016 0x178432b81b10bbe 0x2324546890b0d02) (w 0x2c37f86a30e06 0x3bc3a340a3851e 0x2094425800b10a2 0x28411582c30146)))))) (q (q (q (q (q (w 0x137403d80350836 0xb5400b40a1810a 0x2e54088880f0c66 0xdd428685170b2e) (w 0x2eec2ef85dd0582 0x195c4858673176e 0x106c2f08a8d0e06 0x1dec40587e709ba)) (q (w 0x204c005828f0fee 0x28403d8085102e 0x32ec61285b6802f 0xb62042c43b087a) (w 0x158c41088430702 0x2c546890b0bbe 0x207c0b488508143 0xa3c2ef80a10a1e))) (q (q (w 0x2140058a8d1216 0xd5c14785dd0b12 0xe1c485831d1a2e 0x1ec01a841b151a) (w 0x28600580170b52 0x7d41618489158d 0xd40508b950cde 0x2a7c23240a1802e)) (q (w 0x2b6a051c5f701ea 0x106c4ee85f7051e 0x384c5ed41379976 0x16ec2db824d05ee) (w 0x178432b85dd0b12 0xa3c0058a8d1216 0x106c65d8137158e 0x4de0058a8d1216)))) (q (q (q (w 0x242c2ee85890bed 0xb34147800b151a 0x106c55583d5087e 0x5c05081370456) (w 0x14dc5ef40a180f6 0xb742ba85bf094a 0x21456381510996 0x32ec2fb4137887a)) (q (w 0x16dc24d857e82d3 0x2f740ef835a82df 0xf920d8c00b01be 0xf541ed830782de) (w 0x1bdc32b81b0863b 0x106c0fa89d70306 0xd418e81371026 0x284406801700f6))) (q (q (w 0x23244918a70826f 0x202416181830dea 0x1fdc01a841b026e 0x4de050807b1026) (w 0x106c4ee8c1902d1 0x5c09b828f00f6 0x7ac5b941378016 0x2c06f80f90e32)) (q (w 0x16244b988ac8307 0x1c642db824d03d6 0x11941cf82f7190e 0x4dc21d8ac70306) (w 0x204c40680170836 0x5e050828f00f6 0x248c09bc00b15e9 0x5c40483770836))))) (q (q (q (q (w 0x1ec05088130fee 0x2f7c29b8b9c802f 0x2c233407b8b7e 0x60e01a8b008143) (w 0x204a0d8cd791041 0x29a21abc7f706ee 0xec460b435b8602 0x211c545874086bb)) (q (w 0x1c0c3c588c9103e 0x121c57f43818016 0xe021f9c485023a 0x24dc55a43f78836) (w 0x100e00588090e6e 0x106c201809307ed 0x11cc16e877e8127 0x2f5c39a43f78a5e))) (q (q (w 0x80610087fc8807 0x2d02203c2250569 0x24ea205c00b013e 0x270c3e3442d8016) (w 0x2c1c3c588470e46 0x195c07b800b003e 0x10be00580df0bc2 0x1f7458080371555)) (q (w 0x10ba01bc41b0fa2 0x2aac50283b10a5a 0xcf4166841b1602 0x110422289d70682) (w 0x20ea217c03513ba 0x91461a81330f16 0x80c20d822516b2 0x18fc1ff80950502)))) (q (q (q (w 0x106c54685e10d02 0x14b4032800b050e 0x2c045558a050762 0x5c01a8037085e) (w 0xd0419e82cd13ba 0x1af201bc441088a 0x277401a803707aa 0x2c112892c806f)) (q (w 0x1cb40b28706885f 0x75a0b2c0e301ce 0x1cac33680b51492 0x7ac6ef416582ca) (w 0x34442f08657056a 0x3dc0058225085e 0xdc22089d701be 0x2c37e8d56806f))) (q (q (w 0x1acc2c48ade8867 0xc045468d6f0f16 0x2aac25081fe886f 0xdc1ea86cb07ca) (w 0x2f5201bc9dd006a 0xd42938c530636 0x7c69587b68637 0x2c00b803518ea)) (q (w 0x954557444d81be 0x275c220445b8bc2 0x5c3f187df089a 0xdc0fa823b0636) (w 0x101a226c9dd006a 0x117600585e10cae 0x19406f80f713e6 0x11141a08337124e))))))) (q (q (q (q (q (q (w 0x113418d844113ba 0xdc01a81f50476 0x7d411d89d713ba 0xdc4ee8441006a) (w 0x205c22d87bc806f 0x113600580370eae 0x37c577823b13ad 0x1f4c22089dd089a)) (q (w 0x2a32226c037002e 0x38c39b445b8016 0x11b637e815c88cf 0x1d5c14c841b089a) (w 0x342a226c00b006e 0xcdc493806508ce 0x8ec40984450682 0xa6422681f50636))) (q (q (w 0xd401b87d30eae 0x2c22089dd002e 0xc6e0058436806f 0x10de1f284a11b21) (w 0x21dc1bd81e11ad1 0x204c3fb8d5f0e32 0x16ec1268a66889b 0x195c3758b6c88cf)) (q (w 0xa641fe868711b2 0x1f443ee87510602 0x297a237c00b0fa6 0x17d42bc84799142) (w 0x2c23a8bab0762 0x26dc533449b9556 0x1ef443e864d0947 0x275c06f849b0eae)))) (q (q (q (w 0xec4237800b0a8e 0x32ec5188b471556 0x5c2a389d701be 0x110401a80370836) (w 0xdec041446f93ba 0x1d443ef87130107 0x25aa24dc7d10fba 0xdec0d144ad9a06)) (q (w 0x34443b087090602 0x59c256896b12da 0x161c453824d0066 0x128406c80d70b7e) (w 0xc1c1f28589093a 0x2c2f289f301be 0x1c5c12982b6860f 0x200440187350f76))) (q (q (w 0x32142db42b78eaa 0xc042c487231086 0x242c4aa83fd0bba 0x1934327865311b2) (w 0x27cc00582990566 0x94c052889e893b 0x1d3c3b1872b0602 0xec4005849d0ec2)) (q (w 0x3dc06f8307056e 0x277420d890900ca 0x11141a1846f0116 0xd42208037063a) (w 0xade46a8cb8814b 0x242414c84b500ca 0x2943ab88111026 0x11044ee80350836))))) (q (q (q (q (w 0x126a052c0df08de 0xec400580f708f2 0x5a42bc859d1556 0x3dc38c43079556) (w 0x1d5c40888130106 0x106c05283070fee 0xdc4ee8017006a 0x3722041c46f0882)) (q (w 0x275a052ccbb063a 0xd423780a50106 0x20e220803713ba 0x342a052c03515ce) (w 0xc1e00588031a06 0xc7639081330e21 0x11be14c898d0c46 0x1d7c38480490559))) (q (q (w 0x27cc183846f0e9e 0x110403280df01ee 0x1424299816713ba 0x2940b485750a02) (w 0xb9c22289d70682 0x20c0fa8aab0476 0x277422080371976 0x16c0194037806a)) (q (w 0x8540bd86c480cb 0x14a408c8d648107 0x1fe46a68402814b 0x7d6005862882f7) (w 0x112c00980470005 0x24bc46c835107fa 0xc041bc84570d16 0x20c14040038016)))) (q (q (q (w 0x229c54840138506 0x20e6cc87d4808f 0x1f72173c78b103d 0x6ba183c7d10f16) (w 0x106c01a80370402 0x106c049817a8807 0x2b8420180938762 0xd40c184750d96)) (q (w 0x11be3ec81ae8807 0xc0423a835d14c1 0x11bc3ea87d10fba 0xd40c18037002e) (w 0x11be65d81ae86bb 0x1eec39a82070545 0x1462103c00b0ff2 0x2ab416c83e90342))) (q (q (w 0x242c175882b0e82 0x296c57a8d170f16 0x158c173800b151a 0x81c29e8b2f0b52) (w 0xc9411582430836 0x11d4365846f087e 0x100c2f280370306 0x334c0d64207806a)) (q (w 0xa745988285114e 0x81c06f80dd0dde 0xd7423782430156 0x81e01a80370806) (w 0x95409988d30491 0x2fbc3d287bd0dfe 0x90e005880f102e 0x156417c84d11b55)))))) (q (q (q (q (q (w 0xb661a0833d0a5a 0xfbc1f48aa31a29 0x1cdc49182a3156a 0x2c3bd880b0fce) (w 0x2a3443e890b0c9a 0x1e943de82e78016 0x10fc404832505b2 0x1f4c1218bab08de)) (q (w 0x60c23a86cb040e 0xdc00b80350836 0x176434981248307 0x255435b86eb06b6) (w 0xff414b868311b2 0x2c287830104ca 0x10ec21e8150824b 0x1bac5e586e6840f))) (q (q (w 0x1ae435888c90d82 0x90e00583770a1e 0x1f5412182fb06b5 0x1f8c09283b1040e) (w 0x106c3e887dd0fbe 0x1a0457b4243891a 0x10cc1438a8d0502 0x21ac5dd42658016)) (q (w 0x1a04485864d07fe 0x211c4218a8d10fa 0x1e2c3f7878d1056 0x15f456382e304ca) (w 0x2c1d8841b090a 0x20c4092883884cb 0x278c4f74125905a 0x1eec0ef82d99a56)))) (q (q (q (w 0x2c40388011006 0x81e132820685f7 0x1922132c00b1b39 0x9e40198043044a) (w 0x1b941328287019a 0x41c057813b0236 0xbdc4f984a9024e 0x7c07a8465073e)) (q (w 0xb74103843b1212 0xbec092800b158e 0x2424246841b003e 0x10ec1038ae10762) (w 0x2ac14040cd8016 0xa1459880dc824b 0x494063829d0196 0x24242f284370afa))) (q (q (w 0x5c01b81830486 0xc6c4104125806a 0x334c3964207903e 0x6b413cc0ef04cb) (w 0x5ee0bd82070702 0x5ea103c3771085 0x4943658ae10762 0xd420d8243019a)) (q (w 0x60c0458037002e 0x132c16e807a819b 0x54465d8575158e 0x1ee21d843d010a) (w 0x1b0453882a913f1 0xddc35c86b11192 0xd6c4ba89f4810b 0x192092c81f1042))))) (q (q (q (q (w 0x42413f40658156 0x30820a8cbb3114e 0xd4484417b8a6e 0xddc04289928487) (w 0x1f5400f835b03be 0x2c3e887dd0fbe 0xaa601a8b10810b 0x81a057c0af0219)) (q (w 0x2c1aa83530602 0x15f40578280840f 0x90c23480850552 0xd401b80cd00f6) (w 0x2be20d80170306 0x195c48382791971 0x355c0ef86f71326 0x1fe440088030f46))) (q (q (w 0x19d432b82ae84f3 0x16f4169824d040e 0x27cc2be857707ca 0x10c5988cd3050a) (w 0x11a409280dd021a 0x133401a800b003e 0x11a400b808504f2 0x32c06382870836)) (q (w 0x2bc14e829b18da 0xdc03d8469010a 0x106c00b8183006a 0x1b02042c243019a) (w 0x77c1bb89f90142 0x1f7c3ea801f0602 0x28600587d10fba 0x37c48388cd1611)))) (q (q (q (w 0x2ac37780f30e6a 0x27d2057c00b1006 0x2bc3dd4125856e 0x9e2057c7a30ff2) (w 0x1ec20d80af050e 0xc042dc81a2815f 0x2c40f88210e36 0x6f41268d448347)) (q (w 0x1a5c32b862d056a 0x13340d189070252 0x229c0b381811a1a 0x37c0fe89f3001a) (w 0x1bbc07982810506 0x2eac005801f0156 0x106c03d80a1015e 0x6b4092400d859a))) (q (q (w 0x2382057c81f1042 0x2bc48381ad0016 0xa144538cd313e6 0x2c00f80dd1662) (w 0x31c065829d050e 0x106c03d80a1001a 0x90c04286cb087e 0xd4066807b0456)) (q (w 0x360c18037002e 0x77c40b82d90f79 0x204448487a50016 0xe2c40b40859026) (w 0x204420d80851012 0x11a427840859026 0x4e40bd86b10396 0x264c6a586eb03a6))))))))) (q (q (q (q (q (q (q (q (w 0xa1c14d829d02ba 0x2044287853702a2 0x110a050c81306ee 0x202405087a51246) (w 0x204c287808500f6 0x343fb87d31022 0xdc00b80350836 0x106c183400d8306)) (q (w 0x211c3528842810b 0x5042ef85dd0f1a 0x1b14485878b05c6 0x2a342198d17158e) (w 0xa6c14e86e50402 0x2b841d8841b050e 0x332c00584750d96 0x1b2c57083b1010a))) (q (q (w 0x5c0c1800d08ea 0x2b82042c035006e 0x11d436580850126 0x11b2042c035001a) (w 0x332c005841b050e 0x24c1c588088127 0x1f4c4088813102e 0xd420d80850fee)) (q (w 0x2160c18037002e 0x1f443ee841b0635 0x30642db40938fbe 0xa1c065846505ee) (w 0x32ec563841b02a2 0x5c04983b50016 0xdc0c1800d010a 0x15e40b440a1806a)))) (q (q (q (w 0x61403240af9556 0x31e4538da680cb 0xd0c04580ab00ca 0x28423a86cb087e) (w 0x3401a80170126 0x341da80370306 0x312032c183006a 0x16dc143801305ee)) (q (w 0x242c2c4815d09aa 0x10f45638a8d1ade 0x204c40886cb0836 0x3423a880d0306) (w 0x21400b80650fa6 0x22e0058035006e 0x2b1448584b31559 0x202c3f38a8d1586))) (q (q (w 0xc9400583770a1e 0x106c045843f1012 0x16a401a86cb0ac6 0x60c40988110fee) (w 0x11d40428065101e 0x14ec0ff4065801a 0x360c1800d00ca 0x2b542c68bbd0cc9)) (q (w 0x8a42ca85d30962 0xfac5dd8c7d0fb6 0x242c32686c10dbe 0x954546887d0d02) (w 0x1f5c3b887d90f6e 0x2c3ef87e30f9e 0x2166c2800c80cb 0x10ec20d8ae700c9))))) (q (q (q (q (w 0x1f6456382e3087a 0x1f440068037006a 0x26ac3ed4065802e 0xb0c37f88d304aa) (w 0x7c01a800d00ca 0x2c04280170fc6 0x1eba032c0170f6e 0x22e15881d3050e)) (q (w 0x24e1a08337124d 0x32050c23b087d 0xfdc57c40cd8462 0x4a6297847307e6) (w 0xaba09cc2551475 0xe9c112828713e6 0x21f43268ac71996 0x19401a801f0016))) (q (q (w 0x2c01b8085019a 0x4cc09c86fe8283 0x1f0c3d588390962 0x4a40a088311052) (w 0x334042800d006a 0x13dc37240cd8016 0x4a614082850536 0x4a42be8aa50a11)) (q (w 0xcdc05585e51556 0xdc11d843f0682 0xb0c11580650253 0x1960668035001a) (w 0x33616682cf087d 0x253c2df80df16d5 0x149c65d84cf11a2 0x3d419587128273)))) (q (q (q (w 0x1f7c0ef86450092 0x195c63a801f0272 0x2c3db87d10bc2 0x1ec00680170fb6) (w 0xdc65d8ac7006a 0x3e428e89668273 0x234431a894f0b7e 0x32ec2938a31099e)) (q (w 0x62c2bc82848283 0xe9c178806307ca 0x2ac5c980a308ca 0x32ec563807b01ea) (w 0x32ec56380638282 0x19409c80850876 0x1ee01a8037001a 0xbe428381d3196d))) (q (q (w 0x28e19b83410a4e 0x28c3ef808314e1 0x106c63a801f0266 0x2c3ed87d50fa2) (w 0x178443e862d0d16 0x8ec21f80170f6e 0x8ac01a800d0586 0x2ada041c00b00f6)) (q (w 0x5a405783b10b12 0x1f22051c00b1556 0x28a057c83d0266 0x94c46540a38836) (w 0x8c4051413981de 0xd4161808300ca 0x196006807b0456 0x113203dc80d035d)))))) (q (q (q (q (q (w 0x1ec40984b1074e 0xfdc3d2880f0266 0x3401b8ac7010a 0x1ee03287bd101a) (w 0x8ac00b81290fa5 0x19401a800d0586 0x1ee032881700f6 0x10ec563808500c5)) (q (w 0x20340068037006a 0x19403d80170fa6 0x24c17387a4806f 0x2843e9841b064a) (w 0xdc11582c31012 0x1ef400b800d006a 0x2c37f400d80ca 0xd60058b34802f))) (q (q (w 0x1a2a01bc08b0569 0x2c52e4063808a 0x2aac11d83c280cb 0x2e3c563407b801a) (w 0x21600585b28107 0x1152045c00b08b1 0x2c20040938016 0x28e00583fc8143)) (q (w 0x1012094c00b08ad 0x2c1a841418016 0x576005835282a3 0xd520bdc00b0699) (w 0x2c49e41838016 0x6be0058a588347 0x22020dec00b0c71 0x2c2f041fd8016)))) (q (q (q (w 0x806005870283ff 0x9da103c00b0e01 0x2c155422b8016 0x8ee00588de8463) (w 0x2cb2044c00b0111 0x2c54142438016 0x7e005801e84ef 0x1b5213cc00b1109)) (q (w 0x2c562429b8016 0xaa6005888c853b 0x21e2155c00b17d5 0x2c15142b78016) (w 0xb0e0058c448547 0x2a4a16cc00b0c55 0x2c64542e78016 0xc1e0058aa885f7))) (q (q (w 0x337a18dc00b0bf1 0x2c676432b8016 0xd0e00586ce8683 0x1aba1a6c00b13dd) (w 0x2c4ed43518016 0xd560058cf286a7 0x19121adc00b0f51 0x2c68e435d8016)) (q (w 0xb9600582e48703 0x342a1c5c00b1a55 0x2c69643a78016 0xfae0058d62876b) (w 0x2d321f9c00b1add 0x2c35043f78016 0xffe0058d0487fb 0x2a3a200c00b111d))))) (q (q (q (q (w 0x2c46044038016 0x10ce0058ab2880b 0x353a21bc00b10f5 0x2c182443f8016) (w 0x2e00588da860b 0x7a226c9fd00f5 0x10c0248455839a 0x147467e855c88af)) (q (w 0x11b6508856088b3 0x4640ad85230ac1 0x11be4fe845e82b7 0x179223cc3bb0825) (w 0x29e4433449b8b9e 0x1ec29582f8893b 0x169203dcbed088a 0x12a656788bd0472))) (q (q (w 0x20a256c4211029 0xfbc3324083886a 0x8e413144b187d2 0xc040b882d88973) (w 0x12ee484801e85b3 0x152a1dcc3c70771 0x1a2c36081290666 0x133c4f0433386fa)) (q (w 0x4a21e3c5bf0b76 0x27d220fc36f083e 0xa643b244bd8836 0x132e0f58726897f) (w 0x2df20dac1b501a9 0x1fc32d44d58a5a 0x14a453743c98792 0x137e0a684b689b7)))) (q (q (q (w 0x1d12278c04f0cc1 0xd8c40244f781de 0x135602d84d489f3 0x140605a85cb1501) (w 0xabc28ac0450c99 0x145e485845a855f 0x38c3938ce90ec9 0x13dc411874501d6)) (q (w 0x10b227bc83501be 0x5c4115451d83a6 0x151e14c8cb88a4b 0x23e218fc335063d) (w 0xa1c25e454f8172 0xcc62e58330897b 0x61447689d30009 0x4a449883f68adf))) (q (q (w 0x1cc1d7457386f2 0x301c08c876a875f 0x144384577980a 0x117a2bec9e90af3) (w 0x2aac2268bed15a2 0x16da2cac52b0a52 0x2ed22cbcacf185e 0x168e06f859f808a)) (q (w 0x16963ea87750eb1 0x10ca2d5c04512f5 0x1b4c00b45af81d6 0x16f64aa82068b67) (w 0x81c2cf89550b59 0xe1e21283868b5b 0x15721a9c42506a5 0x10622e0c39b0a56))))))) (q (q (q (q (q (q (w 0x287410345d1862a 0x104646884108bc3 0x16fa2f7c4210125 0x81a25cc5b70972) (w 0x11454a45f58d6e 0x72a2fec50f0bf3 0x14cc01b4601827a 0xddc0454037830e)) (q (w 0x181e0f58d6c8c07 0x802308c14b16b5 0x15c1b446138ce6 0x178618085e08c33) (w 0xa061408a4304fd 0x171c29389d1047a 0x177a10ac215023e 0x37c216423d8a2e))) (q (q (w 0x193436f8a728c47 0xdd41b886648c4b 0xdd6215813686e3 0x189e0e889d30279) (w 0x8f2314c0e70585 0x162c173423d851e 0x18be1d189fc8c57 0x9d2319c44d08bd)) (q (w 0x145453343418682 0x18de21287608c6b 0x1daa31cc5f509d5 0xb7c49a85570062) (w 0x16c335845113f6 0x14040c58bae8c77 0x6ce0d985228c7b 0x8aa322cabb03fd)))) (q (q (q (w 0x29e45bc422b841a 0x1926084806116e2 0x74426b8c4b173d 0x46c03084c50c92) (w 0xafc27287ee89af 0xf4c2cc46498576 0x1bac147823d0bb6 0xc544e04651808a)) (q (w 0xc7e015831e8cb7 0x10620c5c18b0f59 0x2072321c4170c86 0x235422946699292) (w 0x77c4fc44538566 0xe4e29483928ceb 0x19e602e85391281 0x19fe41081b10d51))) (q (q (w 0xf0a341c2870859 0x1a462dd868587ae 0x16e648385b91041 0x11c2349c9f30859) (w 0x1a5e60189fb0632 0x167a34dc2990e11 0x21b400b469d83be 0x1a8665d8cee8d3f)) (q (w 0x137a352c37b02b9 0xcd41b446ab85da 0x7d40e0433586d6 0x1344296855e8d5b) (w 0x1ac629588b28d5f 0x350a35ac489181d 0x2d46cf46b983be 0x1b0e2e689a88d7b))))) (q (q (q (q (w 0x1742362c539122d 0x14b410a45d18b92 0x62e2e5818a842b 0x293a366c53916fd) (w 0x5f426a46cf8b92 0xc4e49c831289ab 0x1162009c5c70025 0x2d8450244598a4e)) (q (w 0x1b5e65d8bce8dab 0x56a371c2c71b91 0x14e45d3415b82c2 0x1ba60808bc282c3) (w 0x196a308c47f0c21 0x14b426b465b8a62 0x11e2e3804689af 0xf222bec5270af9))) (q (q (w 0x3cc67443c9857a 0x15be05a856e8de7 0xda37accbb18f5 0x3dc67240378b96) (w 0x61c29981cc8dfb 0x1c062e68b188dff 0x368a371c2cf0dc5 0x14a427747038b92)) (q (w 0x15be02d856e89df 0x7a31ec5cb0c79 0xad444f81d30d8a 0x1c360ea86108e17) (w 0xf92042c2570109 0x25413a42578aea 0x1c5e0d4895084eb 0x160a38ec0490e49)))) (q (q (q (w 0x166c0b7410b8216 0x1d2612985aa82df 0x1d2e39982610fc5 0x29609d81530149) (w 0x17820a9c17f0c01 0x20243fc881f0362 0xee603f83b882ff 0x212a3a6c42107e5)) (q (w 0x2f6a3aac7c904aa 0x7ac216475b84aa 0x1eec15187348eef 0x1e1621087f68ef7) (w 0xad23c3c9830c21 0x4442c6878f84ba 0x1e761fa86590cca 0x1e23d1c28f10fd))) (q (q (w 0xe5c5b847a594d6 0x39c38d47a98a56 0x1f7a073cd2f0eb2 0x7c435747ab86ee) (w 0x22c1b984268d5f 0x65c37447ad8126 0x6613982710032 0x1b720cbc2eb0339)) (q (w 0x14ac16d86bf1b8a 0x9ce28b89f4833b 0x239a1a0c2930681 0x2bec1ea88f51b8a) (w 0xbea28bc53505be 0x230c22646dd8532 0x7fc32b84668dd3 0x1ebe180815088cf)))))) (q (q (q (q (q (w 0x2c6a3d8c17105c9 0x77c2a547eb86f6 0x20266eb88e68ff7 0xb92405c9f70019) (w 0x2f4a428c09f051a 0xec405148558ac6 0x5340a2849490af 0x14c42e48c48828b)) (q (w 0x2b6419f84da829b 0x1d1c4cc8b8490b7 0x193412088ac90bb 0x5c4022834306b6) (w 0x3a439c485f851e 0x38c3ac48638e56 0x1f6a435c86301de 0x1f1a436c7dd08d6))) (q (q (w 0x1845c0486f93b2 0x21d60b8889c90e7 0x27ca198c8a70661 0x39a43cc399072e) (w 0x1b32073c0df150e 0x375416f887b8632 0x16f62de854c90fb 0x208440f866914d1)) (q (w 0x1d7e14c875e90ff 0x1d94411842b0969 0x27c42cf44b5908a 0x1f541a888209103) (w 0x22160f586289107 0x14c418c8b710a0d 0x18c602f86308a0f 0xf1c1eb830f0d61)))) (q (q (q (w 0xca443c95307ca 0x29fc187803d16e2 0x150c11e403380a6 0x280a01ec0cf026e) (w 0x16b413c488d8236 0x36dc2d545ad83be 0x140e6c08502911f 0x30f42b781851671)) (q (w 0x224e287823a8adf 0x225e1b6845f0b71 0x228639680ed000d 0xb4417882571721) (w 0xb443378529162e 0x315442d8b27159e 0xe4a12bc4c50a52 0xb42178ccd518da))) (q (q (w 0xb7c4044335866a 0x1afa404c00d0cdf 0x14a400688091646 0x42e08585ba914b) (w 0x42a455c5c316c5 0x632085c3bd0b36 0x146c22c855d038e 0x14ac2e188ab061a)) (q (w 0x13b42df418d871a 0xe8c28841c789a2 0xb1c288430d9462 0x3260648aaa88b3) (w 0x13b6345892f02f5 0x144602a8cd310e1 0xef416f89cf0669 0x5bc1f242df95f6))))) (q (q (q (q (w 0x3dc666416f85a2 0x22ae1b68b96866b 0x11cc2e189bd0179 0x22c62108136817b) (w 0x1c5e29687170939 0x159c328c6db0ca1 0xa44273829b0b1a 0x17ec10386b70a1e)) (q (w 0x22ce14785fd03fe 0x1522328c58d0ca1 0xa6c45985671a52 0x1adc4aa829109ce) (w 0xf4c0ff85fb040e 0x8f4196828f0bfa 0xbb45a142918a1e 0x1524128832d0522))) (q (q (w 0x81c4aa88ad069a 0x17f41e981ff0cae 0xa46287823d051e 0x138c0bd8159100d) (w 0xeda0acc5630ce6 0x15c453483fb00fe 0xba4259884102b2 0x80441b87f50cca)) (q (w 0x116c36882070d6e 0xa3c2fe83d30a7a 0x19ec3f1850f047a 0xc2423584b682b3) (w 0x1adc2a281590582 0x19442c6823d040e 0x1e640f287e30a1e 0x201a0acc83703d2)))) (q (q (q (w 0x56414e83710d8a 0x158c10689d508e2 0x1634328801f02ce 0xa440e981df1166) (w 0x17ec41b87f50f32 0xa3c2fe83d303fe 0x1f8c423850f047a 0x93c102824682b3)) (q (w 0x1f8c0ff863f02b2 0x816093824a82b3 0x18fc3e681d30396 0x2ca40a8429183fe) (w 0x1fac21684e101be 0x19c44aa837b03d6 0x26642d542c1840e 0xb043948ccd01be))) (q (q (w 0x212c0b386c5100e 0x1540e687cd0a5a 0x188c66642c182ce 0x211c39482c103a6) (w 0x267c3f1826d012a 0x3c45c588248583 0xba6314842d0ece 0xba6174805b0d11)) (q (w 0x7ac425852d0521 0x267c0b382c105d2 0x1f8c136826f012a 0x9be0f5859e84db) (w 0xa46230862f08c9 0x1d920fac1f5037d 0x3e426542c18de6 0x2c8412c85aa85d3)))))))) (q (q (q (q (q (q (w 0xdc641987950be6 0x299c1dbc2530f95 0x195c06f80f50eca 0x5da1fdc74503fe) (w 0x87c109861f0002 0x96412980190c1e 0x7fc2d5842d0bf6 0x6dc41987950fc2)) (q (w 0x63a2829909ee 0x14cc2818c8918fd 0x1c0a0bbc5cb030e 0x1eca109c5c90cb6) (w 0x12de13080ef0d3a 0x66c1e982ed0f0d 0x167c0fe84010452 0x24c045832d0b56))) (q (q (w 0x3bc3f9879500c6 0x18e25b83f104c2 0xf4c176836f0f0d 0x100413c82290336) (w 0x16ac652859f03fa 0x3bc22787f30f2a 0x24e3a283f104c2 0x1e72031c0630e89)) (q (w 0xfbc3268333052e 0x654022825907d2 0x1e540ef869d074e 0x3bc3d988330fe6) (w 0x1734595419b8e8a 0x2c343c785f28453 0x1e545568aa30a26 0x9863d988330fe6)))) (q (q (q (w 0x2b9c2588659108a 0xfbc485864d06de 0x116c022813707d2 0x1fcc1148805032a) (w 0x21243a280ef1066 0xbb62e680630336 0x1fcc258865904c1 0xfbc1f480ef1066)) (q (w 0xc9c19784e884c3 0x2f1c422817104c2 0x4dc35b890b0c9a 0x654103845b008a) (w 0x66c42482ed0fc2 0x18c3a280ef0f66 0x1f2c12989aa80c7 0x18fc2e68b01107e))) (q (q (w 0x2f720cdc7b303fe 0x66c3f08289161a 0xfa41f784290cb2 0x3bc41987f30f2a) (w 0x7fc32b80630e8a 0xa9c10f40638f66 0x7540ec8bdb04a6 0x7fc2fd86571066)) (q (w 0x2f743d9884502e2 0x66e07781ff0cae 0x20cc3f983710f59 0x8a4402426181de) (w 0x75410088c904c2 0x66c3f087b303b2 0x8a615187ca8337 0x2f1c3a280630336))))) (q (q (q (q (w 0x21240ef822880c7 0x18e3a287b300c6 0x17cc09982210489 0x76426d8665107e) (w 0xdb41b781d303aa 0x21341f483ef11a6 0x5c09b82a30b56 0x1fcc3ca8093032a)) (q (w 0x94c34e88491066 0x24e3a280ef0f66 0x2c84173829519d5 0x74c0ec85c10a1a) (w 0x65415185ab07d2 0x113c4198795194a 0x1ecc129869d1092 0x1084049880501de))) (q (q (w 0x18e0318745102a 0x9e420e83730cc9 0x232420f84b1032a 0x18c3e540938402) (w 0x76412e859e80c7 0x1c9c0ee82288337 0x18e03187450f66 0x3ac1db84330f65)) (q (w 0x2122114c7450e4e 0x1194411425d8d3a 0x1d92144c06304c3 0xea414480f90c6a) (w 0x8a4031882309ee 0xedc27b87b304ba 0x18240cb40638e8a 0x80420183750b56)))) (q (q (q (w 0x31d403140f98856 0x135c24f84d8832f 0x135417f861d0c42 0x27fc5cf853900b6) (w 0x334c25a422980c6 0x8a442483890e4e 0x11409b86eb06da 0x172c2e688150842)) (q (w 0x14e433c8a7d0ade 0x18c41a8185089e 0x8a627b8661016a 0x18c4a681d30699) (w 0x9742f18bb084bb 0x61405a884906ee 0x8a440280630cc2 0x1734256813684bb))) (q (q (w 0x14b4028856f1ac2 0x2d427b884504ba 0x20d40318661030a 0x198405a863d0452) (w 0x8a60e288a280a3 0x97603185e31425 0x1d92144c94d00c5 0x18c02d8b8b0346)) (q (w 0x2d412e828903a6 0x1984028882309ee 0x976030806280a3 0xa261b6804302a1) (w 0x1f841478da10b55 0xe606f803885cf 0xdb41cb83751045 0x7345b8866085db)))))) (q (q (q (q (w 0x2244031853900c2 0x21240ff865705da 0x1f843b2829301be 0x27c0a6881485db) (w 0x1c9a193c835012a 0x2112196c0f7110a 0x10ac172832704e6 0x7340b3832d1046)) (q (w 0x14e403082ed0072 0x1f843b2829300c6 0x3dc3f587268073 0x143c4fa842b1046) (w 0x35842868cfa85db 0x10ac1ba85df06da 0x212429683fb1046 0x11436086eb05da))) (q (q (w 0x201406f8063108a 0x1464087861485db 0xdcc1b783cf07e2 0x4a41fe85dd0bbe) (w 0x114215868b0dd6 0x208c40280df0fe6 0xdd2087c7450eca 0x37c411810f06ee)) (q (w 0x43e40287650526 0x18c0f181e70001 0x37c07b8727085a 0xa4c01c82ed09ba) (w 0x137408787650fc2 0x1d94149803905da 0x2c433040018fc2 0x2c614782e48073)))) (q (q (w 0x1f82087c5a107c1 0x59c0c382ed8162 0x3a41aa418780c6 0x3694018816081d3) (w 0xc9e27b88b082c3 0x2c842fe82270b55 0xbbc21382278b1a 0x52c3f9813704f2)) (w 0x11436089f9053a 0x1e5441984f7108a 0x297 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1089973375210848370),(1,145656971797817566969107077688709546737681),(2,1026919682631073931),(3,9664806928),(5,29319845736440270149992480),(6,133605495619790),(9,73450656103665879947215002),(11,420),(12,52174349017582079009859655311515041832),(15,1425454),(25,8781587041621451612299),(26,66524144861216),(27,11806974655902626807840),(28,1089991516884263026),(29,72845455256518530608226440),(30,508960090381312032),(31,544755278406032920444406988938),(32,12765845015779298992207),(34,413),(35,8966171564951662182538),(40,16241877106),(49,16241770610),(50,50583642456090),(61,4888630235815197581866053836079260),(64,111838108835827811588194388),(65,8929264588548772438173),(66,299616551934913580619228512281),(67,481935743771074586),(68,12322888955985366491143),(69,1585320401054597152),(72,10470162465),(73,1010189298781438891347935494169),(75,601709589665870997346227699912),(80,1558296054712582170),(81,1558296054712647754),(82,1085496168560312487),(87,1080990361922691111),(88,3959767066),(94,601710798849972050053532188827),(96,1058466323049701515),(98,8302016734450257854619),(99,137451504091274),(100,126457931768014),(102,125909115576538),(103,3959816224),(112,3959881760),(114,6641602578040792817697),(115,1008926722719072289),(116,53332421509149),(124,2028481140682278259793357674094618),(126,1130531),(131,1368202),(132,1400970),(133,1126036812349481146),(134,1859722),(135,9187469457737460916372),(136,14905419600110310195234),(137,1384586),(138,1417354),(139,1482890),(146,4169446096400049102880),(148,1585320401323032608),(149,8966158076695788814540),(151,3394610777814538207261),(152,265743167696273434),(154,1121530463204573352),(155,53332488618016),(156,34155733486838173957218329),(157,11678318759),(158,15436415143),(159,15436464295),(160,1558295504352788506),(162,1612345298024603689),(163,102265050841121),(165,8929278036667974557776),(166,8670996655768945770638),(167,29319845682389375690997777),(168,1504246261309063182),(169,71939757272709762448203944),(172,9150639005135377670199),(173,8892384607350803603625),(174,1504246261309030414),(176,70730204160225930347110542),(177,1908873),(178,123707608760353),(180,1121530463741853896),(183,619045284241119224810872340680),(185,13355924648406880313355),(186,163425616307353245215308726278),(187,1080993118353318063),(188,747805852612901954708832616486),(189,1504246261309063238),(191,72544183262030423676157994),(193,1504245711217672206),(195,1090000313916473370),(197,129205234262155),(198,601711705544332251379747209354),(199,1053944579064430763),(200,1053937981860438154),(201,1053944578930204810),(202,53332488683552),(203,137455195742322),(205,25841274978329),(206,8892357580805170077835),(209,3221487645),(213,120409141239978),(214,15033565217),(215,66528171720760),(216,1080992568462647392),(217,130307833176253),(218,71636972226331059042861204),(222,3758546994),(227,1121528814340014249),(235,85771570913305),(237,175938503704605),(246,2271877479334687806636249575604240),(250,26391433527310),(254,66528238829624),(255,432),(256,428),(258,170435509936178),(259,424),(263,1441184319505956881),(265,71032804635591001771557038),(266,1094507216642728117),(267,133605831172282),(268,16241819827),(269,16241868979),(271,52174511276858908223245567086349860904),(274,2031673),(275,1012669108237898796818969673760),(276,596759038655941520765704560807),(277,517946396431958042),(279,1035951066040360999),(280,114860719424482289627127837),(281,16712106173),(285,486438792501616669),(286,7248511035),(289,75264524642039040540377120),(299,1121529914053157040),(301,175929981050912),(302,133054799667314),(303,1441218403963764753),(304,1089985469771300960),(306,10537279512),(307,1441182670238515217),(310,9150639005135377096731),(311,62126165327889),(313,62129588371516),(314,1414215499172503594),(315,544988887400284185),(316,53332220182560),(320,75566497648920365718945964),(324,1504317184104063050),(328,1085492869623144608),(333,3959832618),(334,62129588469840),(336,12685099164),(337,53330005327897),(340,517972787932479526),(341,63779392733266),(342,463901001343385614),(343,4026990640),(347,36574286124865180886564896),(352,8929251076095253299228),(353,32438814507037),(363,113809990828177),(364,264946674421302480245042307086),(367,73451025232213134908964966),(368,1071970524056518795),(370,32989308600346),(371,1089973372526149664),(372,73148313846684093688717361),(374,1089973372055797786),(376,75264524642111064458494120),(377,133606300934298),(380,1085498366912733360),(381,66528171753532),(383,1085496166949920910),(386,4464621025927824343072),(387,32989308665882),(388,1630361895557636173),(389,133605361311945),(390,73451135908185524089266382),(392,1085496717980950733),(393,9224426000128558121099),(397,27808651491857247890653210),(398,1035907082286850064),(399,119860794843279),(400,16643481632),(403,1089933788496748624),(405,62129588420650),(408,1058448728514576522),(410,123706803437713),(416,7708172398799445101611547197939738),(417,481918149437308975),(418,134156727894235),(422,62129588273200),(423,8966144564247773536465),(424,62126366777376),(425,1032517559593652374177608605722),(427,8855419053355559501905),(429,26391433527334),(430,463901001410535438),(442,53331682918429),(448,436899196801646618),(451,1126033503612788765),(453,544997681010171936),(455,1026937277300465809),(457,1121528813870399654),(458,1085498363892015185),(463,1026944424327389329),(464,1085492868750647441),(467,62126433886240),(469,1008923428546789520),(471,72543814259587258091184289),(474,517946946456313882),(476,34458075608697675058839579),(483,9187564041576040202424),(484,2028471242300489109506482273075206),(488,3579078221850168655904),(501,544997684231733304),(505,63779258589276),(506,297135835857880420980431011864),(507,12322861933837510909966),(508,131953945960560),(509,133056007774322),(511,106394622693045905440645152),(512,66527433523256),(514,36574249231379233027620896),(515,175938503835680),(517,8377254210081223103721064366563357),(519,8412728729037641613469),(520,1085492869622661277),(531,15052993577442286829634),(534,4026925088),(535,16643489824),(537,30789479956497),(539,4280081524298156048416),(543,508960090113040416),(544,123160135155868),(545,34156139337732942140399648),(548,63778184716348),(549,12765628834750780792858),(550,8486529218331325087944),(552,127558852821199),(553,4280081524296276901920),(554,1071953479747092526),(555,8781442906083953877007),(556,133606099558606),(557,416),(558,16643391520),(563,136905572483101),(566,8892393620597372297396),(567,1026944424797143240),(568,16242262243),(570,15705358563),(571,16242229475),(572,990912328840593562),(583,113810192154769),(589,1090001967412625594),(590,8892380108696830992554),(593,11806898041374594301981),(596,1121529364297343187),(597,1071984270165729319),(600,123314123386405014953541657),(604,16712007848),(605,16779108398),(606,1711489367120158827),(607,133051376877629),(608,1121530463808970936),(609,487304290122605574901487157182466651111458),(611,75868987551918382066147547),(618,132502896615563),(619,9187564044324550647983),(621,1121528813870252208),(623,297137347494716231541116469282),(630,1589814654229102662),(631,9187564044875917443246),(632,133050638917746),(635,16241279009),(636,73148793673723937272250446),(638,4169446089802912104465),(640,129205167079563),(643,9224435015573411848331),(645,9224444022773874507914),(648,130853629042833),(650,321),(651,8523422706478744199307),(654,11878760480),(655,1414189110826254383),(656,131957302050988),(657,130307833176236),(658,481917599077490714),(675,1441214006319906845),(679,120960977551547),(697,29319845682389374684241934),(699,6973675500414187045006),(700,71939498793112199188775054),(702,72846451628415734097707150),(712,1013430326843277515),(714,9187564047624495177928),(715,1121530463808798926),(716,13724918087124272185396),(719,3758489632),(721,10804985904),(722,96722330548270654896406560),(723,136355885252788),(725,4026990624),(726,4464621025927287398432),(727,30789479899153),(729,371),(730,9150666055327894225034),(732,1080987069696835665),(734,62129386946608),(744,1058466323049865370),(752,486447589735653418),(755,14351864145614343323654),(756,916150591401302634678472015922),(757,16778911919),(758,14315123789751604543522),(759,1585320401255989280),(760,15089733908562725388294),(761,15089887040847405711394),(762,363),(763,9187577558973267345608),(764,7785513020),(765,3547451),(766,63779258589244),(767,3514641),(768,8781686103768810471592),(769,12987016787981637378080),(770,3318043),(771,1657386792460754961),(773,3547421),(774,4169428061659701968921),(776,277330306866150144393750085666),(777,335),(779,15973703867),(780,1071971074416623761),(781,3186987),(785,10805018672),(786,1020135438933372122259253362713),(787,1071983166896816270),(788,32438814482449),(789,66528171884636),(790,3547439),(792,1035941726299480203),(793,8486529218330452672712),(795,1053928081825964123),(796,58830449360938),(797,8892371099300633370763),(798,1090000314990542987),(799,3547447),(800,3383611),(801,75566128853659827435700378),(802,3691397158),(803,123155772080189),(804,199027308986435),(805,1130563),(808,2434171436923296868801944423374882),(811,3547457),(812,14942313105852063088706),(814,1130597),(815,15436169318),(816,16241475698),(817,16107257968),(818,15052993570294320398402),(819,1094503917571096746),(820,8634112177563386011744),(821,114363102257291),(822,10470113308),(823,130857387557071),(824,3481935),(825,3514703),(826,1657386792460615727),(827,3187027),(830,113811198836890),(831,111230030895666729744859183),(832,3416411),(833,12683968544),(834,134706416533715),(839,1711434386572542012),(840,1121529362753675448),(841,1080943079433035808),(842,15704604778),(843,8929264576999940276363),(844,133605831172274),(845,85771571142672),(846,62126165450784),(847,377),(848,1121520016501768337),(849,3449191),(850,12322933991431280402446),(851,75264635363109004216041653),(852,1657386792527921199),(853,297137347494756763937762803746),(854,26391433494542),(855,1121528812326477993),(856,8892357580805170086086),(857,3416427),(858,130304208887976),(859,3481963),(860,8855491099951259574315),(861,1121530461661241528),(862,12550627356),(863,1085492868750647503),(865,120960977617083),(866,113811266068650),(867,1666466566462398514),(868,619041959399944847107890200714),(869,1126033512673812693),(870,932356186829086859),(871,1058466873409249419),(873,3449203),(874,74962293218737005958660296),(875,136905439903965),(876,614091106047884545614090428616),(878,66528171753501),(880,837768498281513018),(881,1121529913986040021),(882,9224489063168194543794),(883,13577312603838975057999),(884,72846267160999739101085856),(886,2150183023526277184971203076702218),(887,1126003273486303386),(888,66526963769398),(889,125359426347153),(890,9187568551774012547272),(892,136345952133174),(893,614091106047884545614090436808),(894,15101190289),(895,1058448728581857422),(896,120410617757883),(898,1414180314733232157),(901,11806848545763050848288),(902,277330306866150144393750110242),(903,594283158208386356740013293710),(907,614091105863399060789456642216),(910,8855085735304879267855),(918,1130520),(932,32989040082969),(933,136351924568121),(934,522479686363390043),(938,136355548889145),(941,1441218405171912736),(943,126454307012669),(948,120409074057386),(949,792729753094520974),(951,1360149213027319846),(953,12483379258),(954,1441184320109936669),(955,62126433763345),(956,13825556558),(957,113256207859760),(958,14630862938),(959,1071983720075411630),(960,15033516128),(962,981897974974750798),(965,481935743771099215),(969,133605764063437),(971,6530692400876118867997),(973,132502896590993),(975,1071953480082743435),(977,486439341250707488),(978,62871485216827956612153484),(979,846779546363838618),(980,1085491219147350155),(981,8855274878243026100282),(982,1010265461218782103974638534688),(983,12322906976431257542670),(984,481918149437284378),(986,1121523856738582560),(1013,1657386792527716369),(1021,1657386792527724591),(1028,8966189603542582116560),(1029,1094496219311980698),(1063,16309248198),(1064,50031738830877),(1065,12322934001327489499206),(1066,136905372541043),(1067,1558361475721683018),(1068,1071970524325290126),(1069,1121528813870227632),(1070,11807033165858908635191),(1071,481917599413043247),(1072,9150670557827942441133),(1073,123155771564056),(1074,1117019166458298457),(1075,1085464278964977830),(1076,1117024664016519257),(1077,15033663521),(1078,8634112156672665083962),(1079,1053968764360220726),(1080,130853628919946),(1081,126457730162858),(1082,91277847448039477437923375),(1083,3383599),(1084,1013424829015400495),(1085,1058459725174530187),(1086,129208120107183),(1087,896341132625904374340834295882),(1088,1080959577744670752),(1089,8855446063958139985952),(1090,62126366629905),(1091,75264672261088106744578187),(1092,594245071879327059109264850984),(1093,3481959),(1094,131953543487632),(1095,102265050824736),(1096,175933739204640),(1097,4169446095851232911389),(1098,133605428519114),(1099,1080984870673580113),(1100,8412670174545636294795),(1101,1058448728514674830),(1102,11142297321521979711530),(1103,1441214006924009504),(1104,79174099017761),(1105,8892402628897749205164),(1106,8966203114341934014682),(1107,1466506),(1108,8781663602814647148686),(1109,1085498359395721297),(1110,175925820325936),(1111,932346839503855755),(1112,53332421509152),(1114,119857237205085),(1116,13892706350),(1118,136905372786872),(1121,132506252337312),(1122,9597009966),(1123,130307833036972),(1124,3514721),(1125,34155733486838174024327200),(1128,132506252288160),(1129,3449143),(1132,3383643),(1134,3416379),(1137,102265118744634),(1140,12987052816778052313120),(1143,3481903),(1144,98967590600728),(1145,123154899664974),(1146,1026944424327389391),(1147,116561924391050),(1153,1130550),(1155,1080977169931051089),(1156,16779108527),(1157,3416445),(1159,123155704971322),(1160,136354475016249),(1162,113812004143243),(1164,14315123807345938333762),(1165,96218006110347),(1166,137455262802098),(1168,1116978476005138460),(1170,12550627418),(1175,3383631),(1177,1711427238203187229),(1179,1117012560865607769),(1183,4464630030376152334365),(1186,128653330300989),(1190,1071959527463968907),(1193,16711983288),(1194,3481969),(1195,123159933321309),(1197,1080987070167130256),(1198,12987016787981838319633),(1204,522476934429868064),(1205,522468138336845856),(1206,522468138068213789),(1207,1035947767102824487),(1211,11437499272096421175334),(1216,12322906976431257542726),(1219,11745222672),(1220,11142315338119445266446),(1221,75566497788544600430035082),(1222,2914855805465093472273),(1223,12550791339),(1227,71939720181062681064751242),(1228,16643465271),(1233,71032730812578761746538634),(1237,1396172513092231215),(1241,13208332681418425950255),(1243,119852807692343),(1244,133605831172277),(1247,1058466322848465038),(1249,11806461172968749006865),(1251,2434178864865468816020628893401122),(1253,13651108582383788974135),(1254,1445718706264408119),(1256,16175194339),(1257,1071952929991499918),(1263,1013429776415981724),(1266,15100805213),(1267,1130531065322496166),(1270,132506252443855),(1272,131953073455153),(1273,131951059410991),(1274,1711429987989159996),(1275,133605361270938),(1276,1657386792460615728),(1277,127007486197902),(1278,1026944424931451080),(1279,114363102478511),(1285,15101198493),(1286,10537361462),(1291,16711614569),(1292,16710967353),(1293,1558298803491651610),(1295,113813011087535),(1296,8781713157805590528187),(1299,62871522074282908965781644),(1302,123709354041504),(1304,1085492869623087313),(1305,136905439903956),(1306,87971266175115),(1310,15101173920),(1315,123705394077838),(1316,123705394077835),(1317,1071953480082833547),(1318,75264561576132708304060583),(1320,1094498968963555482),(1321,16712106153),(1322,1126020317460406426),(1323,133056142303399),(1328,53332421525578),(1329,1071983718934585510),(1330,75566497793053148128592076),(1331,175925618802717),(1332,1630365194696540234),(1334,16711737481),(1336,12987016787981905813536),(1341,53332421574688),(1346,13577312604388663763017),(1347,120407261945998),(1348,15906644173),(1352,75566497644411818020651146),(1355,16309403883),(1356,16309379279),(1357,16779141327),(1359,136905573933257),(1360,1121530463809020113),(1361,1711543786435682336),(1365,126457931743432),(1366,63140763971218915807341201539184787522),(1367,238048025772061),(1368,10335928353),(1372,16779141351),(1375,14315123789751940145186),(1376,981863890114289680),(1379,1026944424931295389),(1380,1121527164602957993),(1381,16309379303),(1383,136905574195431),(1387,680007),(1388,1121528814205984944),(1390,1026944424058880157),(1392,9224489063168194805970),(1393,1026942225773822109),(1394,16309428459),(1395,16779190507),(1396,3514715),(1397,986403780672577675),(1399,133606837903547),(1405,15503868111),(1406,1121528814205984976),(1407,8781695141208057561256),(1409,15101173963),(1412,11806425144171730042905),(1414,14905419600110645796898),(1415,13577884615420161097782),(1419,8892402628897749467340),(1423,15772377295),(1424,1842027227269890082),(1427,1121529914053157077),(1429,16779190479),(1435,16779108559),(1437,8117414157133615824923),(1439,1071953480082866191),(1442,1126002723327918234),(1444,136903493353653),(1445,1116991675178483769),(1447,14020043460559512240179),(1448,16711614581),(1449,10469482550),(1450,1711504753772953657),(1451,1666466560019808338),(1454,133055538389193),(1455,1035948325114331336),(1458,43524908584347950702313519),(1459,74962293209714411527602344),(1464,1071971074416402571),(1467,4169432579003828797472),(1472,1035941725494132878),(1473,1085496716772638891),(1477,123705595478158),(1478,133055538430150),(1479,133056410894537),(1485,16175161531),(1487,114363102445743),(1489,1085498367919333575),(1490,1085498367919333552),(1494,12550627382),(1496,1126032960300335258),(1500,15772475611),(1503,1896078671618916402),(1504,136904767873081),(1506,133055538405577),(1507,16175161563),(1508,136905574121529),(1510,5030634340744270197658532351172780),(1512,9187568552323835527389),(1513,136905439977673),(1516,16443654323),(1517,175925820325920),(1518,175925820260384),(1522,136905439715529),(1523,15772278971),(1524,247605539200129040543652315146),(1526,1085492869623152852),(1527,16779190447),(1529,1612416766616059942),(1532,1950085030084952078),(1537,127008761307302),(1538,103915862720668),(1545,619041959141658907628417532046),(1549,120407261847691),(1550,15369437304),(1551,127008761307310),(1553,170427993604121),(1555,1013423729169260689),(1558,927840490828922958),(1559,128108541395150),(1560,1121529913650340019),(1561,1071984816164249742),(1562,1035941169227751463),(1563,3579078221850168655901),(1564,9187564047075141615785),(1566,1126003273486426266),(1567,1080977166776803382),(1568,123709756276893),(1571,13208386729564038815782),(1573,15637995687),(1574,71939831077705953421156518),(1575,614091106047884545611942690984),(1576,981899631557959818),(1578,132507124932784),(1580,96218006134923),(1581,16309403867),(1582,8781587041620982096017),(1583,619041959436878880846095171756),(1584,810742502202245148),(1585,13355924648408021327914),(1587,132506923262127),(1589,9150675030637351862389),(1593,247606446115881703097323814922),(1594,16779141295),(1600,1085481323207377038),(1601,15772475579),(1607,1396179110363332663),(1608,8486484121854260568154),(1609,133605361016971),(1611,8265123242997524987979),(1612,8892375605650314870952),(1617,1053944571010342955),(1619,8264979081079198007328),(1620,1008926173768532061),(1621,1008905284121591904),(1622,810742502202146832),(1623,1035926881885814886),(1626,133605361328329),(1628,1441214007192444960),(1629,2040037),(1631,113807104753718),(1632,14942313113000029519938),(1634,2434178864865948503441732438204450),(1636,113812004118673),(1637,1126023614518747293),(1638,96218006110353),(1639,1058442681200550027),(1640,1914089222441812010),(1641,10537279627),(1644,1085487920612253835),(1646,616566986126455307264943587499),(1649,1121528812259319953),(1652,1026944420837302417),(1656,224307486441571),(1658,132506251952273),(1659,1085497268340654256),(1660,132506252443793),(1664,91282533105681783849156622),(1665,113260167282749),(1667,9664143376),(1670,1026919682631098536),(1671,8892357563211104788625),(1672,131951865233469),(1677,8043708243427744768027),(1679,11806997156850347401248),(1680,247617327739620402908436430882),(1681,136349911810109),(1682,79168461479983),(1688,1612413468081176614),(1689,1080992567254687822),(1690,136353266909241),(1693,8892402628897749311664),(1694,1053962166686457949),(1695,237502296981564),(1701,981883686357368922),(1704,1116994968679555130),(1705,648584873305120784),(1707,114856808354500720858873916),(1708,927827291655610446),(1709,8117553796212875042955),(1712,8929151952371149709393),(1720,8855139796093801996316),(1725,123155839590496),(1727,981886983817895994),(1729,114856882069391935814860860),(1730,16309379247),(1731,1117015863359905820),(1735,15772377263),(1741,11807006180546168946720),(1748,136351992471672),(1752,109412029908202684592807978),(1755,12483526717),(1758,13892968586),(1770,15503843466),(1776,8892371100401353335003),(1781,133606837870811),(1801,15101198369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2539076 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20540a585c9032d 0xdc6cd414b864e 0x95401bc4f700c6 0x10845e38814832f) (w 0x52c42484f7026e 0xcb62628cdc864f 0x18c0c9813d1495 0x41c06c81ce865f)) (q (w 0x6940be81a701a6 0x59c0588095065e 0x17942e687e10836 0xdd43b283271872) (w 0x52c42480630a5a 0x13dc09b8421102a 0x14b41938c390c02 0x2c60a5884900c6))) (q (q (w 0x34ec45183df0369 0x2b6456782d10072 0x2f4c058885b098a 0x2124296841b106a) (w 0x1d9419380630296 0x4dc210881506ea 0x1734173403989ee 0x2c8412a85aa8163)) (q (w 0x21341f887448297 0xe627b82790072 0x1f8442485cd17dd 0x175c5ee88150a96) (w 0xe40e9842d0842 0x193427b8063026e 0x1f8201cc0450d82 0x1143268bdd00a2)))) (q (q (q (w 0xd2427c41a589ee 0x69e17e836d05a6 0x2014393853918b9 0xdb403183770712) (w 0x33045568194836b 0x78c1c2837f0222 0x1ad402c821d0e4e 0x49c0a18867039e)) (q (w 0x13dc41987f30f2a 0x1abc2d480450dd6 0x18c296855d0a1a 0xe41b681a503a6) (w 0xb4c12e83688287 0x5c3518143092e 0x157c25784db107e 0xe41b680630a5a))) (q (q (w 0x21120a1c1a503a6 0x7340b38b8309d2 0x81c35b81a709e2 0x18c296855d0a1a) (w 0x35841b681a503a6 0x73a0d3c0390286 0x69c24b812700aa 0x20fc25781431ac2)) (q (w 0x5c35184db0abe 0x6940e9803906da 0x6520a1c0630a5a 0x444660865907ce) (w 0x97c0f1838506fe 0x69e022864d04b6 0x1f2c10ec2550491 0x234c27881cf024e))))) (q (q (q (q (w 0x18c29681d3002e 0x50c42681a70e4e 0x20cc27b8039034a 0x19420a1c7950fe6) (w 0x1f2c12787e105ce 0x13a4422803702ee 0x73417e8a5702ce 0x14e402c8367039e)) (q (w 0x150c0da88050e4e 0x50c42483770712 0x20cc3ca81a503a6 0x11432684f700c6) (w 0xe41b682070d6e 0x50e2e589088073 0x73437f816705d9 0x3d400041a580c6))) (q (q (w 0x74c27b80ce834f 0x26020dac0510fc2 0x115c0ae41cd8c26 0x81c0d482d30ce2) (w 0x14dc23888c7094a 0x57640281b500c6 0x18c48485cb034d 0x69e01c882308c2)) (q (w 0xb2c4f6855302b9 0xea4393836d17da 0xe4411883508be 0x1442e7415d834e) (w 0x57456c884d0162 0x24240da84f7034e 0x195c0cb40b180c6 0x1f2c2868d830dee)))) (q (q (q (w 0x72c18f8a570a0a 0xa4c2328187034a 0x1f8400085cf013e 0xf543b283e500a2) (w 0x2e3c168884d158e 0x131c17c8bd1102a 0x208c41a89090162 0x6d403185370072)) (q (w 0xeb466786608163 0x242443e85c9171e 0x2c40da8063067a 0x57401c826082bb) (w 0x45c78adc830f 0x20d42e585c9030e 0x24240ae80391046 0x20c25f415d80c6))) (q (q (w 0x211422d890b13ea 0x208c41a841b02ba 0x57605888490072 0x208c23080510001) (w 0x1182000c15d0072 0x1443f080cf05d2 0x212401c882309ee 0x6000815d0162)) (q (w 0x12fa028c8d1158d 0xe44118835158e 0x95412889c68163 0x177c2d583c50a26) (w 0x2c41688aa30bba 0x1e542308a3d0836 0x208c27b88351066 0x1bac32688450072)))))) (q (q (q (q (q (w 0xfec41140b1808a 0xb02058c0b10072 0x20d43a2825314ce 0x193401c882309ee) (w 0x94c3a2415d808a 0x1c9c0f5859f030f 0x313a0aec4f702ba 0x213401a81d30e2e)) (q (w 0x28c458b84cf09a6 0x20d40ae88490a5a 0xe441184f700c6 0x2c416382c50002) (w 0x19340c380368003 0x63e58001008a 0x59c20b84bd0505 0x143c53484e705fa))) (q (q (w 0x195c44840378b9a 0x28428686870aba 0xa3c212823b013e 0x18e14982fa8073) (w 0x32050c52d003d 0x15fc1de8bed1656 0x162c00085c7068a 0x11d43a3873d0b12)) (q (w 0xacc0ee87068163 0x118422f80df0752 0x10420aec5dd0836 0x57414c872b01ea) (w 0x1cbc022864d0dd6 0x4c5c6415d8e7a 0x2e945d180c503e2 0x10f421a843b0746)))) (q (q (q (w 0xa1c14c872b158e 0x106c2ec85dd0a1a 0x1caa009c52d0e7a 0x118406f80f503b6) (w 0x11432b86eb0026 0x2e6c058815d03fe 0x177406f89e48027 0x2c6112828f17b6)) (q (w 0x2c2062ca970001 0x7fc02286570dd6 0x57600980b18e66 0x117c5f683bd0191) (w 0x37ac1a2418793da 0x170c20586ea832f 0x1cac37d82931266 0x1b54563850d1512))) (q (q (w 0x1cdc20d80130e66 0x65c006852b072e 0x162c00081870b12 0x4e39e874702ba) (w 0x696163819d0e59 0x61c0cb800d0026 0x5742c4858b0002 0x672009c7470e7a)) (q (w 0x3d4395415d858e 0x1cca0cec425032f 0xbf43a08a2117b6 0x1a040ce80a30f16) (w 0x9340ff845b0cae 0xec41e387371542 0xeec1eb84770b2a 0xe8c1ce80c901be))))) (q (q (q (q (w 0x117c2308bed030e 0x28e39a80130e7a 0x56a0c3c0df155d 0x16742e2826315ce) (w 0xe8c2db85bf001a 0x28c22684cf17a6 0x692051c0130e7a 0xf6c233415b8e7a)) (q (w 0x67646180df13da 0x27fc397835d0e61 0x2c0c0e983670086 0x1cac0ce82d100f6) (w 0x14ac0ad846f158e 0x4c05189ed072e 0x19ba009c73d0e7e 0x229203dc529072e))) (q (q (w 0x37845c640a3909e 0x117c1f283d50146 0x56e286862a8147 0x37c3cb419d8ab2) (w 0x6940ad8b66834b 0x2f443a3819d0992 0x1cac39b88090002 0x28c16e8ac713fa)) (q (w 0x1cf422f84650836 0x1b72051c0130a52 0x65c0008747084a 0xa4c5cd873282b7) (w 0x7343a082fb033b 0xf5439583e505a6 0x56c230841b0876 0x4c03d87350e8e)))) (q (q (q (w 0x28c39e8a3106da 0x67469f415b8002 0x11840cb8425030e 0x61c0e68740830f) (w 0x9342c483e505a6 0x22f45678bd10952 0x1ec39a873d02b6 0x56e051836d0026)) (q (w 0x8e457f84d505e1 0x131445e8acf1592 0x173405841878a52 0x61c3a3858b14ca) (w 0x27f403d839d0e5a 0x1cdc1dd84710746 0x4c0518a3102b6 0x1cdc5dc80010e7a))) (q (q (w 0x1cda058c01302b6 0x1cf43a08097039a 0xf941698acb0e6a 0x28c41d180b1077a) (w 0x4c03d80a306da 0x37c20340138e7a 0x12bc22f84650dae 0x143c1a6854906da)) (q (w 0x74c4a6872c80f7 0x11432b86c100f6 0x50c2e3874103fe 0x4c3a189090a6e) (w 0xcd405a872c80f7 0x178c3418c3c812f 0x6145c5862702ca 0x7ac396805b016a))))))) (q (q (q (q (q (q (w 0x1d0c03d80970e0e 0xd7439f407b8026 0x199c3a040978e62 0x5443f58bb109c2) (w 0x19cc36089e7037e 0x80402284af0c5a 0x1ab409385bd03fe 0xa439a837b012e)) (q (w 0x374021802b00ba 0x1d0c03d872f03be 0x2d452487070026 0x77c0d140978e5a) (w 0x3d439580130e86 0x1ec397809701be 0x4c1a8874280f7 0x1caa04bc07b0e66))) (q (q (w 0xcd45c58707110a 0x4c3a18097003e 0x4aa04bc07b0e66 0x28e28b800d0862) (w 0x224a04bcab1012d 0x2f439a87410602 0x4c3a1853713f6 0x2c639587370e66)) (q (w 0x2e0400680d708c1 0x170c1c340b18162 0x1cbc14687b10e82 0xa341da80010162) (w 0xb405487370e56 0x25c04a80b7005e 0x25e03d87330e62 0x1cac68080830d9d)))) (q (q (q (w 0x27dc103862911de 0xd7439f87070e7a 0x70425586a48107 0x16f44778671095e) (w 0xb643a0852f040e 0xd7439f80830e6e 0x1cbc4f8837b0e62 0x16c01387070e6a)) (q (w 0x10c015804f00ba 0x1ccc0098743012e 0x2f6a013c72d00f6 0x106c03dc28f16aa) (w 0x25e1a7800c8107 0x422058c5350cdd 0x42c16840bd8152 0xb4416d861881af))) (q (q (w 0x994431415b871e 0x83414d4187835a 0x67634c8000832f 0x20d1cae50001) (w 0x2bbc00041a58b8e 0x6d62b1849a834f 0x72e295839706cd 0x7366168c631a95)) (q (w 0x307a0edc5870001 0x32d4000423b836e 0x97e565800084bb 0x2130c6e50001) (w 0x1bac5a742c18b02 0xb66022830700ca 0x6216ecd031aad 0x660a4820d049e))))) (q (q (q (q (w 0xb9e18b8ae31ab5 0xba618e80491869 0x16fa176c71d1005 0xf0400042f997e6) (w 0xc7e2e28000860f 0x2193c59d0001 0x160c000432f8afe 0xd262c280008667)) (q (w 0x21a7c5c30001 0x158c238435588e6 0xdd62bd800086e3 0x8621bfc5750001) (w 0x158c1e142198ac6 0xe8e1de8000870b 0x173a1d6c3bf0001 0x158c10d43b78ac6))) (q (q (w 0xef62cd80008437 0x11da1dfc9f70001 0x158c51943c18ac6 0xf8652880008787) (w 0x21fdcae10001 0x2c9c00043fd8f26 0x102e36580008807 0x2208c56317a1)) (q (w 0x158c5f2441d909e 0x10ee2b18bc4883f 0x221ec56316b9 0x2a64000430b8616) (w 0x85e10b800088af 0x1b5a233c9b90001 0x158c526446f8ac6 0x11ce62d800088e3)))) (q (q (q (w 0x31aa1a2c3450001 0x324c00044778ac6 0xbce1798000892f 0x17a224dcd850001) (w 0x1b8c000449f8ac6 0x360068000894b 0x2254c8950001 0xe1c000412b8256)) (q (w 0x12ae2b186f4870f 0x2256cc310001 0x158c5ec4047808e 0x85610a8000896b) (w 0x1a4225bc5630c79 0xd4c00044bd8ac6 0x12fe2b18bb086a7 0x2263c5630d2d))) (q (q (w 0x158c34244cb923a 0x1356405800089a7 0x20b7c16f0001 0xb7c000430d861a) (w 0x42e085800085bf 0x212bc2570001 0x1164000418d831a 0x28e051800088b3)) (q (w 0x204bc0970001 0x234c00b400181ae 0x136664b887e81af 0x254043c425010d) (w 0x1a543bc89250d7a 0x43405c8dbd1346 0xa2423144e3816a 0x19b43c08b8b01ea)))))) (q (q (q (q (q (w 0x112c0438a1b0836 0x282c3c042898602 0x261c0a883f706da 0x21c46de87790086) (w 0x4b412243f78bc6 0x18e45f4817504a2 0x144c2c985650ad2 0x2642ef878b0bba)) (q (w 0x19b414c8425013a 0x9a40db828907ee 0x1bac32e864b09c6 0x8045748673008a) (w 0x1de4180801711a6 0x42425f40999b7a 0x12fa04cc4e30132 0x2643be898f0b9a))) (q (q (w 0xc1c4c5409989c6 0x2640d280c6813b 0xcc434a409989c6 0x24fa04cc4e30132) (w 0x26448140c784aa 0x4b606f851c8133 0x92c38887770f91 0x724093801711a6)) (q (w 0x15dc6698bef025a 0x80c48d80df00b6 0x6141418287050a 0x246a096c4e30132) (w 0x25340e984e30c46 0x5d604c812d0bc6 0x130411281bd16a5 0x189c19a8b8b111a)))) (q (q (q (w 0x80c02d85e3129a 0x8b409681a5096a 0x5d4143827d0f4e 0x7262718099030a) (w 0x1c4431d80030f75 0x10843a78cd3111a 0x1f1c3de87bf0532 0x37c13487b90eda)) (q (w 0x189c4a685cd1236 0x172c1b8805b0bc6 0xa1c3d3812d034a 0x2640c284e302ea) (w 0x9f410186450392 0x7440938175050e 0x61402d812d0bc6 0xd02001c4e30132))) (q (q (w 0x189a04cc09f084a 0x4b6299805b0312 0x218a0bac36d0251 0x25c23041c9804e) (w 0x3c0988077041a 0x1bf404a89d303a6 0x84016879f13be 0x1d6402a8c1b199a)) (q (w 0x94c077875d0cda 0x51c0e480e303ae 0x1a007c0df0006 0x316439680eb0a22) (w 0x3e06f8537001e 0x27ec6de80310d89 0x35c124402180c2 0x246a04bc12700ef))))) (q (q (q (q (w 0x7440e9802d0b46 0x16c29b80971496 0xb0c288874e8263 0x37c00187b7161e) (w 0xddc2de41479236 0x94c01387430e72 0x1142cf86c1028e 0x1cd429b891b01be)) (q (w 0x51e257813104a6 0x1ccc0e4c20d0c89 0x4c42538253024e 0x51a0ebc0030a6e) (w 0x74460181d3005a 0x35c12581271496 0x16c0eb820d098a 0x94c112872d0e66))) (q (q (w 0x6f206bc0030a6e 0x4c43b98147841a 0x1eea06bc00301ae 0x11ac66841318bc2) (w 0x1ffc40081d1840e 0x178464884e683af 0x59c28682070d6e 0xa3c2b385da848b)) (q (w 0x1adc273886d0536 0x173402282070dd6 0x13cc0b3850d048a 0x14340b384f303ae) (w 0x17341c28aaa83af 0x108422f881e848b 0xa262e688110c56 0x231c16582c50489)))) (q (q (q (w 0x1f1a122c4f30352 0xcc63ee829b041a 0x13cc0eb8167048a 0x13bc144884683af) (w 0x14840c2833f06e2 0x14341db8523118e 0x42427981d70352 0x9142e68330848b)) (q (w 0xcb2122c4f302ce 0x7162f18393038a 0x65e3f181970f99 0x17e2144c69f0b61) (w 0x129a198c74b051e 0xa22114c5e30452 0x12bc0cb858b0662 0x143429081c50452))) (q (q (w 0x63c0eb837102ce 0x129a0cbc4f30352 0x7162f18c4d0aaa 0x8a63e885e10fa5) (w 0x1bac3158d230bbd 0xa2622f8957008a 0x37c1ff845f192d 0x173414480d30f4a)) (q (w 0x1adc27482011192 0x129c2648555040e 0x178c27780a50efe 0x75c1b881670a1a) (w 0xa4011802d048a 0xcfc291818504f6 0x13cc0cb8521118e 0xc0c840d38352)))))))) (q (q (q (q (q (q (q (w 0x6a427980d30326 0x6162f0881681a7 0x2f320cbc2290fb9 0x1f4c2f188ad03a6) (w 0x8a6093824883af 0x139c23481d7038a 0x81c326863f0d6e 0x20443de804503fe)) (q (w 0x14840c781670a1a 0x69418f84f30352 0x4c43e341c581a6 0x7fc31f82490263) (w 0x178c2aa8a4b024e 0x14840c781670a1a 0x13cc0d481a50326 0x65a0e2c1c501a6))) (q (q (w 0x228c0e98197915a 0x14342f1864d038a 0x14840d2831f02ce 0x11406981a909e6) (w 0x143412a8130838b 0x4c60e284f302ce 0x71409882550f79 0x211a098c0d3063e)) (q (w 0x14340988807030a 0x34c18f84f302ce 0x93428a81968263 0x178c19684c103a6) (w 0x63c35786b5064e 0x148409888c7067e 0x34c0d2831f0352 0x616286816709e6)))) (q (q (q (w 0x74c2aa8bc9032d 0x4f40ff8c4d0cae 0x59c28685e3030a 0x63c35786b5064e) (w 0x4c4463833f034a 0x34c18f81a90a42 0x1841b340d389e6 0xe345b881910672)) (q (w 0x178c27980d3118e 0x13cc0d485210352 0x152c355854881a7 0x61607781868263) (w 0x10fc3e841879956 0x14920c7c7df0faa 0x334c4814197841a 0x1f22076c0ed0e22))) (q (q (w 0x10ac03141a9887e 0x1f242a3874e80c7 0x1d3c0718730838b 0x37c3e18ce883af) (w 0x3ac388424583ae 0xcba122c731048a 0x3b43df427b8762 0x3b639881d7048a)) (q (w 0x23d20ebc7b701c2 0x10ec00642458746 0x11845638391086a 0xa2607a84650f86) (w 0x1182193c0f51881 0x10d4006432d881e 0x5de1aa8176865f 0x15b2136c26d04e1))))) (q (q (q (q (w 0x76426143318482 0xcfe48885a48673 0xd0632a88c90251 0x1d721fbc825056a) (w 0x1e2207c73d01c6 0xde43e487111a1e 0x4a221ac7c306ee 0x10d6076843509da)) (q (w 0xfec2df824d12d9 0x10d43df82890e9e 0xbd43dd802b004a 0x1074185890305a6) (w 0xb4420d82fd04ba 0xf8420a83bf14aa 0xc1c18f80ed05e6 0x6741a2858908ce))) (q (q (w 0x240c06087c308ea 0xc1c18f8a550256 0x240a12ec7c3042e 0xc2e10b82f58176) (w 0xc2c18f840b04b9 0x97417a841484bb 0x976183831f042e 0x12a420a802f1205)) (q (w 0x240a17ac307063e 0x11d42e8830b816e 0xf8612e830715f6 0x11d427a830b09a9) (w 0x10741f084730942 0x1f1212ec25d05ea 0x15e217ac50f03a2 0x6a43df430b9866)))) (q (q (q (w 0x10ca0d4c0ed0f76 0x1efc38d83e184a6 0xbc21fdc1ad0e72 0x7bc45e8acf0472) (w 0x954158423983e2 0x1ef44db824885e3 0x10d605b8772883b 0x7a231c6eb00f5)) (q (w 0x143c0e844698006 0x129e12682ae8943 0x7742b083a91959 0x48408e812303a6) (w 0x77c4188489090e 0x12a40508c548953 0x254c5a544c183a6 0x47409184c9849a))) (q (q (w 0x18fc64784d58242 0x138e3ec87c303fe 0x2ac6568a4911ed 0xd439e816501d6) (w 0x138c001801f0952 0x47416782cd0592 0x20e43e181210246 0x229c26542c99976)) (q (w 0x1daa167c1a519a6 0x7c02a8335017a 0xa3c15781d30952 0x47426a82cf0fb2) (w 0x7ac41840bd8592 0x1cf4075859f0982 0x2f626a80bd0e3e 0x7fc32b84d514cd)))))) (q (q (q (q (q (w 0x2f420780bd0eba 0x12142458344817b 0x13ac1a582ac8593 0xa9405984bf02ce) (w 0x4cc10c82a90502 0x7c2e681210246 0x116c359882d08d6 0x14ac65787fd0f86)) (q (w 0xb24293852d0a52 0x185c0918121023a 0x22c4078871e8167 0x156462a836d03e6) (w 0x206c24484870a5a 0x2ce059880d017a 0x2cc00f89ab0f85 0x20a2140c01711a6))) (q (q (w 0x121c24282811932 0x47426480b3023a 0x3072059c1230242 0x3c40674281849a) (w 0x31540e981f30e3e 0x1f6405e881b0a5a 0x2a1c40642c98166 0x11dc03184490eba)) (q (w 0xa3c05e881b1072 0x18e0918121023a 0xa3c03184a712a5 0xc6c59d875c80c7) (w 0x108461b830102e2 0xd3c40680cd105a 0x2f440d8063063e 0x217c3e14063851e)))) (q (q (q (w 0x18c62f882d019b 0x1cc038806d0ffa 0xdb40e981f90736 0x121c242855918aa) (w 0x2cc3ec829f0912 0x7c0918121023a 0x80c14d40638592 0x3343ec406d8996)) (q (w 0x5c40364071803e 0x2fc053406d8fb2 0x73458686430c0a 0x25417e801b0602) (w 0x18e4359807d0412 0x11ac22d83430f62 0x1ff40b8807100da 0x14a4295882d195e))) (q (q (w 0x7c03185e30a4e 0x2cc3ec828f0592 0x4743c1847b059a 0x6e05e81210246) (w 0x2f440d80ef0e79 0x2f6c178828080c7 0x193414787c300c6 0x110a036c7d9008a)) (q (w 0x1b2038c4210a1e 0x132434e406d8006 0x18c0908123023a 0x6c418806d003e) (w 0x10c15689028037 0x32ba031c8b900ba 0x1a540b880631806 0x43414286e10426))))) (q (q (q (q (w 0x42408a81170226 0x17445c8107114e 0x18e00d840900c2 0x1ac2036c64d08c5) (w 0x1f600d815d1132 0x14e029838f06c9 0x12342638a6305bd 0x2ce34e87de814f)) (q (w 0x862029c01b00a5 0x12fc5488191023e 0x1c6c5608128817b 0xd8c1b688b0817f) (w 0x5c1068bbe819b 0x1a5432f877308d6 0xd92090c903023b 0x6c1dd88f50b22))) (q (q (w 0x21c443d81b48247 0x23d400183e30776 0xe8c00d80610a72 0x9120aec01b11ea) (w 0x28b447a41b58036 0x5a422e41cd8036 0x2f9c0fcc371183e 0xe5c1c881cd01be)) (q (w 0x7c47a887907ae 0x73600d81b502ba 0x17dc104c999028d 0xc6460f89030ee6) (w 0xf8c54d836b09f6 0xf5c1cb83910a62 0x7340da88f502ba 0x37c0fc801b01b2)))) (q (q (q (w 0x21e41eb83970722 0x6d40ae801f11ea 0xf8c170415d8036 0xf540ae8460836b) (w 0x11120aec01b11ea 0xf541b28123066e 0x119422f80f501b2 0x1c2a091c15d07c6)) (q (w 0x22bc00f415d8a2a 0xf1c2db85570866 0x73600d839b0e36 0x9ac2c781e718e5) (w 0xaac22e85ab037a 0x206433484330c72 0x1efc40f873904a6 0x35c3bf41f9904a))) (q (q (w 0xdc438d81cd03f2 0xda41eb83a30736 0x574410852b00fa 0x4418c830f0062) (w 0x94c1f1878111e6 0xec41a387bf0e72 0x248203ec2fd0246 0xa1c49b842301aa)) (q (w 0x1a2c158808b0252 0xbc01280450c9a 0xf641ea83bb0646 0x6c1b686bf071a) (w 0xac21980068117 0x2e7c1b48619003e 0x14ac1f1808b01af 0x3544ab81368117))))))) (q (q (q (q (q (q (w 0x98c0178025046a 0xeec1e38a530646 0xe341ec83d707aa 0xf8c06b836d0d7e) (w 0x1f4045852b0246 0x94c39640258036 0xf8c2dd88871206 0x96012824d044a)) (q (w 0xc5418c8a610ef9 0x1f417e83b1004a 0x197c306801e804b 0x37543968dbd1206) (w 0x298420e408b8cc6 0x2c2439f40d78762 0x35e06b8133015e 0xec406b8a610f79))) (q (q (w 0x114326801711a6 0x5765c0801e81af 0x35e045805d01ae 0xbdc01083af1235) (w 0x101a010c451183e 0x1140aa864d0d76 0x17ac00f813b13e6 0xdfc1d182df02b6)) (q (w 0x29c010837106ea 0x35c24685350162 0x6c045805d0246 0xc64017830f0062) (w 0x1f417e808b062e 0x94c2cf4021804a 0xd343e38741004b 0x240c08e83be80fb)))) (q (q (q (w 0x21d2045c5350762 0x20743ea882103c2 0x18b43df881f0e36 0x304a053c1ff026e) (w 0x6c0a680210116 0x22c05e83068117 0x846098539029a 0xdc410408b8036)) (q (w 0x1bac359881f0cd2 0xdb4022845b026e 0x48c1f1830706ca 0x14ac0a684170836) (w 0x6c0108c130a6a 0x14c1b680a6806f 0x8409183e306ca 0x22c01b83d50836))) (q (q (w 0x14e429a852b003e 0x8420b814d1826 0x8420b80630036 0xf8c50f8c1e806f) (w 0x172418f83710042 0x1740904053806e 0xec402983e306d6 0xc7c2e685e30042)) (q (w 0x67201bc0370b92 0x240c21a8695032e 0x287c00f8095114e 0x26fc23a80b9016e) (w 0x36c010836b0a6a 0x1df201bc3e3006e 0x48c3c08037019a 0x1d32029c02107c6))))) (q (q (q (q (w 0xb0434a86630b12 0x14c2f185310a56 0x1df4453810d0f02 0x204a029c0370246) (w 0xb5c4f9842100fa 0x18e09b89570152 0x18c41081b10ff5 0x18e00f80450d82)) (q (w 0xdac298836506da 0xf8c50f805d1902 0x14c09180370042 0x1e04458877c80a7) (w 0xf8c50f812300c6 0xdc29585310042 0x17405e812080c7 0x18c1b6836501b6))) (q (q (w 0xec42f185350a62 0x14c01083e3143e 0xfc654813680c7 0x17406c88f306da) (w 0xdac1b1805701b6 0xb2c1ec83d500c6 0xdc1f18053070a 0x8609183470042)) (q (w 0x1e0401080571141 0x7243b940378246 0x37405580e4807f 0x1e0406f8037007e) (w 0x45c08981150246 0x7c01080ed0266 0x32a4032403f9b7a 0xa143be80950156)))) (q (q (q (w 0x1df2029c1a50ed2 0xdac17e840d0282 0x18e1d8809501b6 0x262434a834f0d91) (w 0x18c06e804306b2 0x7fc574862d07c6 0xec402987730402 0x43445380df0246)) (q (w 0x8407681330212 0xfe01f8dbd003e 0xfc1f186191141 0xfe09187810042) (w 0x36f401f8c1f0cbd 0x37c0da403f821a 0x289a01fc03f0042 0xcec3c088a10226))) (q (q (w 0x3740178323058a 0x8406f812306c2 0xda017c03f0a62 0xde1f1836500ba) (w 0x103406e402f805e 0x37c017803706c2 0x21aa017c03f0042 0x61a01bc0210246)) (q (w 0x14e08a8113022e 0xd7c06e80370152 0x8406f803f005e 0x4cc15440218246) (w 0xbe481865f0d2a 0xd2201bc02107c9 0x1bca01fc34f08ea 0xba45fc40638036)))))) (q (q (q (q (q (w 0xb4203ec35b03fe 0x6c47a408b8036 0x2a600d8a30814f 0x1042002c01b0009) (w 0x6c57140b18036 0x33600d839e817b 0x343206bc01b0d7d 0x6c09540d98036)) (q (w 0x39600d89fc81b7 0x15f208ec01b158d 0x6c1d041218036 0x4ae00d844c8247) (w 0x18ca09dc01b078d 0x6c374415b8036 0x65e00d8ce8830f 0x5ba0a6c01b0299))) (q (q (w 0x6c186416f8036 0x6d600d8290833b 0x28a0e4c01b0425 0x6c00040a38036) (w 0x14600d80508003 0xcb20e6c01b05cd 0x6c18541e18036 0x6e00d823883f3)) (q (w 0x16ac21683d31989 0xcca109c5fd04e6 0xa1c1d3403f807e 0x8e62fa8a68846b) (w 0x18e2122c2bf0576 0xafc15d801f02e2 0x8457d426b8f9e 0x59c59f818284e7)))) (q (q (q (w 0xae410086390ce6 0xa0629482bf0576 0x143401a8afd0fe9 0x5ec324836d00ce) (w 0x116c33986b30306 0x137415d82b90402 0xa040e981f30e2a 0x2bf410e87f480cf)) (q (w 0x19240dd836d0a1a 0x18fc359818302f6 0x7fc22d86390ce6 0xafc15d82b90402) (w 0x1f94033801f09ba 0x645ee406784e6 0x272a00cc28f17b6 0x1fba0ddc2bd057e))) (q (q (w 0x6ea10ec06704be 0x87610e81bb8b66 0x1fbc10e8c830f9d 0x6ec3e7406780ce) (w 0x81a10ec1a318ce 0x4cc24c82819116 0x874148c7a1050b 0x19c3f682bf0572)) (q (w 0xafc15c8284843b 0x285c24942858fda 0x9543fa80170d46 0x19c3f682bf0572) (w 0x22ac272429f849a 0x19c435b849302f6 0xae400b82070d46 0x19c3f682bf0576))))) (q (q (q (q (w 0xab6296821d0fde 0x195c14f80f10569 0x1c542ad81d303fe 0x15641cb87e90736) (w 0x5c3518493095e 0x1adc272850d0572 0x8743f782bf040e 0x14b415d80670fda)) (q (w 0x1fb414882ad0fca 0x19e15f82b900ce 0x3c615f82b91365 0x87603382450fe1) (w 0x1a8c0788ab90fd9 0x8743f785cb002e 0x66437640f18f42 0x25452387148333))) (q (q (w 0x50402180490fd2 0x19c4574818310a6 0xae43f382070402 0xa1210ec2bd0576) (w 0x1e8410e821706aa 0x9ac3f780670fe2 0x3c43e781bb01e2 0x1e84139828481e3)) (q (w 0x192a078c0f10fca 0x59c31c87ef025a 0xafc15d80611702 0x126c324406181e2) (w 0x1adc249817b0a7e 0x5c10386a30ce2 0x3c415f82bb0572 0x1fb40dd80610fca)))) (q (q (q (w 0x8763e780670fe2 0x10c29f889b0c91 0x12640c1817b024e 0x1a8c33886b70926) (w 0xaec15c8017040e 0x1fc43f680f1057e 0x87403087e500ce 0x5ee10b87e680c3)) (q (w 0x18210ec2390fdd 0x29a43f7423984e6 0x1fc410386b7057e 0x1f3c0a182bb00ce) (w 0x50e07880610376 0x25404f8b8b0ea5 0x5ec15e82bb0282 0x1f3c1aa820115d2))) (q (q (w 0x3c4030814302ee 0x214c02187e900ce 0xae411c87e50306 0x19cc03387f10576) (w 0xafc15d821d0402 0x1863dc80670fe2 0x2992033c00d08bd 0x33422f40f1888e)) (q (w 0x5061f88194819b 0x1efa0a1c11902a5 0x8842f9415394f6 0x6f42d5819b03aa) (w 0x3bc12982a30126 0x3ac13340ef80c2 0x212c3ad87de82ef 0x1d542d5417b8f92))))))))) (q (q (q (q (q (q (q (q (w 0x60e022864d1972 0x6ee4018d350d39 0x179a0dec2250d39 0x12e030804d0096) (w 0x1f2405787550491 0x13600b88d3037a 0x184049819b0be5 0x6f623a82168127)) (q (w 0x85e26d83ab0785 0x198a10ec1a5166d 0x52410f40bb8176 0x195c2fd82b30562) (w 0x8e66c7801e8443 0x3332012c9f30049 0x94c0bb424581e6 0x10841a08bda82ef))) (q (q (w 0x9ae031872484cf 0x1962142c0610be1 0x18448c429180c2 0xab60308664853f) (w 0x2ab215cc0610bcd 0x18466042bb80c2 0xafe0308426857b 0xfd2160c0610961)) (q (w 0x1843d642c980c2 0x3e603080f8859b 0x1da030c0611a41 0xb3e3e4801f015e) (w 0xb463e482530006 0x30141ed81190269 0x9dc42582cf01b6 0x1d0c14380cb04a6)))) (q (q (q (w 0x3743b481ab168a 0xbcc52a88210006 0x105420d84190056 0x125c3e481a5060e) (w 0xb4205dc0bb0cc6 0x198c52a87430146 0xc1c0d283f90d86 0x18c433140a38176)) (q (w 0x76c1698d308177 0x1a8c125820307ca 0x7c057801711a6 0x840d2883d0176) (w 0x1d0a05dc21d0f92 0x1e44417882101de 0x7c3e480a31026 0x4d605d88030006))) (q (q (w 0x37c3a180f70049 0x28c006813508c2 0x2ec001801f0f92 0x28e2278184804b) (w 0x50a05dc05108c1 0x29409f41358a66 0x4fe1cb819c814b 0x2e0208cc1190279)) (q (w 0x17c18b89fb005a 0x93417d83f68287 0xf6c1ee846f047e 0x104c6db82a10836) (w 0x39c1dd80d9039a 0x336406b81f10aae 0x86c1b3836d10b2 0x2e040be8631077e))))) (q (q (q (q (w 0xc5c4fd85390286 0x372073c1d300be 0xc5c1b3870f00e6 0x104a039c05f0a72) (w 0x39c03981858042 0x29a039c3170286 0xd9c42c80e508f2 0x39618b805f0a72)) (q (w 0x106c06f8137067d 0x256c0e6841300ea 0xd9c1b688590776 0x55423881570046) (w 0x7fc32b813d0236 0x1b345258c4b1146 0x1cc29c8b8102fa 0x50c1df814d01ca))) (q (q (w 0x17c18b89fb0c62 0x22c19e818480e7 0xd9c42c814300e6 0x1ce02f83170a72) (w 0x1f1c3db84fd0e21 0x10ac4b540758f92 0x292c62588a281cb 0xc5c218847881cf)) (q (w 0x178c01084188237 0xc5c08d80a706ce 0x104c2f1870e814f 0x29c18b80210832) (w 0x29c07d80dc8237 0x46c2958859017a 0xd9c06b8479062e 0x29e18b811b0a56)))) (q (q (q (w 0xd9c441836d026d 0x106420985e30836 0x1bf401080df0e02 0x336400f83171836) (w 0x1ce02e8073014e 0x1c8c18e82a90e41 0x1ce05b8072814f 0x43403985c90a15)) (q (w 0xc1c20a40b780e6 0x1240df40bd863e 0xa04623411b83ba 0x146c283818c827b) (w 0x6c10b4143871a 0x2fbc00f4155898a 0x5f624d801e82af 0x5ca0c2c58904f5))) (q (q (w 0xc5405b41738606 0x64c08c8996816f 0xa6407c842c8233 0x63617784de81f3) (w 0xacc15a86030446 0x15b20cec64d0d16 0x21439941cd8922 0x16c2042c7e31aa2)) (q (w 0x6840ce41db8c22 0x1e020d0c54d0a96 0x7c6134890f146a 0xcba10bc22f0491) (w 0x44208ec11d0876 0x229c1304111857a 0x265c00f421b821a 0x19b4071872c843b)))))) (q (q (q (q (q (w 0x88c60d80908447 0x14c111c32701be 0x37c60d81ac80a7 0xed2029c22300a6) (w 0x35ec43542239b6e 0x1182051c1ad0146 0x24408ec1e1023a 0x28c0298e1301be)) (q (w 0x6b63cd801e80a7 0x44c071806318c1 0x28c0138117022a 0x4ac230423f80a6) (w 0x37c1d280ed001e 0x1d8c0ef82ae801f 0xea407680e304a6 0x7c6698db7004e))) (q (q (w 0x28c029823f001e 0x28c0298e130732 0xe8c1de803e801f 0x14e02c801e807f) (w 0x12f402ccc2f0b7d 0x7ce0f9801e81c7 0x44c08a80eb11e1 0x592075c007022e)) (q (w 0x3ae075800f00c6 0x244620811d08c9 0x3c07580b51492 0x1df2051c0a301be) (w 0x1974001801f01de 0x229c3b4400381fa 0x240c001826481bf 0x42406f8cc90ef2)))) (q (q (q (w 0xe07981f119a6 0x4cc075c25300ed 0x1cb2089c65f0e5a 0x1dcc051828f0e92) (w 0xe0018cd31206 0x58c2df815f0971 0x9e41ca8400823b 0x93416982f882bf)) (q (w 0x596010824907ca 0x5bc06dc2c701b5 0x7be0f7801e82df 0xaca0f8c28f0e91) (w 0x1abc00f423f8516 0x1ffc21f883c84c3 0x114326801884cb 0xd4400cc45b11ba))) (q (q (w 0x9ee147821284ef 0x7060e186b90381 0x1c4a0e1c29703b5 0x1d2c0d7406380c6) (w 0x95407041af8fc6 0x1d2c18287d483b7 0x195c0bd42818fc6 0x6742a6428b83fe)) (q (w 0x2b5c4c0419d86ee 0xdbc21481288543 0xabe16082cc8553 0xb0615482590be6) (w 0x1b7c1f682950385 0x1dc402281af0b56 0x70e3f1858b0e96 0x212a0cec6c10339))))) (q (q (q (q (w 0xb1e41b87cd04ee 0x676326823f0339 0xa243a7828d085d 0x1edc0e18034847f) (w 0xf9c16641c38faa 0xb4615488e9055a 0x1e4216fc537003d 0x562170c0ff0ede)) (q (w 0x4ba173c75504aa 0x954123412f8846 0x5c46987c5041a 0x5b428984e6848f) (w 0xbe654282be85ef 0x5b60b6819f09cd 0x72a0cfc50d12d1 0xe5c17f852b0db2))) (q (q (w 0x120c24085da85ff 0xc1612685be8607 0x1f4a0f4c1e90569 0x1eac3e842b59162) (w 0x7a612881e88617 0x157c28d84cf0001 0x6293834f19ee 0x17f45ed84af1781)) (q (w 0x1572186c28f053a 0x106c209430f81a6 0xc5e12688bc862b 0xb1406d431997b6) (w 0x4f6257813c81b7 0x9342c4819f15b1 0x22f4567801b051e 0x1143268318833f)))) (q (q (q (w 0x16fc09d8c2e858b 0xc8e41580188633 0x10b20b8c1710535 0x68602286c10342) (w 0x2aac0b483b116ad 0x414195878c864f 0x89c17c41058202 0xc1c1fe816e844f)) (q (w 0xef42dd416f863e 0xc7e19483c885f3 0x7a18ac3b10629 0xb6c01b432998ea) (w 0x109416c40378116 0x19e09f806685b3 0x2ba195c3ad0829 0x36f218ec31d12ba))) (q (q (w 0xb633e8873005a 0x1f4c389895d0fbd 0xcbe6a8818e865b 0xcce2db84af0539) (w 0x162415582a10101 0xb8c14f86770666 0x29c41e68309064e 0x1f7c436818f0616)) (q (w 0x80446486730fae 0x116c35980170da6 0xd5c04c87628103 0x22d409b8a710616) (w 0x17ec10088c915d2 0x63e02286eb03fe 0x1c6214fc8b10f79 0x1c1440942a18e0a))))))) (q (q (q (q (q (q (w 0xcb410682a10712 0x4dc46485fb1ae2 0xa8645a820103fe 0x10ac1498b510bb9) (w 0x1cda149c0450dd6 0x1c62155c72b0462 0x16c204cc7090132 0x8342c58977039a)) (q (w 0x1f8c1188816839b 0xc2e08685b485c7 0x7a0c4c189003d 0x6dc0c841cf839e) (w 0x16e02d801e8323 0x7a02ac055003d 0x6dc29d405f80be 0xcce29c801e865b))) (q (q (w 0x7a0fdc1b703f5 0x21c400f43378cd6 0xd06430801e8677 0x7a1a3c1b70efd) (w 0x6dc0e44349984e 0xd360db84ee8393 0x11a1aac1b71521 0x48400f4047836e)) (q (w 0xd5e24e801e8243 0x7a1acc79f003d 0x135c00f435f8c02 0x2960db80a486c3) (w 0x7a1b1c1b71101 0x189c00f436790e6 0xdae62c801e86d3 0x7a19ac335003d)))) (q (q (q (w 0x7e400f416182c2 0x6e00d801e83f3 0x7a096c12d003d 0x4d400f436f9b7a) (w 0x916122801e826b 0x7a0dbc1b7059d 0x55400f40e781ce 0x46608c801e82ab)) (q (w 0x7a016c02d003d 0x133c045401f833e 0x49c0e981ce833f 0x7fc31f89770b3e) (w 0x7ac02a8728859f 0xfaa1bac59f059e 0x1f7c3ed87d51aa2 0x3841c4c74b0fc6))) (q (q (w 0x21721c7c0a304aa 0x2094022828f0c9a 0xe3e1c783918fc6 0x74c31f8229039d) (w 0xe3c293803503fe 0x532114c8b904aa 0x36da1c7c8b9015a 0x10cc38985ab0006)) (q (w 0x8a612a822901c2 0x79c1cac0030e25 0x1a2c6db82d10296 0x1f4401a80450b56) (w 0x52e12a87710fae 0x1c820f3c34f02ad 0x76c0a542d18006 0x59c13a414b8452))))) (q (q (q (q (w 0x1f520a6c14d02ba 0x28c12a814b01c2 0x3864cc80e08297 0x2ea0a5c14b0721) (w 0x238c19a422981ea 0x36dc5ed82758e26 0x95401a85ab03d6 0x114326814b02f6)) (q (w 0xe5e1148db68723 0x52c1c882550b56 0x33e21ccc38b0723 0x14607a871300a2) (w 0x10cc2d58db717b6 0xe441cc817b04aa 0x28c0a580450c9a 0x1f8c05183208297))) (q (q (w 0x1b1c617414b8296 0x6620bdc5bf0b76 0x1f6c1ae889d002a 0x11f42b640158ee2) (w 0x93c00a41998906 0x2cc0ef83a703d2 0x11432687d70fbe 0x5ea00ac1ff0c5a)) (q (w 0xf1416440b3849a 0x1d440f5839482f7 0x1143268a670b3e 0xe46129873286bb) (w 0x621aec7df06ba 0x6600b86d30332 0xd741cac20d09ba 0xd44057824a8733)))) (q (q (q (w 0x540ff820d0c7e 0x2be05184dd0732 0x1194230841f0955 0x661068018873f) (w 0x3d46db8749004d 0x3d40f0439f873e 0x52c1cf80ae83c3 0x1dca057c17d0146)) (q (w 0x22e41c78db7029a 0x5360ff85fb025a 0xe3e1a881f10e85 0x28c26e80af002a) (w 0x98408b8120802b 0x4b40a682b506da 0x18fc0b240af9172 0x4cc00b86a303fe))) (q (q (w 0x543ea87db015e 0x108403d40af8296 0x48602286eb0c9a 0x33c14d81b90495) (w 0x2bc1068019029b 0x2be0ff863f09ba 0xd3c0a1810b006d 0x52c00a80af006f)) (q (w 0x17c0c4815c815f 0x42e0f7813480bf 0x16fa036c64100d9 0x2ba09ac2f9033e) (w 0x17c1b740af8146 0x36dc3a4873280bf 0x2ba40f882aa8287 0x7fc10086eb0bf6)))))) (q (q (q (q (q (w 0x7240f08143008a 0x2bc051805f0782 0xde0a58015006e 0x17e42a8b5f0115) (w 0x6b2057cbc70029 0xde438981f31706 0x1f543e882b506da 0x6401b8015015e)) (q (w 0x540f380a309ba 0x52c188805e815f 0x59600a83c1006e 0x36dc1c2874902f5) (w 0x1c4c42a80031556 0xaa453d837906e6 0x1f5c3e887d3056a 0x5ee022868b0b52))) (q (q (w 0x18fc0bd820d0299 0x2cc5ed414d83fe 0x5940a687d5041a 0x5c36980450c9a) (w 0x2bc00a814b006e 0x2be00a81a30146 0x93415880f51b6d 0x2aac230839d0276)) (q (w 0x5442a812b02b6 0x11432680af006e 0x5429380c50296 0xde13980158146) (w 0x354a057c32f0fa9 0x1174434837503d6 0x2ce0018279044a 0x2444410826f0e35)))) (q (q (q (w 0x2ce00185b90166 0xa8402a8225059d 0x11432680b3067e 0xdc05782390a5e) (w 0x9d46db40af802a 0xd4059c5ab03d6 0x3163f1874b0fbe 0x4ae07a836b0615)) (q (w 0x36dc2d58255058d 0x14bc26e80c50256 0x2be05180af002a 0xde43e980b70fa1) (w 0x354404282b70842 0x5429780030e26 0x2163a587e30faa 0x2146db80e50ea1))) (q (q (w 0x1f543f1874b0b16 0x3164e682f0810b 0x28c26e80190109 0x6411480ae8033) (w 0x35fc2e484ba810b 0x1f8c0428751018e 0x9540624085802a 0x6404282291b6e)) (q (w 0x17240ab40c5815e 0x190446c890b05c6 0xa34158864d0c9e 0x21406282290ece) (w 0x28c4cc80af0032 0x216051869c8033 0x643f1838b0fbd 0x3161a8884a815f))))) (q (q (q (q (w 0x31400c838b0515 0x2be0518019015e 0x5424681c30fc5 0x31e0ed80c58a7a) (w 0x31c412828f10b9 0x2bc06280450c9a 0x16ac0288db6818b 0x2bc00c874b0866)) (q (w 0x186200cc321018a 0x28c00c40518736 0x6412f80148033 0x2be5dc80148033) (w 0x1a72062c0a30731 0x204a063c7df0722 0x5c369819904ee 0x31c26e8121041a))) (q (q (w 0x31405180191106 0x1bc06840c5815e 0x55426d83df01aa 0x2c4045801b159e) (w 0xb2c1e1401b90aa 0x36dc14384c50036 0x36dc47184210486 0x1f4c3ea84210486)) (q (w 0x5400c80c5015e 0x6e0518395006e 0xa5414b80930e65 0x1f4c3e884210486) (w 0xb143b887d70faa 0x2bc00c8015006e 0x6e051801b018a 0x4c40bc85d30661)))) (q (q (q (w 0x1b0431686d30c36 0x1140ff80170bda 0x77c1d3824f04a2 0x1dc43eb87df0d3a) (w 0x16a400a848d09ba 0x2cc2cf40378032 0x1f7c00d806f8722 0x2c8467880368127)) (q (w 0x7a404983a7052e 0x1f5c3ef80450c9a 0x5424684dd0ee2 0xdc1c78394806f) (w 0x93407a888e806f 0x131423788bd08c2 0x6400d8015006e 0x5600a825f0146))) (q (q (w 0x1f4200cca850221 0x1f5400a87dd0102 0x1c4c0b3805502ba 0x1f7c3ea86070942) (w 0x1b043ed87dd0712 0x210200dc015008a 0xc2dc4037848e 0x25405682228103)) (q (w 0x1cc102821c8127 0x2b600a83331172 0x2be2b882fd0629 0xb9c01b81cd02b1) (w 0x18fc02286df093e 0x5400b86d303fe 0x164c00c4037841a 0x15b417b850f007a)))))))) (q (q (q (q (q (q (w 0x116c35986c108d6 0x5c369820d0332 0x66022864d03d2 0x93c37381e50319) (w 0x51c13287ff033a 0x11436081050032 0x22200cc5a90646 0x7b415c82cd05d6)) (q (w 0x17cc1e5807f1112 0xed412782510bda 0xaa42b8856d02e6 0x11ac1478bdb02da) (w 0x1e4441e80cf1006 0x1a2c32680370032 0x1acc1008673008a 0x5c369819908b6))) (q (q (w 0x7fc31f80ad0646 0x6600d8015041a 0x19a443f80af0479 0x1b4c04980190362) (w 0x5422d86b3002e 0x23200cc01b041a 0x256c38780d5111a 0xcdc0188023039e)) (q (w 0x9141258119024e 0x9c404a82871b6e 0x22e41b381670456 0x7fc2fd863f0666) (w 0xde00d820d002a 0xed44ab80950489 0x181c147803d1582 0x6419180450d82)))) (q (q (q (w 0x22c203fc01b002a 0x200c409818f0102 0x6401b832300fe 0xc8c26c801b002a) (w 0x1acc00d8019006e 0x66051801508b6 0x2fa200dc29518e5 0x16ac216824f03ca)) (q (w 0x1284534801d0036 0x21b43ee87df03d2 0x11432687d70fb6 0x6e00a845b0d66) (w 0x7600a82e7028d 0x1934178826d0769 0x540ff85fb008a 0xe7c00e4037841a))) (q (q (w 0x66051801b0032 0xdb402183650fa1 0x70416982fd0696 0x4cc4d98a690cea) (w 0x1f6c43687dd0fbe 0x7fc31680450d82 0x116c35980170d46 0x210a00dc019002a)) (q (w 0x6c00c801506a2 0x1fe1068170803b 0x6c03f80a30039 0x1bc1ae40198032) (w 0x2d442fe401b8fbe 0x7402d8662803b 0xa6c0e9816708aa 0x824126828f019e))))) (q (q (q (q (w 0x6c10681470646 0x28c00c82df002a 0x7608082e08037 0x93c28782970261) (w 0x77c44f83a70716 0x12343b887dd0fbe 0x114360864d0032 0x210a00cc0150036)) (q (w 0x1b4c106819904ee 0x64106851f002e 0x5400d81ff0bf6 0x354414040198146) (w 0xf3c2cc401b8faa 0xa7202dc3f3032a 0x1841c1827905de 0xa5459086db00b6))) (q (q (w 0x1f5400d85a90426 0x36da00dc7d70ee2 0xd417881eb00c6 0x19340f4801b0fc6) (w 0xd600a87dd008a 0x1f440cb87eb0e25 0x84c6db81e101ea 0x7a400d80350b52)) (q (w 0x64022864d0d82 0x1f7c28787d70ee2 0x54200dc0150fba 0x1fac024837b09c2) (w 0x28c00d40358236 0x19341738bda8037 0x28c00d8015008a 0x41413d874080b7)))) (q (q (q (w 0x11437583030b52 0x640f88743051e 0x28c00d805b002a 0x6e17c86a08033) (w 0x82c120804b1311 0x18b42168343157e 0x142025c24f03fe 0x75444e40518a56)) (q (w 0x74c12b405b82d6 0x4cc32240618b3e 0x35443ea4063841a 0xa3c01b406f835e) (w 0x1572037c06f006f 0x74428685d702ea 0x74c61c835f02ce 0x1a2c32682b10b3e))) (q (q (w 0x1f6c1c880a1008a 0x1bc00a87dd0faa 0x30e41af40818032 0x33c14d81d302ce) (w 0x284040820d011b 0x20603780150032 0xac42cf82950671 0x5c35180450c9a)) (q (w 0x93c12884c28127 0x1f6c099805b0126 0x1dc43eb87dd10da 0x7fc31680190a7a) (w 0x16e00a80170d46 0x18e03f80631075 0x1bc2d4808100b6 0x2d442ed405b802a)))))) (q (q (q (q (q (w 0x16e051805a80df 0x50a03fc39705e1 0x16e00c805b0452 0x16c106808d006d) (w 0x28c00c80a1002a 0x54031805a806f 0x7f201bc0a3006e 0xbc46a88ca70baa)) (q (w 0x11432687e30e96 0xc3c1af405b8faa 0x1cca031c2610142 0xdb403181d30546) (w 0x11cc0ab87d31162 0x28401b87d500b6 0xe4415840638032 0x6403182291b6e))) (q (q (w 0x1da031c0450c9a 0x1f6c03181330722 0x1574286806e80c7 0x6f2037c135071a) (w 0x209203bc015006e 0x1934147875b10ba 0x1cda040c063008a 0x11cc0f887390242)) (q (w 0x28403180370102 0x7c4013408d8032 0x1ba046c063011a 0x74c375828f0a56) (w 0x19345ed824d019e 0x484408406f808a 0x4843fb4093903e 0xd0c081804b0ff2)))) (q (q (q (w 0x2f6c03b806f0126 0x64040828f0606 0x114375864d006e 0x1be0468063002a) (w 0x1c1a03bc0e100c5 0x20600c81b501ee 0x6e39180f70035 0x8a404c86fd1a35)) (q (w 0x1ec41a181030096 0x83c12680810036 0xa3c18181f117b6 0x18c046806f00ee) (w 0x1bac32680370032 0x2ba40ff85fb008a 0x6e05180150402 0x19343f1807f00b5))) (q (q (w 0x28c0708019008a 0xdc404b8392806f 0xdc00d8019002a 0x6c01b8019062e) (w 0x6c0308018802b 0xdc2628305006e 0x28c00a80190036 0x4340838392802b)) (q (w 0x1ef4210803c8033 0x543db87c90f7e 0x57200dc333016e 0x89a01bc3330232) (w 0x143c067803d028a 0x5c36086a303ae 0x1f143e3886f008a 0x1db43e087c90f7e))))) (q (q (w 0x6e00d80150f6e 0x1bda01ec167043d 0x1e8c2ef81e50442 0x59c147850f0842) (w 0x11cc3de8367197e 0x1edc3e087c90f7e 0x9cc00d8333002a 0x27c16c401b8146)) (q (w 0xa3411c84570f7a 0x543db82890e9e 0x1504249404b8036 0x22a417e82d309ca) (w 0x7ac388834900a6 0x116c16186a30d66 0x1f14199846b002e 0x29c2890e9e)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,75264524660114468254384242),(1,15033671825),(2,98967590600843),(3,9664806928),(5,29319845736440270149992480),(6,121510666289266),(7,1523745),(9,16175079448),(10,1523767),(11,420),(12,136905372786826),(13,1080987069764288558),(14,166042362306595),(15,9187564043215105802272),(16,1728719),(18,131953945624688),(19,1843224),(22,126457730039854),(23,8634112130284385779759),(25,8781587041621451612299),(26,911224825362320089969479507985),(27,70730646882077100091719726),(28,596759037696075765852426993693),(29,72845455256518530608226440),(30,52175667408880726763549023065208094760),(31,1121522765348094066),(32,12765845015779298992207),(34,413),(35,8633918484298045734959),(37,1080993117078241326),(38,1117024664418639904),(40,132505044304017),(41,38219868933519090022737273769314074656),(42,9731956782),(44,1121522765146996920),(47,75264524637602518773891187),(50,50583642456090),(51,8892366595151988637810),(54,1418770777993863200),(56,34156102444244244965482528),(57,14698537099),(58,72544183090852947449790496),(61,14020966784795389943840),(62,8486430094597690875946),(65,14020966784804046987296),(66,7583760431),(67,481935193209544730),(68,12322888955985366491143),(69,14228750536),(72,10470162465),(78,75566497788542397916987506),(80,16175194158),(81,33),(82,132506855989295),(83,70730646598311286072008720),(84,132506252378321),(93,132506251952285),(94,120960977158258),(95,106393737249296278226206736),(96,1058466323049701515),(100,126457931768014),(102,123709823811729),(103,3959816224),(105,16846266539),(107,132505379938511),(108,98967590625448),(109,127008291496050),(111,120409073991818),(113,9187514496482245279859),(115,596759038655792902527756886062),(116,53332421509149),(117,3691298841),(118,442401),(119,247617327665864945762736291865),(120,5071181824559229691157567728353436),(124,3689785682599610654746),(126,1130531),(132,1400970),(133,1085496718249009198),(135,9187469457737460916372),(137,126453098668079),(138,1417354),(139,1482890),(142,2039945),(144,1121449639636590624),(145,132505379938449),(146,4169446096400049102880),(148,1585320401323032608),(150,129208052441134),(151,3579078218551633723421),(155,53332488618016),(156,34155733486838173957218329),(157,1121528812528042168),(158,1049401942277414950),(159,1085493969134690418),(160,544988887400054809),(167,29319845682389375690997777),(169,1008856350216077344),(173,1035951623313670344),(174,1035941725158359086),(175,596759036515619265770166878240),(176,70730204160225930078437422),(177,1908873),(180,1121530463741853896),(183,1121523315909550194),(187,1441182120482643985),(190,15771516974),(191,72544183262030423676157994),(193,1117024653010133024),(194,1126024159509233747),(195,8892366595152189915296),(197,129205234262155),(200,1053936882281431087),(201,1053944578930204810),(202,53332488683552),(205,25841274978329),(208,2434168957718266375670545084858400),(209,16175161458),(210,16845856882),(211,132506654826610),(212,1080987069696376886),(213,120409141239978),(214,132502560841774),(217,130307833176253),(219,1080990361922764847),(221,9150666037725439057952),(226,11806997156850213183520),(227,1121528814340014249),(229,1085491219147604110),(235,12482707510),(240,15101190301),(249,132503030603822),(250,26391433527310),(252,8781699616766514282542),(253,1080961228892078127),(255,432),(256,428),(259,424),(265,297140067983796383705364447264),(266,1085498914386649202),(267,93700237531266764281143343),(268,12081062003),(269,1126036258365194354),(270,71939720181057731651780654),(274,2031673),(276,16175079581),(279,1035951066040360999),(280,114860719424482289627127837),(281,16712106173),(282,103911432511520),(284,15772377134),(285,127008761307183),(287,1117016406605873184),(290,86321998733358),(301,175929981050912),(302,14697775158),(303,15772475506),(307,3579078221850168721440),(309,1080987616164053008),(313,1892559),(316,53332220182560),(322,1841990940500246534),(324,15100780598),(328,1824012830304206920),(329,1121497468795052061),(333,3959832618),(335,981838050449866784),(337,53330005327897),(340,1585320400450592800),(342,1837523629186318408),(343,1010265461218782099026634604569),(349,7707612789455434058513330266013768),(350,1824012831176761416),(351,1837523630058872904),(352,58488060295680909584238072413102014489),(356,36271464338120168576712728),(360,1035951070134452240),(363,113809990828177),(366,114856808354500725153955918),(367,16040910894),(370,32989308600346),(372,8486430094597623701519),(374,8855364976076176875535),(376,1441218405239021600),(377,128107802738802),(378,8486020249993129410602),(381,66528171753532),(383,74962293200719308578742414),(385,25502195772),(387,14698569842),(388,1630361895557636173),(390,96723252556684628467343392),(393,9224426000128558121099),(396,9187564042675216285880),(397,27808651491857247890653210),(398,7140002461222792698794984717213728),(399,2028471242300452216018334853971974),(403,916150893558925510649477750882),(404,16779141166),(405,9224362949183616008306),(406,8855513644349823500335),(409,16040714286),(410,123705394077742),(413,130851414294574),(416,9150670557827942424622),(418,134155586986098),(419,1071983720075411503),(422,9187564044875917443119),(423,16846250098),(424,62126366777376),(425,1032517557195287414219215183898),(426,75566497644411816678342703),(427,8892380108696830951470),(428,1071953478740434990),(429,26391433527334),(432,9187564044324550647854),(433,1080943079164600352),(435,126457730121774),(436,1071983166561042478),(440,15705333875),(447,134705409843314),(448,436899196801646618),(451,1125962585112797213),(453,544997681010171936),(457,1121528813870399654),(467,62126433886240),(475,1130532163961700467),(476,34458075608697675058839579),(478,136905641074802),(479,120410080493682),(481,136904768651379),(488,3579078221850168655904),(496,247723820176318481),(508,131953945960560),(509,123154966773807),(511,106394622693045905440645152),(513,1121528813870293106),(514,36574249231379233027620896),(517,1126024166489366642),(527,136903225057395),(534,4026925088),(537,30789479956497),(539,4280081524298156048416),(542,119860660609139),(544,123160135155868),(549,12765628834750780792858),(553,4280081524296276901920),(554,1071953479747092526),(555,15772278898),(556,126458133069938),(557,416),(563,124259512262770),(564,1531950),(566,8892393620597372297396),(569,15973703794),(570,15705358563),(583,113810192154769),(587,120407999996018),(593,11806898041374594301981),(594,1121528264047370354),(598,1121525513992953970),(602,16443138163),(603,1058448727105167475),(604,16712007848),(606,1121516168144158835),(607,1126002722589589619),(617,134704805863539),(640,129205167079563),(650,321),(675,1441214006319906845),(679,120960977551547),(697,29319845682389374684241934),(715,1121530463808798926),(719,3758489632),(723,136355885252788),(725,4026990624),(726,4464621025927287398432),(727,30789479899153),(732,1080987069696835665),(734,62129386946608),(759,1585320401255989280),(765,3547451),(767,3514641),(773,3547421),(786,1020135438933372122259253362713),(790,3547439),(795,1053928081825964123),(799,3547447),(801,75566128853659827435700378),(803,123155772080189),(811,3547457),(814,1130597),(817,16107257968),(822,10470113308),(824,3481935),(825,3514703),(826,1657386792460615727),(831,111230030895666729744859183),(833,12683968544),(839,1711434386572542012),(841,1080943079433035808),(845,85771571142672),(846,62126165450784),(851,75264635363109004216041653),(852,1657386792527921199),(857,3416427),(859,3481963),(862,12550627356),(873,3449203),(887,1126003273486303386),(888,66526963769398),(892,136345952133174),(893,614091106047884545614090436808),(894,15101190289),(898,1414180314733232157),(902,277330306866150144393750110242),(918,1130520),(932,32989040082969),(938,136355548889145),(943,126454307012669),(951,1360149213027319846),(954,1441184320109936669),(956,13825556558),(957,113256207859760),(958,14630862938),(960,15033516128),(962,981897974974750798),(977,486439341250707488),(979,846779546363838618),(980,1085491219147350155),(983,12322906976431257542670),(986,1121523856738582560),(1064,50031738830877),(1066,136905372541043),(1067,1558361475721683018),(1074,1117019166458298457),(1079,1053968764360220726),(1083,3383599),(1089,8855446063958139985952),(1093,3481959),(1099,1080984870673580113),(1103,1441214006924009504),(1107,1466506),(1112,53332421509152),(1114,119857237205085),(1116,13892706350),(1121,132506252337312),(1122,9597009966),(1124,3514721),(1125,34155733486838174024327200),(1132,3383643),(1140,12987052816778052313120),(1153,1130550),(1155,1080977169931051089),(1157,3416445),(1159,123155704971322),(1160,136354475016249),(1162,113812004143243),(1170,12550627418),(1175,3383631),(1186,128653330300989),(1194,3481969),(1195,123159933321309),(1206,522468138068213789),(1207,1035947767102824487),(1222,2914855805465093472273),(1237,1396172513092231215),(1243,119852807692343),(1249,11806461172968749006865),(1256,16175194339),(1263,1013429776415981724),(1273,131951059410991),(1276,1657386792460615728),(1286,10537361462),(1292,16710967353),(1293,1558298803491651610),(1316,123705394077835),(1322,1126020317460406426),(1328,53332421525578),(1331,175925618802717),(1334,16711737481),(1336,12987016787981905813536),(1359,136905573933257),(1365,126457931743432),(1376,981863890114289680),(1395,16779190507),(1396,3514715),(1397,986403780672577675),(1412,11806425144171730042905),(1414,14905419600110645796898),(1423,15772377295),(1424,1842027227269890082),(1429,16779190479),(1444,136903493353653),(1458,43524908584347950702313519),(1464,1071971074416402571),(1467,4169432579003828797472),(1485,16175161531),(1494,12550627382),(1508,136905574121529),(1517,175925820325920),(1518,175925820260384),(1553,170427993604121),(1562,1035941169227751463),(1567,1080977166776803382),(1576,981899631557959818),(1601,15772475579),(1617,1053944571010342955),(1620,1008926173768532061),(1636,113812004118673),(1637,1126023614518747293),(1641,10537279627),(1649,1121528812259319953),(1658,132506251952273),(1660,132506252443793),(1665,113260167282749),(1667,9664143376),(1672,131951865233469),(1679,11806997156850347401248),(1682,79168461479983),(1689,1080992567254687822),(1694,1053962166686457949),(1708,927827291655610446),(1731,1117015863359905820),(1748,136351992471672),(1752,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2539076 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x10940f5850f0f45 0x11cc07b87bd0e22 0x1f1c3a78053005a 0x543db87c90512) (w 0x28c025801b0666 0x1be4202401b84e6 0x543db828f0f9a 0xd840fc402d8842)) (q (w 0xccc210802d0f6a 0x1edc14788b90036 0x13fc0ae402d802a 0x42c01687bf0396) (w 0xca458f84570f7a 0x9cc00d80151172 0x5411281d6805b 0x8943ba874e8097))) (q (q (w 0x4f2029c7bf0512 0x93410e85bf024e 0x12c1db81d700e6 0x22e401687c50f8e) (w 0x16e00a83330bca 0x33c0c981d301cd 0x18600a87b70682 0x80c5b8803f01ad)) (q (w 0x10840368271006e 0x59c3db828f0f7a 0x22e40b080d300c2 0x179402d847306ce) (w 0xccc00d802d002a 0x1efc3d48036807f 0x5445c8367007e 0x6e139802d0036)))) (q (q (q (w 0xb642a8b490115 0x1f2200dc0a30035 0x1edc076803786a2 0x1cc201fc01b002a) (w 0x1be413c836d0c4a 0x14c02287cd0a56 0x11432687b7007e 0xe9a01fc0a3002a)) (q (w 0x14e144874f051a 0xde00a80370f6d 0x4843de405b8036 0x1edc3df890300e6) (w 0x1f2201fc03f002a 0x14e00a87b700a6 0xa3421680f71a49 0x543db874f1186))) (q (q (w 0x16c01f82290036 0x1bc40d4401b8146 0xfe00d80150f9a 0x16e00a8239053d) (w 0xfc022864d0619 0x30fc02d87c70f6e 0xfe00a87c90036 0xfe01f80150f7d)) (q (w 0x77c34e8a190b79 0xfc61f85ad0f9a 0x16e00a87c90036 0x77c2d687990341) (w 0x16c441406186ee 0x8fc3db403f807e 0x18e01f805b802a 0x1b4c193841f08bd))))) (q (q (q (q (w 0x1bac041406f802e 0x21bc022806f0c9a 0x6c00a82390f6e 0x1d3a037c03f00c6) (w 0x1edc14487bd0462 0x17ec02286eb002a 0xfc1008ae903fe 0x34066406f80de)) (q (w 0x5412e4077894a 0x225c03a407f80de 0x540be800d00ee 0x1fc037801b007e) (w 0x14e01f805300c6 0x18e18380c908bd 0xcd402a83590675 0x10b40e981eb0e22))) (q (q (w 0x1f24144874f051a 0xb7c01f80150f6e 0x263201bc03700a6 0x1c443a78ca3051a) (w 0x543db82890f76 0x28c01b403f8036 0x14e15e8b0c806f 0x33c12d828f0d1e)) (q (w 0x232432686eb11d2 0xb0202ac201008a 0x1be0678bdb03aa 0x1eda03ac2a9055d) (w 0x7e01b8015003e 0x89439883f102bd 0xdc00a87bf0f9a 0x1fe01b80a103e6)))) (q (q (q (w 0x1c441bc86f904f1 0x6c00a87bf0f76 0x1543e6407f80fe 0x1db43e087bf0f76) (w 0x15600d80150f6e 0x1fa037c19b00dd 0xa44586405580aa 0x28c02d805480ff)) (q (w 0xa14108829a80ab 0x1f1c0b38309055a 0x44096836910de 0x1cc41f78903118a) (w 0x9e409b8089079a 0x2834122871106f2 0x1f043b680370142 0x1edc3e2801b0f76))) (q (q (w 0x81c35b8671002a 0x3c00f80150f7e 0x4602a80370452 0x1934345806f0e61) (w 0x1db43db800f008a 0xdc11487bf0f82 0x4400a801b0f76 0x2416a831e801f)) (q (w 0x15ac24984eb00f6 0x8e443787c7092a 0x214417287bd0136 0x1624257835702ce) (w 0x1adc36985bb0b7e 0x93432686eb1116 0x114103801703a6 0xa343e2842d0b56)))))) (q (q (q (q (q (w 0x3b43dd874f003e 0x543db876d0f82 0x15400780370036 0x16ac12682928013) (w 0x1edc007874f051a 0x4600a80ed00aa 0x443df80f719e9 0xa3421681dd0e22)) (q (w 0x543db80ed0e9e 0x26004800f006e 0x1152007c01504ba 0x74c0a481e3007a) (w 0x15cc13383d10086 0x1b4001871106f2 0x1f1c1808421051e 0x12c01b80a102fa))) (q (q (w 0x3b43e087b70012 0x1ef43df801b0f76 0x2d92008c015001e 0x6c3dd87b70006) (w 0x5400787bd0f7e 0xdb400040118022 0x1a345ee812903a6 0x1c1410183530c9e)) (q (w 0x12c01b834f00da 0x108c076828d0012 0x3c3de809f0f7e 0x54008874f0f6e) (w 0x4a403487108003 0x1a2c0d682b30186 0x59c65186570c16 0x112c097868711b2)))) (q (q (q (w 0x27c00087c70602 0xa3400787bd0846 0xdc3df80110e9e 0x6c3dd80ed0f6e) (w 0xd3c1c34001802a 0x8a43a787b70012 0x3c3de80370002 0x100c09f4011802a)) (q (w 0x28401c40178152 0x8a43a780ed0f6e 0x1ef400887c70602 0x5400d87bb001e) (w 0x240258001002e 0x106c18d4009806e 0x2401f8ca319f2 0x27c00887c70602))) (q (q (w 0x1d3c146800f0f7a 0x3b43dd80010452 0xdc00d80150f6e 0x2004c2690003) (w 0x172c000400f804a 0x5605c80008023 0x200bc0b50001 0x9fc000401b8156)) (q (w 0x961418000803f 0x201bc27d0001 0x69400040398b9a 0xfe0c08000807b) (w 0x2021c9250001 0x69c000404b975a 0x16e575800080ab 0x2034c1ab0001))))) (q (q (q (q (w 0x24487406d8dde 0x1be3d380008013 0x203dc0c10001 0x320c00040819736) (w 0x2266d480008107 0x2046c6bd0001 0xfe400040939996 0x2661aa8000812f)) (q (w 0x2023c0470001 0x153c000409b8a02 0x28610a8000813f 0x2055c4b70001) (w 0x12fc00040ad8316 0x2c66648000815f 0x2059c4690001 0x37c00040b5922a))) (q (q (w 0x208407c87628003 0x86a05bc791105e 0xc4a05cc03908ce 0xe405c85a70816) (w 0x2e62338345060e 0x1eea060cc3f053d 0x30e3e287bd1b62 0x1f1c1be850f0575)) (q (w 0x1de2062c7c10f92 0x2540468043010e 0x10c41954087802e 0xa6415940c78072) (w 0x1f22066c2890e9e 0x1f1a067c7c705ea 0x145406640c38186 0x2e623a80b881a3)))) (q (q (q (w 0x5a202cc30700b1 0x59c01240d3953e 0x1d2439a4025850e 0x128c3ab40d59a06) (w 0x25bc18e822e81af 0xb0459082b081bf 0x1d603a81d503b2 0xa9c17d830300a5)) (q (w 0x2324474870d0b62 0x11437586df0402 0x162c0ff865704b6 0x1204354882e80a7) (w 0xe6c01d40e188fe 0x39608480ae8077 0x2c2439640e78156 0x40600b804b012e))) (q (q (w 0x2402180e90119 0x198c2a3866c81d3 0x40e0ff86570166 0x13340b181fb00f1) (w 0x190c1dd833d0786 0x1d0a02dc05b082e 0x4dc06a825306ee 0x5fc68f80d58182)) (q (w 0xfc011805b12ae 0x195c05781670062 0x35433f405b83fe 0x347c12685bf095e) (w 0x13c02d803912ae 0x11432b86c10206 0x20c00180b303fe 0x16e14c8124809f))))))) (q (q (q (q (q (q (w 0x2bc10c811f0321 0x68469940998132 0x1b0417680ff0a96 0x1140fa835b07f6) (w 0xda06ac5b913e6 0x3542dd8167096a 0x167c143824d0b52 0x2cc24689f30d26)) (q (w 0x39a027c083009e 0xcb42f240d58022 0x13c06a80b301cf 0x347c12680e281ff) (w 0xe40ff86570006 0x38e059804f01fe 0x93401b84b50b75 0x1a4c1b18167050e))) (q (q (w 0x38c4f9804f00fa 0x29c4323404f8166 0x2dc46483a71a06 0x5400d89570402) (w 0x13e059804f012a 0x151c395407d84e6 0x2de68f82530e86 0x27cc071c0df06b5)) (q (w 0x59c06780b701e6 0x2bc05580b500e6 0x80446480b301ca 0x712067c1ff0cae) (w 0xda079c0b1016e 0x1a9a07fc109114e 0x40e01b806f096a 0x934081816701c5)))) (q (q (q (w 0x27cc3498363050e 0x33c01c843d01e6 0x8040ff88c90cae 0x13e03e804f0166) (w 0x6541d982a30591 0x1941c081df0706 0x25c074865d1952 0x254004804b0086)) (q (w 0x13c00a801b002e 0x10e05180b30b52 0x6ec34e80611221 0x167a027c04d091a) (w 0x20843aa884b00a6 0x1340dd848d009e 0x10c0ff862d003a 0x1a740db404f8166))) (q (q (w 0x2ac1b882250476 0x60c14380ff00a7 0x13e02780430166 0x224025838b012d) (w 0x28c02180b3009e 0x7dc2a884b88087 0x10e402f404b80f2 0x13e01c85e50a52)) (q (w 0x13c07d81230095 0x3742f283bb023a 0x8c0148419013e 0xe405780e50062) (w 0x44c48140238086 0xd3405940198032 0x203c077873e8053 0x1cd2025c8270f12))))) (q (q (q (q (w 0x1d02027cc351846 0x9244db82531b62 0x30c027804b0266 0x116c35981ff0c7e) (w 0x98c11680368097 0x71c26984bd0466 0x178c09b836d1556 0x1cda027c0af10aa)) (q (w 0x1ac13c87af011e 0x7741bc80490866 0x22d469e8cd31582 0x80433985ff0f0a) (w 0x2ac0258167009e 0x1ce41178c228093 0x7fc31f80490f7e 0x6405583710052))) (q (q (w 0x6601180430166 0x2192011c529068d 0x18fc0ca86f91356 0x85c3df402983fe) (w 0x89431f80230052 0xdc41f1841b03fe 0xc40558419013e 0x2cc01c80af01ca)) (q (w 0x299c6c340238086 0xffc0018957032a 0x195c10088c9044a 0x8e00c802303fe) (w 0xbc438d80030c8d 0x8c41287bf1386 0x640ff86570166 0x4457380428033)))) (q (q (q (w 0xb411b810e8047 0x338c536803b000a 0xcc220808b0df6 0xb6c1f1802f00e6) (w 0x15c1cd805105a6 0xdc411d852b0162 0x1cc04c40058166 0xb2014c0b30072)) (q (w 0xfc5b880d9071a 0x16fc25a84d1006e 0x10b412682870b76 0xbc05381dd0866) (w 0xdc411d852b05a6 0x141f2802d8166 0x6401080230086 0x1c1c5608140805f))) (q (q (w 0x89421987290e36 0x2cc0028029005e 0x1600c80230086 0x1c07f81dd0d05) (w 0x3f407c40198166 0x25404680090cba 0x160518005002e 0x1ba004c0f7091d)) (q (w 0x4540848117054a 0x2da011c0051492 0x27cc0ff80d10cae 0xbe212805a8053) (w 0xce00280290165 0xde219869b0b55 0x2aac1ce813b049a 0x2941c9885502b6)))))) (q (q (q (q (q (w 0x3541b880050066 0xda019c0230166 0x2cc0118033044a 0x10cc34e826a8047) (w 0x3d414480bb04a6 0x2cc00280270046 0x27cc05b80cc8047 0xf9401680288067)) (q (w 0x35405980050012 0x14a010c0230042 0x17407a802105fe 0x2cc11d8019016a) (w 0x8c00480d506e2 0x7a004c0a3000a 0x4540848117054a 0x2400d8017114e))) (q (q (w 0x195c08040118022 0xd340c3401983fe 0xdc4051801919f2 0x6c00a80f713be) (w 0x4400480050166 0x3440bb80128033 0xdc0198d0703ba 0x2cc00281ff0cae)) (q (w 0x2400d80190122 0x16ac04389448027 0x2400d82250146 0x1a008c0130022) (w 0x5c396890307c2 0x6c37e80910166 0x1600880050012 0x1cc2003c25f0099)))) (q (q (q (w 0x263e087bf00ea 0x461448a670e9d 0x2009c77b0ff1 0x6183807b0212) (w 0x1cb448184210271 0x2b200bc7810efa 0x2cc0518017046a 0x4c0028001001e)) (q (w 0x14059800f03be 0xef45e488ca8027 0xbcc52a808b0836 0x5418380db017a) (w 0x28c002803d0166 0xc01a80be802f 0x21dc49789551192 0x194c32a8d3d116a))) (q (q (w 0x28c44f88cb0c9a 0x94c060401986ee 0x1c439b401f8146 0x5c00c801f0e82) (w 0x1400780a30166 0x255c00a80bc802f 0xc32381250836 0x24bc4aa80350e36)) (q (w 0x2c24326865310ee 0x5c39c87bf103e 0x1400780a30166 0x356416e40178026) (w 0x25544fc89070006 0x2c2432786531216 0x1fe439a87bb1002 0x77c0518013002e))))) (q (q (q (q (w 0x5e0598005001e 0x3c403480cb01b9 0x27452a80310056 0x5418383bf017a) (w 0x5c0734019807a 0x1400980b3007a 0x89404280b28027 0x4e002800f0026)) (q (w 0x1d244d582d10ebd 0x28c05982530b5e 0xee200bc1ff0c7e 0x17bc5308a1b06e6) (w 0x1cdc15483011162 0x2ba400b873b0e82 0x1402282010d16 0x215c2cb401f8146))) (q (q (w 0x25b4326858911b2 0x8621080a314ce 0x1624192807f08a5 0xfa41f785bb0632) (w 0x61421b40238146 0x93412c80230016 0xc3a782990042 0xc04210814f0e22)) (q (w 0x1f043e387310f7a 0x2744059801f0eda 0x64051803d0bca 0x140d1805508b2) (w 0x1efc11780ea8007 0x1eea005c0b30e72 0x2c0018735002e 0xe009800500aa)))) (q (q (q (w 0x5403484970139 0x1402a4019807a 0x5c39a40218026 0x16ac1438019003e) (w 0x1eea00bc0050146 0x167c00b876d0012 0x28c022868b0c9a 0x8400580810166)) (q (w 0xe00182250026 0x6fa000c0050001 0x14240b3876f05d2 0x152c04d850d18a2) (w 0x21dc4aa84ad06fe 0x193432980d30192 0x2c240ef845f112e 0x9c0078077001a))) (q (q (w 0xc0d18083007a 0x28c00080050166 0x77c07680d08003 0x2cc0d180010f92) (w 0x2ca000c003000a 0xf45738005000e 0x60518001000a 0x2cc000816f0659)) (q (w 0xc002803d0bca 0xbcc0d9846c800f 0x5403180590032 0xf42f280a100aa) (w 0x406380070152 0x1e0018005002a 0x26002869d001d 0x1c11280b30146)))))))) (q (q (q (q (w 0x4c02a80b88027 0x1e0008005000e 0x1d84408863712d9 0x12bc2db89f90b12) (w 0x3d43298b7712aa 0x11840ef8b0906da 0x34007825308be 0xc00280b3004e)) (q (w 0x1b2006c0070002 0xa1c68189450082 0x32007c005007a 0xbc3de400d8146) (w 0x1f1c144874f0f92 0x2cc000800d01da 0x19a006c003000e 0x140068055000a))) (q (q (w 0x2ca006c0070006 0x28c00682250012 0x33e420d800e8013 0x24c06b803701ee) (w 0x193457482870022 0xf402282010b56 0x89400380b30002 0x340018009000a)) (q (w 0x1422b80018146 0x1e13980008007 0x11a004c03d1655 0x14059801500e6) (w 0xd6a006c0010006 0x37c4f98693004a 0x2dc00d82d703c2 0x1934002803d1656)))) (q (q (w 0x400680450d16 0x312007c0070166 0x2c0a984b3057e 0x19d406886a91642) (w 0x66c0ef850f0426 0x1f143de87c70f92 0x38400e800f0e62 0x7fc36086eb0c5a)) (q (w 0x2cac05985a9008a 0x1c0068005007a 0x3442001c0030002 0x60c1b1869d0162) (w 0x1400182250012 0x5180010166 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h32 h55 h59 h61 h62 h75 h79 h95 h96 h97 h107 h108 h111 h123 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u76 := (R u107 (R u79 (R u75 Z545 75) 79) 107)
  have u73 := (R u107 (R u79 (R u75 Z551 75) 79) 107)
  have u67 := (R u107 (R u79 (R u75 Z556 75) 79) 107)
  have u91 := (R u107 (R u79 (R u75 Z557 75) 79) 107)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2539076 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4109,(R u1 Z12 1),(R u1 Z12 1)⟩,(R Z1234 u96 96),(R Z2300 u61 61),Z3434⟩,⟨(R u1 Z426 1),(R Z1496 u95 95),(R u34 (R u18 Z2560 18) 34),Z3735⟩,⟨(R u18 (R u1 Z836 1) 18),Z1866,Z2747,Z3884⟩,⟨Z1057,Z2027,(R Z2960 u123 123),Z4000⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4137,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1293 18),(R u62 Z2332 62),Z3524⟩,⟨Z637,(R (R Z1549 u96 96) u126 126),Z2632,Z3786⟩,⟨(R u82 Z912 82),(R Z1901 u97 97),(R Z2801 u126 126),Z3912⟩,⟨(R u18 Z1094 18),Z2053,Z3007,Z4020⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4156,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1343,(R Z2378 u126 126),Z3589⟩,⟨Z694,(R u34 Z1719 34),Z2671,Z3826⟩,⟨Z970,(R u98 Z1948 98),Z2872,(R Z3935 u76 76)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u107 Z2102 107),(R (R Z3123 u108 108) u128 128),(R Z4042 u91 91)⟩⟩,⟨⟨(R u79 Z346 79),(R u32 Z1413 32),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3637⟩,⟨Z788,(R (R Z1795 u67 67) u97 97),Z2710,Z3859⟩,⟨(R u82 Z1011 82),Z2000,(R Z2911 u128 128),Z3956⟩,⟨Z1192,(R Z2166 u108 108),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4124,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1242,Z2308,Z3456⟩,⟨(R (R (R Z506 u66 66) u73 73) u76 76),(R u32 Z1501 32),(R u98 (R u82 Z2586 82) 98),Z3756⟩,⟨(R u82 (R u65 Z862 65) 82),Z1877,Z2751,Z3896⟩,⟨Z1065,Z2031,Z2965,Z4005⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4142,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1306 18),(R u62 Z2343 62),Z3540⟩,⟨(R u79 Z646 79),(R u32 Z1620 32),(R Z2644 u123 123),Z3792⟩,⟨Z922,(R u34 Z1910 34),(R u127 Z2837 127),Z3916⟩,⟨(R u82 Z1109 82),Z2057,Z3071,Z4026⟩⟩,⟨⟨⟨Z310,Z4162,Z310,Z310⟩,(R (R (R Z1366 u11 11) u31 31) u59 59),(R u63 Z2385 63),Z3596⟩,⟨Z712,(R u98 Z1737 98),Z2680,Z3830⟩,⟨(R u18 Z981 18),Z1959,(R (R Z2881 u55 55) u64 64),Z3941⟩,⟨(R Z1176 u95 95),(R u34 Z2122 34),(R u127 Z3164 127),(R Z4046 u91 91)⟩⟩,⟨⟨Z369,Z1447,Z2488,Z3661⟩,⟨(R u32 Z793 32),(R u34 Z1802 34),(R (R Z2724 u55 55) u61 61),Z3868⟩,⟨Z1025,(R Z2009 u111 111),Z2922,Z3981⟩,⟨(R u32 Z1200 32),Z2236,Z3318,Z4085⟩⟩⟩,⟨⟨⟨⟨Z194,Z4128,Z194,Z194⟩,Z1254,(R Z2323 u111 111),Z3491⟩,⟨(R Z586 u11 11),(R u62 Z1507 62),Z2598,Z3761⟩,⟨(R u18 (R Z900 u2 2) 18),Z1886,(R u62 Z2761 62),(R Z3901 u91 91)⟩,⟨Z1072,Z2042,(R u62 Z2971 62),Z4009⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4146,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1322 82),Z2356,Z3553⟩,⟨Z653,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2652,Z3801⟩,⟨Z934,(R u34 Z1918 34),(R u127 Z2846 127),(R (R Z3923 u76 76) u91 91)⟩,⟨(R u82 Z1119 82),Z2064,(R (R Z3093 u59 59) u64 64),Z4030⟩⟩,⟨⟨Z329,(R u32 Z1399 32),Z2450,Z3616⟩,⟨Z720,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2691,Z3835⟩,⟨Z995,(R Z1982 u55 55),Z2892,Z3945⟩,⟨(R Z1181 u95 95),(R u34 Z2132 34),(R u62 Z3194 62),Z4053⟩⟩,⟨⟨Z395,(R (R Z1469 u31 31) u61 61),Z2513,Z3684⟩,⟨(R u32 Z797 32),(R u98 Z1826 98),Z2734,Z3876⟩,⟨Z1038,Z2014,(R (R Z2938 u59 59) u61 61),Z3985⟩,⟨Z1215,Z2242,Z3327,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z211 1),Z4133,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1285 u73 73) u91 91),(R Z2328 u111 111),Z3510⟩,⟨Z625,(R u62 (R u32 Z1516 32) 62),(R (R Z2620 u55 55) u59 59),Z3765⟩,⟨(R u82 Z906 82),Z1894,Z2776,Z3908⟩,⟨(R u18 Z1081 18),Z2046,Z2989,Z4013⟩⟩,⟨⟨⟨Z261,Z4150,Z261,Z261⟩,(R u82 Z1329 82),Z2364,Z3575⟩,⟨(R u79 Z660 79),(R u34 (R u1 Z1663 1) 34),Z2656,Z3808⟩,⟨Z950,(R u98 Z1937 98),(R u127 Z2852 127),(R Z3931 u76 76)⟩,⟨Z1130,(R Z2088 u43 43),(R (R Z3119 u123 123) u128 128),(R Z4036 u91 91)⟩⟩,⟨⟨Z336,(R u32 Z1406 32),(R Z2460 u64 64),Z3620⟩,⟨(R u79 (R u75 Z755 75) 79),(R Z1768 u43 43),Z2697,Z3848⟩,⟨(R u82 Z1000 82),Z1988,(R Z2906 u128 128),Z3952⟩,⟨(R u32 Z1187 32),(R u98 Z2152 98),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4058⟩⟩,⟨⟨Z402,Z1478,(R Z2539 u97 97),Z3703⟩,⟨Z818,(R u98 Z1838 98),Z2742,Z3880⟩,⟨Z1048,Z2020,Z2948,Z3994⟩,⟨(R Z1229 u96 96),Z2278,Z3337,Z4105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4110,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1235,(R Z2301 u61 61),Z3445⟩,⟨Z459,(R Z1497 u95 95),(R u34 (R u18 Z2561 18) 34),Z3738⟩,⟨(R u18 (R u1 Z838 1) 18),Z1868,Z2748,Z3885⟩,⟨Z1059,Z2028,(R Z2961 u123 123),Z4002⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4138,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1299 18),Z2333,Z3536⟩,⟨Z638,(R (R Z1550 u96 96) u126 126),Z2636,Z3787⟩,⟨(R u82 Z914 82),(R Z1903 u97 97),(R Z2804 u126 126),Z3913⟩,⟨(R u82 Z1103 82),Z2054,(R Z3012 u126 126),Z4022⟩⟩,⟨⟨⟨Z300,Z4158,Z300,Z300⟩,(R (R Z1362 u11 11) u31 31),(R Z2379 u126 126),Z3591⟩,⟨Z695,(R u34 (R Z1729 u2 2) 34),Z2673,Z3827⟩,⟨(R u18 Z971 18),(R u98 Z1949 98),Z2875,(R Z3936 u76 76)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2115 u73 73) u97 97),(R u127 Z3161 127),(R Z4043 u91 91)⟩⟩,⟨⟨(R Z349 u67 67),(R (R (R Z1441 u76 76) u91 91) u96 96),(R (R Z2485 u111 111) u128 128),Z3639⟩,⟨(R u32 Z789 32),Z1799,Z2719,Z3860⟩,⟨(R u82 Z1012 82),(R Z2005 u111 111),Z2912,Z3957⟩,⟨(R u32 Z1196 32),(R u107 (R u75 Z2211 75) 107),(R u127 Z3254 127),Z4063⟩⟩⟩,⟨⟨⟨⟨Z158,Z4125,Z158,Z158⟩,Z1247,Z2309,Z3458⟩,⟨(R (R (R Z507 u66 66) u73 73) u76 76),(R u32 Z1502 32),(R u98 (R u82 Z2587 82) 98),Z3758⟩,⟨(R u82 (R u65 Z864 65) 82),Z1880,Z2752,Z3898⟩,⟨Z1069,Z2039,(R u62 Z2966 62),Z4006⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4143,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1311,(R u62 Z2345 62),Z3542⟩,⟨(R u79 Z647 79),(R u32 Z1623 32),(R Z2645 u123 123),Z3794⟩,⟨Z924,(R u34 Z1911 34),(R u127 Z2840 127),(R Z3918 u76 76)⟩,⟨(R u82 Z1113 82),Z2059,Z3085,Z4027⟩⟩,⟨⟨⟨Z316,Z4163,Z316,Z316⟩,(R (R (R Z1367 u11 11) u31 31) u59 59),(R u63 Z2390 63),Z3613⟩,⟨Z713,(R u98 Z1739 98),Z2681,Z3831⟩,⟨(R u18 Z983 18),Z1971,(R (R Z2883 u55 55) u64 64),Z3942⟩,⟨(R Z1177 u95 95),(R u34 Z2125 34),(R u127 Z3165 127),(R Z4047 u91 91)⟩⟩,⟨⟨Z378,Z1452,Z2499,Z3665⟩,⟨(R u32 Z794 32),(R u34 Z1810 34),(R (R Z2726 u55 55) u61 61),Z3873⟩,⟨Z1027,(R Z2010 u111 111),(R (R Z2933 u59 59) u61 61),Z3982⟩,⟨(R u32 Z1202 32),Z2239,Z3320,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4129,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1259,(R Z2324 u111 111),Z3493⟩,⟨(R Z588 u11 11),(R u62 Z1510 62),(R (R Z2615 u55 55) u59 59),Z3762⟩,⟨(R u82 Z901 82),Z1887,(R u62 Z2762 62),Z3902⟩,⟨Z1074,Z2043,(R u62 Z2972 62),Z4010⟩⟩,⟨⟨⟨Z244,Z4147,Z244,Z244⟩,(R u82 Z1323 82),Z2357,Z3564⟩,⟨Z654,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2653,Z3803⟩,⟨Z935,(R u34 Z1922 34),(R u127 Z2847 127),(R Z3924 u76 76)⟩,⟨(R u82 Z1120 82),Z2070,(R (R Z3094 u59 59) u64 64),Z4031⟩⟩,⟨⟨Z330,(R u32 Z1400 32),(R Z2456 u64 64),Z3617⟩,⟨Z721,Z1746,Z2692,Z3837⟩,⟨(R u82 Z997 82),(R Z1983 u55 55),Z2897,Z3947⟩,⟨Z1182,(R u34 Z2134 34),(R u62 Z3195 62),Z4055⟩⟩,⟨⟨Z399,(R (R Z1470 u31 31) u61 61),Z2525,Z3686⟩,⟨(R u79 Z805 79),(R u98 Z1828 98),Z2735,Z3877⟩,⟨Z1043,Z2016,Z2944,Z3986⟩,⟨Z1218,Z2243,Z3328,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z212 1),Z4134,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1287 u73 73) u91 91),Z2329,Z3512⟩,⟨Z626,Z1532,Z2623,Z3773⟩,⟨(R u82 Z907 82),Z1898,Z2782,Z3909⟩,⟨(R u18 Z1087 18),Z2047,Z2994,Z4014⟩⟩,⟨⟨⟨Z276,Z4153,Z276,Z276⟩,(R u82 Z1331 82),Z2368,Z3577⟩,⟨Z664,(R u34 (R u1 Z1666 1) 34),Z2664,Z3809⟩,⟨(R (R Z964 u67 67) u91 91),(R u98 Z1938 98),Z2855,(R Z3932 u76 76)⟩,⟨Z1141,(R u107 Z2091 107),(R (R (R Z3120 u108 108) u123 123) u128 128),(R Z4038 u91 91)⟩⟩,⟨⟨(R u79 Z340 79),(R u32 Z1407 32),(R Z2461 u64 64),Z3632⟩,⟨(R u79 (R u75 Z761 75) 79),(R u107 Z1777 107),Z2699,Z3849⟩,⟨(R u82 Z1007 82),Z1990,(R Z2907 u128 128),Z3953⟩,⟨Z1188,(R u98 Z2160 98),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4059⟩⟩,⟨⟨Z405,Z1482,Z2541,Z3706⟩,⟨(R (R Z829 u76 76) u96 96),(R u98 Z1841 98),Z2743,Z3881⟩,⟨Z1051,Z2021,Z2955,Z3997⟩,⟨(R Z1230 u96 96),Z2281,Z3339,Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4111,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1236,(R Z2302 u61 61),Z3447⟩,⟨Z460,(R Z1499 u95 95),(R u98 (R u82 Z2577 82) 98),Z3739⟩,⟨(R u18 (R u1 Z840 1) 18),Z1874,Z2749,Z3886⟩,⟨Z1063,Z2029,(R Z2962 u123 123),Z4003⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4139,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1302 18),(R u62 Z2339 62),Z3538⟩,⟨(R Z639 u15 15),(R (R Z1552 u96 96) u126 126),(R Z2641 u123 123),Z3789⟩,⟨(R u82 (R Z916 u66 66) 82),Z1905,(R Z2805 u126 126),Z3914⟩,⟨(R u82 Z1107 82),Z2055,(R Z3016 u126 126),Z4024⟩⟩,⟨⟨⟨Z306,Z4159,Z306,Z306⟩,(R (R Z1363 u31 31) u59 59),(R Z2380 u126 126),Z3593⟩,⟨Z701,(R u98 Z1735 98),Z2678,Z3828⟩,⟨(R u18 Z972 18),(R u98 Z1950 98),Z2878,(R Z3937 u76 76)⟩,⟨Z1156,Z2117,(R u127 Z3162 127),(R Z4044 u91 91)⟩⟩,⟨⟨Z357,(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3641⟩,⟨Z790,(R u34 Z1800 34),(R (R Z2721 u55 55) u61 61),Z3861⟩,⟨Z1021,(R Z2006 u111 111),Z2920,Z3958⟩,⟨(R u32 Z1197 32),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),Z4079⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),Z4126,(R (R (R Z189 u66 66) u67 67) u76 76),(R (R (R Z189 u66 66) u67 67) u76 76)⟩,Z1248,Z2320,Z3488⟩,⟨(R (R (R Z509 u66 66) u73 73) u76 76),(R u32 Z1503 32),Z2594,Z3759⟩,⟨(R u82 (R u65 Z866 65) 82),Z1881,Z2753,Z3899⟩,⟨Z1070,Z2040,Z2968,Z4007⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4144,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1316 82),(R u62 Z2348 62),Z3543⟩,⟨(R u79 Z648 79),(R u32 (R Z1627 u31 31) 32),(R Z2646 u123 123),Z3799⟩,⟨Z925,(R u34 Z1916 34),(R u127 Z2841 127),(R Z3921 u76 76)⟩,⟨(R u82 Z1114 82),Z2060,Z3091,Z4028⟩⟩,⟨⟨⟨Z319,Z4165,Z319,Z319⟩,Z1394,(R u63 Z2396 63),Z3614⟩,⟨Z717,(R u98 Z1740 98),Z2682,Z3832⟩,⟨(R u18 Z985 18),(R Z1979 u55 55),(R (R Z2884 u55 55) u64 64),Z3943⟩,⟨(R Z1179 u95 95),(R u34 Z2128 34),(R u127 Z3166 127),(R Z4048 u91 91)⟩⟩,⟨⟨Z389,Z1455,Z2511,Z3668⟩,⟨Z795,(R u34 Z1811 34),Z2727,Z3874⟩,⟨Z1032,Z2011,(R (R Z2934 u59 59) u61 61),(R Z3983 u91 91)⟩,⟨Z1205,Z2240,Z3321,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),Z4130,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1268,(R Z2325 u111 111),Z3495⟩,⟨Z618,(R u62 (R u32 Z1513 32) 62),(R (R Z2616 u55 55) u59 59),Z3763⟩,⟨(R u82 Z902 82),Z1892,(R u62 Z2767 62),Z3904⟩,⟨Z1076,Z2044,(R u62 Z2977 62),Z4011⟩⟩,⟨⟨⟨Z247,Z4148,Z247,Z247⟩,(R u82 Z1325 82),Z2359,Z3572⟩,⟨(R u79 Z658 79),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2654,Z3805⟩,⟨Z936,(R u98 Z1932 98),(R u127 Z2849 127),(R Z3928 u76 76)⟩,⟨(R u82 Z1121 82),Z2083,(R (R Z3096 u59 59) u64 64),Z4032⟩⟩,⟨⟨(R u79 Z334 79),(R u32 Z1401 32),(R Z2458 u64 64),Z3618⟩,⟨Z722,Z1752,Z2693,Z3841⟩,⟨(R u82 Z998 82),(R Z1984 u55 55),Z2898,Z3949⟩,⟨(R u32 Z1184 32),(R u98 Z2148 98),(R u62 Z3196 62),Z4056⟩⟩,⟨⟨Z400,(R (R Z1471 u31 31) u61 61),(R Z2537 u97 97),Z3688⟩,⟨(R u79 Z807 79),(R u98 Z1829 98),Z2738,Z3878⟩,⟨Z1044,Z2017,Z2946,Z3991⟩,⟨Z1224,(R Z2247 u43 43),Z3333,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z213 1),Z4135,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1288,Z2330,Z3517⟩,⟨Z627,Z1534,Z2626,Z3774⟩,⟨(R u82 Z909 82),(R Z1899 u97 97),Z2783,Z3910⟩,⟨(R u18 Z1088 18),Z2051,Z2995,(R Z4017 u91 91)⟩⟩,⟨⟨⟨Z277,Z4154,Z277,Z277⟩,(R u82 Z1332 82),Z2370,Z3578⟩,⟨(R Z669 u73 73),(R u34 (R u1 Z1668 1) 34),Z2665,Z3816⟩,⟨(R (R Z967 u67 67) u91 91),(R u98 Z1942 98),Z2859,(R Z3933 u76 76)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u107 Z2093 107),(R (R Z3121 u108 108) u123 123),(R Z4040 u91 91)⟩⟩,⟨⟨(R u79 Z341 79),(R u32 Z1411 32),Z2476,Z3633⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u107 Z1780 107),Z2700,Z3854⟩,⟨(R u82 Z1009 82),Z1991,(R Z2909 u128 128),Z3954⟩,⟨(R u32 Z1190 32),(R u98 Z2161 98),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4060⟩⟩,⟨⟨(R u1 Z423 1),(R Z1494 u95 95),(R u34 (R u18 Z2551 18) 34),Z3726⟩,⟨Z830,Z1852,Z2745,Z3882⟩,⟨Z1052,Z2025,Z2958,Z3998⟩,⟨(R Z1232 u96 96),(R Z2297 u61 61),Z3341,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),Z4112,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97)⟩,Z1239,Z2307,Z3452⟩,⟨Z471,Z1500,(R u98 (R u82 Z2583 82) 98),Z3741⟩,⟨(R u82 (R u65 Z859 65) 82),Z1875,Z2750,(R Z3895 u76 76)⟩,⟨Z1064,Z2030,(R Z2964 u123 123),Z4004⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4141,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1303 18),(R u62 Z2341 62),Z3539⟩,⟨(R Z640 u15 15),(R u32 Z1617 32),(R Z2642 u123 123),Z3791⟩,⟨Z917,(R u34 Z1906 34),(R u127 Z2834 127),Z3915⟩,⟨(R u82 Z1108 82),Z2056,(R Z3017 u126 126),Z4025⟩⟩,⟨⟨⟨Z307,Z4160,Z307,Z307⟩,(R (R (R Z1364 u11 11) u31 31) u59 59),(R Z2381 u126 126),Z3595⟩,⟨Z707,(R u98 Z1736 98),Z2679,Z3829⟩,⟨(R u18 Z974 18),Z1958,(R (R Z2880 u55 55) u64 64),(R Z3938 u76 76)⟩,⟨Z1158,(R u34 Z2119 34),(R u127 Z3163 127),(R Z4045 u91 91)⟩⟩,⟨⟨Z362,(R (R (R Z1445 u76 76) u91 91) u96 96),(R (R Z2487 u108 108) u128 128),Z3644⟩,⟨(R u32 Z791 32),(R u34 Z1801 34),(R (R Z2722 u55 55) u61 61),Z3866⟩,⟨Z1023,(R Z2008 u111 111),Z2921,Z3959⟩,⟨(R u32 Z1199 32),Z2235,Z3317,Z4083⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),Z4127,(R (R (R Z191 u66 66) u67 67) u76 76),(R (R (R Z191 u66 66) u67 67) u76 76)⟩,Z1251,Z2322,Z3489⟩,⟨Z585,(R u62 (R u32 Z1504 32) 62),Z2597,Z3760⟩,⟨(R u18 Z894 18),Z1882,(R u62 Z2755 62),Z3900⟩,⟨Z1071,Z2041,Z2969,Z4008⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4145,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1319 82),(R u62 Z2349 62),Z3546⟩,⟨Z652,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2647,Z3800⟩,⟨Z926,(R u34 Z1917 34),(R u127 Z2843 127),(R Z3922 u76 76)⟩,⟨(R u82 Z1115 82),Z2063,(R (R Z3092 u59 59) u64 64),Z4029⟩⟩,⟨⟨(R u79 Z328 79),(R u32 Z1395 32),Z2435,Z3615⟩,⟨Z719,(R u98 Z1742 98),Z2690,Z3833⟩,⟨(R u18 Z986 18),(R Z1981 u55 55),Z2891,(R Z3944 u91 91)⟩,⟨(R Z1180 u95 95),(R u34 Z2131 34),(R Z3175 u126 126),Z4051⟩⟩,⟨⟨Z394,Z1464,Z2512,Z3680⟩,⟨(R u32 Z796 32),(R u34 Z1813 34),Z2731,Z3875⟩,⟨Z1037,Z2013,(R (R Z2935 u59 59) u61 61),(R Z3984 u91 91)⟩,⟨Z1212,Z2241,Z3325,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),Z4131,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1282 u73 73) u91 91),(R Z2326 u111 111),Z3496⟩,⟨Z624,(R u62 (R u32 Z1515 32) 62),(R (R Z2619 u55 55) u59 59),Z3764⟩,⟨(R u82 Z903 82),Z1893,(R u62 Z2768 62),Z3906⟩,⟨(R u18 Z1077 18),Z2045,(R u62 Z2978 62),Z4012⟩⟩,⟨⟨⟨Z249,Z4149,Z249,Z249⟩,(R u82 Z1328 82),Z2362,Z3574⟩,⟨(R u79 Z659 79),(R (R u32 Z1632 32) u64 64),Z2655,Z3806⟩,⟨Z937,(R u98 Z1936 98),(R u127 Z2850 127),(R Z3930 u76 76)⟩,⟨Z1129,(R Z2086 u43 43),(R (R (R Z3118 u108 108) u123 123) u128 128),(R Z4034 u91 91)⟩⟩,⟨⟨(R u79 Z335 79),Z1404,(R Z2459 u64 64),Z3619⟩,⟨(R u79 (R u75 Z751 75) 79),Z1765,Z2696,Z3847⟩,⟨(R u82 Z999 82),Z1985,Z2904,Z3951⟩,⟨Z1185,(R u98 Z2151 98),(R u62 Z3197 62),Z4057⟩⟩,⟨⟨Z401,(R (R Z1473 u31 31) u61 61),(R Z2538 u97 97),Z3697⟩,⟨(R u79 Z812 79),(R u98 Z1837 98),Z2739,Z3879⟩,⟨Z1046,Z2019,Z2947,Z3993⟩,⟨Z1227,Z2276,Z3335,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),Z4136,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1290 18),Z2331,Z3521⟩,⟨Z628,(R (R Z1548 u96 96) u126 126),Z2630,Z3784⟩,⟨(R u82 Z910 82),(R Z1900 u97 97),Z2795,Z3911⟩,⟨(R u18 Z1089 18),Z2052,Z3001,Z4018⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4155,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1337,(R Z2376 u126 126),Z3579⟩,⟨Z671,(R u34 (R u1 Z1669 1) 34),Z2670,Z3823⟩,⟨(R (R Z969 u67 67) u91 91),(R u98 Z1943 98),Z2871,(R Z3934 u76 76)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2096,(R (R (R Z3122 u108 108) u123 123) u128 128),(R Z4041 u91 91)⟩⟩,⟨⟨Z342,(R u32 Z1412 32),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3635⟩,⟨Z777,(R u107 Z1789 107),Z2707,Z3858⟩,⟨(R u82 Z1010 82),Z1994,(R Z2910 u128 128),Z3955⟩,⟨(R u32 Z1191 32),(R u98 Z2163 98),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4061⟩⟩,⟨⟨(R u1 Z424 1),(R Z1495 u95 95),(R u34 (R u18 Z2557 18) 34),Z3733⟩,⟨(R u18 (R u1 Z833 1) 18),Z1860,Z2746,Z3883⟩,⟨Z1053,Z2026,(R Z2959 u123 123),Z3999⟩,⟨(R Z1233 u96 96),(R Z2299 u61 61),Z3397,Z4108⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
