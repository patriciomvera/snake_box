import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s2569657 : Store4 := (node (node (node (node (node (lf 155659) (lf 62126769446959) (lf 136903761928345) (lf 3178821)) (node (lf 79724190736521) (lf 12953526455) (lf 13282160193960349040712) (lf 3219847)) (node (lf 119307817394313) (lf 811075) (lf 63228563054643) (lf 105564793733166)) (node (lf 10846928735012479320070) (lf 6510223437) (lf 3285391) (lf 16912449637))) (node (node (lf 10134610055) (lf 1466419) (lf 122060556288154) (lf 3342675)) (node (lf 3422740499) (lf 3959775259) (lf 15906660523) (lf 117657408552976)) (node (lf 102814874558603) (lf 127007083520135) (lf 112434676543674628493180980) (lf 126456051843126)) (node (lf 1908903) (lf 63227757764691) (lf 3391773) (lf 1908903))) (node (node (lf 1138699) (lf 7852171315) (lf 139103053652125) (lf 3162467)) (node (lf 1237015) (lf 33539064438813) (lf 16175177933) (lf 126454038577176)) (node (lf 103914386186389) (lf 14027399305) (lf 136904835801273) (lf 117660629778496)) (node (lf 11745452171) (lf 7852433429) (lf 3162411) (lf 11745452171))) (node (node (lf 7453250302387237781643) (lf 828762948696850582) (lf 958565) (lf 3457393)) (node (lf 118209782145171) (lf 35738222010417) (lf 1657386792527724592) (lf 133051376877596)) (node (lf 19193348118) (lf 14832738507) (lf 68727329235005) (lf 14362124374)) (node (lf 166029477404714) (lf 122610110882003) (lf 3473719) (lf 166029477404714)))) (node (node (node (lf 1204359) (lf 62126769446929) (lf 14967087315) (lf 3293509)) (node (lf 114909770817677) (lf 16711622839) (lf 132506789404873) (lf 3375485)) (node (lf 7969822186296669536392) (lf 1745097) (lf 134706483585203) (lf 11677769774)) (node (lf 11745419399) (lf 6510223377) (lf 3449251) (lf 138553901154406))) (node (node (lf 13355901063) (lf 63225610002451) (lf 68725987057749) (lf 3490135)) (node (lf 14161191059) (lf 103916399583387) (lf 16040681643) (lf 131951059927056)) (node (lf 12550627467) (lf 1646665) (lf 139104933028053) (lf 138550679928886)) (node (lf 1515657) (lf 16309199059) (lf 3473695) (lf 1515657))) (node (node (lf 5033385995) (lf 7852171285) (lf 193520556802128) (lf 3424615)) (node (lf 5838675991) (lf 68723839311917) (lf 1974511) (lf 138548666662936)) (node (lf 121508719730837) (lf 1663051) (lf 136904768684216) (lf 131954281152576)) (node (lf 4094009387) (lf 14832836821) (lf 3408175) (lf 4094009387))) (node (node (lf 112710479126669) (lf 100617260679318) (lf 1612345848116297766) (lf 3359091)) (node (lf 963870385950048390) (lf 175926222979120) (lf 1085498367919587504) (lf 12214255651)) (node (lf 106113677861009) (lf 15906513101) (lf 139104664395965) (lf 136353804124246)) (node (lf 96218744414351) (lf 122609976631495) (lf 3277113) (lf 96218744414351)))) (node (node (node (lf 1543577607) (lf 106114751783057) (lf 14832787611) (lf 3342667)) (node (lf 7674638247921714299016) (lf 136902151184537) (lf 136905372803273) (lf 83572547584016)) (node (lf 1946378259) (lf 5839069255) (lf 134156727763122) (lf 136351119769646)) (node (lf 15503515783) (lf 62128917192721) (lf 3383707) (lf 136355683172466))) (node (node (lf 84122371432583) (lf 133602945163411) (lf 68725987057693) (lf 3318163)) (node (lf 12013756563) (lf 103366643761306) (lf 130857723052202) (lf 85772107743256)) (node (lf 51129237069837) (lf 5436416009) (lf 2039929) (lf 12483035194)) (node (lf 1400875) (lf 133605092909203) (lf 3195173) (lf 1400875))) (node (node (lf 11476770955) (lf 31339772698647) (lf 193520556802128) (lf 3211625)) (node (lf 3691175943) (lf 139101174472891) (lf 1958063) (lf 102265050841116)) (node (lf 8117414157133615939732) (lf 1679437) (lf 207816020082746) (lf 14362001475)) (node (lf 7315267629) (lf 14832803989) (lf 3522863) (lf 7315267629))) (node (node (lf 96216999387271) (lf 66524279136309) (lf 1071984270166999238) (lf 3252619)) (node (lf 84122774184073) (lf 869298094524989600) (lf 1990771) (lf 786467)) (node (lf 105563922038928) (lf 15906480269) (lf 139104597278908) (lf 16107044960)) (node (lf 1071953480082866318) (lf 999917878962077846) (lf 3350935) (lf 1071953480082866318)))) (node (node (node (lf 4765048839) (lf 16174817457) (lf 14966939803) (lf 3490127)) (node (lf 1204243) (lf 4094124075) (lf 16040960227) (lf 100065222246416)) (node (lf 3959644171) (lf 6912794631) (lf 66528306159701) (lf 12214362166)) (node (lf 127005875298439) (lf 114912656949392) (lf 3522833) (lf 127005875298439))) (node (node (lf 10268844169) (lf 133053122240658) (lf 16980353229) (lf 3473761)) (node (lf 86321931657363) (lf 35738222026805) (lf 68727060930637) (lf 105563317338136)) (node (lf 10478164998020038606860) (lf 15638012103) (lf 206716307144760) (lf 133053390143546)) (node (lf 10994466657705893576714) (lf 6241820755) (lf 3326245) (lf 10994466657705893576714))) (node (node (lf 13624270987) (lf 1396146124410372118) (lf 16242229475) (lf 3342701)) (node (lf 118207768879251) (lf 138551351550138) (lf 62129454063665) (lf 10469769244)) (node (lf 19193348118) (lf 7315529805) (lf 8389501021) (lf 16241279043)) (node (lf 90673421238059478307651596) (lf 188022327492678) (lf 3326259) (lf 90673421238059478307651596))) (node (node (lf 95667109314694) (lf 35737953542169) (lf 1071983720075411622) (lf 3473785)) (node (lf 119307817394327) (lf 106115221553312) (lf 64329148424243) (lf 16643981347)) (node (lf 811043) (lf 22415016010) (lf 1949918) (lf 15435874405)) (node (lf 35737416622125) (lf 136903762043081) (lf 3473729) (lf 35737416622125))))) (node (node (node (node (lf 286739) (lf 62125695688721) (lf 1117012018962530504) (lf 3195205)) (node (lf 114908697059469) (lf 106115288719513) (lf 13282196222757368004680) (lf 3277179)) (node (lf 6789122479188201341064) (lf 696397) (lf 13651113095330339110962) (lf 11677491246)) (node (lf 10847144907794593103878) (lf 7583965261) (lf 3293443) (lf 131956831289446))) (node (node (lf 11208351879) (lf 63225610018867) (lf 120960373571738) (lf 3359063)) (node (lf 5570224147) (lf 11584825526706189451290) (lf 15906463915) (lf 9664462864)) (node (lf 10537361547) (lf 127008023044231) (lf 139104933028083) (lf 131953610063926)) (node (lf 1515697) (lf 12470512450370236071954) (lf 3359007) (lf 1515697))) (node (node (lf 1812045835) (lf 4094107701) (lf 1135028616360984732) (lf 3260771)) (node (lf 1677910035) (lf 35738221977629) (lf 16980484301) (lf 131951596797976)) (node (lf 103914386186381) (lf 15638143177) (lf 136905574121688) (lf 12885688384)) (node (lf 12550758539) (lf 14564368595) (lf 3309867) (lf 12550758539))) (node (node (lf 1155085) (lf 101167352135846) (lf 1892455) (lf 3482023)) (node (lf 118209782145159) (lf 1441187618913452080) (lf 1657386792259289136) (lf 136349911810076)) (node (lf 88521223381137) (lf 15906480331) (lf 14020088509751603462204) (lf 126458199326806)) (node (lf 166029477404710) (lf 119311441748167) (lf 3506487) (lf 166029477404710)))) (node (node (node (lf 1204363) (lf 12953460911) (lf 14967087307) (lf 3342661)) (node (lf 114910844559501) (lf 136901614297241) (lf 16175145191) (lf 3391869)) (node (lf 7969822190145161576584) (lf 1745101) (lf 133605898215603) (lf 126455514972206)) (node (lf 15503581351) (lf 7583965201) (lf 3482023) (lf 133057014022256))) (node (node (lf 13356032135) (lf 92487031319405306755432466) (lf 53332555767837) (lf 3539287)) (node (lf 10403111059) (lf 102816351084699) (lf 15235375275) (lf 133050571571216)) (node (lf 837755303000948874) (lf 5436416071) (lf 136355885498580) (lf 105565599039546)) (node (lf 1908921) (lf 14295916691) (lf 3490079) (lf 1908921))) (node (node (lf 5033517067) (lf 93091568025198314593337364) (lf 23623114844) (lf 3457383)) (node (lf 47832447000599) (lf 68723839311901) (lf 16175194343) (lf 10469269532)) (node (lf 121508719730829) (lf 1486229663507824650) (lf 1024115) (lf 133053792796736)) (node (lf 3020251149) (lf 16443449557) (lf 3440943) (lf 3020251149))) (node (node (lf 112159850864778) (lf 1515577) (lf 1612345848116068390) (lf 3277173)) (node (lf 1253401) (lf 106115557171361) (lf 8892402629997261095088) (lf 12482723875)) (node (lf 88521156264080) (lf 14027432077) (lf 139104127525053) (lf 138552827412566)) (node (lf 792729753094504590) (lf 118211661586583) (lf 3359035) (lf 792729753094504590)))) (node (node (node (lf 2617319431) (lf 132504104607919) (lf 14832722075) (lf 3359055)) (node (lf 7674638256168252850316) (lf 16711622809) (lf 16712081641) (lf 85771570872336)) (node (lf 1946378251) (lf 6912811079) (lf 133605831098546) (lf 138550143057966)) (node (lf 100617059360903) (lf 132505178579089) (lf 3178761) (lf 138554706460786))) (node (node (lf 9731907719) (lf 133603213598867) (lf 12839492372788570325020) (lf 3375457)) (node (lf 14161240211) (lf 846779546229620890) (lf 129757540335786) (lf 95667712540696)) (node (lf 51131384569883) (lf 7047028745) (lf 66528306077753) (lf 12483076154)) (node (lf 32438747504683) (lf 16309182611) (lf 3227941) (lf 32438747504683))) (node (node (lf 13624254603) (lf 1396146674501828646) (lf 1859683) (lf 3309929)) (node (lf 5838659591) (lf 139100906021021) (lf 16040911023) (lf 105563585773596)) (node (lf 8117414157133615939724) (lf 5436448843) (lf 2072701) (lf 786499)) (node (lf 4094009357) (lf 16443416725) (lf 3162419) (lf 4094009357))) (node (node (lf 79174434898054) (lf 35737953558553) (lf 1071984270166999206) (lf 3375481)) (node (lf 101715094462613) (lf 106115490054320) (lf 7852679267) (lf 15435874339)) (node (lf 319523) (lf 8707854109071898132620) (lf 139104060407996) (lf 16241279072)) (node (lf 1071953480082833550) (lf 999917328870719638) (lf 3375425) (lf 1071953480082833550)))) (node (node (node (lf 10134560903) (lf 16174686353) (lf 14161633435) (lf 3539279)) (node (lf 1812111379) (lf 4094124059) (lf 16040960203) (lf 102264245534736)) (node (lf 10404224881745549475850) (lf 98531217821732469624815622) (lf 66528306159669) (lf 117659958689846)) (node (lf 1450151) (lf 131955422757008) (lf 3424537) (lf 1450151))) (node (node (lf 110511187435657) (lf 133053390676114) (lf 14832738461) (lf 3490145)) (node (lf 117108525703317) (lf 35738222026797) (lf 68727060930605) (lf 10201096216)) (node (lf 103914654638235) (lf 13490512009) (lf 206716307046456) (lf 136351925076026)) (node (lf 10994520700901422022666) (lf 7852433491) (lf 3162407) (lf 10994520700901422022666))) (node (node (lf 11476885643) (lf 101717107957927) (lf 827491) (lf 3285391)) (node (lf 100615582834823) (lf 138551150198940) (lf 1657386792527921232) (lf 10469810204)) (node (lf 19193348118) (lf 7315628109) (lf 8389500989) (lf 16643981379)) (node (lf 1433647) (lf 188022327492630) (lf 3375413) (lf 1433647))) (node (node (lf 1187857) (lf 66524816023605) (lf 1908841) (lf 3506553)) (node (lf 101715094462601) (lf 581699) (lf 7718330451) (lf 16912449571)) (node (lf 1315106070263595042) (lf 22415016006) (lf 3162371) (lf 16107044965)) (node (lf 26941189365777) (lf 119311441666201) (lf 3506497) (lf 26941189365777))))) (node (node (node (node (lf 9518817198302440800262) (lf 35737416605713) (lf 977398781112287384) (lf 3227973)) (node (lf 114909770817679) (lf 136902151184567) (lf 13282196226605860028488) (lf 3309947)) (node (lf 7969714099905612644488) (lf 11953940565911115726914) (lf 134706483716307) (lf 117659421818926)) (node (lf 10847144912192639614982) (lf 6510223433) (lf 3326211) (lf 133056342933606))) (node (node (lf 13355835527) (lf 32439284424723) (lf 122059885199514) (lf 3424599)) (node (lf 5570453523) (lf 103916399648939) (lf 16040878283) (lf 9664503824)) (node (lf 12550643867) (lf 117661167575174) (lf 136905641320661) (lf 133053121708086)) (node (lf 1450121) (lf 14430150867) (lf 3408159) (lf 1450121))) (node (node (lf 2885787659) (lf 7852204085) (lf 1827031) (lf 3342691)) (node (lf 1677910023) (lf 68723839311925) (lf 139104396091597) (lf 133051108442136)) (node (lf 121508719763613) (lf 14564270217) (lf 136905574121656) (lf 12885729344)) (node (lf 102266259726474) (lf 14832804051) (lf 3375405) (lf 102266259726474))) (node (node (lf 86321394720907) (lf 101167352135830) (lf 57731273252903) (lf 3506545)) (node (lf 819738705199775878) (lf 175926223011896) (lf 132507057856721) (lf 138548935098396)) (node (lf 106113677893785) (lf 13758980237) (lf 139104664527069) (lf 131955757547606)) (node (lf 166029410254886) (lf 122610110881943) (lf 3522871) (lf 166029410254886)))) (node (node (node (lf 9799024774) (lf 11879702673) (lf 14967087259) (lf 3342663)) (node (lf 6493974569610265067656) (lf 12953526425) (lf 136904835915977) (lf 3416479)) (node (lf 7969822190145161560200) (lf 14228750536) (lf 134156727894226) (lf 131953073193006)) (node (lf 12282290311) (lf 62128917192781) (lf 3514795) (lf 136355548954736))) (node (node (lf 7305658333200028598407) (lf 102816619585683) (lf 68725987057741) (lf 3244381)) (node (lf 12013723795) (lf 103366643826858) (lf 130857723248842) (lf 136349106503696)) (node (lf 1286173) (lf 7047028807) (lf 138554908754132) (lf 12482797626)) (node (lf 1908873) (lf 16309215443) (lf 3522847) (lf 1908873))) (node (node (lf 9597722763) (lf 1499191) (lf 193520556802128) (lf 3506535)) (node (lf 3691175955) (lf 95509714816837451367415836) (lf 16175194287) (lf 95667980976156)) (node (lf 6936696433977169445004) (lf 1679563) (lf 1024059) (lf 136352327729216)) (node (lf 7315234859) (lf 14564368533) (lf 3457327) (lf 7315234859))) (node (node (lf 112160656171146) (lf 35737953558581) (lf 1612345298024710182) (lf 3309941)) (node (lf 1261038683667218452) (lf 106115557105825) (lf 1085498367919390896) (lf 12885426211)) (node (lf 105563922071704) (lf 15906611405) (lf 139104597410012) (lf 827488)) (node (lf 1071953480082866342) (lf 999917878962176198) (lf 3391803) (lf 1071953480082866342)))) (node (node (node (lf 2617434119) (lf 132503030849681) (lf 14967005387) (lf 3440975)) (node (lf 7674638256168252850312) (lf 1531963) (lf 16175145161) (lf 9663963152)) (node (lf 3959660571) (lf 6912925767) (lf 2007157) (lf 102266795671606)) (node (lf 127005875364007) (lf 132505178546321) (lf 3457297) (lf 138555109113976))) (node (node (lf 110510650499207) (lf 102266796662930) (lf 16980353237) (lf 3408225)) (node (lf 14161436819) (lf 102816283967642) (lf 130857051963562) (lf 100065759117336)) (node (lf 51131384569877) (lf 14027399367) (lf 206716307144808) (lf 126456320278586)) (node (lf 25841543503883) (lf 1089988771796639890) (lf 3260709) (lf 25841543503883))) (node (node (lf 10403045515) (lf 1396146674501828630) (lf 13060808269526108487714) (lf 3342697)) (node (lf 5838921751) (lf 139101174472861) (lf 1974385) (lf 10469531676)) (node (lf 8117414155484147122316) (lf 7315497035) (lf 8389566557) (lf 15435874371)) (node (lf 7315365933) (lf 9003002018649834406036) (lf 3277107) (lf 7315365933))) (node (node (lf 95667176464522) (lf 66524816023607) (lf 8781695141208057757862) (lf 3424633)) (node (lf 119307280507029) (lf 106115490054304) (lf 7852679251) (lf 16107044899)) (node (lf 352291) (lf 5436432455) (lf 1139544861982818492) (lf 16643981408)) (node (lf 1071952929991475342) (lf 136903762043093) (lf 3408193) (lf 1071952929991475342)))) (node (node (node (lf 11208302727) (lf 132504104607889) (lf 122060556353738) (lf 3162451)) (node (lf 3422724115) (lf 3959840811) (lf 16040960171) (lf 105562780467216)) (node (lf 102814874558611) (lf 127008023060679) (lf 68727597867093) (lf 12214599734)) (node (lf 1515687) (lf 131955422724240) (lf 3522841) (lf 1515687))) (node (node (lf 13490069641) (lf 3825639475) (lf 16980353181) (lf 3514795)) (node (lf 116558434312338) (lf 35738222026781) (lf 13429788191944442740780) (lf 117657945423896)) (node (lf 121506840682651) (lf 14564335817) (lf 136905641238745) (lf 138550948364346)) (node (lf 102816082649227) (lf 7852499029) (lf 3211559) (lf 102816082649227))) (node (node (lf 13624369291) (lf 101717107957911) (lf 860261) (lf 3375473)) (node (lf 118207768879239) (lf 138551351550108) (lf 1657386792527921200) (lf 126454307012636)) (node (lf 2342938) (lf 7315496973) (lf 8389369917) (lf 16912449603)) (node (lf 1360113478899417126) (lf 188022327394326) (lf 3359031) (lf 1360113478899417126))) (node (node (lf 1225023082331250700) (lf 66524816023577) (lf 66528037642343) (lf 3539321)) (node (lf 119307280490633) (lf 614467) (lf 7718330419) (lf 100067235512366)) (node (lf 1368103) (lf 22414966854) (lf 3187075) (lf 16241279077)) (node (lf 62125695688749) (lf 136903762043033) (lf 3522881) (lf 62125695688749))))) (node (node (node (node (lf 1138823) (lf 62126769446957) (lf 1117012018828214424) (lf 3260741)) (node (lf 97317584773261) (lf 12416639129) (lf 136905372803303) (lf 3342715)) (node (lf 7969822190145161576596) (lf 1679561) (lf 134706483716275) (lf 11677728814)) (node (lf 12282355879) (lf 7584096337) (lf 3350935) (lf 136354877866086))) (node (node (lf 11208417415) (lf 63225878470707) (lf 1810525) (lf 3473751)) (node (lf 12013707411) (lf 103916399648923) (lf 16040878251) (lf 126453501706256)) (node (lf 12550627475) (lf 126457260597382) (lf 139104664576213) (lf 136351656640566)) (node (lf 1908913) (lf 133605092925651) (lf 3440927) (lf 1908913))) (node (node (lf 2885902347) (lf 7852236853) (lf 193520556802128) (lf 3359079)) (node (lf 3691192343) (lf 35738221912093) (lf 138554573168844) (lf 136349643374616)) (node (lf 121506572181645) (lf 8560262142083443769480) (lf 136905573990584) (lf 126456722931776)) (node (lf 3288703019) (lf 16443416787) (lf 3359023) (lf 3288703019))) (node (node (lf 112710479093899) (lf 101167352037526) (lf 1612345848116297798) (lf 3539313)) (node (lf 963853893275631750) (lf 175926223011888) (lf 1085498367919587536) (lf 11677319203)) (node (lf 106113677893777) (lf 14832771277) (lf 139104664527037) (lf 133055269191766)) (node (lf 97318524477583) (lf 119311441649815) (lf 3211577) (lf 97318524477583)))) (node (node (node (lf 1105927) (lf 16174686383) (lf 14832787659) (lf 3244363)) (node (lf 7674566190327676371080) (lf 16711688377) (lf 16712016103) (lf 3383707)) (node (lf 1269787) (lf 1630279) (lf 134156727894194) (lf 133052584837166)) (node (lf 15503646887) (lf 62128917192777) (lf 3547567) (lf 138554572243056))) (node (node (lf 1188989885655097350) (lf 133603213631667) (lf 53332555702301) (lf 3293533)) (node (lf 14161207443) (lf 103366643826842) (lf 130857723248810) (lf 138548129792016)) (node (lf 33537051025421) (lf 7047094345) (lf 138555110105300) (lf 117660227125306)) (node (lf 1044936280432230536) (lf 14430134419) (lf 3178789) (lf 1044936280432230536))) (node (node (lf 10403029131) (lf 31339772796951) (lf 23623114832) (lf 3539303)) (node (lf 5838659603) (lf 106115557187741) (lf 1958119) (lf 100066027552796)) (node (lf 8117288054694580748428) (lf 1663115) (lf 942139) (lf 138551351017536)) (node (lf 4094042157) (lf 16443482325) (lf 3506479) (lf 4094042157))) (node (node (lf 96216999387275) (lf 31339772813337) (lf 131407143526567) (lf 3342709)) (node (lf 1261038683667218440) (lf 106115288670369) (lf 1085498367650955440) (lf 14362001443)) (node (lf 105563922071696) (lf 14832738445) (lf 139104597409980) (lf 15435874400)) (node (lf 8781442908838841073806) (lf 999917878962176150) (lf 3277117) (lf 8781442908838841073806)))) (node (node (node (lf 4764917767) (lf 12953460881) (lf 14967005339) (lf 3457359)) (node (lf 7674638256168252833928) (lf 4094124083) (lf 16712016073) (lf 95667175669776)) (node (lf 3959644179) (lf 5839052807) (lf 68727597867123) (lf 105565330604086)) (node (lf 127005338427527) (lf 131955422757064) (lf 3490065) (lf 127005338427527))) (node (node (lf 10268778631) (lf 133053390700723) (lf 14832803997) (lf 3440993)) (node (lf 29139004497941) (lf 1548349) (lf 1941613) (lf 102264782405656)) (node (lf 51131384569869) (lf 14564270279) (lf 1693419988130267192) (lf 131953878499386)) (node (lf 32438747488267) (lf 1744981) (lf 3309861) (lf 32438747488267))) (node (node (lf 11476787339) (lf 1396146674501730326) (lf 16309346531) (lf 3244397)) (node (lf 100615582834835) (lf 105565801365660) (lf 62129722499121) (lf 117658213859356)) (node (lf 8117414157133615890572) (lf 6241787981) (lf 8389566525) (lf 16107044931)) (node (lf 7315234829) (lf 1761367) (lf 3309875) (lf 7315234829))) (node (node (lf 95667176464518) (lf 66524279136281) (lf 1071984270166769830) (lf 3449251)) (node (lf 88520954929289) (lf 106115489988768) (lf 7852679219) (lf 16241279011)) (node (lf 417827) (lf 183623811153990) (lf 1958111) (lf 16912449632)) (node (lf 1450033) (lf 119311441764505) (lf 3440961) (lf 1450033)))) (node (node (node (lf 13355786375) (lf 1080969475564880016) (lf 122060556353690) (lf 3277139)) (node (lf 1812127763) (lf 3959840795) (lf 15906660555) (lf 9664225296)) (node (lf 10537361555) (lf 118210990497927) (lf 68727597867061) (lf 12214640694)) (node (lf 1368201) (lf 1728595) (lf 3244315) (lf 1368201))) (node (node (lf 13490135177) (lf 4094074931) (lf 139103053717661) (lf 3539297)) (node (lf 116558702747794) (lf 68723839311931) (lf 16980517101) (lf 10201333784)) (node (lf 86322065875085) (lf 15638077641) (lf 136905641107641) (lf 12885450816)) (node (lf 12550791339) (lf 6241820693) (lf 3309863) (lf 12550791339))) (node (node (lf 13624500363) (lf 100617327796375) (lf 893029) (lf 3441009)) (node (lf 118209782161559) (lf 1581121) (lf 13577312604388730732592) (lf 131951865233436)) (node (lf 2342934) (lf 14027432139) (lf 68727329366109) (lf 14362083414)) (node (lf 1360113478899417126) (lf 1540278906820018198) (lf 3424567) (lf 1360113478899417126))) (node (node (lf 1225023082331250696) (lf 11511308765289750364184) (lf 66528037642313) (lf 3187075)) (node (lf 119309428007061) (lf 680003) (lf 7718199347) (lf 102266258800686)) (node (lf 56628540203047) (lf 1712209) (lf 3227907) (lf 16643981413)) (node (lf 35737416622097) (lf 136903762026649) (lf 3547567) (lf 35737416622097))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e5e35182030e0d 0x1c023ccc45f0979 0x1a723cdc2030412 0x1e6e3cd86970402) (w 0xc323cec38706ed 0x824356479f867a 0x1e8e34786468f43 0x168a3d2c46d0be6)) (q (w 0x1ea62f987a78d1e 0x1dd23d5c6770b95 0x17ca3d6c76f08fa 0x162c33c47af8d1e) (w 0x17f23d8c64b0a6e 0x19dc2d345fd8b1e 0x16342fd47b38c92 0xaba3dac5ab05d2))) (q (q (w 0x19dc33a47b7821e 0x14dc3ddc5f70f73 0x19dc32f47bd85d2 0xcf4203465f8cea) (w 0x14e42c7867c8f7f 0x115c23847c18b5a 0x1f161fd830c8f87 0x18da3e3c68f0b8d)) (q (w 0x19d633a87c98cee 0x1f3629c87cb889e 0x18ca3e7c47d0a69 0x1f4e0af87d18f4e) (w 0x18ca3eac68f0ce5 0x1e8c33947d78d1e 0x1f6623e87cf08ce 0x192a2f5c68f0bd5)))) (q (q (q (w 0x67413247db8b16 0x171a3efc2690fbb 0x1f542ee47af8f5e 0x1f8e13582648fc3) (w 0x19723f2c35f0f3d 0x19d429c47e78d1e 0x16b62c785ac8fd3 0x19c432b47eb82ba)) (q (w 0x16ce25e85b30fdb 0xc1425e87ed0c09 0x165e31e8596897b 0x77a3f6c1bf03e9) (w 0x6c415847ef82fe 0x5740f0810f0fe3 0x1fce2c885a30b8e 0x99a3fac22f04c9))) (q (q (w 0x12b23fbc0db0326 0x1f1c32e47f98a0a 0x1ff608782b08ff7 0x16a23ffc20105d1) (w 0x1b7a400c5cd0cc6 0x35c1324803857a 0x201e06e83f0900b 0x20263c1818f0e45)) (q (w 0x32405c633089d 0x19fc2e9480d8466 0x203e13a82528ba7 0x204619a833d07e1) (w 0x12c2409c7e70c8d 0x57240ac1f100b2 0x20660f288179002 0x1eda40dc2990536))))) (q (q (q (q (w 0xb940ae87b7856e 0x16442c585f30b52 0x57a2c8c5c70b9a 0x5943a145c7818e) (w 0x207e25f84e6903b 0x1522410c19508e5 0x148c288482387fa 0x209e25f84ac904b)) (q (w 0xb9c414c7a902bd 0x1d3c167873c9057 0xb54169872a905b 0xa1c081482d905a) (w 0x20c631e863a905f 0x20d622688338bf6 0xbe241bc6630c2d 0x18f430c48398432))) (q (q (w 0x177a41dc5cf0c33 0x1f4422645898b12 0x47c091800c907b 0x17b634685ec907f) (w 0x210639882d30eed 0x182a421c83505cd 0x21162dc83050b0e 0x7b21fbc3f70f89)) (q (w 0xeb41f647c5832a 0x212641982e6908f 0x78c425c58b0b99 0x1a3c2ee484d8bf2) (w 0x21463dd8538909f 0x178a429c84f0be5 0x16ac12b88558b1a 0x216633b862490af)))) (q (q (q (w 0x21761ee885b8b4e 0x19cc42fc68f0c45 0x168e3f385a290c3 0x199a431c5890b4d) (w 0x962432c4e30b1e 0x3a2433c5ab10aa 0x163c2e848698156 0x21ae42c86148b1f)) (q (w 0x1da2436c37b07ba 0x21be3a0871b04ea 0x18ca438c4390619 0x1a34345487390be) (w 0x16362c685aa8d17 0x1c743a182750ee9 0x179c34085b08b57 0x21740ac45e782f6))) (q (q (w 0x8ac2c085d482b3 0x180418245818b6a 0x5ec2c385b890eb 0x16e602a81f48b0f) (w 0xac243bc5230a8d 0x6842a448798252 0x21f616882ae90f7 0x21fe157805b0559)) (q (w 0x78c440c7c70c65 0x22161d783ee9107 0x12c2443c1bf03d9 0x84c1794889837e) (w 0x16ce2d9817a9117 0xb9a446c457095d 0x1a3c309488f909a 0xdec449c6331123)))))) (q (q (q (q (q (w 0x1e24243878e912b 0x22662918542912f 0xdec44dc8370b51 0x1d942438762913b) (w 0x228626284ec913f 0x177a451c7db0c4d 0x52405f45df8f56 0x16a40af47ab87a2)) (q (w 0x57a2e6c5cd0b16 0x19dc30a48a590ba 0x6542698476914f 0xafc15e86e49153) (w 0x1cd415e86dc9157 0x1b8415e8738915b 0x22c623e846a915f 0x57a459c7b502bd))) (q (q (w 0x179c13f489d913a 0xac245ac77f0bcf 0x16e62bb81bd0b72 0x53a436c86d0e81) (w 0x6f40f848b78876 0x22ee2e681e29173 0x1b7245ec1a109dd 0x99245fc735022a)) (q (w 0x13ba460c0d7045a 0x1982461c33d0686 0xda426348c58b16 0x23260ff82e8918f) (w 0x19a23fdc7fb09b9 0x88415646698d1e 0x19d422848cb8362 0x23362ef81e488a3)))) (q (q (q (w 0x16bc467c67f0af5 0x14da468c17b000a 0x146429c48d388f6 0x235e2f982e691ab) (w 0x23660f087af05cd 0x15ee2be857b0009 0x95c2bec7e10a75 0x23761e2844291b7)) (q (w 0x1b1a46fc2b705c9 0x1c02470c27304ea 0x239637e88e384ea 0x14e23f8c2b70fe1) (w 0x114622888e784ee 0x1782474c17f08d9 0x17425a48eb8b16 0x16425a48ed80b6))) (q (q (w 0x9d417448ef80ae 0x23ce23e853a91e3 0x184a47ac4bf095d 0x162c2fc47e78fce) (w 0x23de28a856c8b17 0x198247cc1bf03e1 0xadc2b8458b8b16 0x12fc2b646618a2a)) (q (w 0x21c621a887091f7 0x1fec0f048fd883a 0x49c1d784248ff7 0x24061e5852a91ff) (w 0x214e172885304a9 0x15c2481c4110561 0x241e21389058a2a 0x192a484c127083d))))) (q (q (q (q (w 0x14ac2b648eb91d6 0x24361e383b49217 0x15ca487c18b08e9 0x139a488c2b7096e) (w 0x5fc12949138912 0x187633f861c922b 0x15c248bc47b08cd 0x7fc354491985a2)) (q (w 0x76c100891b8e1a 0x246e3cd891a923b 0x1d3248fc85f0cb9 0xeb4212492184ee) (w 0x249633b86489247 0x249e013802b07e5 0x184a494c3c90619 0x69c27647d58faa))) (q (q (w 0x99c38b492b89ce 0x77a496c26b04ee 0x88415a45df8bbe 0x24c6427865c925f) (w 0x23ae23588eb04ad 0x24ce2a181ab0a8d 0x78249ac34f0849 0x21942e849379096)) (q (w 0x21962c482548ba3 0xc1400288cf0c01 0x24e62b4852e919f 0x24ee17b81a305e9) (w 0x9a249ec4530a1d 0x11ec2a2493f845e 0x250e11782b49283 0x15ca422c84502f5)))) (q (q (q (w 0xf2c2b64945856e 0x252624b8542928f 0x112a4a5c3370649 0xe44227494d9092) (w 0x254631e8664929f 0x10824a9c3ad07dd 0x201a4aac439069a 0xf3c286480787ee)) (q (w 0x125c1fc854292af 0xfcc19b83ee92b3 0x16062c0817a92b7 0x1e2a4aec24109ee) (w 0x2424afc54f075a 0x22324b0c36706de 0x216c1ed488d899e 0x127c286496382b6))) (q (q (w 0x1f4422549658ada 0x43c213815b12cf 0x11144918969883a 0xd8420f496b875a) (w 0xa9c095496d884a 0x3240ad496f8162 0x25ce117851292e3 0x25d619f833508ed)) (q (w 0x57a4bbc4570a19 0xb924bcc25510c6 0x1424295497b8596 0x214642882e492fb) (w 0x143423d85150a69 0x864274497f88e2 0x260e24384ee9303 0x21cc22749858aee))))))) (q (q (q (q (q (q (w 0xbd24c4c3dd130f 0x11ec277498b82ca 0xba429d81f7131b 0x1f44227498f84fa) (w 0xe244c9c15d1323 0x265e08a815a932b 0x1f2e23e87cb0a75 0x26664b880c910b9)) (q (w 0x18ea4cdc4c30959 0xd3c25a495192a2 0x267e22b8577133b 0x267c28981c30469) (w 0xdda4d0c00b08ae 0x18a24d1c44f1126 0xac242ac25510aa 0x218c12a49a5856e))) (q (q (w 0x112a4d3c15b10c7 0xf743e4c6250f92 0xc544d5c0d51353 0x108c3828707084e) (w 0x1bf44d0870b088a 0x26be42d815e935b 0x26440ad49b187b6 0x26d61c384da9367)) (q (w 0x43c4dbc0d502b1 0x111438283150e0a 0x268438589ad0dfa 0x26b60e189429343) (w 0x63c4dcc48b08e5 0x143429384c71377 0x26f62bb830b08ae 0xbe24dfc385089d)))) (q (q (q (w 0x153438949c1842e 0x271621184351387 0x26844d689c78dfe 0x19340c0846c9393) (w 0xe8c1ec86290c7a 0x18c42f885bf0c42 0x33c00285830b0a 0x564373870301a6)) (q (w 0x1c1418a810f0082 0x114c12683b709e2 0x1c2c2bb805b096a 0x268422289c9137a) (w 0x128415a49a1869e 0x26f64e3880d0a26 0x49c4e3c54d0dfd 0x2c428885270e26))) (q (q (w 0x26f64d0800d137a 0x1c4c289880d138d 0x26f424f850d0a4e 0xa1c13349a19342) (w 0xb3c4c549bd831a 0x112c4a884da9393 0x24fa4e6c3871397 0x182c18249cf831a)) (q (w 0x49414082dc8c17 0xab415a852704c6 0x273c2508511004e 0x270a4e7c973045e) (w 0x36c4de49c38a4e 0x43c4cc86b3137b 0x1bf44e786ff138a 0x56a4e2c705062a))))) (q (q (q (q (w 0x109c22549cf821e 0x274e16a898a93a3 0x169c4e889cf0845 0x189434786770c66) (w 0x271406a83dd0c46 0x11143838705062a 0x1bfa312c70b1342 0x270e28689731386)) (q (w 0x239421882cf0d99 0x19cc34485390ac6 0xf7415b86230d1e 0x1bf411a80d50562) (w 0x1c1438383151386 0x1c4438984450832 0x144c28a85250a4e 0x189424f84a30a1a))) (q (q (w 0x268400484b70e16 0x131c0c889b88c4b 0xc2c22b850d0a4e 0x18962bb89a10c4a) (w 0x1772344c4530969 0x177612a844b0fae 0x32c4c449a1818e 0x271624c85789387)) (q (w 0x204c23349d58a1a 0x204e23e838709b6 0x20324ebc63d0c51 0x2c0e249d98386) (w 0xc9c1f649db846a 0x18fc2fe897a93bb 0x17962ff85e493bf 0x27861f6802907dd)))) (q (q (q (w 0x27524efc9df0895 0x2756312841d079e 0x27544f1c49b0af1 0x198c31346258c4a) (w 0xaac0e249d587ba 0x279e2f2825893cb 0x13824eec9e113b9 0xe1c22649e9870e)) (q (w 0x11b44ea864a93d7 0x98c132817d0182 0x16c4f249d58512 0x1b324f2c513096a) (w 0x3544d949ed824a 0x8bc4e349ef821e 0x1c1438389ef0dfa 0x27544f786fc93e3))) (q (q (w 0x114c409871113e2 0x1c1c18a838713ca 0x108c2bb84450e0a 0xdb41b184b7083a) (w 0x1c2c26187130e1a 0x2796312830d0982 0xac0c789d913b5 0x14bc247847108e6)) (q (w 0x133c2868513096a 0xd8c26189e508ae 0xf62312c625061a 0xe1c18a84db123e) (w 0xe1c4c383d8923f 0x18941cf89d9862a 0xc34260870d0e16 0x18941d687050752)))))) (q (q (q (q (q (w 0x3540ad49db8e0e 0x190433f860093cb 0x18c43364601860a 0x27be18285210c12) (w 0x99a4f8c47d08cd 0x21641ed49f38346 0xa0413149f58c6e 0x27e6057826493ef)) (q (w 0x27ee23c802904d1 0x123c239819d0a91 0x27fe0c7847293fb 0x15e2302c6050609) (w 0x280e4ed8a01899e 0x2816239802b0649 0x68423c4a0788e2 0x136a505c4711413))) (q (q (w 0x1974503838708f6 0x1c141ec86230d1e 0xe7c25b8a0307d2 0x282c187870d0c4a) (w 0x1c1c4ed8457099e 0x188e243854287d3 0xfa426083a90619 0x148c2b643e98c4a)) (q (w 0xfcc060896a8c4b 0x24fc37e49db864e 0x1bfc4b580c1018e 0x1acc4ed854d124e) (w 0x21c438989dd07fa 0x1c1c186834d083a 0x20f44e7496b888a 0x1074213838701aa)))) (q (q (q (w 0x1c34186896d069a 0x25ac38386fd0e0a 0x280e438862493b7 0x36c1324a0d8e26) (w 0x344cc86b30516 0x1bfc0948127045e 0x25b408787050a9a 0x25ac3828315061a)) (q (w 0xfa450689db0e16 0xf74439844693b7 0x10c44f68422941f 0x153437f8a0f084e) (w 0xc54386838701aa 0x8bc4ea49ed8e16 0xc544f686fd138e 0xd3438384ad08a6))) (q (q (w 0xfa44b58705061a 0x28344ed85770e16 0x1824182496b87d2 0x119c31883130c13) (w 0x14340bd84530b6e 0x1f3c28a851d0a3e 0x18ec31e867b0c9a 0x11f44e584470976)) (q (w 0xd3420e4313870e 0x1c1c18984270977 0x1c2c38486e70e06 0x1c44386830d06a2) (w 0x14bc286451d92d6 0x1f3c21388f68c77 0x23de3198673088e 0x1c4c4e3c34d11f9))))) (q (q (q (q (w 0x1c4a28ec30d0a3a 0x19d429a48f791ee 0x109c28a844713ab 0x111a4edc5730ade) (w 0x1a3c31988f70abe 0x119c40987d90c8e 0x12b42298315070e 0x1114382834d0e0e)) (q (w 0x1c4423e851d0aee 0x1c2c1f4870d12d6 0x13242bc451d861a 0x11324b5c51d11ef) (w 0xe244f6c3791126 0x139a508c349141b 0x16a40ae4a138926 0xdec30bc6170cc6))) (q (q (w 0x285e44a844e942b 0x286e1bf8a19862a 0x111449587050e0e 0xfa428e84c912d6) (w 0xb9c380451d8e16 0x28761e4841c92d7 0x109250fc4a51266 0x10d43124a218252)) (q (w 0x143450f85789447 0x262250fc51d0a4a 0x289e3598a258192 0x1c34499838707fe) (w 0x245a514c70b062a 0xdfc31e84e70c9a 0x3241ee89890c52 0x952314c3ff0d66)))) (q (q (q (w 0x8bc37e863d81aa 0x1784110854d0dfe 0x9ac233864b0cc6 0x18a42a1854708f6) (w 0x1c1438383151452 0x15dc51184450e26 0x14342888453143e 0x147438583e90a4a)) (q (w 0x192e47b870c8c53 0x1f3a50fc4c91255 0x268a3eac79d0faa 0x13244958a2386fe) (w 0x1c1418a87d50e1a 0xfa420e834913ba 0x145438586290e22 0x1c1c28e83cf0796))) (q (q (w 0x12e625c89ca9453 0x14342bc84a50839 0x28ae514851d0792 0x107421389eb0e0d) (w 0x119c323868f0c66 0x1c34382847d062a 0x1c2c26484a513ba 0x143422986290e22)) (q (w 0x15b2514ca2b1452 0x28a42bc4a2b886a 0x1c2c4f8870c9453 0xc4c1c384b8945b) (w 0x157c3ec431388fa 0xc4e18a83131026 0x1e7425cc8a70c91 0x1c4a324c70d145a)))))))) (q (q (q (q (q (q (q (w 0x1c0c38683131456 0x143422987090dce 0x15b438947d98e16 0x113c3eb86469027) (w 0x13a423d84670c8f 0xe643ebc21b0e16 0x1c1c3ec892b06fe 0x1c44385830b062a)) (q (w 0x143422987050aee 0xfa428e86291452 0x114c1a484ac8fb3 0xc4e18a83130faa) (w 0x12b4453c3491345 0x1f5a518c577145f 0xdfc1cc8a3108a6 0xc54189870d1256))) (q (q (w 0x1c2c38486e70e06 0x149c38987070aee 0x28a438287d90a2a 0xfa428e830b0e22) (w 0xc4e51484450c52 0x111a28ec2cf055d 0xc543ce4629884e 0x1f6615281c48faf)) (q (w 0x1c44503847b0a69 0x28c6056800c9453 0x28a422283ef13c2 0x1e74309868f0ce6) (w 0x282c187870d0692 0xdfc227461380be 0x11142458a068d1f 0xf2c29286130af2)))) (q (q (q (w 0x144c28685150e0e 0xfa422b84ad111a 0xc32309c313099e 0x12b43098a29869a) (w 0xc4c26783e908ae 0x184e43083d88627 0xba2519c30f06f5 0x9c1314a3584e6)) (q (w 0x29c05f4a3784ca 0x248e22289229473 0x24e248dc2df1235 0x5d40dc4939879e) (w 0x120622e84808373 0xc6a290c4610a41 0xbf41a5431b85f6 0x6ee0ba81ba8697))) (q (q (w 0x1212241c45d0905 0x5dc115448588ba 0x6060b981808457 0x6121d1c2ff0745) (w 0x5cc0c1418582e6 0x5e60bc84548307 0x24b222ac6f91169 0x11844ae48b584fa)) (q (w 0x160e2c18004925b 0x122c2c5850009 0x16bc0bd40058afe 0x16be2d8817a8aff) (w 0x5ea2d8c5b502f5 0x17140ec417b8b6e 0x92e2ed824a83b3 0xc122dac6030609))))) (q (q (q (q (w 0x1a0c2a843058c0e 0x171634285508b6f 0x16822a8c6870aa1 0x19dc2cd45a18d1a) (w 0x165633185948b37 0x16722ccc5ff0b31 0x19fc320459d8bfe 0x16ee33f85ba8bb7)) (q (w 0x16ba2e0c67f0b81 0x1a042da45af8d02 0x1633880048b6b 0x190a2ffc6710c09) (w 0x196c2d846038cb6 0xc1632d83048b63 0x160a302c6310c5d 0x18c430445838c62))) (q (q (w 0x17662f885d88c0f 0x5e22c2c5f10b09 0x25f20bcc45b0602 0x5dc496445b878e) (w 0x182645184668be3 0xb92309c6130f9d 0x2bc3ef462f857a 0x19062fe82e68c63)) (q (w 0x190e173858b09c1 0x196e29c886107b5 0x169c331c7b90a75 0x19de2f282548ce3) (w 0x144a33fc3c512ad 0xdf2340c50f078e 0x132c2bc46838c2e 0x34c06785848d0b)))) (q (q (q (w 0xb242c3468782be 0x188e29286228d1b 0x1912451c8c509c1 0x1eec29d492d8b0a) (w 0x11ec4abc2e90f77 0x257627684e703ee 0x11da4bec5ad02bd 0x185c1bc4a3b82fa)) (q (w 0x24f251ec38b0c2f 0x664006493d8442 0x29061688572947f 0x258a521c39f07b5) (w 0xc8c1f94a458192 0x29262fe82e4948f 0xbda32dc0cb0cb5 0x22e16781530116))) (q (q (w 0x12b2525c0bb02a1 0xf1c2b84a4d896e 0x269e11389a6949f 0xf6a528c0c107e1) (w 0x8c0064a538196 0x196e13b865a94ab 0x198617286610a71 0x18ac42f85fd0ce6)) (q (w 0x16bc328848094af 0x296e18a815894b3 0xfbc4f080ab0019 0x2ac02e800c94bb) (w 0xfbc4f0841d083e 0x263a530c3a514bf 0x169c3d387b90be6 0x299606e800c94c7)))))) (q (q (q (q (q (w 0x15b2533c5291265 0xd2420e4a698a52 0x162c2714a6b873e 0x145c409458b85d2) (w 0x2d431848138a2a 0x29b601283f28c63 0x113a537c47b09cd 0x11041864a719062)) (q (w 0x20c44f54a73887e 0x251e1e4894694eb 0x12242384a779216 0x115c18e84cb14f3) (w 0xce419a84e694f7 0x13b419f84e894fb 0x1f0e26787c294ff 0x8742774a8188f6))) (q (q (w 0x2a1622b863a9507 0x133c543c4570959 0x14ec12285209513 0x149c1d3850c9517) (w 0x2a2e5458534874f 0x99a546c7c30e15 0x3243594a8f831e 0x13a410d83989523)) (q (w 0xc2418584c909ce 0x145429a847b1216 0xe8a549c7110ada 0x28e1ec83dd0146) (w 0x2a561f484890f85 0xc342458a7d0f85 0x15b45438527069a 0xc1254bc4cb097e)))) (q (q (q (w 0xe7c30f83130652 0x1c0c38483d90146 0xea418943058e1e 0xc84006461f861a) (w 0x2a6e10d86969533 0x113c1bf838909da 0x12fc549867b1062 0x14d254ec4270e26)) (q (w 0x127c2114a9f8902 0x2a8e34784e69543 0x157e26d855f0a69 0x2a962ff862d0865) (w 0x2a9e260834d0959 0x23ec48583cb14c1 0xbe2554c445097e 0xd940474aab843a))) (q (q (w 0x2abe1c3844e955b 0x11ec40fc4c9103d 0x291e0718a469563 0x297e22283ad14bd) (w 0x187a559c5870ca9 0x12245438ab5869a 0xf6255bc7c3152a 0x1f26187839f0f92)) (q (w 0x110a55cc51511f5 0x23da55dc9230246 0x20cc2254abd888a 0x18fa560c2e5157f) (w 0xc241894ac39492 0xd0c1f64a85950a 0x2b16189831d0f86 0xd3c18383091575))))) (q (q (q (q (w 0x18fa55dc3ad0626 0x43c4c94ac78fd6 0x28fa564c427083e 0x4a449a4acb9182) (w 0x11ec5658476926b 0x2b3629c853504d6 0x13dc23d8a3b101d 0x1bf447285390a76)) (q (w 0x4a41a784209477 0x1c042678a3a959f 0xf6427a87ce9477 0x18cc31b885f0f72) (w 0x13cc3ed8a2c95a3 0xe7c1ec86130c4e 0xe1c56884471592 0x1c2c18a88f70e1a))) (q (q (w 0x1c3c38287111402 0xdfc245881e8c27 0x152c2bb8a9c9593 0x66c23b4a9d8e1e) (w 0x21c42448a7f14fa 0x111c31b87b91526 0x1c4c25f8ac9153a 0x184c2bb870f0a96)) (q (w 0x63c01c81ae9527 0x11ec0fb879b050e 0x12dc16884db09c2 0x1c4c28a88130ae2) (w 0x204e2a786ff0a96 0x2a76094834f0845 0x153c37f88131599 0x108c25182b09593)))) (q (q (q (w 0x35416889cf0ae6 0x1c4c56486fd1476 0x153c37f8a9d0a96 0x23143dc8a331593) (w 0x18dc2d685e51122 0x113c31f86330c72 0x99a569c387084e 0x1bf429c826b1596)) (q (w 0xf6406080d509ea 0x2a74564830f141e 0x17942d6854f0dfe 0x2314319885f0c7e) (w 0x111c31b87b90c72 0x11ec25084709593 0x12dc2b584db0562 0x30414382649597))) (q (q (w 0x13d42b783db0fb2 0x152c3898acd0a2a 0x2b562a786ff0386 0x28ec168852b0add) (w 0x1c4456584b115aa 0x153c37f854b0e26 0x28e40844a3b8e1e 0x14e413582651597)) (q (w 0x30406a84f50dfa 0xcdc19d8a0f07b2 0x102c2068a3b061e 0x2b2421a8871087a) (w 0x179442f88c50f72 0x18fc31986390c6e 0x1c143888ad3088e 0x15dc387854b0e26))))))) (q (q (q (q (q (q (w 0x2a4c38683870c26 0x2b263e9844e9477 0x2b561c38ad38192 0xad422982210a05) (w 0x204c56681c3096a 0xf6406a830f0dfa 0x19a446287b907b6 0x18cc31c863710be)) (q (w 0x102420a8417089e 0x2b543598a3b073e 0x1c44549870d070e 0x1c3c2a786ff0e0a) (w 0x24aa281c6130aee 0xdfc1c3870d097e 0x12fc51746698aee 0x1c34568844e9027))) (q (q (w 0x116418a86691026 0x184c2bb85030e16 0x152c38987050e22 0x16fc0c145038e1e) (w 0x16fe27a83da8307 0x12d41f481c31531 0x184e2678457150e 0xd341a78a990c3d)) (q (w 0x15341d986ff0c26 0x2adc54b8713150a 0xc1c2634613899e 0x19a62678a8707d2) (w 0x204e0cc832108f1 0x133c22b8231001a 0x1e74187897e945f 0x18cc31b88910f72)))) (q (q (q (w 0x2c42118349089e 0x115c2898387099e 0xd3c02d84228f3b 0x1e7411a8a2f133e) (w 0x1e7622b83130a26 0xf6426d830f1501 0x18cc31c885f118a 0x105454384b7089e)) (q (w 0x28043ce899f873e 0x279a3cec387099e 0x25fc23c867d02fa 0x203437e832101aa) (w 0x144c4b98a9d0442 0x267c26784570626 0xe1c267879d1402 0x1c1438886130e1a))) (q (q (w 0x2a5433443218a06 0x2a1420787c9150e 0x184e21384cf0e0a 0x1e7623c833908e5) (w 0x1594543840b0af1 0x25fe22b84cf0a1a 0x12dc23d89cd0e19 0x1f2454387c3156e)) (q (w 0x109c309897f081e 0x140c38284cf0642 0x1c044728a568643 0x1f2616882b08c27) (w 0xe1c13587e9088d 0x11bc386851504c6 0x8bc4b986850a22 0x15a4157446f8af2))))) (q (q (q (q (w 0x27d422547e98a22 0x259428a87d4933f 0xd242bc84c90e1a 0x125440f47d58e16) (w 0x25961bf83870e1a 0x16b44e6c10f02b9 0x113c1a4863f0846 0xc4c4f3c9651346)) (q (w 0xc5437f854d0e26 0xc2429749f58e16 0x8bc28883130faa 0x26dc37e47d58e22) (w 0x107c20e810f0faa 0xc844fa870b062a 0x14ba3eac7050a06 0x1444189830913ce))) (q (q (w 0x27d43858315045e 0x279e38285030642 0x114c24f8a6f08cd 0x28be18983090c76) (w 0xb4451dc4bf0ae5 0xdfc517861314df 0xd243eb83770e1a 0x20dc3ed89cf0846)) (q (w 0xf7431586270b5a 0x15dc4f386fd01aa 0x140c38889f50faa 0x1c14190870b062a) (w 0x1f56448837a8c27 0x273e1c38895088d 0x49415749e7862a 0x1444221893913eb)))) (q (q (q (w 0xc4c11783070612 0x28be389854d0dfe 0x109c325c9e70c95 0x184c38283210e16) (w 0x2a1615e894c9503 0x7dc54282190e01 0x2a1e26484bf14fe 0x1bf248bc917103d)) (q (w 0x109c3828a2f1356 0x1bf406a83dc9357 0x1fa4319822f10be 0x1b3454386ff0896) (w 0x10344d58871087a 0x109c4f3870d1502 0x1c2c18a85030c26 0x112a309c7050642))) (q (q (w 0x49436687e98862 0x2a061a4837c9357 0x26ac31388370842 0x18dc389854d0dfe) (w 0x184c1cf83d910b2 0x1c14190870b062a 0x119c23d8aa29527 0x143c22984a1145a)) (q (w 0x1c44117852f056a 0x2a0a54ac5770e16 0x14d434b88e508f6 0x15541bf83890a72) (w 0x216431b844b089e 0x15dc388885f0ce6 0x11f42af89e68d2f 0x2a5434b870d070e)))))) (q (q (q (q (q (w 0x153437f89ab1526 0x140c1d487110e26 0x18dc31388c50fb6 0xf6442f867310b2) (w 0x1c2c18a8613073e 0xdda2afc7050642 0x25541a4861f12ca 0x23ea34bc3150842)) (q (w 0x1fe626484bf0ff2 0x1c34472c38706f5 0x1a5c20d87f912cb 0xe7c1ec8627106e) (w 0x136a34bc70b062a 0xe1c23e8453149a 0x1c2c3fc870d145a 0x157c34b8577082a))) (q (q (w 0x23143ed85030e22 0x184c1cf83d90c4e 0x1c14190870b062a 0x109c204864a8a07) (w 0xc8438586130a06 0x3041f943218e0a 0xd244d189b3061e 0x111420f841d021e)) (q (w 0x136c53886648a07 0xe1c48584b70abf 0x1c44386870b08fa 0xe1c28183a51402) (w 0x1c4c2228aa90e1a 0x184e190870f0a96 0xad2325c32307e1 0xc7c1f846658472)))) (q (q (q (w 0x2a4e1c389b28d2f 0xfcc40f80c10e1a 0xc4c19b833d0686 0x2a56087854d0e26) (w 0x1c4c3d386331355 0x1c34060881f02b6 0xcf41a1838707e6 0x297c1898503066e)) (q (w 0x11141d6841f021e 0x297c20f8a950dfe 0xc842228613075a 0x184e53e83ec8a07) (w 0x26ae2a68a870e25 0x19bc3cc83031515 0x74412285870cb2 0x1ee427187cf0a76))) (q (q (w 0x272c31c8637118a 0x56a181c47d088e 0xe1c1814659907a 0x1c2c36689ab0e1a) (w 0xeb44bf8871087a 0x153c2a6870f0e26 0x1b3621386e70e12 0x20f619e8343103d)) (q (w 0x6024bfcabd0641 0x276c2dd82d111c6 0x74425b83190afe 0x136c29d8a2d08d2) (w 0x11f4279851b09c6 0x1c24500870b0f9e 0xe1c2a587130dce 0x1e8c46287b90e1a))))) (q (q (q (q (w 0x111c31986390c6e 0x746222870d070e 0xc662f2822104a9 0x109c387897f03a1) (w 0xc8428186cd0dfe 0x203415a41d18e22 0xd0c27344f3863e 0x127c27983ed067a)) (q (w 0x110c09289230956 0x2aec18383090c76 0xeb422283130992 0x12fc41e86128a37) (w 0x9dc12a46138992 0x238e110822f0dfa 0x111428d861310e1 0x9dc3e5451b875a))) (q (q (w 0xc3c1f683fb0d66 0x49449183490c92 0x1c2c31d844308a6 0xc4c56283070612) (w 0x11143888a2f0dfa 0x19263868387075a 0x1144385846f0df9 0x238c28885150f9e)) (q (w 0x18fc31b85e50f72 0xfec06084470d66 0xe1c21383ed07e6 0x1b9c384830288a3) (w 0xc0e386870b070e 0xc0a237c34f1245 0x154c4388451063a 0xeb428d870d0c92)))) (q (q (q (w 0x1b3437f81d109e2 0x1c442228503084e 0x48415841d18642 0xed2190c1c30607) (w 0xf62228c4210166 0xe7c1ec4503862a 0x192626384ac8a37 0x98a366c3490841)) (q (w 0x122440f46e7845e 0x7460e887068e13 0xc32471c4310899 0x131a4bfc43b086e) (w 0x272e25689ab86da 0x29fc4c081f712d5 0xadc1a6830d0922 0x23ec2b984ad0a52))) (q (q (w 0x207a4b5c4bf0992 0xdfc1c3870d0922 0x28b610e84ec93b7 0xac2517c23b04d1) (w 0xc541be4a878ad6 0xfe41fa830c952b 0x2a5e02d81c487eb 0x38c3254a99896a)) (q (w 0xc741d783ec9547 0xd341a7830d001a 0x11c419b8a069553 0x2b161ff830c956f) (w 0x3244d94acd8802 0xffc21186b3021e 0xa4417c4ad18786 0xf241b3879e95af))))))))) (q (q (q (q (q (q (q (q (w 0x13a40d185488f3f 0x133c25f848715b3 0x1146228841c95b7 0xc8c246802708ed) (w 0xd34554830d0c96 0xa4c2a4464b899e 0x15cc261830c9553 0x18fc320870095bb)) (q (w 0x7dc1bf844f1302 0x15cc27484e7056e 0x2b7e26784bf090e 0x2a52570c2910a91) (w 0xb542b94ae38c32 0x266e1a6899a95cb 0x1084573c1270019 0x11143258323159e))) (q (q (w 0x11dc18789c30e0a 0xa240ce86b30dfa 0xe1c24785490526 0x133c5338adb0e1a) (w 0x1acc4d086fc8c97 0xabc11082930512 0x109c1358a01081a 0x111450049a183a2)) (q (w 0x150c2b489a095b7 0x192c438848d0a92 0xd24571464b83a2 0x13244b584ad0bf6) (w 0x113a4b5c1d1097e 0x1f5c4d0c8370c72 0x270c37e4ae3870e 0x270e14982890d66)))) (q (q (q (w 0x114418685771335 0x2b8c2a48349092e 0xc541c389c314ce 0x11644b5870d0e0a) (w 0x1c1c382864b0e16 0x270e38986ff03a2 0x130c2b982a90965 0x15e2571c34d12aa)) (q (w 0x2c411c4ae9888a 0x159c575c2ad0562 0xb92577c49d15db 0x2bce15b8af19052) (w 0x31c5748aef0ae6 0xa2438086b30dfa 0x1524135828f0526 0x24cc571830d092e))) (q (q (w 0x7444e1844514c2 0x153c37f864b08b2 0x1c1c387854b0e26 0x298618a837a9387) (w 0x18cc448864b0e16 0x74443889db089a 0x3040af464b884e 0x2bde19c83f115eb)) (q (w 0xa2435985c70df9 0x111457b85490526 0x18fc2d6864b0e0a 0x109c43889db089a) (w 0x153c37f87071386 0x744387854b0e26 0x26cc2b387fc8c97 0x1acc0ce80c90a8a))))) (q (q (q (q (w 0xc3419b840108ee 0x130c24f84a115a2 0xde23fec48f099e 0x99437e49c38692) (w 0xed41ed80af01aa 0xaa41528423073e 0x224442f89c30962 0x251c29f844f0c66)) (q (w 0xe1c3fe856d0ae6 0x2b7c247870d156e 0x14fe38281d1099e 0x1ff64cd857715c5) (w 0x28943598401158a 0xc544b5870d070e 0x1c1429f870b08b2 0x133c22c453f83a2))) (q (q (w 0x1ff44e1c57912d7 0x14fc22283f5158b 0x63c37e453f83a2 0x133c23b817d04b2) (w 0xf6c18a84ff0e16 0x32451285e510be 0x1acc382863f0c66 0x10041a183f9088e)) (q (w 0x109c43889db066e 0x1c4c37f864b0a7e 0x744383854b0a9e 0x8b4134453f8e1e) (w 0x276e14485488c97 0x124c56c4ad1891e 0x1bf256cc4bf0992 0xa2414986b30196)))) (q (q (q (w 0x2b7e1bf84ee8d67 0xc4a571c0291295 0x133c19b8ab707c6 0xfb257bc7c308ae) (w 0xeb422283130672 0x123455a866895f3 0x2ad61d985128cd3 0x107257dc0c702b5)) (q (w 0x189257ec36d06c6 0x2bf41fa4aff8872 0xaba57ec3ad088a 0xfe41894b01845e) (w 0x2c0e29f81d1075a 0x114c25684c912c9 0x189c41b87db08ce 0x2a24385831507b2))) (q (q (w 0xfa430f839f069a 0x1c1c23d83430626 0x187e58187050a7e 0x25961898401144d) (w 0x189c513c83706f5 0xe1c4b2839f07b2 0x2bdc38583150e0e 0x1c1429f81d10c3e)) (q (w 0x100454849659606 0xf641ee839f0626 0xe2454d84ee9523 0x216431b844f06fe) (w 0x259438684c91522 0x74457b870b062a 0x2c0c382853f0e0e 0x2bf457f461f8c3e)))))) (q (q (q (q (q (w 0xc54546496587ea 0x18040bc4a8d861e 0x19a44f3870a8c03 0x279e57c870509aa) (w 0xc5426d87d50cb9 0xe1c4f3870b0ab2 0x1c14249870d0cd2 0x19a6389847b15f2)) (q (w 0x248c28984ab09e5 0xc4c1f68a5d101a 0xeb42228abb13c2 0x2a344e7431394be) (w 0x153437f83130e0a 0x187c38386690e26 0x283a279c1d10a7e 0x68c27746b38d66))) (q (q (w 0xdfc359470b8992 0x13cc38685490e16 0x1bfc1898705151a 0x187c33487130a9a) (w 0xc4e0e8853f0e0e 0xc12279c387144d 0x10a427884f30c4e 0x297c3828a8d085a)) (q (w 0x19a43898313084e 0x14fc0e887070c3e 0xdfc4c3830489e7 0x13cc38685490e16) (w 0x10b452f8705151a 0x19a418984270852 0x74429f84f10e26 0x24ca182c61f0e0e)))) (q (q (q (w 0x14fc30f83138a46 0x18920e8c1d1060a 0xea4438830d098a 0x5e42ed857e860b) (w 0x14fe260830c89e7 0xc3230fc5290619 0x1a1a334c87114d2 0x1082343c15d0226)) (q (w 0x251c20146b392fe 0x112a37fc4bf107a 0x81c2c346758cea 0x13e627c82548e17) (w 0x207a386c0d502bd 0xd84494471386fe 0xb4414682f4939f 0x283e09489ac93cf))) (q (q (w 0x289e1d880e107dd 0x143252ec5250a19 0x251c1864a698752 0x26024a3c4bf107a) (w 0x8cc15a49818916 0x2a46303866c951b 0x242a4eac9d5089d 0x2aa254dc30b098a)) (q (w 0x25442714aa9891e 0x2bde28b88509577 0x150a57cc80d055d 0x285257ec56d0f3e) (w 0x31c4bc4aff862a 0xc341b684e69607 0x2c1e05a83b4960b 0x139a584c28f0a91))))) (q (q (q (q (w 0x2c2e262856d0a7a 0x14b2586c1f705e5 0x2c462a28b0f8796 0x143a589cabb089d) (w 0x114c2344b1588ae 0x2c661b2806a962f 0x14da58dc4571415 0x17040dd4b1d8b56)) (q (w 0x70c1584b1f8afe 0x2c8e0d881e09643 0x25324efc43113bd 0x1c9a592c2cb0862) (w 0x18fc2264b2784fa 0x2cae0df82b49653 0x12d2596c2090e45 0x153438a4b2f88ae))) (q (q (w 0x1bc0e081f09663 0x2cd613e8ac09667 0x161259bc7af03c1 0xb9259cc1170232) (w 0x15fa59dc27b058a 0xe4c4504b3d83f2 0x2cfe0fc817a9143 0x26525a0c1250561)) (q (w 0x14325a1c423021e 0x7ca5a2c3cb0786 0x6fc1584b4780e2 0x2d2e22c84b49693) (w 0x10725a6c4571689 0x22925a7c4210166 0x224c1bc4b518192 0x2a2e5488a8a96a7)))) (q (q (q (w 0x85c548c28d05f1 0x2d5e11982ae96ab 0x2d66169811d02a1 0x255e100847d12ad) (w 0x2d3455b83430619 0x2ad25adc457099e 0x7b25aec00d101a 0x2c41564b5f8316)) (q (w 0x18cc2254b618562 0x8ac2a6852096c7 0x175e12085d70cda 0x152c398822f0ee5) (w 0xff435f466d8a9a 0x107a5b2c2730b56 0x5f40f14b6790e2 0x236a5b5c58f16d3))) (q (q (w 0x11c423c847b02fa 0x17462e881e296db 0x107a5b7c35f0731 0x214a5b8c30d0792) (w 0x97c15a4b7384e6 0x2dde11a851296eb 0xfcc1f78337064d 0x144a5bdc3af16f3)) (q (w 0x7244684b7d875a 0x2e061d68b7696ff 0x2dc25c1c1bd0cc9 0x6541334b7192da) (w 0xafc157872e970b 0x2d9438e4b87856e 0x2e260bf81e296cb 0x1b5a5c5c34308ed))))))) (q (q (q (q (q (q (w 0xc741864b8d887a 0x2e46101869a971f 0x24be12c81b1125d 0x77a51ac2011469) (w 0xce41f847af8f5e 0x213c1294b938686 0x129450e4b958be6 0x2e5e2b4852c943b)) (q (w 0xd34210836d0965 0x8c01284789733 0xfbc18e8b709737 0x80446c431d87e6) (w 0xed41e28420973b 0x6dc4684a219442 0xf141da4b9f8366 0x2e8e0bf876e9743))) (q (q (w 0x2e9618683a916cd 0xc2421a8a4f16cd 0x2e9e2438472949f 0x14fa4c6c37f1319) (w 0x1244273453f9186 0x103c15284b29753 0x240a5d5c56d0ade 0x15dc21049038ad6)) (q (w 0x10542bc4bad896a 0xa9c5d64baf8936 0x15c2481c9030ae2 0x127415285790812) (w 0x8d45d58baf1206 0x148c287850d016a 0x12bc1b184b49207 0x2eb61c58a149757)))) (q (q (q (w 0x8043fd4baf8d36 0x1d0c48f87468ff7 0x7923fdc7fb0e82 0x3540bf85cd8b9a) (w 0x1fec3b287230f06 0xc541c4889c923f 0x12dc48f83e89763 0xe7c2bc84ad07c2)) (q (w 0x247e1a1850d08f6 0x1b643a182cb1739 0x29843a34b9d8eee 0x78410084d70e82) (w 0x18fc319858f1122 0x10ec3fd8b9d0896 0xe7c4918421084e 0x2d141a1830d08f6))) (q (q (w 0xe1c27144d78a1a 0x2e761c584e28ff7 0x1d9226bc4d703a1 0x162412c80d51246) (w 0x1e0c0bf81e50b96 0x8840e884d70e46 0xd3448f85770a1e 0x6fc15582a505e6)) (q (w 0xc342a089030362 0xd0c11a81a7168a 0x135e287850d016a 0xb722afc3870abd) (w 0x1c7248fc14f05f2 0x2d4c2274bb39746 0x2e625dac38716a7 0xd0c1868bab0aee))))) (q (q (q (q (w 0x3544154bb7968a 0x1d0c3af82cb0402 0x1dc438e87770db2 0x1d9406a89629773) (w 0x2ee65dc855f0e46 0xfa25ddc0d507b5 0x49425984b71772 0xe7c481834d075a)) (q (w 0x143c28680b5046a 0xbcc0878bab09a2 0x143c05a8235054e 0x69c26b8bb70a82) (w 0xd0c2868b45061a 0xa4c20243e988f6 0xdf25dbc30709af 0xf645dcc627106e))) (q (q (w 0x20dc1bc4bbd862a 0x5fc1c382530bc2 0x1c6c38287650ebe 0x294a5dfc26b177a) (w 0x1c8436080cb10aa 0x13445df8a538ec6 0x8841a484150af2 0x7425dfc26b073e)) (q (w 0x239438e4915922a 0x179441b89150e46 0xc541ec862b0c4e 0xe1c53885e29783) (w 0x1c6c3b2875f122a 0x19242688a531782 0x2edc26b8401177e 0xe7c1108903075a)))) (q (q (q (w 0xfa42a2826b168a 0x1b7a1f4c50f0a1a 0x1dda26bc737022a 0x245639886498a9a) (w 0x133c1f0848f156d 0xf861f4850d1402 0x230c1f4c1a30a89 0x1324553830d092e)) (q (w 0x25e21f0cb4507c2 0xf844994a5381aa 0x2ede1d6850c87c3 0x1e0a5dfc38706f1) (w 0x131c2574bc1952a 0x13ec2334bc39756 0xc5442f87a307b2 0x2f162c185c289f7))) (q (q (w 0x2f1e25b84271481 0x7c40f6805514a9 0x2f261588b6114ab 0x15cc2b783cf0a55) (w 0x2f3626881ec9797 0x2f3e0c980db04d1 0x2f4628786810a5d 0x14e25e9c4cd03d9)) (q (w 0x2d421246758cea 0x2f5e3ce832497ab 0x1d025ecc45708f1 0x11ca5edc747062a) (w 0x6740f64bdd88ae 0xc3c23c4bdf8346 0x2f8e11c82ac97c3 0x2de25f2c4bf09d1)))))) (q (q (q (q (q (w 0x64c1344be78762 0x2fae1c4844e97d3 0x15ba5f6c4cf08ed 0xc543904bef8a46) (w 0x1fb626887ec97e3 0xbe25f9c1bf0969 0x6fc5e94bf5851e 0xfbc4f080e497ef)) (q (w 0x2d1e0c48b4697f3 0x7aa5fdc2dd0561 0x2ff6106818900e2 0xe5a5cacb9505c5) (w 0x13961b4833f09ca 0x2ffe010802703e5 0x99c1318a310aee 0x300e43885729803))) (q (q (w 0x21ea602c1a10a89 0x301e602852d0796 0x30261a781230841 0xe6e1cd83070739) (w 0x13721cec30b0731 0x30361008c0b88fa 0x21ae1ec886b06ed 0xbca5a0c2d31681)) (q (w 0x24442704c0f85a2 0x17f4462891185ce 0x3046227863f0c72 0x13a2489c4cb1225) (w 0x13b2609c4870996 0x132453f4c158992 0x306602e812a982f 0x303a60dc28f181d)))) (q (q (q (w 0x12fc2b74c1d8432 0x2126424844e983f 0x107a610c3950619 0xcdc3e14c23824a) (w 0x123c2394c258686 0xc76222831c984f 0x78a614c34f0019 0x7cc0e24c2b9076)) (q (w 0x115c2678a08985b 0x109c2b94a098f86 0x30c61428548985f 0x8ea619c28105f1) (w 0x277261ac509016a 0x15e261bc3ed0672 0x15c0f64c3989a2 0x98c056823a9877))) (q (q (w 0x70440a4c3d84ce 0x30ee61d81f2902b 0x14fa61fc37100d5 0x14fe2a485450796) (w 0x31060d381a103e5 0xfb61f683390a91 0xabc15881bd1461 0x3116213841e9887)) (q (w 0x311e223855909c1 0x312614882cf05e9 0x29c51c82cf0469 0x313626185729897) (w 0x1b2627c3870e45 0xe1c4c94c5180a6 0x210e15e884298a7 0x3156183830b0809))))) (q (q (q (q (w 0x2c625cbc3cf172d 0x1114423405380a6 0x2a9e2648aa6908f 0x2602444c4d11111) (w 0x59462449818996 0x28ae2938a2a9633 0x2d7a2ebc4f70bad 0x13245f24c4989a6)) (q (w 0x2fa60718be897cb 0x20525b2c2df16c9 0xfe41f6481589a2 0x1d4003807687db) (w 0x1de21c87fc80eb 0x22a3fec00b1705 0x10e4562408b82ce 0xc541c4837a958b))) (q (q (w 0x14be168852e9707 0x4aa536c02114d9 0x281262bc0070012 0x112a502c7c308ae) (w 0x640c04c599062 0x6061c486ae8033 0x11aa62dc3890d25 0x19140bc4c5d862a)) (q (w 0x318618a878898bf 0x2952631c02104cd 0xc3c4544c6580b6 0x1e2423e879498cf) (w 0x31ae02f81c498d3 0x31be2578c6d895a 0x31ae4468c6b1511 0x1a8a241cab30905)))) (q (q (q (w 0x11f43c84ab38716 0x2f5c23c4c718f0a 0x1d9c28b876a97af 0x31d60df8bc898e7) (w 0x39263bc3c707dd 0xc543ea4c798156 0x1b263dc6330fab 0x2ac1574c7d86e2)) (q (w 0x3206092816a98ff 0x13a2641c0df04c9 0x132c4dc4c858942 0x321e0cd86e69373) (w 0x1aaa644c3c70a59 0x16c42f74c8b8716 0x323610582f28bdf 0x11f429b4c8f851e))) (q (q (w 0x49c5ea82ae9923 0x324e25b888897ab 0x32560df84d11791 0x161264bc3ad13c1) (w 0x161264cc1130222 0x49421040c5818a 0x32760c784589937 0x327e266821503e1)) (q (w 0x12ca650c07103e9 0xab24b5c4b112d6 0x2ac15a4ca3845e 0x992653c265194b) (w 0x32a611786e7004e 0x32ae22d84110ae1 0xfbc1f983371251 0x32b619b84069253)))))))) (q (q (q (q (q (q (q (w 0x151a657c3910f99 0x25aa658c5290792 0x104c4b54cb386da 0x318e0118c62996b) (w 0x32de19f833d0a91 0x7d2296c22f0a59 0x8b46534cb98326 0x32ee26884b4994f)) (q (w 0x32f63f684d111dd 0x3265fc4b712d5 0x3841324cc18386 0x33160ca82629987) (w 0x2f5a622c39f1889 0x12ac2114cc7831e 0x332e094800c9993 0x30c2666c37f06f5))) (q (q (w 0x38c1334c319622 0x33461058c48999f 0x1522669c12714a9 0x123c66ac545161e) (w 0x6fc6684cd7851e 0x9dc06588da99a3 0x16c02f892291b7 0xb8e42682e280bf)) (q (w 0x3366143818704cd 0x13a427784c50731 0x8642498be499b7 0x337e26488f499bb) (w 0xc32670c5230a89 0x8645f24ce38726 0x339e16882ac99cb 0x1af2674c2d10add)))) (q (q (q (w 0x23aa675c0d5018e 0x32439748eb82fe 0x32438d4ced8d6e 0x1b02675cceb0d6a) (w 0x782677c17f018e 0x5fc45d48819102 0x78441d837899e3 0x1c9c0bf87869077)) (q (w 0x33d6265847299e7 0xeb44b68929083d 0xcf44234cf7888a 0x1f4c4f54cf9866a) (w 0x33f63e08afa99f7 0x1d0c35181ff05cd 0x340606a825699ff 0x24f2681c11515f5))) (q (q (w 0x14dc40784690a2a 0x24f63dc8589124a 0x12c2682c20105cd 0x9cc1724d07869a) (w 0x342e0c682669a13 0x89604f822504b1 0x98a686c371098d 0x153c3b94d0f850a)) (q (w 0x2c8e4258b229a23 0x1ddc689c54b0ee5 0x345e0ff88b29a2b 0x346622280d50ebd) (w 0x15c22ecc5d90cdd 0x1dac36b866f887a 0x24743cd87489a37 0x24c0d2808e8f37))))) (q (q (q (q (w 0x1dc2688a96923b 0x144268ec4ad0966 0x12fc5164d1f845e 0x33ac4d34a2d8992) (w 0x147c27949a78e36 0x348e21486069a43 0x1a32692c27d05c9 0x23143fd468d858a)) (q (w 0x6fc5a047fb8bf2 0x153c15d84f29a4f 0x11f43dd82e489e7 0x182a694c27b0572) (w 0x348a695c42d0852 0x36c1334d23885a 0x13c461e4d2d8332 0x34c60d388209a5f))) (q (q (w 0x11ca699c0bb0769 0x9c42c34d359882 0x34e63ce830c9a6f 0x311a69dc0c102b5) (w 0x17ec41885f9118a 0x34f653885fa988f 0x242243cc1c310f1 0x642344d3f8766)) (q (w 0x12f200cc47d13e2 0x11f43dd44bd86b6 0x1e8c2dd80188f77 0x14ec15c86730afe) (w 0x80410387bb05ca 0x191c00c47bb88fa 0x1eec13d857f0b76 0xc92323c201040e)))) (q (q (q (w 0x1eee3ce84791736 0x1b5a45cc06f1171 0x115c4dc4b9b8862 0x26e60be817f0ec6) (w 0x15ea6a0c3b30a21 0x121c2a24d438232 0x351e2a6872e9a8b 0x134422b818b184d)) (q (w 0x352e08a86d69a93 0x2e72683c4c11a0d 0x5f412c4d4d8412 0x354626685789a9f) (w 0x354e10581651521 0x2dca657ccaf0ebd 0x2dce38d86bd19d6 0xc326aac0d10af5))) (q (q (w 0xe4c1ca8acd0c46 0x124c3b24623930a 0x9ac437820919c2 0x26163a082e505ce) (w 0x253a6abc48b17c9 0x83c2fd87651062 0x35660fb82b705ce 0x138422684b7185d)) (q (w 0x17e42fd88c51062 0x15c41b68acc985f 0x356e291854717de 0x30bc174826b10de) (w 0x83c3b28d5d8722 0x351c3b581f71ab2 0x14544694d5f8e82 0x13a43b4886f1ac3)))))) (q (q (q (q (q (w 0x12fc6b1c6250ada 0x35966a3876b099a 0x20c46b2894f0ec9 0x26142fb85fb0f72) (w 0x351c3b582b7028a 0x351c51d876a929f 0x29cc25f8a7e9acb 0x351c3b584cd1aca)) (q (w 0x1a846af894f1acb 0x35726b3c75f02c6 0x253c6b387650412 0x58c3af86a11abe) (w 0x253e6a3876b0e82 0x1d7a6aec3910ebd 0x359e4188d5d089e 0x1a844c28d698bf6))) (q (q (w 0xadc107820d0eca 0x1a846af875e930b 0x35742704d5f842a 0x8342fc86a1118a) (w 0x148c25b886f05d2 0x1d040fb85710ae6 0x357c3b2843d1ad7 0x26166a3876b130a)) (q (w 0xe4c0858bff00e5 0x149c61d830d0806 0x6ac0d08c41035a 0x13a453f856d0c4a) (w 0x1dac25f84cd09da 0x15ac53f4d5f9a8e 0x1dac2668d5f14e6 0x62c5ee4d5f9a8e)))) (q (q (q (w 0x11ec23e876309a6 0xb942fb87b90a6e 0x189428a876910de 0x1d046a3876b0ada) (w 0x2c5658a87629adb 0x23141c384db08fa 0x1da443782e50bf2 0x130c56644db8e82)) (q (w 0x136c3af4d6f9266 0x35b425b85671ade 0x1d946a3876b056e 0x10f44a789851abe) (w 0x1e7226dcd470ed6 0x253e3b1818b08ae 0x14dc33c88c51369 0x130c186894f08fa))) (q (q (w 0x149c4a7c75f096e 0x15cc28a85230ed2 0x351c3b585710eca 0x15c4291886f09a2) (w 0x359421e8d470ed6 0x351c3b5898509b6 0xaf44a6875e89b7 0x136c16b4985884e)) (q (w 0x1d944c28d6a9abf 0x1dac0fb8d5f041e 0x136c36b87411a8e 0x23ec3b549858e5e) (w 0xe1c4214d659a8e 0x35b653f88709ad7 0x35c62668a3b097e 0x1da443784d1129d))))) (q (q (q (q (w 0x15cc28a85230a4e 0x1024288494f8ae2 0x35d64a785791ae7 0x21bc1728a750bf5) (w 0x109c3af8d750a46 0x1d0436b82bd129e 0x1e9c0ae4a7589a2 0x35c453a87649aeb)) (q (w 0x1cbc26d89851abe 0x1a8226dcd470ed6 0x26163af820d1ab2 0x1d9253acaf30e81) (w 0x10f44a7ca3b129e 0x19f414b867695e7 0x1454291876911ce 0x2bca6acc6bd0e36))) (q (q (w 0x33ac6a3876b14ea 0x1c6c3a086bd04e6 0x1e9c14f815a94eb 0x169c14b886495e7) (w 0x357e14d886582b6 0x342253ac4db14e9 0x35c657d87a70be6 0x29d436b82bd022a)) (q (w 0x1c6c39784db0d7a 0x2bcc2f944db8e82 0x35de47d876494eb 0x304a6bcc54f0ecd) (w 0x35e43974d7b897e 0x124c56685489afb 0x360614984c51aff 0x253a6c1c4db1af9)))) (q (q (q (w 0x35e43a0876b130a 0x2efc6b18764929f 0xd240f6875f0946 0x8d405a80b10846) (w 0x1ee440784d102fa 0x17cc2fb884f1122 0x1c6c3b4886f05ca 0x351c3b582210e82)) (q (w 0x148c6b78624930b 0x253c3b58d7d130a 0x253e3978d471b06 0x30fa4c2c2d70ae1) (w 0x29c0a8815502c6 0x30d45bb800b0162 0x8dc2b885730a0e 0x253c15b82bd0dae))) (q (q (w 0x351c3b5872f1b06 0x136c3b3494f8e82 0x1c6c3978221044e 0x1dac6ac857089b7) (w 0x1c6c35e827319d6 0x253c3a08b73056e 0x35e43978d4709b6 0x3445e2494f8e5e)) (q (w 0x1144cb81b9019a 0x168415181390396 0x17cc2fa87a70bd6 0x10e456641b9822a) (w 0x21bc6bc85230a8e 0x6e43a082e504d6 0x1bbc3a8843d0dae 0x6e621381db0e36))))))) (q (q (q (q (q (q (w 0x1d040dc82bd1719 0x1b5c15e88528373 0x1af46758273087a 0x1cbc26d894f0372) (w 0x1d046a3876b0e36 0x72e29185708373 0x2f9226dc11502b9 0x241465745eb8356)) (q (w 0x9ac35085eb0eca 0xb5417b82f302ce 0x6e43b48d470ed6 0x253e1c387ca8beb) (w 0x2e325b9c4cd1ad9 0x112c31f85ad1a06 0x1d7c213871b0d7a 0x30fe53f8c02978b))) (q (q (w 0xbe40b489950d41 0x32be3978115051a 0x1d9423e82211629 0x16246b2853b04aa) (w 0x169c3b385150f72 0x9dc68189a719fa 0x45465786bd19d6 0x82c38d85f50dae)) (q (w 0x1da43af872f0372 0x1b5c2d684da8beb 0x2f142268d530c7e 0x1d943af8391084e) (w 0x84610886a10426 0xe444d3cac70899 0x1d9417c81690d42 0x109c2b58b73051a)))) (q (q (q (w 0x1cbc6a986d7022a 0x2c5414682f2962b 0x6e42fa8211178a 0x1d7c3978d470ed6) (w 0x128460281ec8423 0x1d9c48186250a46 0xa3c61c85770a9e 0x351c3b582110416)) (q (w 0x21c22fac1b90e5e 0x2c5643b8ce10686 0x17d4147854f0ece 0x351c3b581b90422) (w 0x132c29f41b98e5e 0x1d8c3b2889f1826 0x1cbc2a6876a8423 0x227e0bc846c8beb))) (q (q (w 0x11a4236832d0909 0x2dce2468548890b 0x13b4461836d0619 0x234e3dc88d2978b) (w 0x792657c25102bd 0x45c6a14cfd82fe 0x350e263896a9a07 0x11a26a3c0cd1aa9)) (q (w 0xa7467e4d5582f2 0x17cc3e3884f101e 0x1da4437817f05ca 0x1c126acc71b0e82) (w 0xa7c14e81b91032 0x1c1438d817f1033 0x280a6b1c72f0372 0x1d9425f8be50922))))) (q (q (q (q (w 0x280a6b2c1f70402 0x35b62008acd0986 0x9ac13988770d7a 0x1d9c6b18d65172a) (w 0x1cbc0bf8d590a9e 0x17d40dc87050e36 0x20643974b958e82 0x17cc427871b101e)) (q (w 0x1d04437876905ca 0xc342938a689033 0x2064534c17d0f3a 0x1d9c26784571336) (w 0x1d8c2fa872f0a9e 0x115c4814819972a 0x20642a787671ab3 0x17d43978b950ec6))) (q (q (w 0x2e561de85209033 0x5fc6068931101d 0x5f42ef880e9263 0x1d8c26784570f3a) (w 0x1d9418682011262 0x149c25b84bf0986 0x1d9c21e85710ae6 0x1da42a782970532)) (q (w 0x17d40dc87050e36 0x206415e86d7056e 0x1d9a2efc7410e5e 0x177c2a78d1b0a46) (w 0x1d0440c82b7057a 0x177e2fa85530e5e 0x206626589751225 0x338a498c4dd0ec9)))) (q (q (q (w 0x25d62768a7f1456 0x1d9435084bf0992 0x7f60fb81fd03f6 0x11ec23e8ce50ec9) (w 0x5e400b892c99c7 0x33f200bc46908d6 0x198e3b486630b96 0x24b62e7858d02c1)) (q (w 0x93c14f817f03ca 0x177c671829d0cc6 0x1cbc0dc87050bea 0x94a331c71b0ed2) (w 0x1c6c0bf857d8afa 0x1da467181b90e0a 0x346e33185f50bbe 0x9641128119002d))) (q (q (w 0x17b42c489250546 0x1d4467e85c90b96 0x96200bc17f0dde 0x11a432785e51a8e) (w 0x34dc2bf864502f2 0x9c400b81b70366 0x5fc67186631a36 0x1c6c37787610ea2)) (q (w 0x177c2fa81b90e0a 0x5e397854f0ed2 0x2fa112c1e50e09 0xa34085810902ca) (w 0x1af406087c30676 0x14dc473825708f6 0x8942e587b90b12 0x266c1868c250e36)))))) (q (q (q (q (q (w 0xcee3b18457099e 0x93c49681b90449 0x1a0428a83b30676 0xa7c14e850f0a26) (w 0x17d40dc871b0442 0x153c3b3876308ae 0x15fa112c5df0e5e 0x5841298d4704e2)) (q (w 0x2efc30d85ad0bca 0x2cbc47a83490eca 0x7f40d881b70542 0x1d843a881e303ca) (w 0x115c267875f0dde 0x7620dbc54f0ece 0x15cc0a984b700c6 0xb5421e816503fa))) (q (q (w 0x45468186d70afe 0x1d843a882a3021e 0x33ac0668b9f0dde 0x94c12c827101a2) (w 0x172c3e385ed0b12 0x1d4411281b70b92 0x1c1438d86ef0ec2 0x1d8c2ef87690bea)) (q (w 0x1cbc2a78767002e 0x115c4cd8a690372 0x1d9c00b8763099e 0x5e2fa872f0a9e) (w 0x1e8c25b865d1369 0x11ec1a184691406 0x5fc147887719c2 0x240c6ac84530ec6)))) (q (q (q (w 0x33743b2854f0ece 0x1c1438d872f002e 0x177c3af85f50372 0x73c0d981de802f) (w 0x13c46718d5480c7 0x6de05a82348367 0x21c418685270ae1 0x197451d893083b3)) (q (w 0x18c36b87c7087a 0xadc0e781d50582 0x193c2c781e480c7 0x15f469b86450366) (w 0x1d840bf8ce300c6 0x18e3b3871b0dde 0x206c0be879d03b1 0x1d8c26784571336))) (q (q (w 0x17d40dc870500c6 0xa6414b82b70bbe 0x1cbc2a78767002e 0xa3c58a81ca80c7) (w 0x153c3b380630ed2 0x1cbc2ef8017056e 0x12fc60a40178bea 0x115c2938d3880c7)) (q (w 0xf245e241b3899e 0x7660ff82e28373 0x2cfa0fec80103c1 0xe4c61042259a46) (w 0x1f1c5b48266849f 0xb9c41585f30182 0x30ec5ff8a308583 0xb8e0ca8b8504c6))))) (q (q (q (q (w 0x300219dc4c90ec9 0x17aa2bec187102a 0x83c2be45c9841e 0x15f600b88f7097e) (w 0x15f22efcc3b1801 0x15f62fa87650b92 0x19a2331c289002d 0x9ac4a74815954e)) (q (w 0x206e3b4875f0ec6 0x2084496c4571af1 0x5c397881b0356 0x208606b800c9037) (w 0x206e382881b0af9 0x16bc27985bd0031 0xba4173827b0576 0x138c3d186670bfa))) (q (q (w 0x1bbc3b083871016 0x11f400b824d0e5e 0x1914694870a8033 0x153c1c3864702f2) (w 0x1bbc3b087630032 0x1da400b824d0e5e 0xb8c4968d308033 0x1c143af872f0032)) (q (w 0x15f43a0881b002e 0x69c67040198e0a 0x13ce3978d790577 0x33840e5834314e5) (w 0x61c0f9457d90ee 0x23bc0c38c008b7b 0x177a2dec5bd0af2 0x16f422c8523180a)))) (q (q (w 0x198c00b857909e6 0x16f6438857089e7 0x13cc0ca8d491879 0x1c1400c80170cc6) (w 0x6ac4ff40198bea 0x1d7c15b884889e7 0x2e32323c37f0e82 0x191c2b984271086)) (w 0x1cbc0d3881f06fe 0x17d425f87410ebe 0x66383ee 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(11,117660227911766),(12,8781614054971603075118),(41,13624279181),(47,133605092581515),(49,139104395854000),(58,11678122127),(59,139103389196475),(69,66498631687124958158471313),(81,12619095225769386475590),(98,123615100178949695544115210),(172,47833453641750),(188,23757471843),(189,1819509228529090594),(192,1134986279256858705),(193,1819510327638024198),(194,1324114369164140550),(217,9335156016811905482918),(219,116010960470195),(220,8892402621749917253808),(221,1342104577746755594),(229,1139547611231649980),(232,1425454),(236,2398346976349363945489),(254,157783140196394),(264,75263528306233309789995094),(274,170157800778040553344717729201773397532706),(277,11289920815357093109778),(293,124523639335178673135697940),(295,132505379938449),(349,1139547611231355057),(352,6789226013595078623279),(369,8781690611767021273263),(385,846779545692643467),(386,9335174031211086110920),(393,139104933011672),(396,1950157048700657686),(397,12027736550504451858438),(398,1040449725516693654),(400,103366643654795),(413,131406001733718),(421,181424519471114),(461,16107839632),(462,117112015749264),(465,1522279351851835410),(467,1139544311555875029),(496,1121530463943147702),(500,136905574121649),(502,9187478466036227449016),(506,136903762043084),(507,119311441690777),(552,8929224051753341321418),(554,74957828291419568188260376),(557,136355885244595),(567,133605092442251),(576,1621357445551800392),(577,297137347494842340577020051490),(578,108816532174566936611143718),(604,2941263),(605,122060556353741),(606,307042076661126502511570075692),(619,1080966175620202523),(621,19193618461),(626,15906709713),(633,1071983720075305143),(636,93696068076206599713513494),(637,1860049875002777687),(641,188023401275474),(653,188030649032774),(654,869297544366366874),(656,13724936101522781667380),(662,9298262511619103187123),(663,9150688559029829476539),(671,75264524673641213142171824),(680,224308694499386),(687,62129655578721),(701,14351864145614343323654),(702,9335174031207529119901),(703,1747451634491162658),(704,282280554242613596177798807570),(705,14942159955973048975366),(706,15089733908562725388294),(707,1842027226665943074),(708,3449143),(709,4169432579004432842800),(710,3514655),(711,3547439),(712,1364693503376367672),(714,3481873),(715,3514641),(716,3547409),(717,3449113),(718,3547417),(720,3416349),(721,3023135),(725,1116998272918749241),(726,3547423),(727,1769969632628015138),(728,1805998429646979106),(729,37480722248663320767070242),(730,14499591248083033849922),(731,219910647988282),(732,8228094636420488282251),(733,3186983),(734,139104597115068),(735,1540295401709166614),(736,3186987),(738,222109671243834),(739,19193585689),(740,139104395665583),(742,25841342136342),(744,4169432579003291918374),(745,3186995),(747,1819518576525467666),(748,3055923),(749,3187043),(750,3579082712255388074006),(751,71939314343690258917744806),(754,3547447),(755,297135834677153679078179749912),(757,139104395665584),(758,3416379),(759,1427696060947857442),(760,526953045662466066),(762,138552827920470),(766,3547457),(767,14647165200672710262850),(768,34458075653734221088358466),(769,3285347),(770,3318109),(771,14942313105852063088706),(772,1544791853705740358),(773,15052993570294320398402),(777,9335137990867450216649),(779,5369315354),(780,3514703),(782,3187027),(783,1139547611365736648),(785,616567590700032063271412637841),(786,1139547611231781084),(788,193528878342224),(791,1441187618846343197),(792,14161469587),(797,9298276039463033012434),(798,1396163716999209010),(800,238048629981232),(801,4169450593402942357552),(803,7896147821435609071664),(804,16912220219),(805,842273746773524627),(812,436899746758737942),(813,4464634531228745654297),(815,3088753),(816,113650834099513976659910712),(817,8892294519413861130326),(818,8929066404872709161106),(820,1139547610761756872),(822,100617327452256),(823,139104597016733),(824,157788039610424),(826,544999333096554552),(827,1950089428668399638),(831,133605831188693),(832,133605831123122),(833,4966629402),(834,16175128798),(835,15090724729621026455581),(836,130855441088611),(837,3416445),(838,15089999657227778498594),(839,23624032353),(843,8191327264457543041159),(857,999910181373714586),(870,122060555894859),(883,1094477526137757862),(895,1139547061341593814),(900,1139543212379734217),(901,123616834470152191827386402),(902,19193847863),(905,139104396050513),(971,783705507583754289),(972,1639378441399271468),(973,8855301942176215605295),(974,1071983720075436198),(975,14832836817),(976,9150233644884560453681),(977,3383655),(978,1445712111812001830),(979,3383583),(980,2629919),(981,121508719665298),(982,1117019159009239136),(983,1445681871819456550),(984,1616858794464968760),(985,2941215),(986,157784281120816),(987,102816283074587),(988,3449209),(989,8781690634858845749391),(990,4464634540573453647920),(991,1117012018828288152),(992,157788039708728),(993,133606233923782),(994,8781690611216795689130),(995,3383599),(996,1139516821147566234),(997,4464621029226963402808),(998,544999333096456248),(999,1693419988130340967),(1000,2892063),(1001,2891798),(1002,227056064061520),(1003,12322934004627232448586),(1004,851278747542053002),(1005,3481959),(1006,100617260687510),(1007,12282380438),(1008,3088695),(1009,100617260548153),(1010,119311240405195),(1011,3023183),(1012,193522435891229),(1013,3547162),(1014,102816082608270),(1015,11142297321521979711530),(1016,102814672461867),(1017,1860090012746776623),(1018,1094477526137757846),(1019,828762948495417479),(1020,9335147008512400974026),(1021,1445717609773015088),(1022,8929066404873044705419),(1023,1441214007528063023),(1024,2482463),(1025,8855139778499468304443),(1026,828762948696744083),(1027,8191322754810400415879),(1028,1080955727306866742),(1029,27649646672),(1030,1094477525801844870),(1031,11437526296992653131814),(1032,999917328803635350),(1033,8781690634857973473415),(1034,9335174030111239061704),(1035,2482202),(1036,1085497268072161446),(1038,725165861937872960),(1039,139104396050640),(1040,824242854582894726),(1041,1121523864993988761),(1042,1139547611231568050),(1043,1139543212849643722),(1044,2629654),(1045,35738154827798),(1046,851266649557827642),(1047,6752228991040782237832),(1048,3514721),(1049,2892097),(1050,176478126571600),(1051,3481935),(1052,132504104665248),(1053,360328655341477930),(1054,139104395927753),(1055,10537361542),(1056,851266649558089786),(1057,29319845686888028321480733),(1058,247613398103517356856889933858),(1059,133605160050886),(1061,3481903),(1062,176474837868582),(1063,3383607),(1064,544999330948808760),(1065,2398346976349900914710),(1066,1544765462205054998),(1067,1292563883072208918),(1068,3449175),(1069,2810143),(1070,157785757630486),(1071,3383639),(1072,3088727),(1073,1292563883072307222),(1074,2250768520160596934678),(1075,1292563332980850710),(1076,963870386218524806),(1077,391858252927287366),(1078,7896071198661306482710),(1079,9150548936445525671993),(1080,16980353224),(1081,2892119),(1082,14315123807345938333762),(1083,1139547611231617208),(1084,12617998475),(1085,136903694680231),(1086,1139516821147631770),(1087,103366643826827),(1088,194067023913002),(1089,194067023912998),(1090,999917878961684627),(1091,1071959527463968934),(1092,129755929600175),(1093,1085473625686343855),(1094,133606502359210),(1095,292766964349526054),(1096,3383631),(1097,2892111),(1098,23690084422),(1099,9298280537558256320614),(1100,1139547611231748312),(1101,2744607),(1102,5369282582),(1103,13209463093723203682342),(1104,9335137999662871871633),(1105,1914091971287842864),(1106,5839044630),(1107,111606940434502),(1108,1044962120432017583),(1109,1134992872366907451),(1110,8486340029205837258813),(1111,8929061886975671803965),(1112,13208413754460270542886),(1113,35737886392342),(1114,7084297404314104045593),(1115,7563885732483294199948),(1116,8781492448984833335435),(1117,26391433494550),(1118,1085498366040080551),(1119,1035930179346415643),(1120,842274297670213779),(1121,1085498366644265136),(1122,3481969),(1123,138554573168849),(1124,1441187618644942865),(1125,103366642786347),(1126,170977212579878),(1127,2028448957264014187361744988487686),(1128,247607957051759257103510880262),(1129,1896143544348737592),(1130,1693419988063002680),(1131,226503757889584),(1132,292766964349526058),(1133,4464580488031405129753),(1134,1135028616293875868),(1135,175934544551992),(1136,1116976274834137143),(1137,1585335794821365789),(1138,183626025934918),(1139,1693419988129865753),(1140,13208332681418425950255),(1141,31435871654542306642878486),(1142,130857051578507),(1143,130857051480203),(1144,1441218405574565936),(1145,1693419987928932408),(1146,1139543212849643690),(1147,1974494),(1148,1071959527463968910),(1149,139104597450972),(1150,1139532765609935048),(1151,999917328333758611),(1152,136355885498585),(1153,1139547611231699126),(1154,139102986403957),(1155,139100838338653),(1156,999920077649698963),(1157,9335169527061367455956),(1158,1103514963975757970),(1159,8781695141208057757871),(1160,911220592314652408002562760752),(1161,1085497268072218825),(1162,16912957536),(1163,108208195993492474487914566),(1164,1139544860908855483),(1165,1080959577744744497),(1166,936836693155233932),(1167,5111711970866040685487522242003084),(1168,9150449786876590481433),(1169,133605092835482),(1170,3449191),(1171,999917328870465671),(1172,8191349782456284315798),(1173,132507124990160),(1175,93698650796001910482845718),(1177,16712106200),(1178,122059885076619),(1179,233649442512938),(1180,136355885326525),(1181,12953551008),(1182,8539496118570289373311757392994342),(1183,1094477526070509718),(1184,136905573728361),(1185,1094477526070542490),(1186,139104060407869),(1187,139104395927756),(1188,136905573990601),(1189,119311374540934),(1190,436899745752383536),(1191,544997684231807032),(1192,3023201),(1193,1094496769738989718),(1194,139103120760986),(1195,4464621029224815722543),(1196,136905573982409),(1197,999917328870744214),(1198,72846562344924362912047160),(1199,1080982122229792827),(1200,8154384215269987958920),(1201,47834258948118),(1202,1139547611231625431),(1203,19261038684),(1204,8191300235709865795606),(1205,133056746307754),(1206,122059885224090),(1207,851278746333962378),(1208,157236001456153),(1209,1094498968359362743),(1210,76473524293743486061379729),(1211,134156727935186),(1212,30790016974870),(1213,1441220604597829661),(1214,3547158),(1215,14832697501),(1216,132506990731457),(1217,9187564047074940551344),(1218,9335151500565276999836),(1219,23019135056),(1220,436896997980028950),(1221,869298094524833945),(1222,1085498363892015185),(1223,931027632500577751654765961241),(1224,19261038672),(1225,6510215194),(1226,6509772817),(1227,157234122432534),(1228,47833453641753),(1229,139104194674893),(1230,130857051701387),(1231,436899747228958742),(1232,22482264144),(1233,53331683262534),(1234,102815746965565),(1235,53332488618010),(1236,436899747228860438),(1237,138554573168861),(1238,1094477526070411403),(1239,2809878),(1240,5839142934),(1241,53331682869270),(1242,1657386792527921249),(1243,47833453879322),(1244,73451135836049853315932199),(1245,1085498367583994039),(1246,12282175623),(1247,23623114825),(1248,106115221422225),(1249,16242204894),(1250,15906660574),(1251,1139532765609959624),(1252,869297544769020057),(1253,9298240007917235052746),(1254,2343067),(1255,121510599155912),(1256,23624130657),(1257,1139516820946133145),(1258,544999333566357584),(1259,3514711),(1260,508963389251969106),(1261,136904768684215),(1262,8486502191785355919560),(1263,563003284097794077),(1264,999917878962176135),(1265,15906619595),(1266,157236001693722),(1267,1139516821147484313),(1268,1657386792527863856),(1269,193521630584924),(1270,53332488618058),(1271,2515308503280075497729613917339700),(1272,13208413754460270772294),(1273,100617193570454),(1274,103366643826845),(1275,106115154460838),(1276,950360688727310483),(1277,71939609680746622754275463),(1278,1121527164602958040),(1280,1892574),(1281,1139547611231781064),(1282,8966189604093008986312),(1283,8781695141208057888968),(1284,16309346502),(1285,130857387704518),(1286,53332488568849),(1287,133603213631627),(1288,111606940532753),(1289,1121528814340243664),(1290,5369282586),(1291,6510215238),(1292,56631359103056),(1293,114905878110295),(1294,8818566106408933826770),(1295,16175169744),(1296,599230082293228958457462407307),(1297,114905475268678),(1298,436896997980028953),(1299,8966117537701804040339),(1300,14228742344),(1301,139104530301141),(1302,1139543210836107409),(1303,8929061901822569136274),(1304,98416425255046),(1305,22415990864),(1306,11806425149669825175577),(1307,101167352135815),(1308,116560246309013),(1309,139104395952316),(1310,62127373238289),(1311,1040432130444902538),(1312,1139540462862344379),(1313,188030649032726),(1314,47834258948121),(1315,8523395679382683443335),(1316,238048629981240),(1317,66498779238544706291056793),(1318,130857051963501),(1319,1139532765811146906),(1320,999917878962077719),(1321,47832514355250),(1322,8781442908838840983698),(1323,12655605966224876904504),(1324,277330306866276256178634063906),(1325,56630687514646),(1326,1121529913046376658),(1327,133605428494551),(1328,183625354764368),(1329,86749319959964239933218841),(1330,968358042658816138),(1331,139104932790485),(1333,122060555313227),(1334,999917328870269063),(1335,1139543211641413819),(1336,28790497360),(1337,139103053611165),(1338,176475576098838),(1339,9335169527061367455961),(1340,8892402627248079315142),(1341,1094507216106086601),(1342,1085498367919333575),(1343,1085498367919333552),(1344,22416023622),(1345,8892402627796627103889),(1346,3579082717203458818077),(1347,9335119975917305544858),(1348,133606502359242),(1349,62476231120297846563905718228315865154),(1350,1094477525197996179),(1351,127005942538390),(1352,106114684551321),(1353,62128916742166),(1354,183625354764362),(1355,102266259726491),(1356,8781668103664690380955),(1357,9335169527061703000269),(1358,120960373448843),(1359,113652309244507547402813512),(1360,1067477921022230682),(1361,8523395679932774801543),(1362,307039356319737415769300418588),(1363,16175087821),(1364,136904701575321),(1365,1085473625417711761),(1366,62871706699349633019265160),(1367,23623245921),(1368,139104395853929),(1369,79172421288017),(1370,133605830836371),(1371,8781695141208057913558),(1372,139104395952245),(1373,1589832797848731696),(1374,1974487),(1375,21542740060),(1376,436899745752383544),(1377,194068164870200),(1378,1139543761531543739),(1379,2891802),(1380,6510215190),(1381,534854176828931903333271257224),(1382,136903761952921),(1383,122060556165259),(1384,136904701575351),(1385,53332153073689),(1386,62128917241881),(1387,1121502421899804825),(1388,139104932995288),(1389,1892567),(1390,1139531666232508604),(1391,1085498367650693201),(1392,1121523865061171353),(1393,119311374540951),(1394,1139540462862344349),(1395,102814740201606),(1396,1949911),(1397,1089974476467519658),(1398,76473598085222827482857642),(1399,76473598085223930349969590),(1400,35738154893334),(1401,227053110976534),(1402,2343063),(1403,4612231017208580898872),(1404,8965964399367460831366),(1405,157233853972505),(1406,9335174031760506552529),(1407,56630687957018),(1408,1094478076094898330),(1409,30790016974873),(1410,72846562326917117336223944),(1411,1089988771796639923),(1412,136904768684225),(1413,626472924403076050965243756749),(1414,106115490054193),(1415,138554908754137),(1416,9298280542513307263160),(1417,508963939007725616),(1419,1612413468148555814),(1420,1121502422637977753),(1421,133606636576966),(1422,931005870027791519697861410912),(1423,30225285546889652440678410),(1424,103366643630219),(1425,233657696911407),(1426,563003284097728541),(1427,9150404751430072582169),(1428,237501021913168),(1429,102816284008602),(1430,8855256846250518388753),(1431,1094505566838538410),(1432,102266796220470),(1433,1071953480082661515),(1434,4464548965583463874585),(1435,176474837868586),(1436,15089733922307694616582),(1437,1441220608355999797),(1438,117269494144196338226946082),(1439,122105197422654854925770786),(1440,139100771664029),(1441,990907380299210769),(1442,133605831155925),(1443,1071953480082661511),(1444,103366643802266),(1445,1090001967144059050),(1446,133606166700245),(1447,122060556288147),(1448,5839044633),(1449,6510215242),(1450,106113610752145),(1451,1094478076094660755),(1452,76472675500278829288685715),(1453,1094501717608415436),(1454,1094498966815457414),(1455,1071983716719780010),(1456,103366643761299),(1457,27649646684),(1458,8006855301971831169081),(1459,1139532765609918618),(1461,238055474987055),(1462,589329282504743856253971128342),(1463,114912589840528),(1464,999918428382363802),(1465,1121523315305423032),(1466,6899906535768877908119),(1467,8966135548799832473746),(1468,8486502191235264069766),(1469,8486502191231237513350),(1470,133605831139506),(1471,2028404386888390116771249403281414),(1472,8966135551548611543186),(1473,1504258906900848657),(1474,1040432681274695830),(1475,64684099083895969310842941),(1476,1360143716006101039),(1477,8781690629910171271334),(1479,1040449725651321031),(1480,6862837375892594237487),(1481,1049460773398061206),(1482,13724936101522781741108),(1483,134706416558269),(1484,1017935575335125146),(1485,7895909093815544946774),(1486,1657386792259026961),(1487,2028404386283927224983282201542662),(1488,1089992620221554834),(1489,1035880694544719911),(1490,9335146998065966678170),(1491,9187564047074940698790),(1492,9187564047075276095689),(1493,130857051988138),(1494,62127104802833),(1495,6862837375893399617562),(1496,463924093771759633),(1497,1035927976296177703),(1498,7584096330),(1499,134156727894231),(1500,23018946630),(1501,188022327492663),(1502,56630687973450),(1503,183626025934922),(1504,12323506031599903498314),(1505,1135039063466459306),(1506,72846562277375322411892912),(1507,1139516821147066461),(1508,8781496958631842013354),(1509,1139547061408858300),(1510,96768768688294),(1511,824256600088977543),(1512,1135043461848514738),(1513,1085464278964977830),(1514,999910180568653971),(1515,8781690634858845749382),(1516,1094505566838505638),(1517,1035945574924869696),(1518,1094505566905884838),(1519,130854300278954),(1520,1071983720075149383),(1521,8929070911221921038482),(1522,139104396050608),(1523,73450730043779953600913542),(1524,968374537145409671),(1525,23623114769),(1526,127558852591782),(1527,1139547611231781052),(1528,1035927975692394550),(1529,1071980969685639343),(1530,136902151110816),(1531,1085470326346080422),(1532,67103352950441142543122578),(1533,9298023807093816131738),(1534,96218677125255),(1537,139104060244156),(1538,136905573728423),(1539,1135044011536875687),(1540,122060555919499),(1541,13577348635934797389872),(1542,111225640025577860217970735),(1543,1139516821147680944),(1544,76472675166977817078931504),(1545,1121528814205984944),(1546,132506990543024),(1547,132506990485680),(1548,914332989407846546),(1549,1139547607875936432),(1550,1139543209829425336),(1551,139104597450940),(1553,999920077649698973),(1554,133606166700233),(1555,1121527164602957990),(1556,13624295558),(1557,184171419263014),(1558,71937949248593409650835594),(1559,97025631923314147166126128),(1560,76171514204269011489194167),(1561,106115154444448),(1562,134704335896755),(1563,8597218688323234226386),(1564,1818799),(1565,1071953480082833547),(1566,1089973376754573478),(1567,9335137999664952344752),(1568,130857521504398),(1569,6936818041062713122950),(1570,122056126210131),(1571,11843372707403870634032),(1572,127005405601962),(1573,7822288785896996495509),(1574,139102986543292),(1575,1080963972637270070),(1576,112163810410637),(1577,7584096282),(1578,119311374590104),(1579,102265051635847),(1580,28790497372),(1581,702640713217220636),(1582,1612345848116207654),(1583,27381350499),(1584,1135033558256771143),(1585,101167351849095),(1586,8781442908837834277003),(1587,1044962119425318983),(1588,9298276032309361516649),(1589,1094504467326779566),(1590,8781713152855103619243),(1591,1071986468854382766),(1592,9150675058121249792105),(1593,9298249001915302977622),(1594,1071960077957988527),(1595,9039904513996642492566),(1596,819740354534367366),(1597,194070715228240),(1598,130302598029450),(1599,846779546229465235),(1600,842261651407437968),(1601,968375087236792473),(1602,8892402627797902033067),(1603,1094477526137757873),(1604,138554908754131),(1605,1089950282312196177),(1606,106115490054319),(1607,136902151209135),(1608,13872496542763753201720),(1609,111063225196653),(1610,103366643810479),(1611,1094496769738989703),(1612,15089733908563463725062),(1613,999920077112828061),(1614,133056142172327),(1615,1085463728873414798),(1616,8781438402490166026375),(1617,1094478076094898346),(1618,842270998262898835),(1619,842274297670353043),(1620,1094477526137757831),(1621,9335169510015715664027),(1622,1117012018828206232),(1623,157233988427815),(1624,1139547609755197624),(1625,1089992619617501354),(1626,1090000867028189339),(1627,136903225057464),(1628,8781474434036232470663),(1629,124258371362986),(1630,1017916331868340363),(1631,133054464344173),(1632,102815814008966),(1633,968375087236792467),(1634,1040432681274720431),(1635,8781690634858845888646),(1636,1022438075786420378),(1637,102814740267142),(1638,22416072774),(1639,968375087236694151),(1640,127006546550959),(1641,8781492448984833540251),(1642,1135044011537268920),(1643,1135044011537260737),(1644,100617059246230),(1645,76473450493253091390259344),(1646,139104932995265),(1647,139104396001450),(1648,1139547611231748280),(1650,139104396050625),(1651,1139516821147631786),(1652,1139544861982597307),(1653,117659959230487),(1654,963872585039691799),(1655,8486186851289478258711),(1656,463901001410535446),(1657,9150620988537844391975),(1658,1085495069049110694),(1659,133605092442262),(1660,133605092892873),(1661,62128917282838),(1662,1360143716006092842),(1663,11806780977473848311855),(1664,1396163716999208998),(1665,14351864159359312551942),(1666,1441214007528095791),(1667,132507124736170),(1668,1441187618913443865),(1669,101167351906439),(1670,138554573168781),(1671,1121502422369714342),(1672,16241131579),(1673,16241369184),(1674,16913416288),(1675,292764765258956817),(1676,122601989398551),(1678,9335115475067665465499),(1679,1099011913835569335),(1680,309521584144439989845096759330),(1681,122408351372412926619615298),(1682,1441218405574606873),(1683,139100771704989),(1685,123315045737123898500644930),(1686,1040432681274515591),(1687,837770698042949747),(1689,73147908243494456064647314),(1690,8781690634856228503694),(1693,19194372122),(1694,21542740048),(1695,1094496770007195795),(1696,134156727500947),(1697,9298249016214524870826),(1698,1121530463808970936),(1699,14351864157160289263626),(1700,136905507004591),(1701,963856087936098331),(1702,1657386792259166225),(1703,1396207697397170198),(1704,16175055023),(1705,106114617417881),(1707,139104396042416),(1708,1139547611231740086),(1709,9335174031207529119897),(1710,963832448436281361),(1711,274752016621166614),(1712,1693488165703065656),(1715,1932161895470120977),(1716,1445773135714107409),(1717,34155733486830477644267549),(1718,1139547611231625369),(1720,292766964819116057),(1721,1099011914708263090),(1722,3383322),(1723,9335151500566752788566),(1724,133055268962363),(1725,1139547611097522352),(1726,133055269781590),(1727,1121528812058116249),(1728,1139547611097571481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569657,get4 s2569657 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569657 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe4c35081ff0c8d 0x29cc47d8527061a 0x18c53f8c0305ae 0x17d425f87410cc6) (w 0x31b447a46478032 0x640ed864708b2 0x244a323c5f5097e 0x12fc6354663872a)) (q (w 0x1cbc3238d791037 0x191e2fa801903b6 0x1d7c15b87fb05cd 0x11f400c87410402) (w 0x10f46b586d68ff7 0x21263af8573084e 0xb9c489c29903c1 0x199c2fe858f125b))) (q (q (w 0x1fec42484b7181a 0x1da43b1872f0402 0x643a085f50eca 0x5f423547fb8c8e) (w 0x24c61c38d3c9093 0x15cc2b884c30365 0xadc15e86d714e6 0x63c3ce893105ce)) (q (w 0x5c22b82010e5e 0x191c3fd8d790eca 0x17d43a0875f0e5e 0xe5427741b38032) (w 0x109c4a644898912 0x12fc5f78625056e 0x19a2323c72f1af2 0x29fc350879d8726)))) (q (q (q (w 0x191c0fb81ff00c6 0x1892323c75f097e 0x253426e8427096e 0xa243fdcce108f6) (w 0x1d9400b854f0ece 0xadc17385f9118a 0x1d94100875f0e5e 0x1d042fa80190c8e)) (q (w 0x1fec3b349ff8366 0xb9c2fc854f118a 0x29a62be8d788ff7 0xa243fd82bd0dae) (w 0x80400b875f0e5e 0x6cc4ff86470eca 0x6600c87410bea 0x15220d9ca4b0619))) (q (q (w 0x191e145848d0802 0x1f1c33385fd1259 0x1da423e880b09c6 0x1c1410084cf0ec6) (w 0x13243b2838709a2 0x1cbc14487fa925b 0x9ac53447fb802e 0xaf461786d705d2)) (q (w 0xe1c49687fb056e 0x132438287650402 0x1d043af872f09a2 0x30f200cc0190bea) (w 0x30413347fb830e 0x27fe0af892d82fa 0x292e294849b08a1 0x78229fc53f09d1))))) (q (q (q (q (w 0xb92534c74f03fe 0x1d3c3948a7384ea 0x2da60ff894c962b 0x1c825c6c2750d9d) (w 0xe2453081bf16be 0x18cc2d688910e1a 0x11ec3384b5f8c7e 0x2d7e5af8bea8ce3)) (q (w 0x1e9c5ffc63317d5 0x5ea606c70d1803 0xb94173826d040a 0x11346958d230d1a) (w 0x1c343d386330be6 0x23c60ff88f0840b 0x1fc617387f103c1 0x113c31f85fd0b1e))) (q (q (w 0x1c5c0ff8c218712 0x744635cc0d024a 0x19025afc16f16be 0x113c158863f056e) (w 0x4940fb8389037e 0xe245644c6d8e2e 0x31b66068c6c99c7 0x303438b81251841)) (q (w 0x2d7c0fb8c6d03a2 0x30466c4b5f82de 0x772636c15f1843 0xac413381b102fa) (w 0x57c15b810f0182 0x163c2d682e702ba 0x300463641dd8bfa 0x346e31f8bea9803)))) (q (q (q (w 0x30040e881ff03ba 0x1d1c0608a8e9803 0x16b44488b8302be 0xe24227863f0c66) (w 0x6042274c019802 0xc0e0de83029a53 0x31b631f85ad18d9 0x2d7a698c54b0e95)) (q (w 0x15842254d379802 0x17cc319853905ca 0x15862d387a70f72 0x1a6469cc2750e1a) (w 0x358e34e8d558d5e 0x152c06087f50d55 0x1fd631f85ad02be 0x3596373854b0d55))) (q (q (w 0xe1c35484ef0342 0x1fd63fa844f06fe 0x35963fa819b1ac9 0x34dc35786ad1ac6) (w 0x358e6b186ac9a6f 0x2d7e69b828716be 0x2ff469bc06f0019 0x8340df81f116c2)) (q (w 0x112c09982e49ad7 0x163441885f313ca 0x35aa6b7c5e3109e 0xb741574d6b85ba) (w 0x7dc277878e9af3 0x14ec174847b09b2 0x1e9c1bf87b90be6 0x360e0ad89b30b4e)))))) (q (q (q (q (q (w 0x36162f987a70e19 0x43c15782b7162a 0x35bc12a82211b06 0x1ca4372827501aa) (w 0x2d7c0b18d6a9b0f 0x362e2d6870c9b13 0x363e2258d8d8c7e 0x1b4c38b8d918862)) (q (w 0x44c2c14d938e9e 0x57c0ae80d3019e 0x18fc0bd8d958b5a 0x277c22581f904f6) (w 0x1b3c2188b251b2f 0x366638f86e90e32 0x46e002859f0235 0x36622cfc56102bd))) (q (q (w 0x8846bc4d399a72 0x360c6ccc255021e 0x361a6b7c0d51ade 0x36443934d839a72) (w 0x7446c187950dc6 0x2d7c0b18d931b12 0x362666082b49b0f 0x1732400c80103c9)) (q (w 0x36760608d9b8362 0x98c13282b502fa 0x3686590800c9b3f 0x36964de8da385ba) (w 0x32a40064da79182 0x2fea6d5c1291b53 0x26f40064dad8386 0x26fc1c288949b5f)))) (q (q (q (w 0x6645a548958622 0x36c13282670556 0x4a420c800d1952 0x1e425a5c8c11b4e) (w 0x58c5a54da78a96 0x34c61178d309697 0x361e5af8b4b1b0d 0x277c2b0870d0d9d)) (q (w 0x347a2b0c28704d6 0x145428b874b082e 0x35e431b87b90a72 0x364c2188d310896) (w 0x158613585610da6 0x1b943a7826b1add 0x35bc14387289adf 0x277c37145618ac2))) (q (q (w 0x9ac2b0874d0f2a 0x2d7e5af81631b0e 0x217c288839f1775 0x21443b985f30a2a) (w 0xabc15b8af705ca 0x361e1108a529adf 0x4943ba87771ade 0x35be3a1871d0b56)) (q (w 0x36c64de88c11981 0x19b46d9c2b5050e 0x36de3d4815c9b6b 0x1ddc6b781251b69) (w 0x8aa6dac16f16be 0x36644f24db98a96 0x25ec2f987a7109e 0x1b6438e85ab01aa))))) (q (q (q (q (w 0x35e26ccc7770e86 0x332a6ddc7770cda 0x36f6460826501b6 0x36ec14387770cda) (w 0x2d7c6da81631b32 0x36d6249872296bf 0x36d26dfc3890d31 0xf7a6e0c6990412)) (q (w 0x7426e1c2fb05fe 0x311c1734dc5837e 0x37066df8dc11b6a 0x7446e3c1ff11b1) (w 0x37260d88699037e 0x7fc0e84dcb8e1a 0x37126e6c6a5037e 0x18741d18003167e))) (q (q (w 0x10a41958d2310ea 0x2eec1ee844f085a 0x9b406a8dc30896 0xe1738dcd05ca) (w 0x1e9c42c85f30c66 0x152c6e48dcb0b4e 0xe8e15a82af056e 0x246c216c49309dd)) (q (w 0x113c001837f03da 0x5f417381f70a96 0x21642f9863304b2 0x3542d387a70b12) (w 0x2b32001c2210e1a 0x15242838bc3154e 0x1c946e48dc10a8a 0xe2a583a30006)))) (q (q (q (w 0x74413f85fd1191 0x11340df85e90c7e 0x1ba434c8dbf0b62 0x9fe2988d8f0e3e) (w 0xb24162855d0562 0xe8e0758003056e 0xa4c0928b5f02c6 0x17bc16645e996be)) (q (w 0x141c2498bc2859b 0x1c322f7c5470a92 0x58c0c08dc19322 0x99a2f4c5e90e52) (w 0x15146e4c0f90342 0x5526e5c28b0a8e 0x20aa028c2b100a2 0x99c06081ed1236))) (q (q (w 0xa940d081a70926 0x26f40068051056e 0x14b458780bb0a92 0x23040b1822f1b96) (w 0x3e443d40518516 0x1446e6c26504c6 0x17a45af828b024a 0x4242928a3880a3)) (q (w 0x141c25a45e98a8e 0x37461368b3e9b9f 0x1b3c303885305ce 0x10a42ae86db0d96) (w 0xf74225832b0862 0xbfc42c85f30c66 0x26cc4b185a70f4e 0x13043914dd382b6))))))) (q (q (q (q (q (q (w 0x1b3c59284b10402 0x2b341a88dd301aa 0x43c5fe81d10bde 0x8e420c82ab0442) (w 0x2c411c880d0162 0x1440b7812906a3 0xb7415645ef96be 0x37564b389e49ba7)) (q (w 0x8043918db50a7d 0x74446c8dd783ee 0x375436782cb037e 0xc544744dd58362) (w 0x74436e89251bb3 0x27940df84570b4e 0x114c6ea84310d9e 0x124c29f4dd58a26))) (q (q (w 0xe1c3c5821b1bb7 0x1c9421880d50cb2 0x105c6ea854b0dc2 0x17bc32cc10f1ba6) (w 0x17be028816f16be 0x11e429e80290bd1 0x225a6eac50708e6 0x1e246ea85451526)) (q (w 0x5f465081d102fe 0x43c11082ab04b2 0xc5444b4dd58062 0x15244d983dd070e) (w 0x31840c884769bbb 0x377429e83dd061e 0x162406a8dd50a22 0x43c4f285a710b2)))) (q (q (q (w 0x80444b81ae9bab 0x7840be817f03ee 0x6c40df81d103ca 0x27942d4884b1ba6) (w 0x375411c810f0e52 0x49c00680311bab 0x17bc3948129082e 0xa4c028816f16be)) (q (w 0xb8449b45ef96be 0x57c4bc89378b52 0xac40d881bf03a2 0x6fc5fd4ddd856e) (w 0x32860df8ca09bbf 0x80436e86230dbd 0x7dc65081d102fe 0x17cc12c82e702fa))) (q (q (w 0x1c342d387a70b12 0x36b41108233001a 0x157437080d51af2 0x17bc6c784310a96) (w 0x37865af805102de 0xf826f1c96702bd 0xd3421185090a16 0x378c06085e9159a)) (q (w 0x36b4119800d0062 0x1c9436784311af2 0x17bc5af8de10a96 0x2d7c149805102de) (w 0x379656685469bc3 0xc346f3c4970a91 0xd346f5cacd1bd3 0x37b629285090846))))) (q (q (q (q (w 0xadc15782211bb9 0x25e449b870c9bdf 0x3546ee493781aa 0xe144c44ddd8442) (w 0x2cfc4154df18622 0xb7415881bf03a2 0x8846ee885304da 0x35437d87811af2)) (q (w 0x10ac2178df10c0e 0x1b943c0875d1b1e 0x37846eec72901aa 0x7922f7c0510bde) (w 0x326f0c17d008e 0xa2c6de4df381b6 0x3469684589beb 0xaac0948419096a))) (q (q (w 0xa2c4608df5045e 0x17bc14588c11b4a 0x1132028cb5f00a2 0x1a722f7c3891b1a) (w 0x369638b8163181a 0x43c5954df582de 0x2f6c42c83dc9bef 0x10640ad8b2f0b4e)) (q (w 0x3541eb810f0556 0x151424987489bf3 0x1b4c2188ded19f6 0x3546fc82930e9e) (w 0x2f6c47481d09bdb 0x115c49281bf0e8e 0x144c2d38dd308a6 0x35e4087841702b6)))) (q (q (q (w 0x3542a5874b1bda 0x2d7c1eb87171b4a 0x37326d2c0510e9e 0x1d3c5af8d310516) (w 0x353a028c0511b4a 0x7fc4154d318b12 0x7b41108d4e9b4b 0x7442c481bf056a)) (q (w 0x20ac6d285a703ee 0x5bc0928def0e1a 0x1c743a186a31a32 0x176c44f4d4f80a2) (w 0x1dbc59e817f062a 0x1dc44bd862304da 0x7dc10089250be6 0x1c3441585a70f4e))) (q (q (w 0x35416586f10eda 0x2ff4406489f8ee6 0x152c3b98bfb0252 0x374c5fec777037e) (w 0x152c44f81d1037e 0x1c746a781630db2 0x1443bb874316be 0x9940908df29a9f)) (q (w 0x19b40b788c11b66 0x353c14580510eee 0x170c0dd4db396be 0x36ac3b945c38b06) (w 0x58c2a5866d1af2 0x230402887771b66 0x1466a78b5f0516 0x113a5afcd310b4d)))))) (q (q (q (q (q (w 0x10c46944d3198b6 0x376a6a7c44b1a62 0x7dc29f4db38432 0xe241c386a89b9b) (w 0x2f8622b8be09bdb 0x17be39485ef0d5d 0xdec390830f1635 0x1c346df872514c2)) (q (w 0x1c343944b1b8a96 0x18cc2d688911636 0x5a40b28d4f0c7e 0x30454787849637) (w 0x16b4448815f14c2 0x1e226f7c63f0c66 0x57c53080c1151e 0x18fc31985ad1122))) (q (q (w 0x353c1c48dee9be7 0x37be117854b0d56 0x37bc6a781811be5 0x3043e98d4e9bdf) (w 0x5946f78df384ca 0x14458d828302d2 0x222c1528bd29bf3 0xc3c1ee488b8426)) (q (w 0x1dc26fdc45708f2 0x29840e88ab31116 0x344a445c17d02fe 0x5f4445876f1bf6) (w 0x162442c883704b2 0x1ddc38685a70b52 0xa34110871d01aa 0x309e22b8c269117)))) (q (q (q (w 0x11b41a481b10d11 0x5fc18a8a9503ca 0x21ec29e8ab68d13 0xf8622b8c2707c2) (w 0x1dca613c31507b9 0x309c2a5876f07c2 0xf5c38685a710b2 0xf8638e80d50eee)) (q (w 0x6fc1098cd30845 0x7443b88349073e 0x1a24559837d07be 0x37ee06a8a61062a) (w 0x1a0420b852f055d 0x1dbc22b85130a1e 0x249442588371bf6 0x1c342d385a910b2))) (q (q (w 0x1c743bb83e11a26 0x5a46fc888b0a5f 0x1a06028828d00a2 0xad26fdc66d0eed) (w 0x36c0068dbd0386 0x37ec14188c104ca 0x1460288df90d02 0x9fa340c48f08ed)) (q (w 0x3ac00182c9058a 0x109c6fa85ef084e 0x5bc0a2813d0562 0x31ac6e2427f80a2) (w 0x5bc0a2813d0562 0x9d42ee45ef80a2 0x1d3c394879501aa 0x9fc2f78d629b7b))))) (q (q (q (q (w 0x17be2138d8e84ff 0x7dc1008bc50e45 0x17a446c83c90f3e 0x6c40df80c103a2) (w 0x340188bfb1bc6 0x1c9416582331b5a 0x152c2f787170d9e 0x9fc0b1840d084e)) (q (w 0x363c39445e980a2 0x17a602884270bd2 0x364c69c8d6b03a1 0x17bc6c787268bdf) (w 0x9fc0b185e91b7a 0x9fe1108051084e 0x17a60a2813d055d 0x17a62f4840d1af1))) (q (q (w 0xa4c13fc05104fe 0x177606a85dc8bdf 0x17f45fb8b2d05d1 0x112c635863f03a2) (w 0x58c2ee87170d32 0x8841358051084e 0x177613f81a3033a 0x17742b08a530e4d)) (q (w 0x17bc13f826b0442 0x14b213fc0510bd2 0x9fc6e5852d879e 0x30046b245dd80a2) (w 0x1aba2f7c16304fe 0x9fc2f78b2d9802 0x17be13f828702c6 0x17bc0b78b4b04fd)))) (q (q (q (w 0x2f166d387949697 0x8bc5a585618ac2 0x17a42ee85ef04fe 0x5a46f7427f80a2) (w 0x9fc58d828302ca 0x5a458d82831be6 0x1c3213fc27f02ca 0x1c1c0ff85dd83fa)) (q (w 0xac435181b1037e 0x1d0c0a28163027a 0x1c1a09ec05104fe 0x1b642a58bfd113e) (w 0x9fc3a1877702de 0x19b438e413d827a 0x4f613f8777027a 0x17be13f8d6f1b31))) (q (q (w 0x26f458dc3210019 0x36ea5fbc1451697 0x17bc1168bf7081a 0x4f6028827f027a) (w 0x17a22f7c5111a25 0x222a09ec051027a 0x24e42f745e99bf6 0xabc204877707c2)) (q (w 0xbac6d883e1881a 0x10342f482b5055e 0x14413f813d02d2 0x9cc065885280a3) (w 0xf241a18404827b 0xc3213fc5470a8a 0x86c27745ef892e 0x2fde034830c9117)))))))) (q (q (q (q (q (q (q (w 0x1ad25fecceb02bd 0x1ae2593c8e1164e 0x1b12470c8e11242 0x9e459f49218a96) (w 0x57a600c82b05ca 0x24843644d138192 0x61c4f981f29a73 0x554261806a9ac7)) (q (w 0x15cc11c800b0172 0x2b40844d658396 0x21dc29482391472 0x35ae01c82931266) (w 0x35be01c82930211 0x112a6c7c1c903c1 0x1ee44188539120e 0x2322483c5f70bf6))) (q (q (w 0x7fc2fe81dd04d6 0x36c625f878c9b5b 0x36f628a84270ce9 0x18a6e2c56f0ae6) (w 0x8043b84dcb8436 0x35966b282ae9bdf 0x5bc21e82d3024a 0x37d65668d6a9be7)) (q (w 0x1440b18df98986 0x10e46fa4dfd8aee 0xd342114df58c4a 0x100456688711bff) (w 0x8e409380b51ad6 0x37cc0b18dfd1bea 0x27a26fec57700a2 0x80417385f9118a)))) (q (q (q (w 0x13940d380909c03 0x35bc2a488690042 0x2fc56682930072 0x49c63e85710a52) (w 0xf5c157887f081a 0x9ac6f2487f8986 0x1c343d385f305ca 0xadc2b38e010e46)) (q (w 0x12dc25f84c310fe 0x1440e88df302c6 0xaba701cdfd0aee 0x1892702c573081a) (w 0x13a26b9c5231ae6 0x381e2bb84930436 0xb9a704c831155d 0x38361008e0b9262))) (q (q (w 0x2eec0be84ff04b1 0x9ac01c848f035e 0x17cc34482e50f06 0x2164492884b106e) (w 0x16a43d381f70b12 0x354386882b0b4e 0x381c2bb87230f16 0x381415b8d731c1a)) (q (w 0x7446f98dfd1c06 0x1d1a6fec57700a2 0x130c3448acd1552 0x169c492857700a2) (w 0x1c342d488371096 0x252c3404e038e2e 0x381c55787489c1f 0x1c343d386331c06))))) (q (q (q (q (w 0x7446f98dfd0e2e 0x35aa6fec57700a2 0x37d411c80091c1e 0x5f40bf876f1bf2) (w 0xf5c2bb822104b2 0x1c342d385891a32 0x2aa43b74d6b8e3a 0x24942618689159a)) (q (w 0x16a441b884b0b4e 0x15dc028871d0e1a 0xb9c7038dee9beb 0x35ac6fa8e05056e) (w 0x1c7438687a70be6 0x37cc0b18dfd0e86 0x35ae2bb805103a2 0x37ce10083871821))) (q (q (w 0x6c4440c8810899 0x37d62b982b1084e 0x381a6fcc37f00c5 0xadc5b44dfd9b02) (w 0x1ab413a869896d3 0x381e25184229c07 0x15c4157857308b6 0x116e21e82d3024a)) (q (w 0x1c343934e0f9682 0x228e45185a89c23 0x1e347088201070e 0x279413a87c09c27) (w 0x279270acdf30e46 0x9d417285f30f4e 0x38666f987229c2f 0x14542b882b71c2e)))) (q (q (q (w 0x3856087840d1c2a 0x8041c38c2f0ffd 0x386e13a8a529c2f 0x387640587c703c1) (w 0x386c3918201070e 0xac415781b10442 0x9d46c282e49c3f 0xadc2b58e191b0b)) (q (w 0x12dc7098e151c3e 0x11ec1bf888a9c27 0x1ee4418853b089e 0x9d417285f70bf6) (w 0x12fc7094e198aee 0x2512710c1d11c27 0x80467d882b084e 0x2516393878d01aa))) (q (q (w 0xe1c4a684271821 0xadc6c287230402 0x25164a28e151c3e 0x21c412c866319e5) (w 0x1c9c70285730442 0x122c53087869823 0x7dc27684e906fe 0x20dc60882b71056)) (q (w 0x3542d385a90b12 0x30462bb87271c22 0x9d46e282b71c31 0x113c63d87209b8b) (w 0x13b4274837f0916 0x30446e2821b18f7 0x7442bb8e21128a 0x13d42408a8a9c23)))))) (q (q (q (q (q (w 0xe042da8651153e 0x112c1dc8315070e 0x18cc5dd83dd089e 0x169c3d387b910b2) (w 0x1c5c06a870d112a 0x38443a2873f0e9a 0x12fc70245b58aa6 0x17cc17282b71c0b)) (q (w 0x88410087a70ee2 0x3544bc88b30e1a 0x16d43a1871d0b56 0x1446b58e0f02de) (w 0x381a2dac1d10aee 0x15c40e58573121a 0x2d0421e82d3024a 0x27a610089e89ad7))) (q (q (w 0x381e46081291b5d 0x8044f481dd0ccd 0xac44de8cc09c23 0x151c24b861e9983) (w 0x3866566861f8a92 0x37aa70fc28b0986 0x15bc21c83cf0516 0xd3c2584deb8ae6)) (q (w 0xa9c51b800c9c47 0x15dc7114e258252 0xa944de800d1c4f 0xa2c4608e251b3e) (w 0x7446f5ce1f1bd6 0x38a643c800c9c3f 0x15dc0288e1f0b69 0x38ae0c6800c9c3f)))) (q (q (q (w 0x33064608e071981 0x2672716c22f1b3d 0x38be2bb8a8f08b2 0x63c22c8c290969) (w 0x23042bb8267137a 0x13d43c24e31854a 0x14d41ee83db062a 0x38cc47a878c9c67)) (q (w 0x16fc29a4e3588b2 0x38d4245878b0f1a 0x1ee442c81af08f6 0x20ac2d381f70402) (w 0x3dc12f8e3582be 0xadc1528e310182 0x362207bc57700a2 0x389471680f7146e))) (q (q (w 0x3de46081d11982 0xc2423d832508ed 0x11641da855f031e 0x12fc25a84230e92) (w 0x389c1a784b70ad6 0x38b44de82a5001a 0x3dc6608e251b3e 0x14470f81d107ae)) (q (w 0x3de2da88c10aee 0x8043b884bf1c4d 0xa9471780c11056 0x367c0068d89845e) (w 0x330415b8e25137a 0x74446080f70e86 0xa1c2bb80510b6a 0x25444f540f78b6a))))) (q (q (q (q (w 0x2aec4f545b593d2 0x2aee1008951870e 0x22021e9c3d31471 0x22060e88ded0f36) (w 0x1e3a70fc4450ebd 0x1ffa716c6df0596 0x78a419c9eb1066 0x163c2d688c9195e)) (q (w 0x113a657c1ff0bfa 0xe246578e2f8c7e 0x1d0471bc71b0d42 0x387c0e880f7088a) (w 0x152c3b34e3981ee 0x57402381ba9c77 0x163c2d6817f03ca 0x2cf431f82110b82))) (q (q (w 0x9b40fb820103f2 0x1d844ef8b250896 0xa4c3b584310dde 0x11143a0871b0dae) (w 0x58c70f8211852a 0x38f60e880f71c72 0x161271fc607167d 0x15746958dc70096)) (q (w 0x3441bc89bf089a 0x345c30d863f019a 0x1a844378caf0712 0x1d7c3a0871b0ed6) (w 0x11143a887610dde 0x21bc4ef86d69c83 0x1114721c7410ed6 0x38f472081631c3e)))) (q (q (q (w 0x2ca271ec1d101ee 0xb32594c389195e 0x39061218caf8392 0x32ba6b2c2d31ac9) (w 0x232417381e104f6 0x17ca657c5fd0b1e 0x163c0f147f38fe6 0x113467d863f04a2)) (q (w 0x12dc4514e45870e 0x109c099857302ba 0x385c61782e71c8a 0x1d8a722c201070e) (w 0x5fc187847b08ee 0x78c1bd84e302fa 0x17e43e38891118a 0x391415b82e70be6))) (q (q (w 0x37f43b283870402 0x15dc3a0871b0dae 0x387c0b184451c8f 0x1fce3f982e89c93) (w 0x12fc61fc577187d 0x1d943f98e4b83ee 0x39160e8871b1c8a 0x2efc4f5835b0695)) (q (w 0x10ac305435b93d2 0x393e2258e4d885e 0x5744df80d11932 0x17ec3d3883102be) (w 0x391415b82e50be6 0x1d0438d886f0dae 0x1d443b086ef0ebe 0x58c72484451c8b))))))) (q (q (q (q (q (q (w 0x3dc0e88e3d1c72 0x346e6d68d1a9c73 0x38f635087410ebe 0x2dae31f8b6b04cd) (w 0x3dc0e88e3d1c71 0x1f763ee893e9c7b 0x9ac4608dab1b3d 0x1d9c1178abf12f6)) (q (w 0x7443b584310a96 0x77431f844a9b57 0x253415b87f304d6 0x80472587649c93) (w 0xd3c0304e4b83a2 0xa940318089010a 0x230400681291b3e 0x392c044c287137a))) (q (q (w 0x39240fb82010eca 0x26fc7264e4b83a2 0x5743d385870c66 0x394616182c70266) (w 0x44c00a85851c99 0x5740f189bf013e 0x17ec3d387c71062 0x3944173882b0be6)) (q (w 0x1e9c31989be9ca3 0x4cc59f815d0c0e 0x394e215842f0586 0x8043b280891475) (w 0x392c2138e5103ee 0x38f40b186d71b56 0x1d84377875f0e82 0x3dc0e88e390ea2)))) (q (q (q (w 0x3de0ff8cae8113 0xa1c10d88bd04cd 0x111404448bd8aee 0x28ee06a8da48113) (w 0x1c743518731057e 0x37c41024caf8eee 0x1a6c39e80d50712 0x1c54375872d0e66)) (q (w 0x29a414c8da4840b 0x16a42a6884b0d5e 0x1ca2534c0d50e1a 0x8145348e398a9a) (w 0x1a6a102c019195e 0x1c543988a69981a 0x7fc4898da4995f 0x1a246ac86a69c7b))) (q (q (w 0x212c41b8e3d0d56 0x169c2d4854f124a 0x392e2bb80d50e1a 0xadc25b8e010e45) (w 0x148c0e5862511f6 0x10f4725854f0e4a 0x3954725871c9cab 0x640b78e55995e)) (q (w 0x395e04481d1040a 0x30ae0bf8c2b14c1 0x1b4272cc4311bc5 0x364638a873d1b22) (w 0x225c3c484891409 0x212c41b878f0d12 0x7dc1008793124a 0x15342a785a70b52))))) (q (q (q (q (w 0x15dc06a870d1056 0x364471c88ab0913 0x393e2c38e4e9b23 0xb1c399872d0dd6) (w 0x18cc06a8df10586 0x393a72dc70d0f4e 0x20ac17281f904da 0x1e9c2f986331cb6)) (q (w 0x1b4406a870d1be2 0x1c54375872d0e66 0xa6414b89369cb7 0x39762bb8688852f) (w 0x20dc42585a7124a 0x2b3272fc70d0b52 0x398603188770726 0x1e2a731c7830f0a))) (q (q (w 0x398e7318d591af6 0x7dc100826b1cbe 0x17cc14b882b05ca 0x354386854f0f4e) (w 0x39961bf8a609cbf 0x1c8c2a78e6300c6 0xb940fb820104d6 0x20dc2f982e71cc7)) (q (w 0x4540ae85a90f4e 0x396c72f86cf057a 0x399e0b181d11b22 0x1b6472f82bd0911) (w 0x744733871d0e62 0x22400c8e5702c6 0x1ab414b8a728913 0x1e9c42585f31c7a)))) (q (q (q (w 0x38f606a870d0b52 0x2654150829b1b8d 0x32bc71e871d0d32 0x2240e88019195f) (w 0x2942f84e578912 0x1ee442c85391776 0x22cc52985a703f2 0x35439d82750e1a)) (q (w 0x1e542f98b148be3 0x22ac386854d0f4e 0x25d43c84e678be2 0x9d4734c78d1b62) (w 0x17cc0fb820105ca 0x153c14b87a71056 0x15dc2f88e670e1a 0x161c7264e6781aa))) (q (q (w 0xb9c225827b03f2 0x1e9c2f9863305ca 0xaf408a889502ba 0x1c7438a87270d9e) (w 0x399c38f86e90e32 0x395c0b18e678032 0x122604481d10912 0x395e6ac86890e8d)) (q (w 0x6434e8c0d0e2d 0x303604484890e86 0x153c3a78e570e95 0x169c49285770a9a) (w 0x27942d488371096 0x1d2272bc717022a 0xc541c38a9f1572 0x109c21586070ca6)))))) (q (q (q (q (q (w 0x26cc22583570656 0x395c3a68d93136e 0x1ee406a873f0e8a 0x27943d386330b4e) (w 0x58c38b86d3022a 0x12243a1872b181a 0xcae044801903a2 0x1226706855d1575)) (q (w 0x11ec24484930e6d 0x113a244c1d10a92 0x30f25b5c0f916d6 0x1cf42918c0d8342) (w 0x2dac2a485470912 0xcac1c481ff0516 0x2dae04481d10d36 0x7940ae80470b85))) (q (q (w 0x18fc0be858f0b5a 0x99c06980cf03f2 0x3e46f18b250896 0x1bac14584310912) (w 0x3032244c1d10e5a 0x3932606c54910ee 0x1a1c227844b070a 0x179a6c9c58d1062)) (q (w 0xb9c17482c3058e 0x5f462e4e578bf6 0x11ec2438c3d0e6a 0x3176145854910ee) (w 0x11ec2868b170e69 0x148c67083051a8a 0x23d42438458860b 0x7940d8830517ca)))) (q (q (q (w 0x3e4200826702fa 0x7dc100873718ba 0x364c2e7864d1cae 0x3ac2bb84890e7a) (w 0x1bac1458531049a 0x58c36887330e5a 0x22400c8b6b03a2 0x124c2a443058656)) (q (w 0x265258bc28b0913 0x31763578b6b8536 0x39ae14582c1057e 0x7fc736c54d0d5d) (w 0x22ac1604e6b9cd6 0x39c63238a049cdf 0x15dc530837f0859 0x1e2444b8e709ce7))) (q (q (w 0x5742d488371ce6 0x1b943c78793022a 0x7dc100854d0a9e 0x15dc73581631cde) (w 0x1aaa735c1d10516 0x153c15b81cb16d6 0x124c66d4b6b8582 0x7dc48d8b170802)) (q (w 0x15dc0b7843d16d6 0xc1473581d10516 0x2c5e04480190656 0x153c15b8d5b115d) (w 0x280a5b5c28b0582 0x356e43b84bf0802 0x1e2c43b8dc919c1 0x2c2c6f24dc98516))))) (q (q (q (q (w 0x113c225837f084e 0xa2c2bb88770a46 0xdfc53087849bcb 0x379425f80631826) (w 0x16a43d388370c66 0x4546ad86e09bcb 0x153c6e48de502ba 0x58c5b581f70402)) (q (w 0x640e88e6b162e 0xc14195828b0112 0xadc2be8772860b 0x5bc0ff82c10a9e) (w 0x39843b9457d8d46 0x7dc10087710a9e 0x58c36c82bd0582 0x7442a687770afa))) (q (q (w 0xc14398832b0516 0x63c61e43058112 0x17cc1508d748afb 0x24b258bc2e711b2) (w 0x23240f1815f04d6 0x18fc2fe858f0b5a 0x58c34d8389089e 0x365a496cb250da2)) (q (w 0x1a6c0b186d10862 0x1cb4375892d03fe 0x3dc31f492d8e66 0x5bc1c4812d089e) (w 0x3de39986eb0d36 0x99c72680c11bc5 0xb1c135817d0b0e 0xb9c17481e30586)))) (q (q (q (w 0xc544488ccc9ab7 0x11ec240863309de 0x16bc29d844b0ca2 0x15dc16182e11ca6) (w 0x7dc6c9867b112a 0x18fa240c1f90402 0x3934666c44b1b2a 0xb9413d8b3f0b0e)) (q (w 0x8040fc87370902 0x364c2fd85cf1ab6 0x24b407b81630da2 0x1bac3968733112a) (w 0x244a07bc0190e76 0x572489c5a91096 0x244e489892d8536 0x35d648982870581))) (q (q (w 0x145423d837f13a9 0x10f447d8be500c6 0x246c356854d0d5e 0x5bc6ba81f703fe) (w 0x744195830501ee 0x244c58b416f8112 0x5743388be49227 0xb8437186df0536)) (q (w 0x8040fb88ab057a 0x25d625f89748ce3 0x12c453f8a2b1451 0x153c0d887911b62) (w 0x8f42a682a30f2a 0x17b42f982e508aa 0x4540ae85a50f4e 0x8f62bb86e30f1a))))))))) (q (q (q (q (q (q (q (q (w 0xb94319827b1c9d 0x364c0ae85fb0f4e 0x1bec3728895022a 0x1b7a22ac75d0f02) (w 0xbec0514b1780c6 0x2cf459f861d0c0e 0x118422e85349aeb 0x5dc08a82a29b2b)) (q (w 0x10ac6ca8d7502ea 0xdfc1ab8895162e 0xb94225844f04f6 0x1ee442c85f30c66) (w 0x16942d387a70bda 0x2b0a151c20103ee 0xdfc59e844f04f6 0x1b6c3658b171a06))) (q (q (w 0x57406981150daa 0x153c22a82a302be 0x7e4338823d0a9a 0x58c48981f70402) (w 0x74407580f702de 0xcac12680890032 0x205c0f040f7860a 0x1ddc4ba877282df)) (q (w 0x1dc4351854d0a9e 0x244c0fb820103fe 0x7442bb80f70e62 0x28ac18640f78112) (w 0xa8e6b68876847b 0x15342a7874f0e96 0x3dc395832b0516 0x2f843a343058112)))) (q (q (q (w 0x7945c1837b02fa 0x18cc3a5858f1122 0x113c150854f0c7e 0xcae2bb8389132a) (w 0x2a2c22acab10e91 0x10bc215837f070e 0x1ee4319844b089e 0x153c2d387a70e9e)) (q (w 0x1b4c08a815d0a9a 0x2254195869d02c6 0x640e883050e9a 0x1cac3a1873f0e8a) (w 0x30f2044c08901ee 0x29fc5b740f7993a 0x15dc25f84b100c6 0x5f41358266860b))) (q (q (w 0x17b60f182e90657 0x16a43d3884b0be6 0x22622280888d97 0x179a36ac4870a91) (w 0x7fc16045e78e3e 0x2a2e6c782cc902f 0x1574558c55510a1 0x15cc11c887e962f)) (q (w 0x1ffc716487f8396 0xf3451c4be185ca 0x1ca251cc10b0206 0xe415800301aa) (w 0x32760e885770f36 0x124c29f81f70005 0xe0928577193a 0x6c449b83a30e51))))) (q (q (q (q (w 0xadc15782b10442 0x4940e885770006 0x1ab2001c1d11c6e 0x35521d1c7271476) (w 0x15745944a3b98d6 0x1c9c35687950746 0x26e43b34a3b9476 0x15742a5876503b2)) (q (w 0xe2459488f1188e 0x21bc0ecc76b03fe 0x28ec350871b0ed2 0x3592001c1d10006) (w 0x311e0928e0f087a 0x1a8438d81d90ed1 0xc13582931476 0x1e0a001c1d1188e))) (q (q (w 0x5fc0d7848f0926 0x24bc0f241d982fa 0x1fc40fb820103b2 0x1e9c2c4884b0be6) (w 0x35438685a70b52 0x28ee2bb8dd6925f 0x236412182c90bcd 0x1ba415881b10fe6)) (q (w 0x31ae023811a988f 0x32762f987a702ba 0x28ec6234d03819e 0x340a623c7290a62) (w 0x236441582e701a6 0x311c15b8a3b1a07 0xe449786e90e32 0x494096829501d6)))) (q (q (q (w 0xe14242831a9477 0x12441d837d177e 0x57c04f811b04a2 0x163430c817902ba) (w 0x19143068655124a 0x78434685cb0b9e 0x94614a87f311b2 0x7dc1008ddb0ec9)) (q (w 0x13c4128431b8aee 0xabc15882390362 0x946007800903a2 0x20ac17380cd1939) (w 0x3c12882b711b2 0x32128c1d1052a 0x40c02084858172 0x16340af80c11a8e))) (q (q (w 0x78416485cf0afe 0x1fcc0d8826d11b2 0x1bbc3b087510562 0x3340688c9c8c1b) (w 0xadc46c882b05ce 0xe418d82510c1a 0x1d84377871b0ed6 0x74414a8a3b0ea2)) (q (w 0xa4c2988125025a 0x35ac05c8b5884a3 0x259a128c251087a 0x9b46818225844a) (w 0x1d6c3bf86f90f2a 0x386c52989371be2 0x173a18dc0d50e1a 0x340c0f0855d18b2)))))) (q (q (q (q (q (w 0x19562ab86748c1b 0x2a5241dc2e10aba 0x61404f811b0092 0x22440f2815d02be) (w 0x18fc319858f0b5a 0x2cf469185bb0896 0x147c4284185967e 0x20ec0c285bb84f6)) (q (w 0x1ca439388950c1a 0xc6c38f86e90e32 0xabc15882210362 0x49409681d1052a) (w 0x1e5218dc00f1c1e 0x9b43bf86f9044a 0x17cc6e182e504ea 0x20ac2d387a710b2))) (q (q (w 0x89606a870d1be2 0x6ec31f80470fd5 0x61469185c10896 0x6160fc8b3f167a) (w 0x1c9c68188950b76 0x1c7c37487190e52 0x3c18d82b7044a 0x383c09681d1052a)) (q (w 0x8841708a528637 0x212c2f982af0fe2 0x8942d487a7056e 0xc84406460d8e1a) (w 0x34c6f14a3b855e 0x61659f81851a46 0x28ec15b8d030b76 0x1c9c44a854b0e4a)))) (q (q (q (w 0x1c7c37487190e52 0x74414a831b0c1a 0x9447078125025a 0x2ec46184028637) (w 0x1d9406081030216 0x8840fb820112f2 0x18362bb82af0fe6 0x17ec4188b170895)) (q (w 0xe430682b705ca 0x1c6c3b4886f0ed6 0x383c09281d10636 0x1836044800304a2) (w 0xe541c9897f0365 0x1fcc100876509de 0x1d920d9c1250aee 0x1240f28bbf1372))) (q (q (w 0x27c068811b008e 0x22443b3815d02be 0x17cc2a587a70f8e 0x1dac0d982b705ca) (w 0x68c3a886ef0e36 0x1834135831b0356 0x22400182511c1e 0xe09681d1052a)) (q (w 0x6ce14588c11695 0x340c128c4931b99 0x383434f86950d52 0x15dc0d982b7102e) (w 0x744145812d052a 0x6cc68d86a08367 0x34cc21141b383a2 0x16465b897f123e))))) (q (q (q (q (w 0x34032808d012e 0x35ac15b82c103ee 0x26f46cf822f1182 0xc6e01c828b024a) (w 0x54c0478cb712fd 0xac4006806500ae 0x6cc4de80390636 0x4940e8828b1182)) (q (w 0x7dc0ff87f48367 0x1574225431b8aee 0xc6c0ee82c10c7e 0x383c0e88287165a) (w 0x205c3468d2a83bb 0x18fc14389bf089a 0x1a843b583891b5a 0x7743a887610dde))) (q (q (w 0xc0d98e0f03a2 0x17f459d41dd8112 0x1bdc3ac877d030a 0xdfc227854b0c7e) (w 0x22540068065012e 0xc6e0fb812d1b4e 0x25fc18680bb123d 0x19404b8393072a)) (q (w 0x80418d800d0f1e 0x2c6c15b82c103ee 0x26f44608d9f045e 0x74414a8039050e) (w 0xc6e7078125049a 0xa1c6cf822f1c75 0x383c0ee831b0ed6 0x22409280030366)))) (q (q (q (w 0x2ca4349400383a2 0x724165855d0bce 0x784173824302ea 0x10c44b341b38fe6) (w 0xadc0d941dd8d26 0x14c40ee81ff05ce 0x1e9c2f985a91096 0x7760c089908367)) (q (w 0x7fc22688311cad 0x1b3c34c8dbf0862 0x6cc386871f0dd2 0x4dc22641b38a62) (w 0x1b3c34c8dbf00fa 0x173c49b85971062 0x78209bc1e111b2 0xab425f81b10f36))) (q (q (w 0x7440e585730472 0x7dc182891a8637 0xadc15482e70bcf 0x77442585f30636) (w 0x49c0ae85a90f4e 0x336a0eec10f081a 0x124c4978549068a 0x7fc48d86990d5e)) (q (w 0x4da18dc57703ee 0xabc15882210362 0x1c646c986ce826f 0x17ec0ba80d50e3e) (w 0xadc17388d91056 0x6cc0ee831b026e 0x38dc14981d101d6 0x19620d9c00303a2))))))) (q (q (q (q (q (q (w 0x7762bb855306a2 0xc6e15482a71ba5 0x15dc3948dd50019 0x21fc0938129082e) (w 0x77401c8127081a 0x12fc4b541dd8252 0x11409c43518dbe 0x161c11485831c9a)) (q (w 0x37f43bd878b02f6 0x37c412c8175001e 0x7640f28dfd0eae 0x37f439180d504da) (w 0x7e44128351001a 0xb9c17281f70402 0xadc15382a905ba 0x212c2f9803903ba))) (q (q (w 0x16a43d385a10b12 0x49c0ae85a50b4e 0x43c20b81290832 0x1160d9800303a2) (w 0x311a09cc4310dc1 0x3ac2a98039125e 0x6ba0ecc55305ba 0x7dc100817d1b6a)) (q (w 0x364c2e78e5703ca 0x1c7c37487190d9e 0x14c40758039125e 0x2f920eec2b10362) (w 0x38343918db50436 0xadc6ee8039125e 0x74402281d903ba 0x11614981b30006)))) (q (q (q (w 0x6cc0228e470421 0x15ca022c00303a2 0xe8a0d9c1d11c26 0xadc0d941d994e6) (w 0x353c2f9840d03b2 0x43c0ae87a70c66 0x265434c41b383a2 0x1e520d9c10f0366)) (q (w 0x360c11286e30596 0x371460841dd8aee 0x7440ee8e21128a 0x38840fb84ec83bb) (w 0x360c70a8e5106fe 0x1b3c393844b089e 0x77438f86e90e32 0x5743d386330366))) (q (q (w 0xc0e88577021e 0x120435641b3808a 0x7fc48d86950d4a 0x370c3f881d91a62) (w 0x216442585f30c66 0x1c342d385a90f4e 0x2da20ecc1d101aa 0x1a640ff81371ca2)) (q (w 0x1c7c37487190d9e 0x31ea09bc1d103b2 0x38843f8894503ee 0x364c6c185fb0b9e) (w 0x1ba438c86cf0e4e 0x6cc09b81dd0e3e 0x11400181d10aee 0x4dc7228e42826f))))) (q (q (q (q (w 0x28e2022c003008a 0x36c51b8267003a 0x6ce4608cca826f 0x4dc0d988c11b45) (w 0x7440448deb0516 0x381a0d9c0450006 0x4dc6d141d9850e 0x1140ec80891182)) (q (w 0x8bc2b041dd8006 0x7642bb81dd1af2 0x77600180450366 0x84609b88c11b41) (w 0xadc15285e70581 0x8460e88d9f0422 0x30412f80391c69 0x330415b82a51c62))) (q (q (w 0x15dc6cf822f0422 0x364c2fd421183a2 0x7741438210844b 0xc04481b303b2) (w 0x38ec3b541b3808a 0x1f4098815c83bb 0x18fc2cb858d089a 0x7fc1c48dad1cae)) (q (w 0xadc6fa4211849a 0x38441008e0d096e 0x1a846fe8765070e 0x367c11781dd0422) (w 0x230409b800d0252 0x1d8407585310516 0x3922108c6d70dde 0xf4c08642299ca2)))) (q (q (q (w 0x21c425f856d14ee 0x8bc0318039072a 0x1d940fb81d91b3e 0x8a40ff86a10402) (w 0x1d8437786d70422 0x1b5c6d582870ea2 0x22400180450366 0x153439b400383a2)) (q (w 0x157439e40458f1e 0x784173844b0532 0x1e4018809703ee 0x21a20d9c1d1123a) (w 0x2b34083810d0036 0x12c209fc069027e 0x2242bb81b3118e 0x16a44258419040a))) (q (q (w 0x5743d386330be6 0xc0e281d1021e 0x12442a441b38246 0xdca0eccacd061a) (w 0x55c05d81d90982 0xe4c6bf415785b2 0x106409f81b302ae 0x7440018205081a)) (q (w 0x54a09fc2930112 0x2ec2f7415785b2 0x2b3416c854902a2 0x2aea0d9c15700d2) (w 0x7642a4804508f6 0x109c21d8437159a 0x81409f82930366 0x4fe00181d10112)))))) (q (q (q (q (q (w 0x38620d9c5770961 0x7140d984c30526 0x25a0d9c1230832 0x35cc27280fd034e) (w 0x37fa0eccce110ee 0x1a445b81d9076a 0x10f411a8e190616 0x1a4566810c83b3)) (q (w 0x76405c814f0072 0x39540d98293087a 0x640e88089027e 0xa2c6bf413f8006) (w 0x76605888048367 0x542108c5771255 0x125c18680bb079e 0x2b3416c85490a8e))) (q (q (w 0xa2c70c42298516 0xd460d08ce085b3 0x3d413282670476 0x26f40068067029e) (w 0xdce220828b181a 0x35c133819f0205 0x1cda1b9c3730172 0x7444408abb0532)) (q (w 0xf4e736869a8747 0xe8c2ae8c5d0e79 0x15243cd847b0582 0xa2c0e88acd0366) (w 0xe8e08f800c8367 0xb0415b848502a1 0xdc41b582110f36 0x6cc21d815700ce)))) (q (q (q (w 0xa2c4de883f03a2 0x1a421d81568367 0x26f441f81b30452 0x20fc145837282af) (w 0x4fc0ab82d9137a 0x81209fc0030112 0x55e00c81d11b22 0x1b3c34c81151329)) (q (w 0x398c72b41b39c96 0x1e9c2c688370be6 0xaf408a815d0b52 0x397c38f86e90d9e) (w 0x3ac0ab8e5b0366 0x14c4001801903a2 0x152c39c4157827e 0xb0412887368367))) (q (q (w 0x1cf436882cb1c1a 0x81614581d10aee 0x7dc2a68ddb0f1d 0x8144558e6f1c1a) (w 0x81614581d10aee 0x10e426282d70ae5 0x80439b821185b2 0x1ccc3688d931cae)) (q (w 0x14c407586eb0e5a 0x2612114c1d1049a 0x1e9c319844b084e 0x135c3c5815d0a46) (w 0x2dac2a782110402 0x4fc0ab82050452 0x4fe001801903a2 0x2c520abc5f10e29))))) (q (q (q (q (w 0x15342f98795052e 0x55c71c870d0f4e 0x214a102c01903a2 0xa5c415421194ea) (w 0x15dc734422981aa 0x357c10882e484a3 0x8042a7825104ea 0x38f406a822903ee)) (q (w 0x34c0678b9e8423 0x214441588d904f6 0x23ec2b98515056e 0x1c7c6f98723097e) (w 0x8a639387190dd2 0x1a642a789750e49 0x7dc10081ff0e46 0x55c21e82110452))) (q (q (w 0x81400c81d10aee 0x55c7338cae82af 0xba20abc01903a2 0x2bd42f64205920e) (w 0x18fc2fe858f0b5a 0x2c94681855d0896 0x2cfc2188ccc8423 0x84441d85bb030a)) (q (w 0x2a2a0c2c895049a 0x8462fe858f1ab6 0xe1c2b984bf0e6d 0x18fc225844f084e) (w 0xadc102827b0422 0x1cf4399872d0dd6 0x340c11282e6840b 0x1ccc0c28895040a)))) (q (q (q (w 0x22f2102c6eb0e5a 0x19f41bf85ad15ea 0xb3412385390f9a 0x1cb4375848105c2) (w 0x80439b81f90e66 0x160a108c1ff0d36 0x34c06782671bc2 0x16b40ae815f0182)) (q (w 0xef429a42258b1e 0xe04277860708f6 0x19f4225844f06fe 0x9ec59f82250c7e) (w 0x7dc44a857704d6 0x14ec4c6844e8453 0x17dc2fd87b91062 0x844114c22905ca))) (q (q (w 0x8140fb82010e6e 0x1cb4399873b030a 0x7420c2c5770dd6 0x153c12842059226) (w 0x8040fb854d0f2a 0x8140e881ff0d5a 0x2a92108c1d1030a 0x112a128c381077a)) (q (w 0x1ee43198539172a 0xa6c0ae85a70f4e 0x1e042d8866b0a9e 0x1f040ae42c18df6) (w 0x10f42b8829b0a2a 0xae415f82e10582 0xae60fc82b70ce2 0x1e043ae82290f1d)))))))) (q (q (q (q (q (w 0x8040fb85770df6 0xf6418a8a9e8453 0x393421983b9077a 0x19f4227844b0702) (w 0x894328862b0c7e 0x2cfc2d785870c0a 0x7e4100826b04f6 0x9442254225912a)) (q (w 0x17ec4188d93089e 0x225411282e510a2 0x1bd44ba86f6844b 0x268a128c5770d2a) (w 0xbec17e87571bf2 0x1dec6fc89d4857f 0xafc112846108ba 0x153c2a6822904a2))) (q (q (w 0x7dc10081ff0572 0x55c0c28211040a 0x7440018019027e 0x5d40b981e48007) (w 0x55e6e882e4827f 0x5720c2c5771141 0x81636588d90542 0x2a3a001c4450005)) (q (w 0x12846094211850e 0x5fc3b7848708e6 0x80412c877102fa 0x1dd4415858903ee) (w 0x1c3470d89370b4e 0x6c4110857701aa 0x1ddc6b58e0e844b 0x89438e866d045a)))) (q (q (q (w 0x1d7c0e882af0562 0x188c2d54225824a 0x1dc434482e50ede 0x249442588370be6) (w 0x1e9c35181f70402 0x369441585a70b52 0x15dc38e80d50e1a 0x19b41438d9e8453)) (q (w 0x21042a587730452 0x1d7c0928225056e 0x8960e88003052a 0x49c0d881cb17c5) (w 0x9463f881e1081a 0x8043b88d81187d 0x1dc2128c25103ee 0x386c3ff82211c0a))) (q (q (w 0x74412887750b56 0x1e9c2f985a91096 0x946001871d0e1a 0x152c165889f19fd) (w 0x17cc1288d990eee 0x74438e870d0f4e 0x38a2128c0030db2 0x94414388c1026e)) (q (w 0x152c44f41378112 0x9446fe877684a3 0x17cc3b882e50b56 0x20ac3d386a30402) (w 0x1c7406a870d1b4a 0xc6c6dd4251856e 0x38946c48d9e8573 0xa1c4de88c1001a))))) (q (q (q (q (w 0x4dc15b82510572 0x1d7c0e882250db2 0x233412c41378006 0x1dcc14b8228844b) (w 0x8f2114c71d0a9e 0x8f60c284bf14fe 0x15cc0f084bf1bdd 0x1b642d4843d1096)) (q (w 0xa6c14c82bd02ba 0x9462a68777056e 0x81610280c11055 0x7fc3b8823d0d45) (w 0x8f62bb81f70402 0x1ddc11e82510409 0x8162a787730a9a 0x8f62bb8457198d))) (q (q (w 0x4dc39882050451 0xe00181d10ebe 0x15dc0d5819d08e5 0xe2228002826f) (w 0x14fa102c0390205 0x15dc10d84930526 0x9462bb87ba8453 0x208214bc36f011d)) (q (w 0xa4c24442b981b6 0xb0613a853a857f 0x300a165c5db1679 0x2f9403184bf067e) (w 0xc6e320864e85b3 0x1b8a1b5c79f029d 0x10f42b94371971a 0x1dec3ab884486e7)))) (q (q (q (w 0x1f5432e44178dea 0x110623e843789c6 0x15dc6374461870e 0x14340db850e8903) (w 0x24e1bf8092836f 0x121c25f8afd103d 0xd245df8748890b 0x12262bb84b511ea)) (q (w 0x163c41b87db1cb9 0x1d02262c62b0c4e 0x2f6c1ee4561888a 0x11143a084c501aa) (w 0xc38b87470e02 0xc3c2bb8a0a898b 0x109c21145a186fa 0x111e1bc84470692))) (w 0x1696156822104b1 0x15dc2d7cab713f9 0x131422285b1891e 0xb77))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1004408281698082881),(2,14647012050793696149510),(11,117660227911766),(12,117660630597718),(34,138554572750960),(40,76171108290306255799656535),(41,13624279181),(47,133605092581515),(49,139104395854000),(58,11678122127),(59,139103389196475),(68,1004408281698148505),(69,66498631687124958158471313),(73,6493974569610265067601),(81,12619095225769386475590),(98,123615100178949695544115210),(123,1089995916877168823),(141,163425615864559321056148537350),(155,127008761438393),(156,8928926761944420720733),(158,3210026235790281293849),(159,20267261987),(171,8194885791725961331992154069131298),(172,47833453641750),(183,26391433527322),(188,23757471843),(189,1819509228529090594),(192,1134986279256858705),(193,1819510327638024198),(194,9335137991416534663313),(217,133053390233658),(219,1099011914909302966),(220,8892402621749917253808),(221,1342104577746755594),(229,1139547611231649980),(232,1425454),(236,828762947153240211),(238,138554707198038),(254,157783140196394),(258,6789122479188201341073),(264,127005875183766),(274,2029367053930761338902),(276,1121528813332930705),(277,11289920815357093109778),(286,8966158073946673963142),(293,124523639335178673135697940),(295,132505379938449),(296,8523413698179507732623),(319,9187577548526832779416),(331,66800826302568819349110920),(337,1139547611231355033),(348,100615582834826),(349,1139547611231355057),(351,136905372663961),(352,1693419987324641335),(357,107295856132375647535620130),(358,307039355139028688265558638620),(364,139104395690160),(369,8781690611767021273263),(385,846779546028187787),(386,9335137991414588457104),(393,139104933011672),(396,1950157048700657686),(397,197366699753520),(398,1040449725516693654),(400,103366643654795),(405,100615380738087),(413,131406001733718),(421,181424519471114),(424,1139547611231355047),(429,7464798344888952921596390418014218),(437,65591937173778705698422924),(440,9150404801458388541468),(441,139104060145821),(461,16107839632),(462,117112015749264),(465,86322065784966),(467,1139544311555875029),(489,138550948528144),(496,41875509632898576666755178677861613655),(500,136905574121649),(502,9187478466036227449016),(506,136903762043084),(507,119311441690777),(523,72539681625894416395173932),(534,1121528814340014256),(539,4169432591650293153840),(544,4464621029226292314160),(547,12988012145626122559568),(552,8929224051753341321418),(554,9334989355580159500352),(557,1139547057717338269),(560,4464621029226963460144),(567,133605092442251),(576,1062973771840176302),(577,297137347494842340577020051490),(578,1139547611298930919),(580,827020419139657378526061666368),(604,2941263),(605,122060556353741),(606,307042076661126502511570075692),(610,8486506682188628869273),(619,1080966175620202523),(621,19193618461),(626,15906709713),(633,1071983720075305143),(636,93696068076206599713513494),(637,1860049875002777687),(641,188023401275474),(653,188030649032774),(654,869297544366366874),(656,13724936101522781667380),(662,9298262516566905512115),(663,2810217880884860239769430195112200942163591255),(671,9187564047075007463600),(680,224308694499386),(687,62129655578721),(688,122608432103488),(701,14351864145614343323654),(702,1089998115900424375),(703,1747451634491162658),(704,282280554242613596177798807570),(705,14942159955973048975366),(706,15089733908562725388294),(707,1842027226665943074),(708,3449143),(709,4169432579004432842800),(710,3514655),(711,3547439),(712,1364693503376367672),(714,3481873),(715,3514641),(716,3547409),(717,3449113),(718,3547417),(719,4612231007312976216086),(720,1504329284303183946),(721,3023135),(722,93698687838172068329078806),(725,1116998272918749241),(726,3547423),(727,9187550532977523704022),(728,1121523315976691926),(729,37480722248663320767070242),(730,4169450602750603173935),(731,219910647988282),(732,8228094636420488282251),(733,75263971203740265077915801),(734,139104597115068),(735,1540295401709166614),(736,3186987),(737,163425616233561760373040824326),(738,222109671243834),(739,19193585689),(740,139104395665583),(742,25841342136342),(744,4169432579003291918374),(745,3186995),(747,1819518576525467666),(748,3055923),(750,391843407372607530),(751,71939314343690258917744806),(754,3547447),(756,5111756537916491472763439962390615),(757,139104395665584),(758,96725208226832054089023535),(762,138552827920470),(766,3547457),(767,14647165200672710262850),(768,34458075653734221088358466),(769,3285347),(771,14942313105852063088706),(772,1544791853705740358),(773,15052993570294320398402),(777,9335137990867450216649),(779,5369315354),(780,3514703),(782,3187027),(783,1139547609419579576),(786,1139547611231781084),(788,193528878342224),(791,1441187618846343197),(792,14161469587),(797,9298276039463033012434),(798,1396163716999209010),(801,4169450593402942357552),(803,1121523314298642585),(804,16912220219),(805,842273746773524627),(810,4612231007314788196408),(813,4464634531228745654297),(815,3088753),(816,113650834099513976659910712),(817,1085497268072161425),(818,8929066404872709161106),(820,1139547610761756872),(822,100617327452256),(823,139104597016733),(826,544999333096554552),(827,1950089428668399638),(831,133605831188693),(832,1121527164602728614),(833,4966629402),(834,16175128798),(835,15090724729621026455581),(837,3416445),(838,15089999657227778498594),(839,23624032353),(843,8191327264457543041159),(857,999910181373714586),(870,122060555894859),(874,1121528813870317752),(883,1094477526137757862),(895,1139547061341593814),(900,1139543212379734217),(901,123616834470152191827386402),(902,19193847863),(905,139104396050513),(971,783705507583754289),(972,1639378441399271468),(973,8855301942176215605295),(974,76473745654671269252628625),(975,14832836817),(976,9150233644884560453681),(977,3383655),(978,1445712111812001830),(979,3383583),(980,2629919),(981,121508719665298),(982,1117019159009239136),(983,1445681871819456550),(984,1616858794464968760),(985,2941215),(986,157784281120816),(987,102816283074587),(988,3449209),(990,4464634540573453647920),(991,1117012018828288152),(993,133606233923782),(994,8781690611216795689130),(995,3383599),(996,1139516821147566234),(997,4464621029226963402808),(998,544999333096456248),(999,1693419988130340967),(1000,2892063),(1001,2891798),(1002,227056064061520),(1003,12322934004627232448586),(1004,851278747542053002),(1005,3481959),(1006,1094477526070608022),(1007,12282380438),(1008,3088695),(1009,100617260548153),(1010,119311240405195),(1011,3023183),(1012,193522435891229),(1013,3547162),(1014,102816082608270),(1015,11142297321521979711530),(1019,828762948495417479),(1020,9335147008512400974026),(1021,1089973376754573487),(1022,8929066404873044705419),(1023,1441214007528063023),(1024,157783073046566),(1025,8855139778499468304443),(1027,8191322754810400415879),(1028,1080955727306866742),(1029,27649646672),(1030,1094477525801844870),(1031,11437526296992653131814),(1032,999917328803635350),(1033,8781690634857973473415),(1034,9335174030111239061704),(1036,1085497268072161446),(1037,9335147008513138966702),(1038,725165861937872960),(1039,139104396050640),(1040,824242854582894726),(1041,1121523864993988761),(1042,1139547611231568050),(1043,1139543212849643722),(1044,2629654),(1045,35738154827798),(1046,851266649557827642),(1047,6752228991040782237832),(1048,3514721),(1049,4169401060404111015983),(1050,176478126571600),(1051,3481935),(1052,132504104665248),(1054,139104395927753),(1055,10537361542),(1057,29319845686888028321480733),(1059,133605160050886),(1060,1612380482799722566),(1061,3481903),(1062,176474837868582),(1063,3383607),(1064,544999330948808760),(1065,2398346976349900914710),(1066,1544765462205054998),(1067,1292563883072208918),(1068,3449175),(1069,2810143),(1070,157785757630486),(1071,3383639),(1072,3088727),(1073,1292563883072307222),(1074,2250768520160596934678),(1075,1292563332980850710),(1077,391858252927287366),(1078,7896071198661306482710),(1079,9150548936445525671993),(1080,16980353224),(1081,2892119),(1082,14315123807345938333762),(1083,1139547611231617208),(1084,12617998475),(1085,136903694680231),(1086,1139516821147631770),(1089,194067023912998),(1090,999917878961684627),(1091,1071959527463968934),(1092,129755929600175),(1093,1085498367650955409),(1094,133606502359210),(1095,292766964349526054),(1096,3383631),(1097,2892111),(1099,9298280537558256320614),(1100,1139547611231748312),(1101,2744607),(1102,5369282582),(1105,1292595222710714416),(1106,5839044630),(1107,111606940434502),(1108,1044962120432017583),(1110,8486340029205837258813),(1111,8929061886975671803965),(1112,13208413754460270542886),(1113,35737886392342),(1114,7084297404314104045593),(1115,7563885732483294199948),(1116,8781492448984833335435),(1117,26391433494550),(1119,1035930179346415643),(1120,842274297670213779),(1121,1085498366644265136),(1122,3481969),(1124,1441187618644942865),(1125,103366642786347),(1127,2028448957264014187361744988487686),(1128,247607957051759257103510880262),(1129,1896143544348737592),(1130,1693419988063002680),(1131,226503757889584),(1132,292766964349526058),(1133,4464580488031405129753),(1134,1135028616293875868),(1135,175934544551992),(1136,1116998270905163831),(1137,1585335794821365789),(1138,183626025934918),(1139,1693419988129865753),(1140,13208332681418425950255),(1141,31435871654542306642878486),(1142,130857051578507),(1143,130857051480203),(1144,11806461178466844139537),(1145,1693419987928932408),(1147,1974494),(1148,1071959527463968910),(1149,139104597450972),(1150,1139532765609935048),(1151,999917328333758611),(1152,136355885498585),(1153,1139547611231699126),(1154,139102986403957),(1156,999920077649698963),(1157,9335169527061367455956),(1158,1103514963975757970),(1159,8781695141208057757871),(1160,911220592314652408002562760752),(1161,35738087718959),(1162,16912957536),(1163,108208195993492474487914566),(1164,1139544860908855483),(1165,1080959577744744497),(1168,133051108532248),(1169,133605092835482),(1170,3449191),(1171,999917328870465671),(1172,8191349782456284315798),(1173,132507124990160),(1174,19193634875),(1176,21542871137),(1177,16712106200),(1178,122059885076619),(1180,136355885326525),(1181,12953551008),(1182,8539496118570289373311757392994342),(1183,1094477526070509718),(1184,136905573728361),(1185,1094477526070542490),(1187,139104395927756),(1188,136905573990601),(1189,119311374540934),(1190,436899745752383536),(1191,544997684231807032),(1192,508963939007823920),(1193,1094496769738989718),(1194,139103120760986),(1195,4464621029224815722543),(1196,136905573982409),(1197,999917328870744214),(1198,72846562344924362912047160),(1199,1080982122229792827),(1200,8154384215269987958920),(1201,47834258948118),(1202,1139547611231625431),(1203,19261038684),(1204,8191300235709865795606),(1205,133056746307754),(1206,122059885224090),(1207,851278746333962378),(1208,157236001456153),(1209,1094498968359362743),(1211,134156727935186),(1212,30790016974870),(1213,1441220604597829661),(1214,3547158),(1215,14832697501),(1216,132506990731457),(1217,9187564047074940551344),(1219,23019135056),(1220,436896997980028950),(1221,869298094524833945),(1223,931027632500577751654765961241),(1224,19261038672),(1225,6510215194),(1226,6509772817),(1227,157234122432534),(1228,47833453641753),(1229,139104194674893),(1230,130857051701387),(1231,436899747228958742),(1232,22482264144),(1233,53331683262534),(1234,102815746965565),(1235,53332488618010),(1236,436899747228860438),(1237,138554573168861),(1238,1094477526070411403),(1239,2809878),(1240,5839142934),(1241,53331682869270),(1242,1657386792527921249),(1243,47833453879322),(1244,73451135836049853315932199),(1245,1085498367583994039),(1246,12282175623),(1247,23623114825),(1248,106115221422225),(1249,16242204894),(1250,15906660574),(1251,1139532765609959624),(1252,869297544769020057),(1253,9298240007917235052746),(1254,2343067),(1255,121510599155912),(1256,23624130657),(1257,1139516820946133145),(1258,544999333566357584),(1259,3514711),(1260,508963389251969106),(1261,136904768684215),(1262,8486502191785355919560),(1263,563003284097794077),(1264,999917878962176135),(1265,15906619595),(1266,157236001693722),(1267,1139516821147484313),(1268,13577312604388260847663),(1269,193521630584924),(1270,53332488618058),(1271,2515308503280075497729613917339700),(1272,13208413754460270772294),(1273,100617193570454),(1274,103366643826845),(1275,106115154460838),(1276,950360688727310483),(1277,71939609680746622754275463),(1278,1121527164602958040),(1279,157242512302119),(1280,1892574),(1281,1139547611231781064),(1282,8966189604093008986312),(1283,8781695141208057888968),(1284,16309346502),(1285,130857387704518),(1286,53332488568849),(1287,133603213631627),(1288,111606940532753),(1289,1121528814340243664),(1290,5369282586),(1291,6510215238),(1292,56631359103056),(1293,114905878110295),(1294,8818566106408933826770),(1295,16175169744),(1296,599230082293228958457462407307),(1297,114905475268678),(1298,436896997980028953),(1299,8966117537701804040339),(1300,14228742344),(1301,139104530301141),(1302,1139543210836107409),(1303,8929061901822569136274),(1304,98416425255046),(1305,22415990864),(1306,11806425149669825175577),(1307,101167352135815),(1309,8965964399367662289030),(1310,62127373238289),(1311,1040432130444902538),(1312,1139540462862344379),(1313,188030649032726),(1314,47834258948121),(1315,8523395679382683443335),(1316,238048629981240),(1317,5132066197919072488653884682371286),(1318,130857051963501),(1319,1139532765811146906),(1320,999917878962077719),(1321,47832514355250),(1322,8781442908838840983698),(1323,12655605966224876904504),(1324,277330306866276256178634063906),(1325,56630687514646),(1326,1121529913046376658),(1327,133605428494551),(1328,183625354764368),(1329,86749319959964239933218841),(1330,968358042658816138),(1331,139104932790485),(1332,6862837367098447446071),(1333,122060555313227),(1334,999917328870269063),(1335,1139543211641413819),(1336,28790497360),(1337,1441218405574606903),(1340,8892402627248079315142),(1341,1094507216106086601),(1342,1085498367919333575),(1343,1085498367919333552),(1344,22416023622),(1345,8892402627796627103889),(1346,3579082717203458818077),(1347,9335119975917305544858),(1348,133606502359242),(1350,1094477525197996179),(1351,127005942538390),(1352,106114684551321),(1353,62128916742166),(1354,183625354764362),(1355,102266259726491),(1356,8781668103664690380955),(1357,9335169527061703000269),(1358,120960373448843),(1359,113652309244507547402813512),(1360,1067477921022230682),(1361,8523395679932774801543),(1362,307039356319737415769300418588),(1363,16175087821),(1364,136904701575321),(1365,1085473625417711761),(1366,62871706699349633019265160),(1367,23623245921),(1368,4612231005113952993336),(1369,79172421288017),(1370,133605830836371),(1372,139104395952245),(1374,1974487),(1375,21542740060),(1376,436899745752383544),(1377,194068164870200),(1378,1139543761531543739),(1379,2891802),(1380,6510215190),(1381,534854176828931903333271257224),(1382,136903761952921),(1383,122060556165259),(1384,136904701575351),(1385,53332153073689),(1386,62128917241881),(1387,1121502421899804825),(1388,139104932995288),(1389,1892567),(1390,1139531666232508604),(1391,1085498367650693201),(1392,1121523865061171353),(1393,119311374540951),(1394,1139540462862344349),(1395,102814740201606),(1396,1949911),(1397,1089974476467519658),(1398,76473598085222827482857642),(1399,76473598085223930349969590),(1400,35738154893334),(1401,227053110976534),(1402,2343063),(1403,4612231017208580898872),(1404,8965964399367460831366),(1405,157233853972505),(1407,56630687957018),(1408,1094478076094898330),(1409,30790016974873),(1410,72846562326917117336223944),(1411,1089988771796639923),(1412,136904768684225),(1413,626472924403076050965243756749),(1414,106115490054193),(1415,138554908754137),(1416,9298280542513307263160),(1417,508963939007725616),(1419,563016480116449336),(1420,1121502422637977753),(1421,846779544820138118),(1422,931005870027791519697861410912),(1423,30225285546889652440678410),(1424,103366643630219),(1425,233657696911407),(1427,1116992773347090489),(1429,102816284008602),(1431,1094505566838538410),(1432,102266796220470),(1433,1071953480082661515),(1434,4464548965583463874585),(1435,176474837868586),(1436,15089733922307694616582),(1439,122105197422654854925770786),(1440,139100771664029),(1441,990907380299210769),(1442,133605831155925),(1443,1071953480082661511),(1444,103366643802266),(1446,133606166700245),(1447,122060556288147),(1448,5839044633),(1449,6510215242),(1450,106113610752145),(1451,1094478076094660755),(1452,76472675500278829288685715),(1453,1094501717608415436),(1454,1094498966815457414),(1455,1292624905967648790),(1456,103366643761299),(1457,27649646684),(1458,8006855301971831169081),(1459,1139532765609918618),(1462,589329282504743856253971128342),(1463,114912589840528),(1464,999918428382363802),(1465,1121523315305423032),(1466,6899906535768877908119),(1467,8966135548799832473746),(1468,8486502191235264069766),(1469,8486502191231237513350),(1470,133605831139506),(1471,2028404386888390116771249403281414),(1472,8966135551548611543186),(1473,1504258906900848657),(1474,1040432681274695830),(1475,64684099083895969310842941),(1476,1360143716006101039),(1477,8781690629910171271334),(1479,1040449725651321031),(1480,6862837375892594237487),(1481,1049460773398061206),(1483,134706416558269),(1484,1017935575335125146),(1485,7895909093815544946774),(1486,1657386792259026961),(1488,1089992620221554834),(1489,1035880694544719911),(1490,9335146998065966678170),(1491,9187564047074940698790),(1492,9187564047075276095689),(1493,130857051988138),(1494,62127104802833),(1495,6862837375893399617562),(1496,463924093771759633),(1497,1035927976296177703),(1498,7584096330),(1499,134156727894231),(1500,23018946630),(1501,188022327492663),(1502,56630687973450),(1503,183626025934922),(1504,12323506031599903498314),(1505,1135039063466459306),(1506,138555110080632),(1507,1139516821147066461),(1508,8781496958631842013354),(1509,1139547061408858300),(1510,96768768688294),(1511,824256600088977543),(1512,1135043461848514738),(1513,1085464278964977830),(1514,999910180568653971),(1515,8781690634858845749382),(1516,1094505566838505638),(1517,1035945574924869696),(1518,1094505566905884838),(1519,130854300278954),(1520,96723363809133160428929071),(1522,139104396050608),(1523,73450730043779953600913542),(1524,968374537145409671),(1525,23623114769),(1526,127558852591782),(1527,1139547611231781052),(1528,1035927975692394550),(1529,1071980969685639343),(1530,136902151110816),(1531,954873082702602381),(1532,67103352950441142543122578),(1533,9298023807093816131738),(1534,157244525559960),(1535,27649646609),(1536,8194885791725961331987755015806998),(1537,139104060244156),(1538,136905573728423),(1539,1135044011536875687),(1540,122060555919499),(1541,13577348635934797389872),(1542,9335174016363987927223),(1543,1139516821147680944),(1545,1121528814205984944),(1546,132506990543024),(1547,132506990485680),(1548,914332989407846546),(1549,1139547607875936432),(1550,1139543209829425336),(1551,139104597450940),(1552,100617059246103),(1553,999920077649698973),(1554,133606166700233),(1555,188023401275414),(1556,13624295558),(1557,3800421136335905357871),(1558,71937949248593409650835594),(1559,97025631923314147166126128),(1560,76171514204269011489194167),(1561,106115154444448),(1562,134704335896755),(1563,8597218688323234226386),(1564,1818799),(1565,1071953480082833547),(1566,1089973376754573478),(1568,130857521504398),(1569,6936818041062713122950),(1570,122056126210131),(1572,127005405601962),(1573,7822288785896996495509),(1574,139102986543292),(1575,1080963972637270070),(1576,112163810410637),(1577,7584096282),(1578,119311374590104),(1579,102265051635847),(1581,702640713217220636),(1583,27381350499),(1584,1135033558256771143),(1585,101167351849095),(1586,8781442908837834277003),(1587,1044962119425318983),(1588,9298276032309361516649),(1589,163425616196627736531044548614),(1590,194076084658329),(1591,1071986468854382766),(1592,9150675058121249792105),(1593,9298249001915302977622),(1594,1071960077957988527),(1595,9039904513996642492566),(1596,819740354534367366),(1598,130302598029450),(1599,846779546229465235),(1600,842261651407437968),(1601,968375087236792473),(1602,8892402627797902033067),(1603,1094477526137757873),(1604,138554908754131),(1605,1089950282312196177),(1606,106115490054319),(1607,136902151209135),(1608,13872496542763753201720),(1609,111063225196653),(1610,103366643810479),(1611,1094496769738989703),(1612,15089733908563463725062),(1613,999920077112828061),(1615,1085463728873414798),(1616,8781492448434473541767),(1617,1094478076094898346),(1618,842270998262898835),(1619,842274297670353043),(1620,1094477526137757831),(1621,9335169510015715664027),(1622,1117012018828206232),(1624,1139547609755197624),(1625,1089992619617501354),(1626,1090000867028189339),(1627,136903225057464),(1628,8781474434036232470663),(1629,124258371362986),(1630,1017916331868340363),(1631,133054464344173),(1633,968375087236792467),(1634,1040432681274720431),(1635,8781690634858845888646),(1636,1022438075786420378),(1637,102814740267142),(1639,968375087236694151),(1640,127006546550959),(1641,8781492448984833540251),(1642,1135044011537268920),(1643,1135044011537260737),(1644,100617059246230),(1646,139104932995265),(1647,139104396001450),(1648,1139547611231748280),(1649,6509740049),(1650,139104396050625),(1651,1139516821147631786),(1652,1139544861982597307),(1653,117659959230487),(1654,963872585039691799),(1655,8486186851289478258711),(1656,463901001410535446),(1657,9150620988537844391975),(1658,1085495069049110694),(1659,133605092442262),(1660,133605092892873),(1661,62128917282838),(1662,1360143716006092842),(1664,1396163716999208998),(1666,1441214007528095791),(1667,132507124736170),(1668,1441187618913443865),(1669,101167351906439),(1670,138554573168781),(1671,1121502422369714342),(1672,16241131579),(1673,19193847833),(1674,16913416288),(1675,292764765258956817),(1676,122601989398551),(1678,9335115475067665465499),(1679,1099011913835569335),(1680,309521584144439989845096759330),(1681,122408351372412926619615298),(1682,1441218405574606873),(1683,139100771704989),(1684,1585405616964206689),(1685,123315045737123898500644930),(1686,1040432681274515591),(1687,837770698042949747),(1688,1585352840405852188),(1690,8781690634856228503694),(1691,788210208870621318),(1692,138554706690072),(1693,19194372122),(1694,21542740048),(1695,1094496770007195795),(1696,134156727500947),(1697,9298249016214524870826),(1698,1121530463808970936),(1699,14351864157160289263626),(1700,136905507004591),(1701,963856087936098331),(1702,1657386792259166225),(1703,1585405617769676897),(1704,16175055023),(1705,106114617417881),(1707,139104396042416),(1708,1139547611231740086),(1710,963832448436281361),(1712,1693488165703065656),(1713,1071957328373399694),(1715,1932161895470120977),(1716,1445773135714107409),(1719,9187451410349575798929),(1720,292766964819116057),(1723,9335151500566752788566),(1724,9298023807094353002650),(1725,1139547611097522352),(1726,133055269781590),(1730,544983388030206007),(1731,98412129615927),(1733,29058850871),(1734,23690141751),(1738,25233924197),(1741,94011398602774),(1742,94018377998374),(1743,6899911046516069056559),(1748,8965959894120512241802),(1751,100615582793866),(1752,1139547061072363632),(1753,1121528814339891384),(1755,2629658),(1756,11289970354952994185234),(1758,1103503412861607992),(1760,53332153073719),(1761,188022327369750),(1763,292766964282376209),(1765,139104395853969),(1767,9039999101682572484778),(1772,13208332681419566800943),(1775,9298023807094151676058),(1777,6510313494),(1779,136903694819512),(1780,1121515068699803832),(1782,131951059804241),(1784,53332153016342),(1786,5132033994248828614527219843596335),(1787,102816284008475),(1789,138550747488352),(1792,4169450602748791193647),(1793,9150404794861318774800),(1796,28790628449),(1797,508960088569380912),(1799,139104865443997),(1803,76471494575357098660921391),(1806,436893147541659690),(1807,14966063190),(1809,130857722790027),(1811,129757338747019),(1812,103366643564678),(1813,100616522317962),(1814,9298239962829606625341),(1815,28991823952),(1817,931034281629443043635730505750),(1821,133055269281878),(1823,16617053857906804223007045228454862882),(1824,307039355139028691014270599196),(1830,123314123386407213708361757),(1835,8681168446197887243031481388605464),(1836,68725986533398),(1842,183632468435031)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569657 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22722edc39f0845 0x66c1bf8477061e 0x15dc2438be5103e 0x17be1c38dc08bcf) (w 0x1d0406a85e70e92 0x1d2c2a5874f088a 0x1c5c3a185bb08ae 0x14d22ddc003098a)) (q (w 0x13d41bf838708aa 0x216431983db089e 0x1c342d387a70f72 0x1d34222874101aa) (w 0x179e386874088ab 0x1d241c38991088a 0x11543a582951036 0x113a2f8c7430e2e))) (q (q (w 0x18cc1ee85a106ea 0x16a43d38859106e 0x383c36986870b4e 0x3542f8872b0aa2) (w 0x1d2c22b84450e82 0x1cfc376855308aa 0x1c5a22ac7170e86 0xaac22345e78bce)) (q (w 0xd241ba8513096a 0xf6c1ee85a1073e 0x1e9c42c88370c66 0x115c2bb85a70b52) (w 0x179a223c4450e82 0xc3c50445a1888a 0x16822f3c38706f6 0x11143a080d5088e)))) (q (q (q (w 0x152c2a6874b0e56 0x1d0c2dd84550e9e 0x111e26280030e2e 0x230400681c31339) (w 0x153c3958287137a 0x111c22c874b0aee 0x283c00644558006 0x168665488c1098b)) (q (w 0x16ee3a7854d0e56 0x111c001828b0546 0xd3c41387488547 0x35c436800d070e) (w 0x17c62bb80c101b6 0x20dc0f281b10911 0xd0408544899096 0x1d2423d883d103e))) (q (q (w 0x149c3e78535061a 0xf641cf850d0a2a 0x5f424486790c4e 0x15dc4cd85f104ce) (w 0xd063a3831507ae 0xe1c3ed89170e91 0xf74436862706fe 0x12263a3831507ae)) (q (w 0xdfc1c380630e91 0x18640f18a6103ee 0x11b4327864d0b1e 0x1224060826702fa) (w 0x1d1c18a834108a6 0x1d0c04482870b76 0x111c22a82a30e9a 0xc2b080030e02))))) (q (q (q (q (w 0xa8e52689b48113 0x290a1a0c54d0e55 0x15ac2d38a9d10b2 0x70c060896b02be) (w 0x34547834f10f2 0x152c395874f1182 0x2242238d2d0a9e 0xe00187410e96)) (q (w 0xa22ac54f0e55 0xe2228447050e 0x111c2bb8d2d198d 0xa1c044800308ae) (w 0x20e2001c445088e 0x66c2394089851a 0xa3417c8447834e 0x2b2c64144898aee))) (q (q (w 0x5a455545bb81be 0x18165c887368be3 0x18360b284db0db1 0x1b72311c8390005) (w 0xa320c6cf1856 0x115c370465196aa 0x5c320854f0912 0x122617c81f7088a)) (q (w 0x1224320c99109b5 0x5a244c9d31bda 0x122438a84451b82 0x74431186511bda) (w 0x2e8c0f144898006 0x16a4187884b17da 0x2acc08a815d142a 0x1b645aa81a70336)))) (q (q (q (w 0x122438e87310ee2 0x188c17c81f713a6 0x1ca2244c00303a2 0x370438a46519b82) (w 0x2d546f686510a9a 0x12243118003002e 0x12262448915088a 0x2a6c02d85050845)) (q (w 0x21c41cc81c511f6 0xc140318a7f0956 0x12fc2408cdd0aee 0xb6a311c219060b) (w 0x864001465182ca 0x5a4311865105e6 0x34c2328c0030912 0x37b432086cf1b1a))) (q (q (w 0x196453487148cb3 0x5a43288165002e 0x194622280030912 0x19660b48ded1321) (w 0x188e39886230c91 0x12dc5f6847b09bd 0x5fc18784b10ede 0x28541a481b102fa)) (q (w 0x2acc51e81e103c6 0x212c31187710f2e 0x183408a85a9118a 0x1c7439886d90d46) (w 0x12240b281690ca2 0x122600181d10aee 0x137e2a7854d0f25 0x6ce26f81b30e79)))))) (q (q (q (q (q (w 0x122226fc5a309c5 0x2d52244c003051a 0x59417b460d82d2 0xa3460742f7859e) (w 0x27c06885c28c47 0xde40e385c38096 0x78c0f2815d02be 0x18cc2c785ad1122)) (q (w 0x1d9c22689b90c7e 0x1d44218854b0712 0x1dac38d86a10dde 0x183414a84450dae) (w 0x15dc17c805105ee 0xbe40288e1f0c46 0x86414686230aee 0xbde244800303a2))) (q (q (w 0x6c45e185070569 0x2b1c2c7810f03c2 0x1514587844f0c7e 0x15dc0fb81a715c2) (w 0x188e306828d1bda 0x404324c17d035d 0x11ec2c78ae103c6 0x80c22689510c7e)) (q (w 0x1b5c3b586a10862 0x188c17c80510eca 0xa344e48ded0aee 0xf3462541018c1a) (w 0x30415a81030216 0xf360ae815f021e 0x7dc1e681b11c39 0xbe40d2899105f2)))) (q (q (q (w 0xf363068ded051a 0x11f444885e70ec5 0x25442f3c7670c66 0x10c42a58203089a) (w 0x1b5c3b587690d42 0x4041e680510eca 0xa344e485771bda 0x14ba1e6c2d10c1a)) (q (w 0xf343af85e907c2 0x7442bb82d1088a 0x1834244828d05ee 0x196438643cd8006) (w 0x15c21f0c7230eca 0xab420684191b9e 0x10362bb87c915d6 0x138408784b71be9))) (q (q (w 0x111417a83e102ba 0x19742e7858d1bda 0x10340d881e10f8e 0xf8617981f703a2) (w 0x11344a8854b0bcd 0x1b5c3b587690862 0xf8402881010eca 0xbd44e485771bda)) (q (w 0xf34179844503ee 0x122417b828d0c1a 0x16a2080c00303a2 0x144386840d1646) (w 0x1114080871d0ebe 0xf3417a82f303ee 0x15dc0e88489051a 0x28dc41041018006))))) (q (q (q (q (w 0x45434942f784ca 0xf3626b82030d36 0x2b221f0cd4b0e5d 0x30448a840d9bda) (w 0xbe410c819b04ce 0x1834141816505aa 0x99c0608ac88913 0xf344c9452f9bda)) (q (w 0x298445f45e79bda 0x163430c815d07c2 0x63c2f381e30b9e 0x11146f6852f02fa) (w 0x153c11e87728bcf 0x45450a83150ede 0x1dc43af86d91566 0xa0c18285e70e62))) (q (q (w 0xb6c222860d137a 0xc08081d10912 0x1d945c18782860b 0x12c425b84e10d52) (w 0x212c41b81e10362 0x37b40af85a9118a 0x45457f45e78aee 0x1d7c36c876f1566)) (q (w 0x30a42f387310ee2 0x3042f3c0d7047a 0x8640cd8267187a 0x1114244830503ee) (w 0x74430689bd0506 0x179a182c0030202 0x99c61e80c101be 0xbcc0fb82190336)))) (q (q (q (w 0xa0c0e883051316 0xc080860d137a 0x2dbc18485ba860b 0x12d45d584ef07ee) (w 0x303c17982a51786 0x66c0d0819f08b2 0x320c1338211045e 0x2724306857701be)) (q (w 0x26b471d42118506 0x1443b5800d0252 0x26f42bb821905f2 0xb4410882831182) (w 0x389c686806080a3 0x14400681290386 0xa0c4608c2905a2 0xc144608e29137a))) (q (q (w 0xa0c4de860d00ea 0x99a001c0030202 0x9fc2b8405181f2 0x123c6708c3c80c3) (w 0x85c0b54101831e 0x20245ec87828423 0x153c18783150f16 0x2b5439b84d71332)) (q (w 0xe1c32043058aee 0x122635886c30d6e 0xc244824d0609 0xf84629430583b6) (w 0x18a182c3050eca 0x149c47d45e78432 0x1204438830d08b2 0x179c1ca8d57097e))))))) (q (q (q (q (q (q (w 0x86417c816b030a 0xb440ed8003060a 0x1cdc2a7878a830b 0xbd410882f2860b) (w 0x6160ed8003030a 0x2d44108c3150f05 0xa040c245e795aa 0x27fc0f14185888a)) (q (w 0x113a2f4c58f0b5a 0x18fc10c86239bda 0x59c0fb85e98bd2 0xb5414082f505e6) (w 0x344c2b04185830a 0x372c34e46418b5a 0xdfc1c383890e92 0x1ae4320863f089e))) (q (q (w 0x6160ed8003030a 0x1d1a320c30f17d9 0x344c364465188fa 0x11145cd876a8cb3) (w 0x153468986b68cd7 0x19c631f85ad0cb2 0x10c433ccd130d61 0x1a260ed80030cb2)) (q (w 0x1a8234ac4310dc5 0x1b7a34fc389088a 0x1b12365c78f0862 0x17a23aec6b70a9e) (w 0xbcc2f4c1f7042e 0x1a543ca47bb8502 0x10b610c842c8d2b 0x59c5fa47c18aee)))) (q (q (q (w 0xdfc21647f1842e 0x10b62bb844f0c46 0x8c40a28c290845 0x15146188bf5186a) (w 0x9940d0818d0336 0x57c08780c104ce 0x16b4167828102ba 0x1fc43dd842d0c7e)) (q (w 0x14d42a6873a885b 0x108c24f850d0a2a 0x1ee442c83db073e 0x604060815f0b4e) (w 0x59c1338c3d0d3e 0xbe423d81a10276 0x15dc10c84ed09de 0xdfc3dd82cf0502))) (q (q (w 0x10b42258427089e 0x85c0b382f8885b 0x1a7c21686228d3f 0xa840f2442d8502) (w 0x33b4133817d0c47 0x16b40af815d0182 0xc216863f0b1e 0xa043dd82cf03b6)) (q (w 0x1f04365442d888a 0x112c227838706fe 0x1a26344866a8f83 0x99a32cc6590ed5) (w 0x57c11780c1180e 0x16b40ae810f1b3e 0xb6c14087c10c7e 0x38ca3e0c7bb085a))))) (q (q (q (q (w 0x122c13386e70182 0x15dc541847b0342 0x1ee442c86cb0502 0x1a241bf8d4f0b4e) (w 0x113c1c3866b0d2a 0x1eec21682db0896 0x344c362466b8f82 0x152c6cf822f0ece)) (q (w 0x43c22286590502 0x19ac31f85ad02ba 0xc3dd842d05b6 0xa0441c42db83b6) (w 0x19661a0874e885b 0xde2335c54d0e9d 0x122c3e146898702 0x1d241878bdb0e96))) (q (q (w 0xf5c56a8b510a96 0x61416d86b90e9e 0xb6c2b081db0006 0x125c2024185830a) (w 0xb6e6708877168a 0x2ac54684a712e5 0x1b2e07385618c62 0x8bc654857904ca)) (q (w 0xb7c0c28a008f77 0x1fc618a8b508f83 0x6143e088f70bcd 0x12fc63747f385be) (w 0x1a1422c87f58992 0xb7c0c288f6900b 0x205e05584249013 0x308c1578a4f160d)))) (q (q (q (w 0x2de240dc125087a 0x208613383f30056 0x18ea41cc9690849 0x1fcc2fa483b968a) (w 0x38461488388beb 0x280441080c101c6 0x21161408841875a 0x17d616f81850bea)) (q (w 0x101a434c493035d 0x21143dd487f8616 0x6142fa88458502 0x1aaa075c0eb05be) (w 0x152c3c545f58712 0x132427748818f1e 0x227e07581b2912b 0x2b22450c2b702a1))) (q (q (w 0x22f63b288ab870e 0x350a463c3871101 0x38c466cb991852 0x4a40608459117a) (w 0x38c070800d0386 0xb7c0c280c1117a 0x233247ac8090f82 0x8b417982a5054e)) (q (w 0x99c132818d0336 0xa0416f818511ea 0x227c40487c108b2 0x2202075c0eb0fe6) (w 0x70c25a489f9156 0x23361d68820896b 0xb7c0c288411179 0x129441c48418182)))))) (q (q (q (q (q (w 0x30445e83ad16fa 0x20243f9884104ba 0x210616f81850af2 0xbcc56382d507c1) (w 0x1d941c3819b089e 0x99c16f8185119a 0x23d64af873687c3 0x3ac40487f307c1)) (q (w 0xfca1f0c8410f82 0xf82420c3ef195a 0x13c04843e18502 0x34614842100aa) (w 0x8ec131819f0336 0x112c227842706fe 0x10340af87a70c66 0x61406080e301c2))) (q (q (w 0x18c411d490785be 0x61448382651042 0x35f4140890785be 0x1f041f088090fe6) (w 0x240463b852a87c3 0x18c41408da88fe7 0xabc02d84a712e6 0x129e1688ca3045e)) (q (w 0x103248bc19b04cd 0x303c48b80c1042e 0x109c567491d8502 0x245e48b8c0e923f) (w 0x3ac1f088091239 0x113c27d863281d7 0xf9c4a543e1870e 0x153436443e78052)))) (q (q (q (w 0x247607584fb8d6e 0x78a297c19b0a5d 0x5740be83cd879a 0x3042c785ad04ce) (w 0x24be227840d0c7e 0x14be404852f05f1 0x1e3c3ca84610f11 0x59429744618a9a)) (q (w 0x37b4497452f923a 0x2702297c52f1012 0x14bc48e892f82d2 0x14bc14184fa8a5f) (w 0x30d420e452f81d6 0x15cc0cd89f70936 0x6142bc843d0ae2 0x14bc16a82f305be))) (q (q (w 0x3ac244491d8502 0x2b5a244c809123a 0x21dc15d835100a2 0x24bc20640518506) (w 0x2b1c2c78622881b 0x37b2311c44f0c7e 0x99c0be8623125e 0x1224141840d0182)) (q (w 0x37c466440d9012 0xe1c50c46238506 0x1cdc39a872f119b 0xb7c0c28623081a) (w 0x10363e088090912 0xb7c0c281db1009 0x1cbe0cd82f88c47 0x1e14402c38714c1))))) (q (q (q (q (w 0x201439a492f8f16 0x24be497854f0e6e 0x1cbc0b483cd02b9 0x57c060826702fa) (w 0xf36141858f0b5a 0xf3430d892f1af9 0x122420686230f82 0xa0c483852f123a)) (q (w 0x1f04244840d0c46 0x211449043cd8a5e 0x3ac16f81850d92 0xa0c2d040eb879a) (w 0x11ca206c3cd01d6 0x2e8449a4473834e 0x2e642634489959e 0xa9c2d0c4b30a5f))) (q (q (w 0x99c0cd82f3054a 0x30444f462384ca 0xb7c0c28c290c46 0x23043e0840d08b2) (w 0x3ac4de83cd0506 0x152c3b540eb9012 0x3ac2f48c0e881b 0x316a075c281079a)) (q (w 0x2d121e6c1810862 0xeb464b8841143a 0x188e2228c968bd3 0x26ea397c1db0f35) (w 0x133c597479b8996 0x20262bb8d628f83 0x31fa422c4cf1409 0x13445ef489f815a)))) (q (q (q (w 0xb8e26982e2920f 0x12222efc5770bbd 0x117424144898016 0x117e22f84bc8907) (w 0x40225ec2891819 0xb4c40d41018512 0x24762688ca09037 0x3472244c4890365)) (q (w 0xe241bc49218986 0xe76184839c925f 0x9fc16d84990c49 0x251610b8c32926f) (w 0x17a61d685e916f1 0x14724a5c0eb1a29 0xa043dd495f824a 0x252c3bb854d0e62))) (q (q (w 0x1e5c45d47bb81d6 0x3040be877112d3 0x19b4132826311ee 0x1ddc3dd828302d2) (w 0x1cd23ddc0eb03b6 0x206c0b54975862a 0x6c408787c89037 0x163c2d681e102ba)) (q (w 0x1eb425b84dd0cce 0x30740fb87711796 0x3ac40d8283181e 0x1afa141c7bb05a2) (w 0xa0c0b4881b8fe2 0x3ac3af8a010ede 0x26162a787308507 0xa0e07587730506)))))))) (q (q (q (q (q (q (q (w 0x1aac4c5c54f0d35 0x26462a786b6931b 0x1afa4dcca010edd 0x28524ddc75f16a2) (w 0x207455986d9022a 0xc5439889bb02d2 0x23dc4dc8771094e 0x15e407582df0ebe)) (q (w 0xf62141c7bb0506 0x1e6432b85ff0742 0x138419981d706ba 0x197403f807d173a) (w 0x1854448859910b2 0x2acc18a8a610c36 0x76c35187971372 0x1dcc3af876d0ea6))) (q (q (w 0x252c66e87710aa6 0x303a0ebc0eb0506 0x153c39882df842e 0xa143b9894b03ae) (w 0x265a0ebc0eb0506 0x148c49b435d8192 0x75c3dd80510af2 0x1cd2028c283050a)) (q (w 0xe2c53041d788e2 0xe8607589148507 0x10da253cdc30ea1 0x1dc44dc87ad1566) (w 0x251417c81f70ebe 0x280402880eb0502 0x1f3a028c051085a 0x221a216cc0b0cbe)))) (q (q (q (w 0x3221bc18709a2 0x30e40e84599845a 0x12ba32fc0510caf 0x25f433e479989a2) (w 0x20762a5878e8f77 0x74249bc54b0f29 0x80c35349459296 0x330c262494b8f06)) (q (w 0x251411782811952 0xc3c528465f8cbe 0x197e61c865e928b 0x1cc24dcc0eb0cad) (w 0x30e42a681d101d6 0x3ac3bb465f8cbe 0x197e32f8c3903a2 0x138c4ddc2171565))) (q (q (w 0xa042be49f7918a 0x27fe1d6841c8afb 0x742502c2810ff5 0x2c6c0b54a1d80a2) (w 0x37c07180e1042e 0x287416882ef122e 0xa0460742ef8cbe 0xbd2177c65f05de)) (q (w 0x197c16882ef0502 0x344439842ef9872 0xbbc0e880eb143b 0x57c4fb85a89473) (w 0x1eb41d688210182 0x7dc02880eb0ee2 0xa0451c81d105e6 0x33e401e809093ef))))) (q (q (q (q (w 0x248c47e8055009e 0x3840b5800d1852 0xeb441080df01c6 0x27dc16a82ed05d6) (w 0x197c51c81d100a2 0x138c2d1815c807b 0x1b644dd87ad022a 0xb540fb87310ee2)) (q (w 0xf407582f505f2 0xa0417781d10cbe 0x13e2a78734807b 0x153c39b40518f0a) (w 0xbb62a7873a85d7 0x30e401e42ef8f22 0x168e10582f8807b 0xf650088f70079))) (q (q (w 0x20e232fc22d1985 0x11ba410c3ad069e 0xf2c42049bb8246 0x289c11880e10a22) (w 0x9f44ab49f78762 0x1226244800c944f 0x2bc484842719f5 0x173a51cc8810182)) (q (w 0x5f40f28a439c12 0xad40d88a3904c2 0x7441168881024e 0x194429d42618912) (w 0x18dc2fe87b90ffe 0x2204463844f0c7e 0x6cc130826b03a2 0xd3c5104261807a)))) (q (q (q (w 0x1946665800d0913 0x231e11681271655 0x9860d982610ca2 0x1b2c328c22f0fb9) (w 0x2aba130c2610af2 0xf400c80450ce2 0x14bc4b5426184c2 0x1164094834f0386)) (q (w 0x8b407087de8a5f 0x14be297800c8ce3 0x1312365c2610ce2 0x1b2e13086cb13ee) (w 0x17a41a780c11071 0x2ba41d689f7001a 0x98636582610366 0x35c460819d0c95))) (q (q (w 0x14be130852f0bd3 0x192e2ab85551299 0x98429785e90989 0x2de2297c1b3098b) (w 0x15644a646cb875a 0x192c39a842d0ab6 0x118400c442d8a9a 0x1cf401e80df08c3)) (q (w 0x1b2c01e84608fbb 0x804216873d0fba 0x14bc01e81d10cb2 0x11461c84c504c2) (w 0x247c67d4261898a 0x1d02216c00d0182 0x1ae421680e10bce 0xd3c543896a885b)))))) (q (q (q (q (q (w 0x3432881c3159e 0x11860068129085a 0xf8633883e10e81 0x10b4328874b08c2) (w 0x1222216c74708fa 0x35c0068129135a 0xd2465f446181be 0x340e18bb50abe)) (q (w 0x1d2c1f0874708fa 0x1d1c23e84610ca2 0xf86130803d085a 0x2532216c4b70ae9) (w 0x2c82230c201123e 0xf840e88461056e 0xabc15b8e0a88c3 0x804230800d045a))) (q (q (w 0x2b9a1f0c1d107c2 0xf861f084618252 0x2362262c2b711ad 0xad415781b1056e) (w 0x122600584888a5f 0x1b2e06f8659935a 0x2cd23eec599055d 0x70c15882b7123e)) (q (w 0xf8401e87490d86 0x16ec4aa83f69073 0x70c5a08b79074a 0x19442448267033e) (w 0x98441c86cb050e 0x109c318841e8913 0x1ebc17345bb966a 0x16ec2f486c28d97)))) (q (q (q (w 0x122400687dd056e 0x11841f0803d0e92 0xe7c213899e87c3 0x2c4a244c4250842) (w 0x16ee23e8201070e 0x112c3698115158d 0xd3c2108427087a 0x1ebe2a7874a8bd3)) (q (w 0x25422f4c5e90e55 0x11f41a78421084e 0x253241cc1d10402 0x22b6213843d115a) (w 0x22b421083491769 0xf42f488390402 0x17a61f081d104c2 0x153c21283b30e95))) (q (q (w 0x343958bb50692 0x20e62f483e1007a 0x235e05c81630205 0x107a48fc5bb03a1) (w 0x153c3c283b3115a 0x98448f8735001a 0x20e410085e907c2 0x43c62945e983a2)) (q (w 0x36dc17345e98bd2 0x18cc42f85029073 0x641cf84270896 0xd3c49184250842) (w 0x1cdc01e854f0f16 0x22b62f4878307c2 0x112c1c0842b1c7d 0x1d5c37a8839089e))))) (q (q (q (q (w 0x1e9c31982bd0ef6 0xb944df827b02ba 0x5743d385f30c66 0x43c09186df057a) (w 0xf43a481d1115a 0x22b61f085e90e6e 0x35c18a8cf70031 0x135c59a86c30d06)) (q (w 0x109c21e86df057a 0xecc212841f0692 0xf43a4854f0f16 0x214248fc00d0e6e) (w 0x1b7c28a82bd0fc6 0x153c3c5811f0a22 0x247c05880ab0166 0x1d2413088ad001a))) (q (q (w 0x1e0c1f08737007a 0x7044ce42618bd2 0x9822f4c4d107c3 0x8b415a42619872) (w 0x10f420f47e3837e 0x235e01c88d6915b 0x2ad23d2c3150f49 0x1344599491f8462)) (q (w 0x8043568711133b 0xe1c42181f70412 0x1084213843d0dc6 0x1cec2a6834f0f2a) (w 0x14ba32cc74d0cb2 0x8b43f187110402 0xf43a68659001a 0x1f5a421c2610f1a)))) (q (q (q (w 0x109c1a489eb1126 0xbbc1d9841f084a 0x1da432c800d1086 0xf413087870f1a) (w 0x80461c87108cb3 0x27ac31f85fd05ce 0x2c8415b8acf084e 0x210c23782ee9087)) (q (w 0x19c467b82ee88df 0x1964237800d01c2 0xf4130874d0f1a 0x395a32cc46108df) (w 0x19c61008a610c32 0x5f40fb831b08d9 0x32ec0fa81f108a6 0x2894338871109a2))) (q (q (w 0x9343b48387062a 0xc6e3c3877f0df2 0xc1c49480c11041 0xc6c1d688fd083a) (w 0x16c09186e3057a 0x1d343c6805d00aa 0x1e94172431b807a 0x994134826b02fa)) (q (w 0x1e1c01e874d0ed2 0x1b8c22982bd16f2 0x2ac059811f0a26 0x1e5418d800d0162) (w 0x196439d82ef0a9a 0xf4130874d08de 0x3215ec8f704c3 0x61c0f6431b8fc6))))))) (q (q (q (q (q (q (w 0x1966266820f08df 0xb5a338c0b513f1 0x15344ba4711825a 0x10c436947a598c2) (w 0x2cc28948218e9e 0xf244ee48438162 0x267e0708cf69127 0xad24eec12502a9)) (q (w 0xfac21249f7837a 0x27e60708b7a87d7 0x2132193c339064d 0x242219cc7ff0402) (w 0x7dc0f64a21875e 0x145415b88509473 0x1b40474a4d8ae6 0x29d64628d4c94d3))) (q (q (w 0x41253bcb8f108d 0x238438b4a83817e 0x1d1c67887169517 0x9401083f09557) (w 0x2ade13b8b6c956b 0x269a55dc0030af1 0x31c67d49a78712 0x168e14685a29597)) (q (w 0x139a56bc31f100d 0x12fc60b4ae186ce 0x1a5e071869695fb 0x18cc33bcaf30ced) (w 0x200c3a44af38c7e 0x1b0c13987229007 0x2d1c1818af895ff 0x134c0c586808607)))) (q (q (q (w 0x48408e800c8d03 0x7dc15b8bc88243 0x9d449e4af985ca 0xf161e28892927b) (w 0x224e3c1817f0e45 0x57a583c20103c1 0x824459485790ae 0x2c4e2cd85f6961f)) (q (w 0x2c562fb847d1279 0xba258dc0c710ad 0x5fc58d4af995f2 0x2c8e1cb80909643) (w 0xb440df820b1791 0xaee0d182ba964b 0x328a509c4c91425 0x3412594cb0100b6))) (q (q (w 0xadc4154b2d8f52 0x2cee5ef8266965f 0x7d259ec577030e 0x8b412f800d0042) (w 0x2d560108cb89697 0xa3c58884931611 0x22ea584ccdd0926 0x18241ec4b1183ee)) (q (w 0x2da60bf82248c13 0x1c825b5c85b07bd 0x2f4a5bdc76314a6 0x33c43b14b8d8342) (w 0xe1c3b94b918e36 0x25164a2837a972b 0x7425ccc2091055 0xb9413581f705c6))))) (q (q (q (q (w 0xd2a5cdc2e71a0a 0x2bd413343838706 0x1744333817d0b5a 0x19041bd4b9f973a) (w 0x2e8e0d184368c83 0x1fa5e4cdb705c9 0x226c5df4be38722 0x30362fa844e97eb)) (q (w 0x27e2608cc2f05d1 0x7f40af49f9888a 0x1c00580e683fb 0xefc04d88ce982f) (w 0x1ffc58980ec8137 0x74c00888d0877f 0x1fc0ae809f0086 0x46121815f00fa))) (q (q (w 0x27c023801516fd 0x57c0ae81e303c2 0x10e12185ad0b1e 0x161203fc4cb1305) (w 0x78404f8015008e 0x1f1c0af815d03c6 0x18c45bc40158f4e 0x10c17341d38012)) (q (w 0x78a021c5fd05d2 0x163c2f6432b8656 0x335c3c245ed8bfa 0x53c3cf810c8c63) (w 0x234661181b2919f 0x25a4c1c00b18c9 0x3f6034814f01fa 0x23ec3c58bb50ee5)))) (q (q (q (w 0xf2c18488fd0692 0x34920a7c3c311a2 0x1b143b987911262 0x15ca468c3f707ea) (w 0x17cc3304b138946 0x19862d387a70f72 0x16b42e34b7f84fa 0x30be29c867d183b)) (q (w 0x1e2a618c34d07e9 0x1dcc1a48bb511ee 0x9f45588b349867 0x30d664d81b29563) (w 0x9f461fc9310ffd 0xfdc4a386c50f16 0xac424e8578988f 0x27a43b94c4b9482))) (q (q (w 0x15cc25b80430cce 0x80437b87590efa 0x2d243878c4b0e96 0x312e62689470f16) (w 0x17cc1748e4105cd 0x8040ae816f0f4e 0x251c3c5865718b3 0xa542a986f70efa)) (q (w 0xb4c6268c4b021e 0x312e619812d186a 0x1c3c57780eb0ee5 0x29042b8857909a2) (w 0x30d41698c4b0e96 0x31c4554aef9866 0x1dcc01e87251897 0xfdc1fa878b0d8a)))))) (q (q (q (q (q (w 0xb542b984c3097e 0x53c6198451186a 0x1dcc6238790989b 0x130c4b54c4787ea) (w 0x311e38781c5188e 0xe1c15b89050f99 0x1dcc3c8827d11a2 0xfdc1fa878b0d8a)) (q (w 0x270c4cd48d1928e 0x1d2c62384d111a2 0x30d45778451189a 0x53e604814f1866) (w 0xef4124838d13dd 0x113c225847f0c96 0x1ee4418853b0a72 0x1ffc1df85f70bf6))) (q (q (w 0xc32124c20104fa 0x107421083a51242 0x13121dfc871088a 0xd543058575002a) (w 0x138c270832d096e 0xf1c5ca837b06f2 0x10c333861b076e 0x1df43ac86f70402)) (q (w 0x5bc0878420865b 0x12dc1a4896b0362 0x574150855086ab 0x163c2d6801503c2) (w 0xd5427086670cba 0xd561bc86f70eb2 0x10b2262c387142d 0x231417389e9056e)))) (q (q (q (w 0x113c31f86390bfa 0x8aa216c3870402 0x3402290c5210bb2 0x1ce22ecc5a70b12) (w 0x80c0f048d1837e 0x1e2c1078436920b 0x1f4c490c44f070e 0x27be3b986c50192)) (q (w 0x24862a989210365 0x2e14006845907c1 0x285e2bb87f71182 0x1d9c4f78c6d1241) (w 0x24862a981b3088a 0x27be0df857717bd 0x1d2c577c1f71055 0xac43e482e3056e))) (q (q (w 0x3041f0812908b2 0x1fdc4608a17001a 0xf860df857713de 0x112c217842b0c0d) (w 0x1b1406487d31be2 0x17143b386e107c2 0x1d643be84451682 0x6fc14a89210f26)) (q (w 0x2dfc0af43e18ee6 0x1b143c8842f8192 0x1d2c3fd82870512 0x11143b3843d140a) (w 0x2f222e2c3e10366 0x1d2c45787fb04d6 0x17143708115140a 0x32921f0c3e10e72))))) (q (q (q (q (w 0x843f645c5845a 0x9940c985989243 0x1f9c1bc4a0584ce 0x2dfe1448264942f) (w 0x21da5e4c1850e85 0x48451d4c3392ca 0x15dc0cc89fa8243 0x28ee5b5816093f7)) (q (w 0xc2a48cb70809 0x124c274820f0346 0xe543ce4c358aee 0xc5423b876e8f3b) (w 0x13ba623c577061e 0xfa62bb849307d2 0x43c1bb889b13c9 0xdde20e841f0692))) (q (q (w 0x1c5a5b9cb7308b1 0x2a2a626c6b90196 0x2f6c4364a8b964e 0x31763f681d090db) (w 0x185a61bcc370a85 0x10745b38349021e 0xf7c535837c98cb 0x169c2d48859106e)) (q (w 0x1a0a535c70d01aa 0x12fc40a4c6d821e 0x1cc431786d8902b 0x61c2ef4c6f8e86) (w 0x11c263dc28918ef 0xf6a238ca07066a 0x94469a4a078192 0x1edc4b842518aee)))) (q (q (q (w 0x1ede2fe85ad05ca 0x2f324b8c2811919 0x240058073041a 0x99c571854898ff) (w 0x84c5ef82f895c7 0x1d7a641c4c9037e 0x83c6244c8d889a 0x41264ec1bf192f)) (q (w 0x206621814d0102 0x354c38280eb0ebd 0x20ba0a6c019002e 0x532417c03701b6) (w 0xa344e4414d824a 0x1ed63da815c9943 0x8342bb88f9002d 0x20c1b548f98006))) (q (q (w 0x14544068d408107 0x1dac57b88510ece 0x340a88b59056e 0x19d41818c7286d7) (w 0xdac213814b087a 0x1a4566876910de 0x1d7c0b18083012e 0x5c65087410072)) (q (w 0x3405c820d029a 0x2bc20a5c06f00e2 0x41415b826b0182 0x2e40a58081021a) (w 0x23e4038806f001a 0xe40b185770006 0x53400b8ca10e82 0x15fc2e98db88103))))))))) (q (q (q (q (q (q (q (q (w 0xb9411f81cf059a 0x3a43d380990be6 0x840af89791166 0x434082826b0182) (w 0xa5438d86ef0ec2 0x5c6508741025a 0x20cc2138c9a8133 0x25c382824f0eca)) (q (w 0x1bc02c826b0346 0x3a4006810b00ca 0x20400b8ca10e82 0xe404c80b90176) (w 0x2fda040c1630ebe 0x31aa0a5c097068e 0x1e9c0af815d019a 0x80440587c703c2))) (q (q (w 0x52c1bf824f0eca 0x1c1408581a30356 0x3c0388021004a 0x1bbc04c80bb0102) (w 0x4b414a871b0ea2 0x1d0401c875f02c6 0x182a040c0171942 0x14e42f983bd002a)) (q (w 0x2b343b4886f05d2 0x109c3b2821b01fa 0xdfc1c283870702 0x18fc33e844f0896) (w 0x1d4437787610086 0x32843a0875f02c6 0x13ba04cc14d002e 0x100a066c48b0996)))) (q (q (q (w 0x6ac1a181030176 0x3fc041889481fb 0xe40b180fd035e 0x3fc149886881ff) (w 0x2640fb82010eca 0x1c401080230e0a 0x5c65087410072 0xe4c04b40ff829a)) (q (w 0x133403c410b80d2 0x52e04b84ef009a 0x58c04180bb049d 0x14ec06087ba839f) (w 0x73c0a5847b01fa 0x42c566876910de 0x5c650803902c6 0x3f604080ff029a))) (q (q (w 0x14ec17484d9089d 0x1e9c3dc85f30c66 0x6fc624414b8b4e 0x112c2138b58839f) (w 0x10c325863f0ed6 0x1d8c0e787050402 0x1d8429c853b08fa 0x5420e7c7510dde)) (q (w 0xb9422582b7084e 0x19f433d85fd1062 0x2e43b4886f039e 0x134034800d159a) (w 0x32843a0875f02c6 0x20407f814d002e 0x1c120e7c0fd0eca 0x342fe806f1a0a))))) (q (q (q (q (w 0x54c05c863f056e 0xdfc3cf8083089e 0x3f43b281cf012e 0x1d0401c875f02c6) (w 0x3fc0a680171942 0x26438240838102 0x20404181f7041a 0x20e557875e8103)) (q (w 0x20c04cc0430c7d 0x1d043a886ef0ec2 0x1c140fb80171942 0x15244374083841a) (w 0x9ac23d87410ffe 0x1d0410087ff09c6 0xb407981ae81fb 0x3419f83350312))) (q (q (w 0x3fe05d80b9061a 0x3fc0e7caf50209 0x16b42fe80fd03a2 0x113c31c88c50c7e) (w 0x3f600b8ca106fe 0x21bc05d88a105c9 0x1e7c19e8acd061a 0x113c31f85fd01fa)) (q (w 0x2341bf806500d2 0x1d7c0b18083012a 0x5c65087410072 0x237a032c081029a) (w 0x1e7c566815110de 0x17f42d681cf0e82 0x93c22780bb0c7e 0x86c085809506fe)))) (q (q (q (w 0x1d7c0b180650eca 0x53400b8ca10072 0xf4405f40398102 0x17cc0ab882a80cb) (w 0xac2034c15f0f4e 0x6fc64f4081859e 0x148c34783e88107 0x2ee0128324812b)) (q (w 0x280205fc0030809 0x1ffa07ec4570b62 0x11da07fc201166e 0x134c62481a71466) (w 0x111c607410b8316 0x4de2678457026e 0x2c0c0a6c0030d79 0x4dc22b8bd10442))) (q (q (w 0x33ac12441379402 0x1d843af80030d7a 0x1d0438287690ea2 0x3f4278871b026e) (w 0x53209bc0171402 0x1da438d813704ee 0x312207eca0101fa 0x3f40df818b08e6)) (q (w 0x3f600b8457099e 0x23140be8a391815 0x2be42fb85f9127a 0x1da43a0886f08fa) (w 0x2f0c25b8903164a 0x5c38d81bf095e 0x15dc07e876309aa 0x11f46ae858a826f)))))) (q (q (q (q (q (w 0x8243a0876910de 0x49416e414d8e82 0x15142838b2b055a 0x82c0d3814d19c2) (w 0x1d8c10686a117be 0x3f409b81bf0aee 0x334c595414d802e 0x26d20abc1bf0aee)) (q (w 0x19743af89eb0ab2 0x11a432687a31062 0x30142838156839f 0x1d8c0e7847d0ed2) (w 0x6fc0f6817d08a6 0x2c5457c41578aee 0xd443a0886f0ed2 0x1c6c0ab876b164a))) (q (q (w 0x7b40ce817d0ec6 0x5c09b81bf029a 0x21da09bc0fd0aee 0x44c6a3414d959a) (w 0x1d443778b9102ba 0xb1c2bf81578e36 0x1af42c680390dae 0x223c139826d0b9e)) (q (w 0x1d04100833903c6 0x5fc23186ef0ec2 0x2b2a0e7c7050e36 0x7dc607876b0862) (w 0x1b5c35e8ceb1722 0x27043af816702d2 0x1c6c2318017039e 0xccc01741cf8e0a)))) (q (q (q (w 0x165c1c88be30ba2 0x1d7c10181e30b9e 0x173c2c681570b26 0x31c068817f03c6) (w 0x73c35082031722 0xbe38d84630e0a 0xce44478d5d0021 0xbc36b89c90e82)) (q (w 0x1d8400b8b9119d6 0x165c23187510dde 0x80c0f185cf0b1a 0x1c6c0bf81cf0d42) (w 0x3f471d40118e0a 0x173a017c0110ec6 0x2bac0d889051ace 0x1a84017876b05a2))) (q (q (w 0x1d8c00b80fd0e0a 0xb7c0ee402f8022 0x1d8c00b80fd005e 0x9cc459402f8022) (w 0x55e38d86bd19d6 0x1d8a0e7c0b50471 0x55a008c0111402 0x1d0410080110006)) (q (w 0x1132008c705005e 0x35a43ff402f8722 0x1a84382801104d6 0x3264308835a82af) (w 0x5740f080d1008e 0x8043a886ef1166 0x17cc44887c70f4e 0x17ec41885f9118a))))) (q (q (q (q (w 0x1c6c36b875f0ffe 0xe4382801104d6 0x17cc3d38bfd02ae 0x4413587050ffe) (w 0x8fe675885682af 0x3f43b1817f051a 0x4413587050e36 0x239a07ec1570e82)) (q (w 0x57c27b85a70f72 0x9ac38d87691606 0x1af400880fd0ece 0x1d04008828f19d6) (w 0x1d04008828d02ae 0x8fc38d401182ae 0x11a4690853681fb 0x178442787db0ce6))) (q (q (w 0x6fc2688af882af 0x30e2124c5f3047f 0x443b382df826e 0x130c1a688888607) (w 0x1e645b986688667 0xcfc5768546867f 0x440df8333159a 0x1af4437826b09e2)) (q (w 0x5c3a0871b04e6 0xc0e18184f103ba 0x92219fc47b1a99 0x5c00887410606) (w 0x8844e68b2a8493 0x9243d3884f04a6 0xc0c00b80110e36 0xbc5e384e08493)))) (q (q (q (w 0xb7c00843038722 0x2f0c668845885bf 0xd6e26881bf05a2 0x2baa1b5c2df03b9) (w 0x9240df82df06b6 0x92600b801109aa 0x6fc268820b03d9 0x9240be80170022)) (q (w 0x57411c8df685bf 0xb9c2f987a718fe 0x69c6708aeb056e 0x1fb416f87410346) (w 0x5c0df81ed03ee 0x44268824902fa 0x31fc11c435b86d6 0x5f400b81bf0fda))) (q (q (w 0x273459580110492 0x21bc11f85f30f4e 0x4416f874106b6 0x4dc2bc4249802e) (w 0x4600884d10492 0x2ea09bc1bf19bd 0x3340f98475066a 0x2ee266848b0316)) (q (w 0x443b28137002d 0x327422c41f383ba 0x443b2801703e6 0x23ec2138c8c83e7) (w 0x1da443785390a2a 0x17ec56c87b91062 0xd7c17389470bee 0x207c0fb874106fe))))))) (q (q (q (q (q (q (w 0x122c6ab8981056e 0x5c4b5845915d6 0x9260088765097e 0x139c0fb847b0f79) (w 0x1e7c56c42df89da 0x207c25f85731796 0x371a19ac4590916 0x86c3508335056e)) (q (w 0x7cc3828d570e82 0x6c422c80110eca 0xb445e542498492 0x5c25f824919ba) (w 0x17da124c0110eca 0x9240ee433591a6 0xd6e34682e48493 0x22e36b81250115))) (q (q (w 0x1e743b4886f10a1 0x1d0415b8dc70d42 0x23ec53785730a2a 0x1d9425f8705002e) (w 0x1a821b5c1b10022 0x10d4127875f141a 0x12b41a4836b084e 0x1d940ee8cdf097e)) (q (w 0x7ce12481f30022 0x92603181a7103d 0x7cc008876503ba 0x77600887650992) (w 0xb4410c85eb05e5 0x7ce0088765002e 0xdae266820f18e9 0xe4e0088765002e)))) (q (q (q (w 0x9ac3af8ac30129 0x1d042498d5119c2 0x57c0688c98812b 0x446bb43d182ba) (w 0x13b41bf8c8c87d3 0x20c41f484270ad6 0x25443782e50bf6 0x13340f9874103ba)) (q (w 0x443b2820f056e 0x13a419a82e4812b 0x148c2b3876910de 0xadc10780950a2a) (w 0x443b284cd0726 0x2560f9874103ba 0x20c43508beb0ebd 0xb9416f85fb049e))) (q (q (w 0xcd628a82b70ace 0x1a843af883511e1 0xb7c213837f049e 0x21bc19a84bf0ae6) (w 0x145429185270ed2 0x77400887650e36 0x25438281f30e82 0x11341bf892a812b)) (q (w 0x23ec213856b0ebe 0xadc17285fb1062 0x1d040088765183e 0x124c67042df83e6) (w 0x25416f826b10de 0x7cc0ee80110eca 0x25600887650992 0x8ac0bc86030ba9))))) (q (q (q (q (w 0x94c12b84690142 0x43c21240a182fe 0xea450689a70692 0x1a843af8d07061a) (w 0x11a41e88c5e83e7 0x172c2e789250b1a 0x10c40f981b103ca 0x1af400185f10ebe)) (q (w 0x13c43a886ef04ee 0x11ec04a876b03ba 0x124c3b4849503b6 0x122c3b1817f0356) (w 0x7ce38d80110eca 0x249429b851f0141 0x1d7a16fc7b90b12 0x7cc16f86370fd2))) (q (q (w 0x77427882950e36 0x1da423d80950ed6 0x122c3b180170926 0xb3c36b80110eca) (w 0x6fc1078b8c83e7 0x122c3b1433583a2 0x17da1c9c0110eca 0x1d0443782e505be)) (q (w 0x77427882950e36 0x1da400b80950ed6 0x11ec00b81f305bf 0x1d942498393056e) (w 0x443b284c90022 0x5c0088765066a 0x55c3d880a083e7 0xb7c16482c50aae)))) (q (q (q (w 0x132463a870502fe 0x1d8c179874110de 0x1d843b4848b0356 0x13c414a871b0dde) (w 0x1d9404a876b03ba 0x7cc23d80170022 0x55e1a68c9a8143 0x443b284930141)) (q (w 0x83c3b240a1834e 0x8643b241f38022 0x66c67a42c58022 0x443b2876308ae) (w 0x1d7a164c0a103ba 0x15742e788310896 0xb240bf888f03c6 0x7cc38282c50e82))) (q (q (w 0x2543b5871b03ee 0x1da4135853e83e7 0x1624264880f04a6 0x1d940bf81e30b96) (w 0x1c6c0f980a10022 0x4419d42c58442 0x7942e183788593 0x1f1c448815d02be)) (q (w 0xdfc3af880b0f4e 0xb140fc82c909de 0x5c14a87510dde 0x7cc05080110eca) (w 0x33aa162c71b02fe 0x94c12c826b0be2 0xb2600887650e36 0x113421384310115)))))) (q (q (q (q (q (w 0x1324277875f06fe 0x1dac16485e31062 0x5c0088765012a 0x2c7a045c1f30142) (w 0x78c0f2804b03f6 0x1a2c2b18245125e 0x113431986351122 0xadc16786d70862)) (q (w 0x1794129826b05e6 0xa5437787610b1e 0x38bc0bf837f0d42 0xdfc26484e9096e) (w 0x1d04045875f112a 0x2543b58221058a 0x28400b80110eca 0x12e38d817f03e6))) (q (q (w 0x22e0bf81ff111d 0xe435e827301f9 0x14743a0808b0d42 0x157421886d7024a) (w 0x1324277837f089a 0x1d9404a876b0c7e 0x7cc05080170022 0x79201cc71b02fe)) (q (w 0x16b44e682b50362 0x5fc00b80390b1e 0xe6025875f0e36 0x132c277845708e1) (w 0x2840f980390ec6 0xe6008876503ba 0x320c15a811d05b9 0x624042880d001a)))) (q (q (q (w 0x2f4c63a84ef1666 0x25405081bf03e2 0x1d9426681f303ba 0x5c01c87050022) (w 0x7c44c180728097 0x22e675897c810b 0x51422688cf0c7e 0x108c21384430f56)) (q (w 0x134285875f073a 0x2a3440688ef00b2 0xdfc1b480851656 0x12c2748c7509de) (w 0x67c5ef81f10046 0x2840df8bd3099a 0x443b281dd012a 0x5c01c870503e6))) (q (q (w 0x1c9c47987208023 0x17cc339898e802f 0xeec27a80a28073 0x18e2025c62107b2) (w 0x13603e844f0b2a 0x21620e8c19083d 0x2e1404ac4591979 0x241a050c187127e)) (q (w 0x2f7c50280a1037a 0x98a050c4d1037e 0x1d2207ec1871746 0x7b40fb820b1056) (w 0xadc07e825f09a2 0x2d2a07ec0a10182 0x47612f81f500aa 0x3f415682b109a2))))) (q (q (q (q (w 0x32050c1bf0142 0x1a0207ec0e101c6 0x25604a8ad107ce 0x1caa0a2c4d103e1) (w 0x77a0eec73b04ea 0x10f40b541df8402 0x20c44f5877283e7 0x9162138d050bf6)) (q (w 0x2362129c1150dc1 0x244a162c16f0536 0x285c27042c98402 0xcd61af8aac85bf) (w 0xc3418f8a511525 0x12fc3c584c3074a 0xcee0a78773021e 0x3045ca89b30ee5))) (q (q (w 0x2434186831f07e2 0x10745a7814f078e 0x130c21e8421021e 0x53e4b584bf0f16) (w 0x1e2c65d832d0e1d 0xed44e1896b097e 0x15c416a874b0676 0x34210896b029e)) (q (w 0x53e21e841d169e 0x53e0a78c390389 0xb242b982d50e95 0x30e42bc870f0936) (w 0x23dc3c58739087a 0xe1c16f414f829e 0x12dc0fb88fd0692 0x2b72196c4bf0e6e)))) (q (q (q (w 0x6240f7433b887a 0x2ed450e435f80e2 0x1cdc1e388fd0692 0xcec1b98571097e) (w 0xcee0a7854f087a 0xc3c18a8a0b0e69 0x35f450e838710d6 0xe941a4849f0936)) (q (w 0x10f44568421073e 0x25a1b9c4bf0e6e 0x26541cb898d0066 0x287425f830b065a) (w 0xdcc41f810f0836 0x30401b8104865b 0x35f452289630eba 0xde1cf83c3074a))) (q (q (w 0x4ec0a1832d083a 0xdcc087883f0282 0x4343ae4105887a 0x1454428826b04fa) (w 0x2ed439b432d87aa 0xcc196894706e7 0xbbc1858995131a 0xdc50e88fd0692)) (q (w 0x43c41f81410276 0x19a42a9882d056e 0xde185843d020a 0xdc45683c70ad9) (w 0x153c19d843d020a 0x3740814037829e 0x2fb43ae81ad0356 0x1c5422c8d710646)))))))) (q (q (q (q (q (q (w 0x13445f481891336 0x11444b5823b038a 0x20fc08f81410276 0x130c4aa834d021e) (w 0xadc4168037061a 0x153c21e85530676 0x106c4b54037829e 0x38c5f483f3038a)) (q (w 0xc7c3ae8d710e2a 0x416087830715ae 0x316430b87130e6d 0x195c37587330aa6) (w 0xd24184890b092e 0x43c184810508a2 0x4b441f811f0476 0x20b415b843d006e))) (q (q (w 0x4160a7854f0aa6 0x42211dc28904cd 0x208c1da80af0152 0xc1c01f8acd0526) (w 0x20a201fc4970612 0x2872054cd09018e 0x1c544ed883d06e6 0x125c01f875d0152)) (q (w 0xcb6184854f1216 0xbbc3ae8d3d1a49 0xadc19680368677 0xd244568553105a) (w 0x153c21e81050842 0x41621e8573029e 0xcb601b83090a55 0xb342c4822304a9)))) (q (q (q (w 0x153c0ad8d710b4e 0xd7c0064223818e 0x22b421083af0946 0x7442688223021e) (w 0x5c46088201040e 0x9ac14781a30e56 0x10f42a9812d0a92 0x12fc39b86eb0e66)) (q (w 0x5c62a789db0e2a 0x126c18a89fd0e69 0x35f42288a25093e 0x1d7424b817106e7) (w 0x10f41848a1d070e 0x1cdc01b8567065a 0x53c2a78105097e 0x126c18a81d682e3))) (q (q (w 0x35f42288a25093e 0x5c40ebc3f9066e 0xc2450e8497070e 0x12fc39b832d087a) (w 0x53c2a78037020a 0xebc05e41718eba 0x88c08788ad02a2 0xa3c3958c11040e)) (q (w 0x154c096854904d6 0x1c543758733087a 0x10f41b9854f13b6 0x153c25f8737070e) (w 0x125c0b881d70eba 0x10f41848a1d070e 0x1cdc01b8567065a 0x53c2a78105097e))))) (q (q (q (q (w 0xc541bb41718eba 0xfb439a87151afa 0x2b341498aa913b6 0x28741c38171007e) (w 0xdc183832d092e 0x41425f8737087a 0x19bc0b8c14f0a9e 0x88e1838ad683af)) (q (w 0x81c13a826d0905 0x1f5c4da82e705ca 0x1e9c46288370be6 0x11444f283490b52) (w 0x20bc38a82231afa 0x43c41f81410276 0xadc19483090dd6 0x154c416843d143a))) (q (q (w 0xc3c4878734865b 0x157c4d1847b08fa 0xbbc70081d1070e 0xfc1a4849f0936) (w 0x287419688ad0842 0x154c0eb82b7105a 0x1cdc25b8037087a 0x53c2a78105097e)) (q (w 0x23541ab8aa483af 0x1cb43998b350676 0xb942fb87b90a9e 0x28743ae82ef04fa) (w 0xbbe194812d12b2 0x22b4196c39f1361 0x8040e8835f107e 0x2e644c6882b03ee)))) (q (q (q (w 0x114467684a30936 0xadc41682ef1afa 0xdc184843d0aa6 0x153c08284bf0e6e) (w 0x15c40eb8171029e 0x27aa01bc171087a 0x22ca04cc2010132 0x53e1398105818e)) (q (w 0xd520b8c3491925 0x1d6437b80430c36 0x66c3f641d78efa 0xbbe0df84d103e2) (w 0x5ba19dc2731605 0xab408783558362 0x2cb40ae43738a5e 0x14bc1b9810f056e))) (q (q (w 0x36f460f43738402 0x13fc32d437794de 0x1f440ad439389ee 0xe0e1c1837c872f) (w 0xe760ff884d1191 0x1c321ddc2a50ae9 0x25aa1e3c0d516d6 0xf4663e806d069a)) (q (w 0xe141c0860108cd 0xf9e41b87db06f6 0xfa621088dd0849 0x37ea0dcc79f0371) (w 0x100e0e883ed81d6 0x1fb2223c4d117e5 0x9742cc8c6304be 0x10f4092815088e7)))))) (q (q (q (q (w 0x23e047806d05a6 0x21c169843d13b9 0x21e10b808f02da 0x23e3b7881b0ebd) (w 0x23c40f80eb043d 0x318c0d7808703a2 0x33541a18cb7060e 0x97c117834317da)) (q (w 0x11cc014801b01c6 0x36c18480bd04ba 0x9746f3822d0b32 0x1b143f88766810f) (w 0x1fc43b240bd8f0a 0x10b40d7c6c30f06 0x266c438830d0a52 0x1dac63084c4843f))) (q (q (w 0x23c0c2821f0f1e 0x31845a841858aee 0x12563b586c9043f 0x152c24a88150309) (w 0x21c23980bd03a2 0x1664071845901b6 0x14b413f4087845e 0x21c2478bec817b)) (q (w 0x21e2cc802904be 0x32241da83c30a8d 0x1cbc6f684e2830b 0x16a41e888c5011a) (w 0x69c0b6815b1102 0x6c63180c101d6 0x43c6118cd508f6 0x8b40c2841f0556)))) (w 0x36c07180bd045e 0x23dc043825d0b32 0x1b810e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14966702233),(2,14647012050793696149510),(8,14362787926),(10,15238852613418789494818),(11,113648177664763679797084214),(12,117660630597718),(13,5111783770783819447753854390378543),(23,1585329197751697425),(27,9335142494465130995850),(28,124528251822921401642786841),(30,136354341593271),(31,1121529362283831449),(33,130869909619371662828232738),(34,138554572750960),(37,1837656672307961926),(38,436893147541413900),(39,126456320385126),(40,133056343523430),(41,13624279181),(47,133605092581515),(48,76473745668169972097417368),(49,139104395854000),(50,121506505072786),(52,1000285777286424603647468126230),(58,11678122127),(59,139103389196475),(63,1121528813870252208),(64,869297543829495962),(65,1085470326278725774),(66,8191345276106266869906),(67,75263860361141288231428234),(68,132504104468633),(69,238058630201496),(71,126458199736416),(73,6493974569610265067601),(74,616567286476112600482423431307),(76,279804675603069025610187005986),(77,16617236399593237087901235419493253126),(80,1080966727188471920),(81,12619095225769386475590),(84,35738154885145),(93,8892371099301103141039),(95,8228225255655572308142),(98,123615100178949695544115210),(102,132506654998704),(117,106115153797167),(123,1089995916877168823),(126,118209782145162),(127,508942495779250218),(128,1139547610426065079),(130,292764765796040729),(133,1504329280880197712),(141,163425615864559321056148537350),(142,589315982734222566295573061783),(144,1094478076094685318),(155,1139543212044017839),(156,8928926761944420720733),(158,3210026235790281293849),(159,20267261987),(162,96768768688270),(165,10588976095993111519288),(166,9335174031208602861721),(167,35737819283481),(171,999920077314154653),(172,47833453641750),(183,26391433527322),(184,102816082141259),(188,23757471843),(189,1819509228529090594),(192,1134986279256858705),(193,1819510327638024198),(215,1080990368768655472),(217,16913416378),(219,1099011914909302966),(220,1085498366912831664),(221,1342104577746755594),(229,1139547611231649980),(231,133055068422323),(232,1425454),(233,8486502191233452130451),(235,40213650112156814018516253871794683951),(236,828762947153240211),(238,9150449853946866901047),(239,11142342363015744405542),(249,1139532212565377168),(254,26391433527318),(258,6789122479188201341073),(264,1080990361923018823),(271,1135033558256771097),(273,999917328266371207),(274,2029367053930761338902),(276,1121528813332930705),(277,11289920815357093109778),(285,136901479940246),(286,8966158073946673963142),(287,1441254696840339512),(290,73148166061038128981311535),(292,16980517072),(293,124523639335178673135697940),(295,132505379938449),(296,8523413698179507806374),(297,1089956879381520411),(304,74962256289212361784475745),(319,9187577548526832779416),(321,1504264404861640721),(331,66800826302568819349110920),(337,111229957072649543863828577),(348,100615582834826),(349,139104933011633),(350,9150621010532305518689),(351,136905372663961),(352,1693419987324641335),(354,292766414593712170),(356,62126769528879),(357,107295856132375647535620130),(358,307039355139028688265558638620),(364,139104395690160),(365,76473745663672971284643992),(367,508966136890081328),(369,1040432681274704047),(373,131953878524016),(374,136351925076083),(375,12550791310),(379,828762948696744074),(385,7464798320403150999799123879002129),(386,133057014612080),(393,139104933011672),(396,1950157048700657686),(397,6899906538516784431238),(398,1040449725516693654),(400,103366643654795),(403,128108541304966),(405,11142657661719575658543),(406,14160683030),(409,139101979762863),(410,7564079388915934544008),(412,508942495779250214),(413,35737819299865),(415,1657452763560812561),(416,105565599539264),(421,181424519471114),(424,1139547611231355047),(426,94011465785370),(429,123624471534807940591976482),(430,1288077326143430681),(431,8781442908838840901767),(437,132503769145519),(440,9150404801458388541468),(441,842270994436988975),(443,626470504780324192501023645752),(449,12323911291242856103946),(457,4464630027627306311705),(459,23689642006),(461,16107839632),(462,292764765259087889),(464,1135013221453193263),(465,86322065784966),(467,1139544311555875029),(477,76473561164703736450670763),(479,1139534964968734920),(482,8486502194534135013576),(483,47834259308599),(486,9297861653862831333457),(489,138550948528144),(496,1089993717652512882),(499,8620306363316788786553096195588162),(500,9298158924430633566362),(501,8191322753710955905175),(502,1135013221251833903),(506,136903762043084),(507,119311441690777),(513,1135013221251834030),(518,138552827338838),(523,72539681625894416395173932),(534,76473561092587312499925039),(535,9335043359741347110937),(539,102816619561135),(544,4464621029226292314160),(547,124258371461295),(552,8929224051753341321418),(554,105565599457344),(557,1139547057717338269),(559,37480722217142522764345388),(560,12550627462),(567,1071957328440713386),(568,8781695141208057888977),(576,1062973771840176302),(577,36271648864101102147436578),(578,1139547611298930919),(580,8191264180520675368982),(586,1135033564297101436),(595,188030850195478),(602,1071980969685639307),(604,2941263),(605,122060556353741),(606,1139547609419432119),(610,7584096326),(619,1080966175620202523),(621,19193618461),(623,1292595222442278960),(626,15906709713),(633,1071983720075305143),(636,93696068076206599713513494),(637,138550948593688),(641,188023401275474),(653,188030649032774),(654,869297544366366874),(656,307044495029234019142147137554),(663,6899884008967802060847),(671,9187564047075007463600),(680,224308694499386),(687,62129655578721),(688,8966194082950402990227),(701,14351864145614343323654),(702,1089998116370202807),(703,1747451634491162658),(704,282280554242613596177798807570),(705,14942159955973048975366),(706,15089733908562725388294),(707,1842027226665943074),(708,3449143),(710,3514655),(712,1364693503376367672),(715,3514641),(716,842273747645841542),(717,3449113),(718,3547417),(719,4612231007312976216086),(720,76171182090812593725063322),(721,106114617442457),(722,93698687838172068329078806),(725,1116998272918749241),(726,3547423),(727,9187550532977523704022),(729,37480722248663320767070242),(730,4169450602750603173935),(731,219910647988282),(732,8228094636420488282251),(733,4464621029226963279919),(734,139104597115068),(735,1540295401709166614),(736,3186987),(738,842273747041968275),(739,19193585689),(740,139104395665583),(742,25841342136342),(744,4169432579003291918374),(745,3186995),(747,1819518576525467666),(748,1292580925569687590),(749,120959836307539),(750,391843407372607530),(751,8228076619823022727334),(754,3547447),(755,1080990360916385817),(756,15168037003),(758,15975704609032015052847),(759,62128917241911),(760,1085473625417654417),(762,1089950282312065105),(766,3547457),(767,14647165200672710262850),(769,3285347),(770,8855274904080005603375),(771,14942313105852063088706),(772,3837386691975114801222),(773,15052993570294320398402),(774,12953264273),(777,9335137990867450216649),(779,5369315354),(780,3514703),(782,3187027),(783,1139547609419579576),(785,133605160050823),(786,1139547611231781084),(788,193528878342224),(791,1441187618846343197),(792,9298280542510689173606),(797,9298276039463033012434),(798,1396163716999209010),(800,1504329834394075216),(801,4169450593402942357552),(803,1121523314298642585),(804,1044936280431984679),(808,133603213631638),(810,4612231007314788196408),(811,1818670),(812,132503433502890),(815,968376736571383955),(816,10589570629969407123512),(817,1085497268072161425),(818,8929066404872709161106),(820,1139547610761756872),(821,138551350526011),(822,100617327452256),(824,116010826260627),(826,544999333096554552),(827,15976740386917927280662),(828,1288115265536188444),(831,133605831188693),(832,136904701427887),(833,4966629402),(834,16175128798),(835,15090724729621026455581),(836,183624952029258),(842,9298275991627162722397),(843,8191327264457543311495),(847,106115221397649),(857,999910181373714586),(869,2398346971951317467174),(870,122060555894859),(874,1121528813870317752),(883,1094477526137757862),(895,1139547061341593814),(900,1139543212379734217),(901,123616834470152191827386402),(902,19193847863),(904,105565801365533),(919,1080969473349263407),(942,133053390454808),(971,783705507583754289),(972,129757540114602),(973,132506655146167),(975,14832836817),(976,9150233644884560453681),(977,3383655),(978,1135033562417520711),(979,3383583),(980,2629919),(982,1117019159009239136),(983,133053792387131),(985,2941215),(986,35737886392346),(987,130873119857255742324539417),(988,3449209),(989,3088406),(991,1117012018828288152),(992,133606166577322),(993,133606233923782),(994,8781690611216795689130),(995,3383599),(996,1139516821147566234),(997,4464621029226963402808),(998,544999333096456248),(999,1693419988130340967),(1001,2891798),(1002,227056064061520),(1003,12322934004627232448586),(1004,851278747542053002),(1005,3481959),(1006,6936818045460759527558),(1007,12282380438),(1008,3088695),(1009,842273747377537171),(1010,119311240405195),(1011,3023183),(1012,193522435891229),(1013,3547162),(1014,102816082608270),(1015,11142297321521979711530),(1016,6912925721),(1017,9150688575524450263190),(1018,1139543212044009646),(1019,828762948495417479),(1020,9335147008512400974026),(1021,1089973376754573487),(1022,8929066404873044705419),(1023,1441214007528063023),(1024,157783073046566),(1025,8855301932278463569979),(1026,1504264404861722711),(1027,8191322754810400415879),(1028,1004403333962842254),(1029,27649646672),(1030,1094477525801844870),(1032,999917328803635350),(1033,8781690634857973473415),(1035,999914579554394259),(1036,1085497268072161446),(1038,138554572169328),(1039,139104396050640),(1040,9298023790046486437952),(1042,1139547611231568050),(1043,1139543212849643722),(1045,35738154827798),(1046,851266649557827642),(1048,3514721),(1049,4169401060404111015983),(1051,3481935),(1052,35738154827802),(1053,9298276039463033053394),(1056,74961592138866218084008086),(1057,133605830647955),(1058,1094502268303753416),(1059,133605160050886),(1060,1612380482799722566),(1061,3481903),(1063,3383607),(1064,544999330948808760),(1065,2398346976349900914710),(1066,1544765462205054998),(1067,30790016876566),(1068,3449175),(1069,2810143),(1070,157785757630486),(1071,3383639),(1072,3088727),(1073,1292563883072307222),(1074,2250768520160596934678),(1075,1292563332980850710),(1078,8486466149785136529430),(1080,16980353224),(1081,2892119),(1082,14315123807345938333762),(1083,1139547611231617208),(1084,12617998475),(1085,136903694680231),(1086,1139516821147631770),(1087,1117012018358452376),(1089,194067023912998),(1090,999917878961684627),(1091,1071959527463968934),(1092,129755929600175),(1093,1085498367650955409),(1094,133606502359210),(1095,292766964349526054),(1096,3383631),(1097,8855473083357954695207),(1099,9298280537558256320614),(1100,1139547611231748312),(1101,2744607),(1102,5369282582),(1103,103366643605651),(1105,1292595222710714416),(1106,5839044630),(1107,111606940434502),(1108,1044962120432017583),(1109,7584096278),(1110,1139532765609566362),(1111,8929061886975671803965),(1112,13208413754460270542886),(1113,35737886392342),(1114,7084297404314104045593),(1115,7563885732483294199948),(1116,8781492448984833335435),(1117,26391433494550),(1118,1080981564823355414),(1119,1035930179346415643),(1120,842274297670213779),(1121,1085498366644265136),(1122,3481969),(1123,102816619552915),(1125,103366642786347),(1126,62129319977047),(1128,1089967328567640122),(1131,6789108968389319221393),(1132,292766964349526058),(1133,4464580488031405129753),(1136,1116998270905163831),(1137,1585335794821365789),(1138,183626025934918),(1139,1693419988129865753),(1140,13208332681418425950255),(1141,31435871654542306642878486),(1142,130857051578507),(1143,130857051480203),(1146,1080982122230399088),(1147,1974494),(1149,139104597450972),(1150,1139532765609935048),(1151,999917328333758611),(1152,136355885498585),(1153,1139547611231699126),(1154,1360149213027319825),(1155,12416573610),(1156,999920077649698963),(1158,1103514963975757970),(1160,911220592314652408002562760752),(1161,35738087718959),(1162,16912957536),(1163,9334921798841802350742),(1164,1139544860908855483),(1165,1080959577744744497),(1166,842269348726972551),(1167,133605830877331),(1168,842269348727021703),(1169,133605092835482),(1170,3449191),(1171,999917328870465671),(1172,8191349782456284315798),(1174,19193634875),(1176,21542871137),(1177,16712106200),(1178,122059885076619),(1179,138555109081203),(1180,136355885326525),(1181,12953551008),(1183,1094477526070509718),(1184,136905573728361),(1185,1094477526070542490),(1186,12323424959116941590551),(1187,139104395927756),(1188,136905573990601),(1189,8855473062466562695215),(1190,436899745752383536),(1191,544997684231807032),(1192,508963939007823920),(1193,1094496769738989718),(1194,139103120760986),(1195,4464621029224815722543),(1197,999917328870744214),(1198,72846562344924362912047160),(1199,106115422896285),(1200,8154384215269987958920),(1201,47834258948118),(1202,1139547611231625431),(1203,19261038684),(1204,52593586324489135056011286),(1205,133056746307754),(1206,122059885224090),(1207,851278746333962378),(1208,106115490046127),(1209,1094498968359362743),(1210,1035930174715650106),(1211,134156727935186),(1212,30790016974870),(1213,1441220604597829661),(1214,3547158),(1215,14832697501),(1218,12483190880),(1219,23019135056),(1220,436896997980028950),(1221,102264246001680),(1222,133053390389264),(1224,102264782872600),(1225,6510215194),(1226,6509772817),(1227,157234122432534),(1228,47833453641753),(1229,139104194674893),(1230,96768768483467),(1231,1094492919233200275),(1232,22482264144),(1233,53331683262534),(1234,102815746965565),(1235,53332488175633),(1236,436899747228860438),(1237,138554573168861),(1238,1094477526070411403),(1239,2809878),(1240,5839142934),(1241,53331682869270),(1243,47833453879322),(1244,122058744193121),(1245,133605092466827),(1246,12282175623),(1247,23623114825),(1250,15906660574),(1251,1139532765609959624),(1253,9298240007917235052746),(1254,2343067),(1255,121510599155912),(1256,23624130657),(1257,1139516820946133145),(1258,544999333566357584),(1259,3514711),(1260,508963389251969106),(1261,136904768684215),(1263,563003284097794077),(1264,999917878962176135),(1265,15906619595),(1266,157236001693722),(1267,1139516821147484313),(1268,13577312604388260847663),(1269,193521630584924),(1270,53332488618058),(1271,122608097370287),(1272,13208413754460270772294),(1273,100617193570454),(1274,103366643826845),(1275,842270998598467723),(1276,1035946124077326470),(1277,8523413698177427456135),(1278,1121527164602958040),(1279,1094496770007425226),(1280,1892574),(1281,1139547611231781064),(1282,6899911046515867697290),(1283,188022327492633),(1284,16309346502),(1285,130857387704518),(1286,53332488568849),(1287,133603213631627),(1288,111606940532753),(1289,136905372827856),(1290,5369282586),(1292,56631359103056),(1293,114905878110295),(1294,16241868896),(1295,16175169744),(1296,999920077985243283),(1297,114905475268678),(1298,436896997980028953),(1299,4464621029224815648793),(1300,14228742344),(1301,139104530301141),(1302,1139543210836107409),(1303,8929061901822569136274),(1304,98416425255046),(1306,11806425149669825175577),(1307,101167352135815),(1309,391858252255805462),(1310,62127373238289),(1311,1040432130444902538),(1312,1139540462862344379),(1313,20334911585),(1314,47834258948121),(1315,8523395679382683443335),(1316,238048629981240),(1317,5132066197919072488653884682371286),(1318,76473598058191879439654968),(1319,1139532765811146906),(1321,47832514355250),(1322,8781442908838840983698),(1323,12655605966224876904504),(1324,277330306866276256178634063906),(1325,56630687514646),(1326,1121529913046376658),(1327,133605428494551),(1328,183625354764368),(1329,86749319959964239933218841),(1330,968358042658816138),(1331,139104932790485),(1332,515044717463179285298995609736),(1333,999920069394350135),(1334,999917328870269063),(1335,1139543211641413819),(1336,28790497360),(1337,1441218405574606903),(1338,1914091971019284497),(1339,8966158070098450612428),(1340,8892402627248079315142),(1341,1094507216106086601),(1342,1085498367919333575),(1343,1085498367919333552),(1344,22416023622),(1345,534854175943384603354314457224),(1346,3579082717203458818077),(1347,9335119975917305544858),(1348,133606502359242),(1349,1116998272919207993),(1350,1094477525197996179),(1351,127005942538390),(1352,106114684551321),(1354,183625354764362),(1355,102266259726491),(1356,8781668103664690380955),(1357,9335169527061703000269),(1358,120960373448843),(1359,113652309244507547402813512),(1360,1067477921022230682),(1361,8523395679932774801543),(1362,307039356319737415769300418588),(1363,16175087821),(1364,136904701575321),(1365,69520318997255801788555286),(1367,23623245921),(1368,4612231007312976248857),(1369,79172421288017),(1370,999917878961627271),(1371,589329282504743856253903773718),(1372,139104395952245),(1373,15973335193),(1374,1974487),(1375,21542740060),(1376,436899745752383544),(1378,1139543761531543739),(1379,2891802),(1380,6510215190),(1381,508960090381279257),(1382,136903761952921),(1383,122060556165259),(1385,53332153073689),(1386,62128917241881),(1388,139104932995288),(1389,1892567),(1391,1085498367650693201),(1392,8892402629997261201613),(1393,75264192524140601371189414),(1394,1139540462862344349),(1395,102814740201606),(1396,1949911),(1397,1089974476467519658),(1399,97311141625878),(1401,1589803107813351446),(1402,2343063),(1405,157233853972505),(1406,139104395796656),(1407,8855256894083166642233),(1408,1094478076094898330),(1409,30790016974873),(1410,72846562326917117336223944),(1411,1360149214235320362),(1412,136905439977665),(1413,626472924403076050965243756749),(1414,106115490054193),(1415,508942495779045393),(1416,97309933486102),(1417,1139531665628430507),(1419,563016480116449336),(1420,1121502422637977753),(1421,30790016876569),(1422,931005870027791519697861410912),(1424,463901551636111385),(1425,594272881453273220781851115656),(1427,1116992773347090489),(1428,1094478076094898315),(1429,102816284008602),(1431,103908211294230),(1432,102266796220470),(1434,4464548965583463874585),(1436,15089733922307694616582),(1437,8781474434036232667286),(1438,1004403333963006102),(1439,122105197422654854925770786),(1440,139100771664029),(1441,990907380299210769),(1442,133605831155925),(1443,1071953480082661511),(1444,103366643802266),(1446,133606166700245),(1447,122060556288147),(1448,5839044633),(1449,6510215242),(1450,8781474434036232544391),(1451,1094478076094660755),(1453,1094501717608415436),(1454,1094498966815457414),(1455,1292624905967648790),(1456,103366643761299),(1457,27649646684),(1458,8006855301971831169081),(1459,1139532765609918618),(1460,3800277004654618165270),(1462,589329282504743856253971128342),(1463,114912589840528),(1464,999918428382363802),(1466,6899906535768877908119),(1467,8966135548799832473746),(1468,8486502191235264069766),(1469,8486466144289054720050),(1470,133605831139506),(1471,136901480038550),(1472,8966135551548611543186),(1473,1504258906900848657),(1474,1040432681274695830),(1475,64684099083895969310842941),(1476,1360143716006101039),(1477,8781690629910171271334),(1479,1040449725651321031),(1481,1049460773398061206),(1483,134706416558269),(1484,508942496047480849),(1485,11806956639300933394492),(1486,1657386792259026961),(1487,455617246982699889450912440337),(1488,1089992620221554834),(1490,9335146998065966678170),(1491,9187564047074940698790),(1492,9187564047075276095689),(1493,130857051988138),(1494,62127104802833),(1495,6862837375893399617562),(1496,463924093771759633),(1497,1035927976296177703),(1498,7584096330),(1499,134156727894231),(1500,23018946630),(1501,188022327492663),(1502,56630687973450),(1503,183626025934922),(1504,12323506031599903498314),(1505,1135039063466459306),(1506,138555110080632),(1508,1004408282301333551),(1509,1139547061408858300),(1510,96768768688294),(1511,824256600088977543),(1512,1135043461848514738),(1513,1085464278964977830),(1514,999910180568653971),(1515,8781690634858845749382),(1516,1094505566838505638),(1517,1035945574924869696),(1518,1094505566905884838),(1519,130854300278954),(1520,96723363809133160428929071),(1522,139104396050608),(1523,73450730043779953600913542),(1525,23623114769),(1526,127558852591782),(1527,1139547611231781052),(1528,1035927975692394550),(1530,157787502682186),(1532,67103352950441142543122578),(1533,9298023807093816131738),(1534,157244525559960),(1535,27649646609),(1536,8194885791725961331987755015806998),(1537,139104060244156),(1538,136905573728423),(1539,1135044011536875687),(1540,122060555919499),(1541,13577348635934797389872),(1542,1585400119405985889),(1543,1139516821147680944),(1544,626454483561325360477209296944),(1545,1121528814205984944),(1546,132506990543024),(1547,117657945956491),(1549,1139547607875936432),(1550,29058588697),(1551,139104597450940),(1552,100617059246103),(1553,999920077649698973),(1554,133606166700233),(1555,188023401275414),(1556,13624295558),(1557,3800421136335905357871),(1558,71937949248593409650835594),(1559,544999330344787993),(1560,136903762043083),(1561,1139547611231609016),(1562,75264524664626316098306257),(1563,75264635318068610969821394),(1564,1818799),(1565,1071953480082833547),(1566,1089973376754573478),(1567,508960088569348143),(1568,130857521504398),(1569,6936818041062713122950),(1570,122056126210131),(1571,8560293644184043839559),(1572,127005405601962),(1573,62128916979737),(1574,7084369463005371957271),(1575,1080963972637270070),(1576,112163810410637),(1577,7584096282),(1578,119311374590104),(1579,102265051635847),(1581,702640713217220636),(1582,102815478431790),(1584,1135033558256771143),(1585,101167351849095),(1586,9335052421374682923088),(1587,1044962119425318983),(1588,9298276032309361516649),(1590,10402480198),(1591,11806781000567619321912),(1592,9150675058121249792105),(1595,1004403884255740079),(1596,819740354534367366),(1597,1121518915044114607),(1598,130302598029450),(1600,842261651407437968),(1602,8892402627797902033067),(1603,1094477526137757873),(1604,138554908754131),(1605,1089950282312196177),(1607,136902151209135),(1608,13872496542763753201720),(1609,111063225196653),(1610,103366643810479),(1611,132506654728362),(1612,15089733908563463725062),(1613,999920077112828061),(1616,106115422724249),(1619,842274297670353043),(1620,1094477526137757831),(1621,9335169510015715664027),(1624,1139547609755197624),(1625,1089992619617501354),(1626,1090000867028189339),(1634,1040432681274720431),(1636,1022438075786420378),(1639,968375087236694151),(1640,127006546550959),(1641,8781492448984833540251),(1643,1135044011537260737),(1644,100617059246230),(1646,139104932995265),(1647,139104396001450),(1648,1139547611231748280),(1649,6509740049),(1650,139104396050625),(1651,1139516821147631786),(1652,1139544861982597307),(1653,117659959230487),(1654,963872585039691799),(1655,8486186851289478258711),(1656,463901001410535446),(1657,9150620988537844391975),(1659,133605092442262),(1661,62128917282838),(1662,1360143716006092842),(1664,1396163716999208998),(1666,1441214007528095791),(1667,132507124736170),(1669,101167351906439),(1671,1121502422369714342),(1673,19193847833),(1674,16913416288),(1675,292764765258956817),(1676,122601989398551),(1679,1099011913835569335),(1681,122408351372412926619615298),(1682,1441218405574606873),(1683,139100771704989),(1684,1585405616964206689),(1685,123315045737123898500644930),(1686,1040432681274515591),(1687,837770698042949747),(1691,788210208870621318),(1692,138554706690072),(1693,19194372122),(1694,21542740048),(1695,1094496770007195795),(1696,134156727500947),(1698,1121530463808970936),(1699,14351864157160289263626),(1700,136905507004591),(1703,1585405617769676897),(1704,16175055023),(1705,106114617417881),(1707,139104396042416),(1708,1139547611231740086),(1712,1693488165703065656),(1719,9187451410349575798929),(1720,292766964819116057),(1724,9298023807094353002650),(1725,1139547611097522352),(1726,133055269781590),(1730,544983388030206007),(1731,98412129615927),(1733,29058850871),(1734,23690141751),(1738,25233924197),(1741,94011398602774),(1742,94018377998374),(1751,100615582793866),(1752,1139547061072363632),(1753,1121528814339891384),(1760,53332153073719),(1772,13208332681419566800943),(1775,9298023807094151676058),(1777,6510313494),(1780,1121515068699803832),(1782,131951059804241),(1784,53332153016342),(1792,4169450602748791193647),(1793,9150404794861318774800),(1799,139104865443997),(1803,76471494575357098660921391),(1807,14966063190),(1809,130857722790027),(1813,100616522317962),(1814,9298239962829606625341),(1830,123314123386407213708361757),(1836,68725986533398),(1842,183632468435031)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569657 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1084486849b0ad9 0x12a4212408d883e 0x9fc2b483b50562 0x32d2046c08d1962) (w 0x15c205ec27f0aca 0xaac05e85731496 0x6c046c08d054e 0x974116822f0af2)) (q (w 0x166404380e301b6 0x6c1178d148037 0x6c04685788037 0x36c043825d045a) (w 0x6e2cc80e3045e 0x974631825f18b9 0x314200dc01b0b32 0x6f432c408786ca))) (q (q (w 0x2f62658ba6811b 0x6161fa8acd01cd 0x6c12f822f0129 0x21e400d409583a2) (w 0x1d2471682e6837b 0x1e3c100874e84bf 0x6141b08cb287a3 0x6160038b970a8e)) (q (w 0xd86001844501cd 0xa940c28007159e 0x6c04a81db037a 0x6e117822d04ba) (w 0x2560af889b06f9 0x6166f68ab30ee1 0x301a0dec01b0475 0x6f611781bd04b6)))) (q (q (q (w 0x6c11dce0f02d5 0xbd41798917042e 0xb444b882810006 0x7421f6c3ed04bb) (w 0x11ba1f6c3ed12e2 0xa9420185770416 0x1e6212ec25d07da 0x227c00643ed837e)) (q (w 0xd846cd8ca68807 0x5f451b818703a2 0x97413280c104c6 0x1024286425d8502) (w 0x61c14085de88df 0x136c37244738416 0x15343c4449b8e7a 0xe840e844af8e6a))) (q (q (w 0x30f21d0c47304ba 0x189226cc19b0576 0x9fc4b7850b1542 0xf942918c1705b6) (w 0xc6878267187a 0xbcc16a84bd08e6 0xe84142825d09b2 0x159c07b848087cb)) (q (w 0xbcc1f28c0506a2 0x97423983a109b2 0x63c5ec40f7850a 0x1d7c1ee808f061e) (w 0x28742d3844510b2 0x744075857702b6 0xe86239800304ba 0x1afc1d080c91c3d))))) (q (q (q (q (w 0x1a7c36c81150006 0x74407587310502 0x311a1d0c25d08e6 0x23c5a8847b031e) (w 0x1114559875f173e 0xa041d087970d46 0xc07586bf0ee2 0x1e6a140c47303a2)) (q (w 0x974140857d08ae 0x11cc2228003011e 0x97623981d101d6 0xdea140c4571085) (w 0xcbc24143a18716 0xf2c4618404865f 0xf962658d450daa 0x99a240c0cb07b9))) (q (q (w 0xa1468784838036 0xac014893e8997 0x13a62b086508053 0x141e35c8a450e81) (w 0x13ba28fc16d012d 0x14a42de452d899a 0x85427745378612 0x120e24182628ac3)) (q (w 0x2d9a2b1c85f0b7d 0x2eea2b4c309074a 0x29aa2bec63d09fe 0x124c296458b862a) (w 0xc341fa86968a5b 0x63414484828b1f 0x824451815c8b27 0xecc1d680e68b2b)))) (q (q (q (w 0x16f606489b08b63 0xbc22e1ccc50005 0x27d22eac217051a 0x11144ff45e185a6) (w 0x17e62678bdc8bd7 0x1752300c4451441 0x36c45e245d582d2 0x18d621c8a9a8c43)) (q (w 0xd7a325c00913f1 0x1324683435f841a 0x100e59484028cb7 0xf12337c28f1b65) (w 0x117452c43c58612 0x476155811c88bb 0x165205dc20f0175 0x21c463245958716))) (q (q (w 0x5160df81448cf7 0x15a2345c5310579 0x3840e94569888a 0x1a361fe862283a7) (w 0x1482347c315078d 0x95412083c1013a 0x32c13b88e701da 0x19cc31585e50b3a)) (q (w 0x181c2eb424190be 0x4a44fb409d813a 0x14865fa815e8783 0xf22ebc2770ce9) (w 0xa1426c403d84ba 0xa1417c84d9807a 0x30cc16d469f807a 0x1a8424c8a028d43)))))) (q (q (q (q (q (w 0x21dc67085790686 0x3e401e8285187a 0xa141338c3d10ee 0x3e601e84cb0d3e) (w 0x3e407583511439 0xa1460780f703a2 0xf407b8c39007a 0xd462398c3881f3)) (q (w 0x120a239c4d901f1 0xa1407c84730336 0x129440b40f9807a 0x19c448f857904ca) (w 0x634603800d0462 0xf414280f904ba 0x9743368d0e84bb 0x7440758777007a))) (q (q (w 0x2452075c35101f2 0x3de01e80f71372 0x3ac07c8a0f180d 0x3dc01e82850906) (w 0xc5404a403d81f2 0x1e8c3d2846681d7 0x1adc13e873a81ef 0xec4119851281f3)) (q (w 0xa160cd89f284bb 0xd46004800b00e5 0x1dc43ba87ad1639 0x7760ee87148763) (w 0x1c8c3a482750f19 0x132e13e87ca88e7 0x136638b8b030d71 0x1d1c3a6894f0e91)))) (q (q (q (w 0x3fc3b8466d8e86 0x8342bb8b468ce3 0x1a861048c108d3f 0x61c21b81a30dcd) (w 0x1c161198d40886f 0x1092389c27510a5 0x22c238dc4211742 0x1c8225cc37b0972)) (q (w 0xa3c16b476181aa 0x1c542a787248f2f 0x1e763198aae8f37 0xc1c1858681017d) (w 0x9642c181828f57 0x17bc50e41838bca 0x11641a683be8f63 0x111450083f507f2))) (q (q (w 0x10e461a8b0a877f 0x13244a384bf0616 0x1ef60d983bf11ee 0x1ce41f082c903a1) (w 0x1423e5c03d0e96 0xe1c3e58a011432 0x1e2c3d88725143a 0x6cc1df87bd1afa)) (q (w 0x28045308050877f 0x1ec63198891070e 0x15cc02d803705ad 0x130c21c895512d6) (w 0x2aba3dec1b3069a 0x1ef41fa8d7d0f62 0x28744a38737007a 0x153c0d9803d0f7a))))) (q (q (q (q (w 0x217c2be47b1877e 0x9cc31f86330bca 0x287439b875d155e 0xfd44a38acd1afa) (w 0x153c0d9872b0f7a 0x15f63d8879b077e 0x6cc66e88ab0e6d 0x10f460480368f7b)) (q (w 0x130c1fa40378366 0xf0c02d845112d6 0x1f2e1a7841d0842 0xd3426181c512d5) (w 0x1d7406587bc8fa3 0x1e6c1fa8acd1afa 0xefc2a7857d0f62 0x10e43e587d08afb))) (q (q (w 0x1ec42be8a1c8f63 0x22aa2bec1b31872 0x251c566873719da 0x11141df854f0366) (w 0x26321dfc57d143a 0x2434f83b51686 0x2fc22c87ab064a 0xc2c1a684391336)) (q (w 0x111450e83bf060e 0xefe0d9857d0aee 0x255402d8c390fa1 0xd340d984c312d6) (w 0x1c0128c2c8afb 0x6740d18bed064a 0x266c22c848f0a92 0x25ac2be8577088a)))) (q (q (q (w 0x6cc183834d0986 0x1a040284325877e 0x1d745a8830f062a 0xc3424b85490526) (w 0xefc0d989330a52 0x1462228d7d064a 0x113c1bf82490609 0x344c45587a70c66)) (q (w 0x6cc001875d0192 0x1a0650e84451afa 0x45c18a83170305 0x262431f8119053e) (w 0x1d6406a844f1366 0x1a0208bc54f0dee 0x13fc1ed405180a2 0x14dc3cb85468307))) (q (q (w 0xefc0d9830d0a52 0x125c0288037064a 0x14de419872a862f 0x9163a588af0489) (w 0xdc122854f0a6d 0x1caa122ca1d084e 0xe4435045378f5e 0x30e412281d08d03)) (q (w 0x4aa122c1b30ae6 0x128c5a7842100b6 0x1eae1a485208d43 0x1bc063800d169e) (w 0x7be26881ef06be 0x26340f78e1703a1 0x1a8450e81b30d02 0x276c3cd83050ae6))))))) (q (q (q (q (q (q (w 0x6741358317077e 0xdc3cb875d0346 0xa4c14785370366 0x159412241ef80a2) (w 0xc5c18283bf0a86 0xdc3cb828f04d6 0x15240f781b300a2 0x15220f7c3bf062e)) (q (w 0x18fc2fe82e904d6 0xb5c2b98427089a 0x29fc1bf81f7143a 0x14dc33484911752) (w 0x7bc66e84c9097e 0xefc1928051006e 0x251c44c40518366 0x7be248830700a2))) (q (q (w 0x222a122cb310e51 0xc162648491072a 0x13241e4879f1609 0x110c1b68ae0862f) (w 0xc5c2a1897f0a4a 0xc5e24984c900a2 0xc9625787a50c11 0x6600c803d0021)) (q (w 0x240a1afc31300a1 0xfe413f8289138a 0x144291835f0802 0xd7e0288bef10e2) (w 0xe56147843d05ad 0xd0c43b435f86be 0x144438835f19c2 0xefe06483dc86bf)))) (q (q (q (w 0x1cca2b2c63310be 0x12ba304c7810a9a 0x1a06229845708ce 0x211a350c3870e91) (w 0x1f0c3d2801907f2 0x623aec051061e 0xfe422584fb0aca 0x109c48a85490802)) (q (w 0x15961af84970eba 0x27ac31f85ad0935 0x109c4bf854d008a 0xd7c48a88f70aca) (w 0x43c67b80188937 0x33ec0ae870d0182 0x16b4028803d048a 0x1e5e48a89eb0c7e))) (q (q (w 0x1e5c39580990cad 0x245439686eb0c12 0x109c24d80450c13 0x1d3a24dc35f11ee) (w 0x18fc2fe862f051e 0x126c135854d13d6 0x109c4bf86e5122a 0xd7c2a688f7008a)) (q (w 0x9ac49682e48937 0x27ac31f85ad0bfa 0x91456584fa8f2f 0x1e5c3a7803d0522) (w 0x109c48a854d008a 0xd7c24d856511ee 0x1e9442380188937 0x109c3044565861e))))) (q (q (q (q (w 0xd7c24d88f7008a 0x33c069811a86bf 0x113431f85ad02be 0x269c50683890092) (w 0x34c024811a8937 0x5740af8379019e 0x18fc31985ad1122 0xc1439b8387089a)) (q (w 0x110c096849b0d36 0x1cb448a83070612 0xd7c22280190dd6 0x3364001411b884e) (w 0x30406a8ced048a 0x621bcc4450032 0x245422284271352 0x272a1bcc35f06f2))) (q (q (w 0x1e944228457090e 0x15dc205811b06f2 0x1441af84450032 0x148c22b846e8237) (w 0x25d4028835f0236 0xde61af84450032 0x532226c3870e6d 0xe1c51286b70526)) (q (w 0x21c439881ef0e6e 0x111400c83790872 0x46e028811b06be 0x23c4198a850dbd) (w 0x2f7c0e884d90e5e 0x2fbc63e84a1012e 0xe5415d816d0016 0x9ac1478289046a)))) (q (q (q (w 0x1e7c566834504fe 0x15dc21384570626 0x148c237811b088a 0x21c40f78439087a) (w 0xd7c20488250442 0xc143c7408f80a2 0x10145128181070e 0x245408d854d09f6)) (q (w 0x6420489770f4a 0xd7c0478051088a 0x3dc5b1414d8792 0xa4c2a281ef88f6) (w 0x111400c8427029a 0x12bc2378453122a 0xd7c204805112ee 0x7bc2a1414d811e))) (q (q (w 0x25dc22984af029a 0x111400c842708de 0xd7c48a840900a2 0x12343e1414d811e) (w 0x1b9418787a512fe 0x16b442f899707ba 0x324225863f0c66 0x111400c842709f6)) (q (w 0x245408d854d00a2 0x27f208dc08f06be 0x124418b41ef88ae 0x18cc2244379811e) (w 0x272c1c3845301ee 0x152423d8379008a 0x109c0f784af0526 0x102c22280190aee)))))) (q (q (q (q (q (w 0x144047835f122a 0x233425740f78236 0x14f418b8845008a 0x53408d80f70802) (w 0x111400c808f122a 0x912047c05106be 0x6406080d519b2 0x13ec4c48003088a)) (q (w 0x111400c8387144a 0x111400c87a5122a 0x46e06a88a481ef 0x9120a6c7f7048a) (w 0x108c08781d9136e 0x1e94149808f0766 0x1120ecc0511a92 0x340e0865b01ee))) (q (q (w 0x35243d2814d03b2 0xffc2008051017e 0x2b341a683fd0032 0x261c28140f78526) (w 0x10741cf84af122a 0x1446a4808f069a 0x114107852c829b 0x640a6837f070e)) (q (w 0x1304509414d922a 0x1f044ec84ae83b3 0x6400381c5062f 0x16c18b41c5869a) (w 0x76402281c5001a 0x10845a7801900a2 0x23c1a6841d073e 0x14144a0832480b7)))) (q (q (q (w 0x2a241cf84b308a6 0x16c1b48a9700a2 0x3dc20e8421029a 0xff400c808f0526) (w 0x16e566834d122a 0x11207bc10f1331 0x28941bf83871426 0x13ec07b8423093e)) (q (w 0x1e941d48a5d122a 0x16c1eb8405169a 0x13ea07bc051011e 0x3094257805b0fe2) (w 0x17aa02dc05101ee 0x14402d80191862 0x12942bc405b811e 0x536453891481ef))) (q (q (w 0xe1c1e983050089 0x24540a681c58712 0x1e94246875c829b 0x23c02d8a5f0032) (w 0x5360a6830580a2 0x14407b8a5d061a 0x3241ef40f7869a 0x64540861510b2)) (q (w 0xe7c047805b14be 0x3dc1d4830d060a 0xc5e27d834d00a2 0x99c257847b1091) (w 0x16c14586470a92 0xc9406a8244864b 0x216449283df0182 0xc1418b8a810c2a))))) (q (q (q (q (w 0x3dc1cf83a9061a 0x23c02d8a5f0032 0xefa07bc34d00a2 0xa2c32684fb13ae) (w 0x159423d823508ce 0x151c2a180a7095e 0xf5422984570a22 0x5341868a5d0a4a)) (q (w 0x641a680f7082a 0x144047805b14be 0xe1c249804481ef 0x16c52f8019144a) (w 0x13ec48a8051011e 0x1b442a686e4829b 0x640e28a24860b 0x144047805b14be))) (q (q (w 0x1304292830c838b 0x11426484e70a86 0x16c028837f070e 0x24540a681c5144a) (w 0x23c02d8a5f0032 0x320a6c4fb00a2 0x23b454c8479032e 0x2d3c2b284cf08ae)) (q (w 0xc3c07b81c58842 0x144047805b029a 0x15dc0f787a4862f 0x640a6831703df) (w 0x144047805b14be 0x297c0f78018829b 0x714028808f00b6 0x144047805b061e)))) (q (q (q (w 0x35451d41c581ee 0x1424131824483df 0xa4c499887b03de 0x108420e810f073e) (w 0x23c02d8a5f0032 0x7140a680f700a2 0x197434082a283df 0xdec30a8891124a)) (q (w 0x1524022847b070e 0x16c0288293057e 0x5342bb81c501ee 0x108a02dc1ef122a) (w 0x309a07bc2350162 0x84444e414d93ae 0x2440c2872f0c86 0xd8427281430042))) (q (q (w 0x99c16b80c10846 0x3dc01e82311792 0x128441281ed03a2 0x101416d83c3093e) (w 0x69c24781a1035a 0xadc25b83430a82 0x111400c85770396 0x18942618acd097e)) (q (w 0x16c291808f1266 0x3dc412414380a2 0x18941448903093e 0x16c047814319c2) (w 0x1a8443640f780a2 0x18ac2fe82e50e86 0x3dc1cf8ceb07b6 0x67414782890bf2)))))))) (q (q (q (q (q (q (q (w 0x2b340a18ce104d6 0xadc31284bf0986 0x24cc22280190396 0x14402d8523011e) (w 0x141c524862a81ef 0x33ac087839f07b6 0x20920a1c421083a 0x50a059c0b30162)) (q (w 0xa3c1448903093e 0x3dc0e582b704d6 0x24cc1fa8019159a 0x14429186250986) (w 0x10720a1c05b011e 0xd0c24f830d0786 0xfd40a18ce105b6 0x3dc2918933159a))) (q (q (w 0x14402d86250986 0xc543b04051811e 0x34aa02dc3db07b2 0x23e225844f070a) (w 0x31da07bc4c909d5 0x3544754143841e 0x80c61541ad862a 0x72e10889b6838b)) (q (w 0x3320f7c18b04a1 0x63c24142a38432 0xb5e0608808857f 0xb6e004844517cd) (w 0x217c42784f907b5 0x348c2ae8068862f 0xbc098807c80d3 0x1f61c885971062)))) (q (q (q (w 0x30ba098c635128d 0xdfc40f874f0a2e 0x14ec23d86a1089e 0x307431f867d089e) (w 0x1ae454587170e9a 0xd0e40f86a0864b 0x299204dc3310135 0x12fc331433181b2)) (q (w 0x2efc1be874917b6 0xd864488b6286bf 0xf5c506869d06be 0xda62678bd886bf) (w 0xde622283ad14d9 0x140a1c8c9d10839 0xc1c8c391073e 0x2a544cc83490d72))) (q (q (w 0x264c1c4869d00e2 0x1e9c42c88370c66 0x1d040ae85a70b52 0xda41bc8bdb0e8e) (w 0x140a1cac023004a 0x18441a583a99772 0x185442c8502877f 0x4641df838114c2)) (q (w 0x1c5c49f872b1672 0xefe376873f078e 0xd24213836106f9 0xd861cf8425083e) (w 0x1c434e83891431 0xd845a886b90006 0x3c1ca810f077e 0x2f6c3a387410042))))) (q (q (q (q (w 0x8c012836906f2 0x1541d140258e86 0xe564068b2a86c3 0xe8e01280790682) (w 0x109402c88ad0e9e 0x1421dfc02506c2 0xf1c38b82bd135a 0x118c1eb802517b6)) (q (w 0xe7c1d9800d0e86 0xd860128361077e 0xd2c41b835314c1 0x45426d86830b52) (w 0x33c06985850c22 0x1bb439f81151476 0xf1c38b43bf8da6 0xefc39589430787))) (q (q (w 0x164212839f17b6 0x118c1eb804100ae 0xd7c438404186c2 0xd241d1874f0e86) (w 0xecc20f8425084e 0x1060128041001a 0x2d3c213844b0e85 0x1a0c3d383490c66)) (q (w 0xf5c5ed872b09b6 0x49c00686d308c6 0x1040878055001a 0x19aa020c02506c2) (w 0x49c10a872b00c6 0x1e4039837f0d42 0x43c02a8993001a 0x1d3a02bc0250e86)))) (q (q (q (w 0x1a742a6821500c6 0xdfc1c486a10006 0x4544cc89930d72 0xf5c2318bdb0e86) (w 0x11ec1bf834286bf 0x249441b846714c2 0x180c2d385a902f2 0x1d3c2a885b70d0e)) (q (w 0x118c5ed86ed0e7e 0x259c3a1434387ae 0x1c5c060865086c3 0xd821d1c70d02be) (w 0x1cac1d183430862 0x1d0c27886d306be 0x222c34e43438082 0xdfc1c486a108f6))) (q (q (w 0x20dc2148a6107ce 0xe8c41685a906c2 0x1d14278872b0242 0x1d0c2bb80250e7e) (w 0x4861eb846317b6 0x13143a48a1b0491 0x1d0c090854d0e9e 0xf5c231804117b6)) (q (w 0x62c03c40418686 0x133c22b88ef17ae 0x941eb80410e8e 0x2a2c33a87428083) (w 0x144402885150e9a 0xcc45188395133e 0x1642138079001a 0x15c67b8923083e)))))) (q (q (q (q (q (w 0x1043a08445075a 0xaec60d4025804a 0x2d34612830c8083 0x4860ff804280af) (w 0x99a1a1c44f0edd 0x289c35f435f8356 0xd9c1b680f686c3 0xefe18784808747)) (q (w 0x99a1e4c83b13c1 0x14421eac19909e6 0x190211ac2351272 0x82c0a241e783ce) (w 0xffe3f38b9c87cf 0x1c7435f88db0ee9 0x6fc2688bc28813 0x10942138a108893))) (q (q (w 0x6c40fe446f883e 0x5ac0638081091b 0x1dcc23780030d8a 0xf4392870f0406) (w 0x20635580b50162 0xbcc60782cf1a9d 0x25e43d3826b0c66 0x86401e872502be)) (q (w 0x35455e876688df 0xf4392846f0923 0x2043c582210ee6 0x11be0bf86308103) (w 0x162417a825905a2 0x57c13587910b4e 0x1c940638b0304ee 0x69417c449b807a)))) (q (q (q (w 0x1b141468103034b 0x88438780810936 0x812040c0a7015a 0x11ba081c169051a) (w 0x162410b8259181e 0x9dc3c885c70b4e 0x1b140638b0304d6 0x2b405380810206)) (q (w 0x88401e87250e1e 0x5bc03e85ce8103 0x1e1203ec203120a 0x9dc43141039402) (w 0x8e2102c0c715f6 0x1742040c03d0102 0x1e14638820302fe 0x1324500878b1916))) (q (q (w 0x15e4355803d0e4a 0xbe6387860d0006 0x11be1018883005d 0x5fc2378b090f15) (w 0x1e4c66b84310f0a 0x11be01e872505a2 0x22ea24dc0d50ecd 0xf4392817f0922)) (q (w 0x11bc17981f70206 0x183435580030ee6 0xa443878b190dc2 0x6c4156410385f2) (w 0x11bc081878b00fa 0x183437086ab0ee6 0x20438782f91632 0x31c455877280fb))))) (q (q (q (q (w 0x40e362803d0e4a 0xef41c7838d0139 0x239c225844f01da 0x1f4081409d84ee) (w 0x16b468941038f16 0x112c55e863f0ece 0x10c453787928523 0x1b143b98291084e)) (q (w 0x257c370807d0206 0x28b42fa407d8102 0x22ac227878b06fe 0x171c3d381b30c66) (w 0x20601e8725018e 0x40e14685f11819 0x18cc0818aaf0f15 0xdc37084db0f4e))) (q (q (w 0x20436280030e72 0x24ea03ec77300fa 0x1c3a040c2d502ce 0x1f43a5827d187e) (w 0x12fc52688fa8207 0xa462138b170f26 0xadc2ab8c1f0f25 0xa4433a8b350a2a)) (q (w 0x1b1413e81030f16 0x1d9a081c07d0e96 0xbe62648ae91a26 0x7541c6c5870aa1) (w 0x341413c85b50ab6 0x16b417c878b0ffe 0x1bdc225863f0bfa 0x1f43a5870f0efa)))) (q (q (q (w 0x1e443628051052a 0x10f464d42f98206 0x109c2ae81d6871f 0x1c3c03e874b0402) (w 0x15640e6838c877b 0x5f41de86cb1c02 0x1bdc13582790906 0x80402882950efa)) (q (w 0xe1c387807d0e96 0x1f461f874a839b 0x32445d438d8e1e 0x120c222817d0ece) (w 0x8041c6826b039a 0x14403e874b0e1e 0x5f4588807e839b 0x121c2278bed06fe))) (q (q (w 0x2d443c28633061e 0x32468987f10f4e 0x1e2c2648ae90ece 0x1e120e6c70f039a) (w 0x5fc3c981f71af6 0x215c6f88069029e 0x1bdc222876719d6 0x9cc387877d0eb2)) (q (w 0x1d2c36281cd0e4a 0x326c09c406980fa 0x304c5f2849f0f26 0x5fc3c28487017a) (w 0x41209cc42702fa 0x1c3c58d813903ee 0x1e4403e874b04e6 0x734392805100d2))))))) (q (q (q (q (q (q (w 0x1b14081879105f2 0x1e2c4988a3480d3 0xbe40e6872500d2 0x1b1438781030f22) (w 0x1a63b9807d0e96 0x264213843103ad 0x1df43ac86f7070e 0x80403480030ee6)) (q (w 0x40e387807d0e96 0x186c21386cd177d 0xdc09280430132 0x1d6437b81030dc2) (w 0x1a400187730efa 0x1c3c03e874b0402 0x337c0fb848c80fb 0x2aec034410380c6))) (q (q (w 0x1a603e878b0992 0x107c1a4842713d9 0x18a420e407d884a 0x185c3d383490c66) (w 0x41603e810f02ba 0x1a209ccb490e71 0xd642d941cd9872 0xbe65188b2a83af)) (q (w 0x95a013c0271241 0x104c2b9435984ee 0x12b41a48616871b 0x1a4266848b08b2) (w 0x12fc5f2806306fe 0x15343c98069041e 0x11be14a8050877b 0xf84222849b0e49)))) (q (q (q (w 0x314c3b9448d80d2 0xef639c83bd0f16 0xef2248c4450ecd 0x42a1dec069037e) (w 0x12b6034849b870e 0x1a42568c970f15 0x1e1418a89b6895b 0x56c2d48837095a)) (q (w 0x1a41f0848d0e4a 0xef624883bd0ee6 0x88414f8b2b0e71 0x169c392858904b2) (w 0x5f4246815f07c2 0x43c2bb806903da 0x29cc3c84491877a 0x17cc39c80510536))) (q (q (w 0x177c3d38725037e 0xef403481e902be 0xa7c389879083d3 0x1c9439c80510536) (w 0x7a403483e1028a 0x58c548874b0922 0x23420f4c48d077a 0x1c945ef8979053e)) (q (w 0x7a4135848d050e 0x1aac1de857700d2 0x1ce44f7806883d3 0x57a248c3bd022a) (w 0x2cac0f6822116be 0x1c9406a84ad837e 0x43c34f800d1182 0x1d9c2bb80691172))))) (q (q (q (q (w 0xef408a8739088a 0x1aac0f486e10922 0x12342fa8ac883d3 0x1ee3b981e900f6) (w 0x1234671820d0d55 0x1ec0f4c77300d2 0x1a414d813880f7 0x1ce209cc2b7021e)) (q (w 0x2043a5425384a6 0x45c370813d0bea 0x2d2439c8115053e 0xf8422287250ece) (w 0xef4087806903b6 0x1c92040c6c50ee6 0x20208bc03d0b8e 0x2061de813900f6))) (q (q (w 0x214c02882211655 0x31ec39280c704e6 0x1b141de810f00d2 0x95209cc1e900f6) (w 0x20c43c58725013a 0x123442787b90b36 0x17dc2fd829107c2 0x349459a827d0be6)) (q (w 0x1df43ac81390f22 0x1ec362877300d2 0x94a04ec081056e 0x2743a582d105aa) (w 0x6cc040c3bd0102 0xb3c72c86e0813b 0x2043c98773013a 0x1b1401e8725018e)))) (q (q (q (w 0x1554225409d80f6 0x1e9c3dc86330a72 0x45c13587910b4e 0x1a404e82f3191e) (w 0x7a403d86c50ee6 0x6ca04ec0810f26 0xef408780691692 0x2ac43c840698102)) (q (w 0x1d2c03482b70272 0x1b140408793013a 0x3212034c77300f6 0x15dc05d8c970916) (w 0x1a40e6407b841e 0x2061688c9480d3 0x331204ec1971239 0x68c0f640bb920e))) (q (q (w 0x45e0df819509a6 0xe2c0af889b0215 0x304006806f0d3a 0x8b408b8b8518c6) (w 0x325c3a481950fda 0x6fc05d803d037e 0x2e7423d81e68177 0x69c0d582e28217)) (q (w 0x2ec29b81950bf2 0xe8205dc03d0e02 0x22ac3a1411787fe 0x115c5538b5a8273) (w 0xc3c1b48068832f 0x79e4818068839b 0x297a0f4cb7d00d1 0x18cc181425380ae)))))) (q (q (q (q (q (w 0x82c04042918cba 0x306c10b81f28103 0xaba0f9c2d11276 0x85c168893b1902) (w 0x7143b842d59836 0x1c1c3b7871d0d46 0x5540b542e3830a 0x2c05384c300d6)) (q (w 0x85c16a82390556 0x2904575893b1836 0xb4401e804103e6 0x7f446589788083) (w 0x5fc13b86c080d7 0x1ae45d806b19e6 0x5fc2c4826b1a01 0x7dc4a585a705e6))) (q (q (w 0x1ae01e806b02be 0x169c0d885890b49 0x7ce0bf815f0b9a 0x1dbc3b8847d0811) (w 0x25e2155c7751766 0x1ac10b82f304d6 0xb56455872280d7 0xaac168822100d6)) (q (w 0x10404081d119d6 0x842035c03d0022 0x43c0ac83039156 0xb44675806b055e) (w 0x10404081d10556 0x1c8a035c03d0022 0x33aa1b4c6c30196 0x5342f143bd807a)))) (q (q (q (w 0x1c7435f827704ae 0x7443ba8bb30ede 0x20401e80110082 0x9dc1bb414d877a) (w 0x18aa1bbc2d10f0e 0xddc18a83dd183a 0xf4008804100d6 0x1b02035c14d077a)) (q (w 0x744168806b03e6 0x42035c3bd0102 0x1ac39086b50fe2 0xdfc151406b807a) (w 0x1e9c3918633089e 0x1c74675815f1156 0x27920a6c06b007a 0x95411082af021e))) (q (q (w 0xf7431585ad0bca 0x2f2c2508475061e 0x6ac26785f915d6 0x85c179826b033a) (w 0x44675803d05a2 0x534035803d0082 0xb4449d80410476 0x1040408aba8083)) (q (w 0x6144c982e280d7 0x1ac0878011099e 0xbd40b48081007a 0x132402082d1051a) (w 0x1f1c148406b80d6 0x177434c414d920a 0x6c40e8803d029a 0x1774391414d8f92))))) (q (q (q (q (w 0x6c40e8803d029a 0x177438e414d8f92 0x7dc0e8803d029a 0x1ac10c87c90362) (w 0xa3460782f502d2 0x4416880810082 0x144c0344041807a 0x2060c8800c80d7)) (q (w 0xe7c229850100d5 0x7ce4128068829b 0x71210cc3f50c3d 0x20dc08541c58716) (w 0x3040af85a9118a 0x2343c6838b050a 0x23603786ad03ee 0x1e341c58c930c85))) (q (q (w 0x82c10786ad0e9a 0x7b4037805903ee 0x42e15882b703ea 0x1da211dc86702bd) (w 0x88411d80d51246 0x1640be8727056a 0x42c4a1819b03e2 0x6245e6405989a2)) (q (w 0x1e843c6410b8416 0x7dc0f58bd300e2 0x2f3401181448337 0x30467b876883d7) (w 0x17cc3d3815f0e1a 0xadc0f581f705ce 0x1d344a182b10e4e 0xad402c880d0216)))) (q (q (q (w 0x42e0c987ec80b3 0xe2c32184b70f31 0x1e3408580710d5a 0x64c3a686590336) (w 0x116415b8239007a 0x42e5a4800900b2 0x1da406a820d0959 0x15ac30082ef00e6)) (q (w 0x11645e2879909a2 0x34116872700b2 0x11642f48b490216 0x8e202ccb2b00b2) (w 0x1cc1a88027170a 0x13445ef82ef056a 0x8340c581a70bf2 0x42e0df80591892))) (q (q (w 0x17e4085808d0ff9 0xbbc624818b034e 0xdaa02cc1bf00b2 0x1652046c059054e) (w 0x82c3a68a3d02e2 0x3254087808d0f1a 0x1c43568059054e 0x16402a80b1001a)) (q (w 0x82c41c874c811b 0x13441a88a5503ee 0xab415b8059021e 0x2b9a046c1bf011a) (w 0x16402a808d00e2 0x236546806880b3 0x1caa085c2db00d1 0x45434e86a10106))))))))) (q (q (q (q (q (q (q (q (w 0xb5c0ac8bb11312 0x1d043698bdb004a 0x1d1c0e884450e86 0x2f6a041cbc90176) (w 0x4540ac830f0f86 0x15dc62082ef0e56 0x5c601284450e82 0x115c410837f0205)) (q (w 0x18cc3a3844b089e 0x1ae43d387490fe2 0x744001815f1156 0x20c38b80d502e2) (w 0x11143a086d30e86 0x40e2bb87c48107 0x5d40bb81730449 0x1cdc4f8873482e3))) (q (q (w 0x66e143814282ef 0x1a20f5c88d00d1 0x143c03441f1875a 0xa462868068844b) (w 0x1a216bc51100d1 0x13c429542db88ae 0xdae406806885eb 0x1a21bbc50b00d1)) (q (w 0x13c411c43ad8a0a 0xef629180688473 0xed21f0c52700d1 0xecc03443b589e2) (w 0x8be11780688767 0x1a211bc4f1046d 0x8cc03443ff8a4a 0x8c611880688467)))) (q (q (q (w 0x2432204c92300d1 0x13c422c445789e2 0x11d6278890088b3 0x1a2246c97300d1) (w 0x26b403444918c76 0x13363128068895b 0x1a2269c93f00d1 0x29ec03443a7874e)) (q (w 0x139633f806889b3 0x1a2273ca2b00d1 0x25940344501908e 0x114627884508a0b) (w 0x2b12283c7f900d1 0x13c454d450989e2 0x143650480688a17 0x1a2287cb4500d1))) (q (q (w 0x13c451745119702 0x145e5d280688a27 0x1a2291c4f10cc9 0x13c45cb452596ba) (w 0x14ae5ab80688a4f 0x1a2296cbd100d1 0x188c0344537908a 0x15065db80688a7b)) (q (w 0x1a22a1cc8700d1 0x1b9c03445559952 0x156e2788bca8ab3 0x1a22b2cd1f00d1) (w 0x17c034459596ee 0x165e501806880bf 0x25aa2d2ccf700d1 0x356403445b389e2))))) (q (q (q (q (w 0x177669f80688b6b 0x2baa2efc4f10c41 0x6dc03445f589e2 0x8f611e8068836f) (w 0x1a2304c4f10fe5 0x13c40d9461792ee 0x187e27887fa8367 0x1a2310c65100d1)) (q (w 0x210c0344623923e 0x17ae2f580688c4b 0x1a2314cb2900d1 0xaec034463194ee) (w 0x18d64a180688577 0x1a231dc4f11911 0x2c0403445f98bf2 0xfe278803e8c83))) (q (q (w 0x1a2201c40300d1 0x13c469c46438d1a 0x13a627480688c8f 0x1a22d8c5b100d1) (w 0x13c438d40298052 0x15f6278857c8ca3 0x1a2059c0b300d1 0x13c43cd465d94be)) (q (w 0xc4e18980688ccb 0x1a201bc4f1006d 0x974034466b9376 0x19fe382806884bb) (w 0x1a221bc43700d1 0x15c03442818502 0x96012806880af 0x1a211ac23500d1)))) (q (q (q (w 0x283c0344395872a 0x1a1e4a980688d03 0x1a20e7c4f1039d 0x13c409843c98792) (w 0xde61bc80688263 0x1a20cbc19700d1 0x20c034425384a6 0x20e701869c80d3)) (q (w 0xb2278c8030e6d 0x210420383e3068a 0x6fc2918394805b 0xf8e4338160872b) (w 0xcbe270832f09b9 0x1ca2203c3871345 0xfd421c84dd8a96 0x20cc11f81d08d1b))) (q (q (w 0x2542355c7171516 0x5c23e826b161a 0x1aac1688a010e42 0x10e44a383fb0e46) (w 0x11142fe87b910e2 0x109c225863f0c6e 0x1a3426e871d0e4e 0x137423a89188d1b)) (q (w 0xfda355c68d08eb 0x1b162a587290666 0x8fc39189310e39 0x2c9c2a587290262) (w 0x4c635587170d8a 0xfd42a583330e51 0x111428441318262 0x1aae26e83f50a13)))))) (q (q (q (q (q (w 0x1ad451389470e45 0x1b1638b872707ee 0x1b1428585bb0e45 0x11d438b854b0e52) (w 0x1c9c56d87210e3a 0x1a3409881d10d56 0xc1c43f41318cca 0x142e09886fe88eb)) (q (w 0x142c4a384c91615 0x113c1bf84270e46 0x11fc22f450b955e 0xb9c27184e1058e) (w 0x13141888e4c88bf 0x74411f827b0b0e 0xe1c22f8201040e 0x1c7c39386ff0e46))) (q (q (w 0x154c00887190dd2 0x81e02087170856 0x6fc6248a610e41 0xc460fb820103a2) (w 0x114222fc3871222 0x1304185834d186a 0x117c391894703b2 0x1c540208717040e)) (q (w 0x17f4448854f118a 0x142c31f86330c72 0x1b3c21381310022 0x4c4020866483b3) (w 0x2534097804c840f 0x1c8c6f68209134e 0x4840e88333128e 0x1c64374871f0d32)))) (q (q (q (w 0x32026c44b0c7e 0x2d843908129013a 0x138c15b847d1692 0x112c31c88c5129a) (w 0x2640e88311037e 0x2b343918727070e 0x1c64374871f128e 0x13422586331122)) (q (w 0x1c5c09880110cca 0x13636781d9040e 0xc2c1a6843908a1 0xf745008bf0813b) (w 0x18cc42f804d19d6 0x440ec809d0896 0x1345fe412f8262 0x16b409886650666))) (q (q (w 0x1360ec844b0c7e 0x1340018d130d69 0x112c31f85ad025e 0x1c740ec81310022) (w 0x104394404d89ba 0x4c61a685ea825f 0x59e0b382cf1275 0x29e20ecc10f0bb5)) (q (w 0x2e3c505420794fa 0x114619b8b8a8623 0x1f3c22985150a81 0x18c4187872113e2) (w 0x2b411a445f8a02 0x12dc16b8ce90ade 0x11f43e7855f0a2a 0xfdc39080171516))))) (q (q (q (q (w 0x184c391845f00ae 0x10d421c81f11252 0x1ee431987a310e2 0x1c9c213844b0c6e) (w 0x15e1c387d4802f 0x7a431280ad0b49 0x24222fc511046b 0xe2439186990436)) (q (w 0x278c2b9421b870e 0x107c0f482a70bd6 0xa9e0f8844508be 0xa9c39483970fd1) (w 0x308c20f86cf021e 0x7c422283f30182 0x32153c45f0e3a 0xfd429e8397926a))) (q (q (w 0x8cc0f8844512da 0x112a0f4c45f03d2 0x12440f4810f158e 0x11fe272842703e2) (w 0x18fc49485ad1a75 0x1c7423f844b0872 0x11fe21381f1088a 0x124438e8445002d)) (q (w 0x5e0f884e503d2 0x5e00b810f08fd 0x1c741b2821b1345 0x7c28787e5061a) (w 0x14941bc853d063e 0xa9c1a48129061e 0x117c00b85eb083e 0x1ca200bc1f1088a)))) (q (q (q (w 0x1c8c31989470fd2 0x3040af88ab0f4e 0x7c42228c230d9e 0x4c629e81310e3a) (w 0x4c41f9830f0d05 0x107c08785eb0692 0x1c8a098c44503e2 0x268c1bf8387143e)) (q (w 0xfcc187849f0e3a 0xd2400b81f1088a 0x251c12240178bd6 0x17ac1a68aaf0e46) (w 0x1e9c319871d0a7a 0x5c060813102b6 0x11140f8841f021e 0xcdc1e58a28802f))) (q (q (w 0x2c41f9868705ae 0x17400b800d0156 0x7c422285eb083e 0x104c57a85a4802f) (w 0x1c74225863f0b5a 0x102202ec017084e 0x18fc2d6805d139a 0x5c213871d0896)) (q (w 0x1762138de2802f 0x1c8c18a84c50e39 0x4426784c90e42 0x2f40ce86d48263) (w 0x28c42d815c817b 0x182c43a8b390c3a 0x1c2439440a381a6 0x28c1db8429061a))))))) (q (q (q (q (q (q (w 0x26fc227835706fe 0x1c64374871f0896 0xb6c55380170022 0x139c103830c8147) (w 0x7a616d8aa7097e 0x124423d83090a6d 0x185c28a81e90a6a 0x217c3dc83d9073e)) (q (w 0x1c9c05186330c6e 0x4416d8197017a 0x244c37e40a3802e 0x7dc10e82150e2e) (w 0xdfc1c480630d32 0x28c39082451432 0x4c438a84c50e46 0x28e38e80170022))) (q (q (w 0xc3c18a850d0e41 0x28e00b80110146 0x34140ea82430599 0x18fc2fe89e90ffe) (w 0x2f65578639118a 0x1044af86010471 0x1c8c37e80bd0e2e 0x1ca421e89471a4e)) (q (w 0x1c7c332854f0a96 0x1c74026812d0dd2 0x349c22280be817b 0x4941a687290d66) (w 0xc1c02686650a96 0x1e3a026c0bd0616 0xdfc0c088970ac2 0x2fe5e480ba817b)))) (q (q (q (w 0x29ca098c577110d 0x218429d4197957e 0x86e4c383da840f 0xfdc0338165116d) (w 0x39407480f50246 0x692033c03d000e 0x1c07280fb02ca 0xa3408640f5807a)) (q (w 0x1c072816501ea 0x30a207ac067007a 0x51c60440fb800e 0xe6c1f58346821b) (w 0x3ec086815312fe 0xc0d385d501e2 0x59407982f10416 0x39407a806701d2))) (q (q (w 0x3022033c03d000e 0x3940b285a30006 0x19c0a4803d000e 0x14b2033c12301ea) (w 0x59404440f185b6 0xf400380e500ce 0x2261fa8bf880cf 0xb5a079c0cb06b1)) (q (w 0x1ea44cb40f58a2a 0x2c6a07dc0d50c5e 0x26c077410d84e6 0x239a04dc35701da) (w 0x111461c41238a2a 0x1d4406a84a6828f 0x54e49c82d68293 0xb620d2c44500f5))))) (q (q (q (q (w 0xba453981f7056e 0xf3c12941a784ea 0x13645538541061a 0xbec5dc421d85b6) (w 0x18641be425385fa 0xbec47442a78c9a 0x133c3aa82a70602 0x252153c2fd05f6)) (q (w 0xbf417d800319d6 0xbc4153857885e3 0x2ba2178c24d0e06 0xa9e38182f1054e) (w 0xbc617f82fb07b1 0xa9e2228c39054d 0xdf430a88590291 0x52617d82a705fa))) (q (q (w 0x1d4c17e82fb080d 0xbec63642a78eae 0xd3c20442ff85fa 0x127c4ae42ff85fe) (w 0xf2435d837f04fa 0xfdc00689a30eb6 0xd3432583f5128e 0xbec264821d0cba)) (q (w 0xbfc0f8844505fa 0x1c6401e873f054e 0x8762f587530292 0x134c494843b0255) (w 0x3449380e30b4a 0x7c422281490e32 0x192a095c21d05fe 0x1c64095862305b6)))) (q (q (q (w 0x32404a412b8292 0xbf417d80030d76 0x1d4412982f0843b 0x94c253412b8256) (w 0x6fc59e4253888a 0x52438c854f0e5a 0x4ae12980c10256 0x4ac222821d0ea1)) (q (w 0x876463800c8257 0xbf417d80c10129 0x17b41008756812b 0x1c0c1be861b11ee) (w 0x1cfc17e82fb1872 0x4ac0a48719007a 0x17a410e4095812a 0x23944c2412b8326))) (q (q (w 0xc54235864d0c32 0x192c176801908fa 0x64c095800d00a2 0x118c22c85e902fa) (w 0x276427a89d48293 0x26140c9c38708fa 0x51c00c805105da 0xc54636831a84a7)) (q (w 0xe1c0c2875f00e2 0x12dc1a481f705be 0x111c57487ed03da 0x52412981bf07da) (w 0x116426a84d10bd2 0x1043a1414988c6 0xf943a442538eee 0x9ac54581f70e8e)))))) (q (q (q (q (q (w 0x215c45d87f10272 0x1ae406384450e82 0x5f40e88bc90e2e 0x25406180c48273) (w 0x31612784ec8187 0xa9e1e5843f0ae9 0xb7e0ad87a905c9 0xbc626881bf1675)) (q (w 0x269217dc0a10e6d 0x98c13382e7023a 0x1ed43d3826b0be6 0x6fc0f681f702ba) (w 0x13440ca81db0176 0x16a423d8a74823b 0x262c187815d08ee 0x2ec0ca811d175e))) (q (q (w 0x98e26881db0a9e 0xe2c3d3880b1309 0x1ca17ec98b02ba 0x4ac3f682f1004e) (w 0x98c22c85e905fa 0x6fc32c854f05f6 0x98c48e821c84c7 0xbea10ec5e90256)) (q (w 0x526027854f0292 0x51c00c83150d05 0x13c0a488270692 0x134422c821d0366) (w 0x98e0d28684843b 0x153c17d8c531309 0x87610e811d04c6 0x5f415b88191805)))) (q (q (q (w 0x177a178c1e305ce 0xdfc03f8c150072 0x1dac323877715a6 0xc267854b1aae) (w 0x2dc125403983b6 0x105c55282790586 0x26c427a84ff0772 0x112c0648381070a)) (q (w 0x1d943618771089e 0x18cc2a580390ef6 0x2de04a81db0006 0x1682125c44507dd) (w 0xbf60e1834f11ee 0x1d3c1e8832b17c1 0x212c2f988f7007a 0x7440ae85a90f4e))) (q (q (w 0x4a400680e3043a 0x11140878125024e 0x24da10ec54b0366 0x70c13e82b50036) (w 0x38c06f800d0c8e 0x8742a5803d0e9e 0xbfe0d9826b0cbe 0xbf2180c1c31c55)) (q (w 0x6340c7800d08b2 0x9ac32f82ff04ce 0xbf610e81b3088a 0x109c15b8ac10eed) (w 0xf43a78acf0642 0xebc070831c85ff 0x28a435940e183a6 0x291c0cc8451074a))))) (q (q (q (q (w 0x2a920ccc4cf1546 0x17cc28c88910d12 0xadc1728851166a 0xa1407b84a30562) (w 0x255c323881d0eee 0xca411188111726 0xd342c7830d126e 0xf43a787810692)) (q (w 0x6643c480e3025a 0xbf417f80e1001a 0x8740d9854b088a 0x91c33a40f7812a) (w 0x163c17282cd126e 0x18fc2fe85ed03f2 0x109c21d87770896 0x1d3c3c086fb0a9e))) (q (q (w 0x34071812d007a 0xbf417f821d01c2 0xe942a584450366 0xe941e2841e825b) (w 0x1094096842083a7 0x340cc81d301ee 0x152c22282ff01c2 0x3de17e821d0366)) (q (w 0xfa2096cbfb0365 0xd7c142881d0746 0x96c09681b101fe 0xf43a781b31af2) (w 0x4b20ccc4210a96 0xf40cc82670602 0x20441cc41998366 0x13cc27581d3049e)))) (q (q (q (w 0x342c0ce835f050a 0x128c25480ff103a 0xf43a781b10956 0x240718199069a) (w 0x8742a582fd01ee 0xf40d98bfb088a 0x320ccc0f7043a 0x70c09641d381c2)) (q (w 0x111407b819903a6 0x3de10e81b3007a 0x222421086591355 0x2f7c502412d837e) (w 0x4b41a7800d01c6 0x74426881bf0fc6 0x6cc222821d01ee 0x2ed447b881c81ef))) (q (q (w 0x152c1a484450eee 0x16cc47b84c6825b 0x1dda0ccc445025a 0x2074210810f18a6) (w 0x16cc2a5865b06da 0x4b60cc8445025a 0x133c3c48a4319f9 0x1ddc47b881d15d2)) (q (w 0x7440d880f70e52 0x6cc2a58445037e 0x5b453440f7825a 0x16ca096c8070f7e) (w 0x16ca0ccc4c3069a 0x12a42bc41d3950e 0x96e24785f8843b 0x15dc166c2db0b5d)))))))) (q (q (q (q (q (q (w 0x33aa17ec493088a 0x11da17fc0c104ce 0x15dc144818f15c6 0x15dc337418f891e) (w 0x17e46b082248603 0x95c110817d05b6 0x8962c487b904aa 0x337a183c3230a19)) (q (w 0x62c23c430b8386 0xa0c1a1830f05b6 0x15dc3b88185175a 0x1e9c31985a9106e) (w 0x1dba141c6a302ba 0xa0c03d82491cca 0x26140ae85a9106e 0x1cc436c8115122a))) (q (q (w 0x1ee00184450032 0xa0e53088bf1325 0x61422280191342 0xc6c16d81ee8637) (w 0x7be03d8003088a 0xc6e00182870c3d 0xc7e26b89950d51 0x1994454833f0175)) (q (w 0x262c1d0870d061e 0x18e42d688c5063e 0xa0c0ed844f0c7e 0x11144d08019030a) (w 0x7bc0c2807b0006 0x224413182828177 0x2ec001844f0c66 0x7be222801900f6)))) (q (q (q (w 0x15dc4c581e907a5 0x564610869884c7 0x98c3538315136e 0x316c1c4869b022a) (w 0xc222801903de 0x33b203dc0bb00f6 0x31ba05dc15f09b6 0x14e20f7c74304fa)) (q (w 0x9dc110822701ea 0x7bc01e871d040a 0x26c43dd85f3073e 0x57c3ba81150f4e) (w 0x14422787310db2 0x3d622280190192 0x1dbc48a898503d1 0x1cc436c811514b6))) (q (q (w 0xe240c280190192 0x3d6222857701ea 0x18fc2d680bb0cf1 0x2ee222807b0032) (w 0x2ec07a8beb0d7d 0x2ae454f40bb80f6 0xe1c00c86ad184e 0x194c02889b3070a)) (q (w 0x109c1e6842b0c0e 0x1ee442c86330896 0x1e9c0c283850702 0x3241ae89b30b4e) (w 0x1a6c3528693022a 0x1ec05d86a30d22 0x1ee04a84450032 0xa244ed81a10905))))) (q (q (q (q (w 0xff422288848177 0xda424440f581b2 0x64429241ef8ee2 0x1440e182db04b6) (w 0x109c22587708323 0x96e25183ba844f 0xbac09481c316e9 0x144130877084c7)) (q (w 0x38c22282630d02 0x135c16f426381fa 0x1e34335827d09e2 0xb7a141c74900a2) (w 0x12b415b826b021e 0x30414186290ab2 0x1b0c01e874901fa 0x70c0e940df81be))) (q (q (w 0xbac094834f159e 0x280413141d3903a 0x3f422281d301be 0x10ca131c62101bf) (w 0x17fc59a862d0e22 0x15d41c28381056e 0xf2c361849f1346 0xc341fb83b70a1e)) (q (w 0xc3c3b88349069a 0x256c1f9887111fa 0x23d43c6854d0d0e 0x98c0288737008a) (w 0xf43a484450ef6 0x1a0a131c09501be 0xc3c08782838692 0x256c1f98b6711fa)))) (q (q (q (w 0x37b4036851e863f 0x96c0d18b531682 0x88c30483450ee2 0xc342c788110d2e) (w 0x37c01e8349069a 0x11140e98599103a 0x32aa12dc26305d6 0xe3c210896f0b26)) (q (w 0xe940e9859904b6 0x37c40e82eb063e 0x246a12dc263088a 0x68c03685ed0a3e) (w 0x88c22583450c7e 0x10e43b888110d2e 0x1d24213843d10e2 0x96c05081d1007a))) (q (q (w 0x166440e80df04ce 0x98c175844503a6 0x11140e98599031a 0x4b212dc26305d6) (w 0x1aa40d881990b1e 0xfc42c8839d03ca 0x249c0158023074a 0x74c01e8749003a)) (q (w 0x178405081d1088a 0x9ac134817d103a 0x98c175825b04ca 0x49c070401d81be) (w 0xbac0e9801d001a 0xc4200ec44504c6 0x7ac16d84c3074e 0x91c22e4023899e)))))) (q (q (q (q (w 0xb6c5e1402b83f2 0x2662050c1c3099e 0x2ac3ef40df8422 0x49c17540b18162) (w 0x4b6055810a81c3 0x43c09681cb0ec9 0xa0407080b10e46 0x1dc2058c12705d6)) (q (w 0x109c1fc878d0bae 0x1e3433a877081c3 0x1b0c3c68277084e 0x2b416b851500a2) (w 0x2c420f85a501b2 0x22b402241d38766 0x265a12dc3b30162 0x1dc412d86df12ce))) (q (q (w 0xecc058841f084e 0x74c3b280d50e6e 0xb6c13041d38e46 0x2402281f30ee2) (w 0xecc0e982310c46 0x1ac25582b483a7 0x10940e9800906d6 0x74e00580b10766)) (q (w 0x8440018b510d85 0x11143b281911656 0x2c1b580b1011a 0x33220c8c1d30012) (w 0xb5c0c8825b9272 0xdac035808d0a56 0xecc058800b0012 0x986306807a8323)))) (q (w 0x11cc13b86c313a6 0x98e391878d04d6 0x98c31e87e10a71 0x1d9411082310e46) (w 0x74c22280510f1a 0x98e0c880450a2a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,14966702233),(2,14647012050793696149510),(8,14362787926),(10,15238852613418789494818),(11,118209714733110),(12,14362820694),(13,1121499123834839191),(14,131955825238128),(17,1139537713747542130),(18,105562713768000),(19,102816082485383),(20,896319142465953906),(21,19442231328228242143259605249863049250),(22,41210571101595367365678629146781139079),(23,1585329197751697425),(27,122058274218099),(28,68460130415633351167406597783423557679),(30,1581239),(31,1121512319182119027),(32,139102583791803),(33,130869909619371662828232738),(34,138554572750960),(37,1837656672307961926),(38,119309226369078),(39,126456320385126),(40,2039994),(41,13624279181),(43,1860048775423991895),(44,1116995523670302840),(45,1540357528612429906),(46,14831853590),(47,118208976740466),(48,76473745668169972097417368),(49,139104395854000),(50,121506505072786),(51,869281049879920779),(52,1004408280489803840),(53,124258908258418),(58,11678122127),(59,139103389196475),(61,122608030023824),(62,999914576332726352),(63,1121528813870252208),(64,127004801384586),(65,9150449851753615007760),(66,8191345276106266869906),(67,13624377485),(68,616561242880153808598216147090),(69,238058630201496),(70,842266599142613106),(71,15054128499942016950338),(73,6493974569610265067601),(74,67),(76,279804675603069025610187005986),(77,3122240456194974104802940117469849163925635078),(78,1139532765878394995),(80,9298240004066326438002),(81,837769593899892759),(84,35738154885145),(88,131951798411376),(89,1139547605325471858),(91,68459927571727552536814870165264392236),(93,136903694704823),(94,5111783786197328252215774617018449),(95,1040454122355482688),(97,1841990940970115082),(98,8892402629995918655633),(102,132506654998704),(111,8855473044873369829401),(112,4868325539965923759161477849079833),(117,56630687907862),(120,1135043461042815090),(121,11437526309087280939033),(122,136903627317395),(123,16913195123),(124,9150422813657874776121),(125,3210026235240592629789),(126,118209782145162),(127,508942495779250218),(128,1139547610426065079),(129,8523400165387843002538),(130,122059884339280),(133,1035946121862733938),(134,35737819201561),(139,508963937195524113),(141,5839044663),(142,1040434330542137370),(144,130869909619371662761017361),(145,1693488158186332185),(149,1017916332405285031),(150,1035946122198278258),(151,7896075761092322623542),(152,1004405533053411494),(155,1139543212044017839),(156,8228112643671635198016),(158,3210026235790281293849),(159,20267261987),(161,1085490118092316847),(162,102816149790862),(163,1761455),(164,8855473085561743728755),(165,10588976095993111519288),(166,97863179329587),(167,35737819283481),(169,9150580471538992431218),(171,999920077314154653),(172,47833453641750),(179,106115422724241),(183,26391433527322),(184,30239724167190),(187,886437612163849164542370693178),(188,23757471843),(189,1819509228529090594),(192,1134986279256858705),(193,1540294300318195734),(194,16107307089),(199,1121523315775291575),(200,1080966724772053104),(201,4464630041924179075159),(203,4464548965583463874615),(204,139101979623539),(205,1085490118025142425),(210,132506655121583),(211,11807055750379109621815),(214,3837386685925720252463),(215,1080990368768655472),(217,16912957555),(219,1099002566376079474),(220,1085498366912831664),(221,1342104577746755594),(222,1135044007845879987),(226,4169428079252425007121),(229,8855473044873370066970),(230,127004734013511),(231,116010692010099),(232,1425454),(233,1080985966225539184),(235,37480722248666069546139682),(236,120959835725851),(238,9150449853955188408377),(239,11142342363015744405542),(243,1139547610090487922),(244,1139543212849684594),(245,129757875617906),(247,594278321693275489454212907095),(248,14430134386),(249,1139547609016713330),(254,26391433527318),(258,544965794837250073),(259,188574365188152),(264,1080990361923018823),(268,1139547609352470712),(269,436896998114328598),(270,14899830955),(271,1135033558256771097),(273,999917328266371207),(274,127247965455200005283831830),(275,193530154426480),(276,1121528813332930705),(277,11289920815357093109778),(279,102816619585650),(280,100617327632498),(281,102816350888050),(282,124259243548786),(283,102266796662899),(284,100067571810419),(285,30239925518358),(286,8523400182430742659186),(287,1441254696840339512),(288,849264348114804446113095409689),(290,138550948839478),(292,16980517072),(293,118761685926038),(295,132505379938449),(296,8523413698179507806374),(297,963873132916768832),(301,74962440743135703331070106),(302,1017931725836279922),(303,96723363809152957745594416),(304,1004408832259227801),(305,9039985558444405833840),(319,9187577548526832779416),(321,13623672858),(322,12282372246),(328,134155586912370),(331,66800826302568819349110920),(337,132506654998721),(339,9335115470120399896733),(341,614090803521047506708350033967),(348,100615582834826),(349,139104932470898),(350,9150621010532305518689),(351,1121523313359126711),(352,1693419987324641335),(354,292766414593712170),(356,62126769528879),(357,107295856132375647535620130),(358,9187550532977523605618),(362,1080963972637048854),(363,134154512908402),(364,139104395690160),(365,15504007282),(367,292766964886224918),(369,72544035498902456233623639),(373,131953878524016),(374,136351925076083),(375,12550791310),(376,6491118865425713389594492801515567),(378,136355885252723),(379,828762948696744074),(380,6899870498174692049030),(381,1080964527627829306),(382,1121528813870375026),(383,963871486468358167),(384,136905372721345),(385,8855473036627032989718),(386,138550948626460),(387,127008022519922),(389,1139543212044017803),(393,139104932790386),(395,124825907931285499985453078),(396,1950157048700657686),(397,1004404983767179379),(398,1040449725516693654),(402,74960485185570016083058752),(403,128108541304966),(406,14160683030),(407,7464223873909382567507512227364898),(408,118207768879242),(409,139101979762863),(410,7564079388915934544008),(412,508942495779250214),(413,35737819299865),(416,105565599539264),(421,181424519471114),(424,9866182799),(426,94011465785370),(429,123624471534807940591976482),(432,45943645766385135535005743),(437,842271545871089778),(440,9150404801458388541468),(441,842270994436988975),(443,124808731189362),(444,118207097659506),(449,12323911291242856103946),(454,1139540461721452699),(455,1139532765072941213),(456,106398090698943959571112023),(457,4464630027627306311705),(458,56523997470041351178502278),(459,999914578547720326),(468,463918595878502470),(470,134705409843314),(472,931005871798895162593184219232),(473,14161174642),(474,963886882650996851),(478,139104933027954),(479,1540340479806595097),(480,102816284008587),(481,7084369427270908559424),(482,1035949974918717653),(483,47834259308599),(484,623996741539576004203577925746),(488,9298239982621621100591),(489,138550948528144),(490,8781690634856765243527),(496,139104664330354),(497,247725469846421526),(499,106115422871694),(500,9298158924430633566362),(506,136903762043084),(507,119311441690777),(511,136905641074802),(513,6936818045460558168178),(516,118211057238130),(518,138552827338838),(534,76473561092587312499925039),(535,9335043359741347110937),(539,102816619552882),(544,4464621029226292314160),(547,124258371461295),(548,1135039062660833455),(550,1080966171660525626),(554,105565599457344),(555,1103499570611110003),(556,15436898419),(557,1139547057717338269),(559,1017931725769457778),(560,12550627462),(567,2039867),(568,8781695141208057888977),(569,9150666030035837517881),(570,136354006147224),(576,1540278906014588953),(577,1121499123901980838),(578,1139547611298930919),(580,8191264180520675368982),(582,1017928977057505394),(584,9298276030116244635762),(586,1135033564297101436),(589,12323465468970579927137),(599,138553901662310),(602,1071980969685639307),(604,4464621029225822470182),(605,122060556353741),(606,1139547609419432119),(610,7584096326),(613,36574175471427284195876889),(614,1139547610761887858),(619,1080966175620202523),(623,1292595222442278960),(627,139104060350578),(628,1076463127560872050),(636,93696068076206599713513494),(637,138550948593688),(641,188023401275474),(642,1139547609486778482),(643,9335137989767670087794),(644,1139528916983570547),(649,6863013045421294633075),(651,9335052412577918435442),(653,188030649032774),(654,869297544366366874),(655,515041091276016255618669183112),(656,62128917135382),(657,6899902032168378056819),(658,1017916329385050226),(659,134705007009907),(663,6899884008967802060847),(667,1044962121505898610),(670,118761685311602),(671,9187564047075007463600),(672,134155586953330),(673,842274297670410354),(680,224308694499386),(682,842274297670066290),(684,842274297670320242),(685,1139547061005811827),(689,1860050975252471830),(690,1098993770350174322),(692,139102651064474),(701,14351864145614343323654),(702,122059549524083),(703,1747451634491162658),(704,282280554242613596177798807570),(705,14942159955973048975366),(706,15089733908562725388294),(707,1842027226665943074),(708,3449143),(709,999920070468231223),(710,3514655),(711,75263823593769874975285383),(713,136901748514951),(714,8338874179505261527154),(715,1139547610761724018),(716,842273747645841542),(717,3449113),(718,3547417),(719,4612231007312976216086),(722,118207835979890),(725,1116998272918749241),(726,3547423),(728,950343094393421938),(729,129755929460851),(730,1139547610426032242),(731,219910647988282),(732,8228094636420488282251),(734,5839142937),(735,1540295401709166614),(736,3186987),(737,8523400165938068603033),(738,842273747041968275),(739,19193585689),(740,139104395665583),(742,25841342136342),(744,4169432579003291918374),(745,3186995),(748,1292580925569687590),(750,999920076105867378),(752,139100771729565),(754,3547447),(755,1080990360916385817),(756,15168037003),(757,120960709116018),(758,15975704609032015052847),(759,62128917241911),(760,1085473625417654417),(762,846779546498056307),(766,3547457),(768,120960708993171),(769,3285347),(770,8855274904080005603375),(774,12953264273),(777,9335137990867450216649),(779,134155922456690),(784,102816619348082),(785,124257096065138),(791,1441187618846343197),(794,842273747041992818),(797,138554908500083),(798,1396163716999209010),(800,846779546565034098),(801,1121514514984001650),(803,138548666589208),(804,1044936280431984679),(805,126458267099283),(808,8191318250108308570227),(810,4612231007314788196408),(811,1818670),(813,16174915754),(816,10589570629969407123512),(817,1085497268072161425),(818,102266796138550),(820,1139547610761756872),(822,9150666050927229141048),(824,8854869536682698727466),(826,544999333096554552),(827,15976740386917927280662),(829,1139532765609918544),(831,134152969150578),(832,102816619257970),(833,4966629402),(834,16175128798),(835,999917878961684594),(837,8486502173637977514081),(839,56630687973431),(842,9298275991627162722397),(847,122607291736199),(848,1080969470195408960),(869,2398346971951317467174),(895,1139547061341593814),(901,123616834470152191827386402),(902,19193847863),(905,4464404832802530803734),(919,1080969473349263407),(974,27649777761),(975,14832836817),(977,3383655),(978,1135033562417520711),(979,3383583),(980,2629919),(981,111608014315542),(982,1117019159009239136),(985,2941215),(986,35737886392346),(987,130873119857255742324539417),(988,3449209),(989,3088406),(991,1117012018828288152),(995,3383599),(996,1139516821147566234),(998,544999333096456248),(1001,2891798),(1003,12322934004627232448586),(1004,851278747542053002),(1005,3481959),(1006,6936818045460759527558),(1007,12282380438),(1012,193522435891229),(1013,3547162),(1014,102816082608270),(1015,11142297321521979711530),(1016,6912925721),(1018,1139543212044009646),(1019,828762948495417479),(1023,1441214007528063023),(1024,157783073046566),(1026,1504264404861722711),(1027,8191322754810400415879),(1033,8781690634857973473415),(1038,138554572169328),(1039,139104396050640),(1040,9298023790046486437952),(1043,1139543212849643722),(1045,35738154827798),(1048,3514721),(1049,4169401060404111015983),(1051,3481935),(1056,74961592138866218084008086),(1061,3481903),(1063,3383607),(1064,544999330948808760),(1065,2398346976349900914710),(1066,1544765462205054998),(1067,30790016876566),(1068,3449175),(1070,157785757630486),(1071,3383639),(1074,2250768520160596934678),(1080,16980353224),(1081,2892119),(1086,1139516821147631770),(1095,292766964349526054),(1096,3383631),(1097,8855473083357954695207),(1099,9298280537558256320614),(1106,5839044630),(1109,7584096278),(1110,1139532765609566362),(1112,13208413754460270542886),(1113,35737886392342),(1114,7084297404314104045593),(1116,8781492448984833335435),(1117,26391433494550),(1118,1080981564823355414),(1119,1035930179346415643),(1120,842274297670213779),(1121,1085498366644265136),(1122,3481969),(1126,62129319977047),(1131,6789108968389319221393),(1132,292766964349526058),(1136,1116998270905163831),(1137,1585335794821365789),(1139,1693419988129865753),(1140,13208332681418425950255),(1147,1974494),(1149,139104597450972),(1150,1139532765609935048),(1151,999917328333758611),(1155,12416573610),(1156,999920077649698963),(1162,16912957536),(1166,842269348726972551),(1170,3449191),(1171,999917328870465671),(1172,8191349782456284315798),(1176,21542871137),(1177,16712106200),(1178,122059885076619),(1179,138555109081203),(1181,12953551008),(1186,12323424959116941590551),(1187,139104395927756),(1188,136905573990601),(1189,8855473062466562695215),(1190,436899745752383536),(1191,544997684231807032),(1194,139103120760986),(1197,999917328870744214),(1198,72846562344924362912047160),(1199,106115422896285),(1200,8154384215269987958920),(1201,47834258948118),(1204,52593586324489135056011286),(1206,122059885224090),(1212,30790016974870),(1213,1441220604597829661),(1214,3547158),(1215,14832697501),(1218,12483190880),(1220,436896997980028950),(1224,102264782872600),(1225,6510215194),(1226,6509772817),(1227,157234122432534),(1229,139104194674893),(1230,96768768483467),(1237,138554573168861),(1239,2809878),(1240,5839142934),(1241,53331682869270),(1243,47833453879322),(1246,12282175623),(1247,23623114825),(1251,1139532765609959624),(1255,121510599155912),(1259,3514711),(1260,508963389251969106),(1261,136904768684215),(1263,563003284097794077),(1264,999917878962176135),(1266,157236001693722),(1267,1139516821147484313),(1269,193521630584924),(1271,122608097370287),(1277,8523413698177427456135),(1280,1892574),(1283,188022327492633),(1285,130857387704518),(1286,53332488568849),(1289,136905372827856),(1290,5369282586),(1292,56631359103056),(1297,114905475268678),(1298,436896997980028953),(1302,1139543210836107409),(1304,98416425255046),(1311,1040432130444902538),(1316,238048629981240),(1319,1139532765811146906),(1321,47832514355250),(1323,12655605966224876904504),(1328,183625354764368),(1329,86749319959964239933218841),(1331,139104932790485),(1334,999917328870269063),(1335,1139543211641413819),(1336,28790497360),(1337,1441218405574606903),(1345,534854175943384603354314457224),(1349,1116998272919207993),(1351,127005942538390),(1354,183625354764362),(1358,120960373448843),(1360,1067477921022230682),(1363,16175087821),(1364,136904701575321),(1365,69520318997255801788555286),(1367,23623245921),(1368,4612231007312976248857),(1370,999917878961627271),(1371,589329282504743856253903773718),(1374,1974487),(1380,6510215190),(1381,508960090381279257),(1382,136903761952921),(1383,122060556165259),(1385,53332153073689),(1386,62128917241881),(1388,139104932995288),(1389,1892567),(1391,1085498367650693201),(1394,1139540462862344349),(1399,97311141625878),(1401,1589803107813351446),(1402,2343063),(1405,157233853972505),(1406,139104395796656),(1407,8855256894083166642233),(1411,1360149214235320362),(1415,508942495779045393),(1417,1139531665628430507),(1419,563016480116449336),(1420,1121502422637977753),(1421,30790016876569),(1424,463901551636111385),(1425,594272881453273220781851115656),(1427,1116992773347090489),(1429,102816284008602),(1431,103908211294230),(1434,4464548965583463874585),(1436,15089733922307694616582),(1438,1004403333963006102),(1439,122105197422654854925770786),(1440,139100771664029),(1443,1071953480082661511),(1444,103366643802266),(1448,5839044633),(1450,8781474434036232544391),(1458,8006855301971831169081),(1459,1139532765609918618),(1460,3800277004654618165270),(1462,589329282504743856253971128342),(1463,114912589840528),(1464,999918428382363802),(1468,8486502191235264069766),(1469,8486466144289054720050),(1471,136901480038550),(1473,1504258906900848657),(1474,1040432681274695830),(1475,64684099083895969310842941),(1476,1360143716006101039),(1484,508942496047480849),(1485,11806956639300933394492),(1493,130857051988138),(1496,463924093771759633),(1497,1035927976296177703),(1498,7584096330),(1501,188022327492663),(1502,56630687973450),(1503,183626025934922),(1504,12323506031599903498314),(1508,1004408282301333551),(1511,824256600088977543),(1514,999910180568653971),(1517,1035945574924869696),(1519,130854300278954),(1522,139104396050608),(1532,67103352950441142543122578),(1535,27649646609),(1536,8194885791725961331987755015806998),(1541,13577348635934797389872),(1543,1139516821147680944),(1547,117657945956491),(1552,100617059246103),(1555,188023401275414),(1556,13624295558),(1562,75264524664626316098306257),(1563,75264635318068610969821394),(1564,1818799),(1565,1071953480082833547),(1567,508960088569348143),(1568,130857521504398),(1569,6936818041062713122950),(1570,122056126210131),(1573,62128916979737),(1574,7084369463005371957271),(1575,1080963972637270070),(1578,119311374590104),(1579,102265051635847),(1584,1135033558256771143),(1587,1044962119425318983),(1588,9298276032309361516649),(1596,819740354534367366),(1608,13872496542763753201720),(1612,15089733908563463725062),(1613,999920077112828061),(1616,106115422724249),(1619,842274297670353043),(1634,1040432681274720431),(1639,968375087236694151),(1640,127006546550959),(1641,8781492448984833540251),(1644,100617059246230),(1647,139104396001450),(1649,6509740049),(1650,139104396050625),(1651,1139516821147631786),(1652,1139544861982597307),(1653,117659959230487),(1655,8486186851289478258711),(1656,463901001410535446),(1657,9150620988537844391975),(1661,62128917282838),(1666,1441214007528095791),(1673,19193847833),(1675,292764765258956817),(1676,122601989398551),(1681,122408351372412926619615298),(1684,1585405616964206689),(1686,1040432681274515591),(1687,837770698042949747),(1691,788210208870621318),(1694,21542740048),(1699,14351864157160289263626),(1703,1585405617769676897),(1704,16175055023),(1705,106114617417881),(1707,139104396042416),(1719,9187451410349575798929),(1720,292766964819116057),(1730,544983388030206007),(1731,98412129615927),(1733,29058850871),(1734,23690141751),(1738,25233924197),(1741,94011398602774),(1742,94018377998374),(1751,100615582793866),(1760,53332153073719),(1772,13208332681419566800943),(1775,9298023807094151676058),(1780,1121515068699803832),(1784,53332153016342),(1809,130857722790027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2569657 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7443618d5308e5 0x376447385390dbe 0x16b43ed8673132e 0x309c315862710be) (w 0x114c3c6824d01aa 0x9f417b86c284cf 0xf43a4800b04d6 0x109c55085728503)) (q (w 0xa044288675056e 0x99c391803d0e92 0x98c03582db0f06 0x1d941d980b10a2a) (w 0x1e3402287370ee2 0x74c222819100a2 0x18f4299846680d7 0x18ac31385e50fb6))) (q (q (w 0x1c8c06a8267184e 0x8c422987830422 0xb5c14886170442 0x1cdc028878d00d6) (w 0x74c22287650322 0x334411b406b8766 0x646001806b08b2 0xc22280410891)) (q (w 0x9dc3618191046e 0x1e34126806b08e6 0x2eec27a85388323 0x178c42789d70ce6) (w 0x1ac3c681910c7a 0x64622287650442 0x74e2228a530ec9 0x8de17580411039)))) (q (q (q (w 0x1b0c00183331039 0x111411b874904e6 0xbac11081d300d6 0x1d2413986c3159a) (w 0x74c1358547046e 0x1114110806b0322 0x1c8c2cc82ea846f 0x24005806b046e)) (q (w 0x936175806a846f 0x24a2131c31d16f1 0x25b448480091462 0x8dc05880b50016) (w 0x2b346b74267849a 0x4f40cb86c30f1a 0x4f639185f5056e 0x4f415284a30add))) (q (q (w 0x109c212896d0442 0x1aa440e87490ee2 0x20740208771141a 0x109c1a482670eca) (w 0x934484822d084a 0x29c51880b5046e 0x1ac058800b0012 0x109410e82b4814f)) (q (w 0x1a2a09ec0a70162 0x8de0cb87231402 0x1e3401f8b7f03dd 0x7be15b840f046e) (w 0x8de21084a30ad9 0x29c035800903de 0xc341d78765015e 0x7be05889550756))))) (q (q (q (q (w 0x1dc40f78427046d 0x1d2405382b5055e 0x2c409e83af0082 0x84209ec06b103a) (w 0x7dc0fc87a7016e 0x1d242978d1316a2 0xc43e87650d86 0x2cac0e8813d088a)) (q (w 0x29c03580b1103a 0x2c410e8424816f 0xbcc3a4413d816a 0x7f4135833b03ee) (w 0xc67581d30d86 0x2400587dd0e46 0x74415881b10442 0x2c4158813d0162))) (q (q (w 0x28c42228262827b 0x7be05a80090016 0x2c40f78b490279 0x2b4a09ec0b1055e) (w 0x1b0c0fb872f0126 0x1e40b680870a5e 0x180421180030eca 0x7443b88749083e)) (q (w 0x2cac16982d10a4e 0x2c004881d016e 0x1e6058813d00d6 0x1f7c36180a90e45) (w 0x28043c140878006 0xfc36180c901d6 0x274210830d0692 0x1d245958765010e)))) (q (q (q (w 0x2dc168852705ea 0xadc03580b1103a 0xeac1d780af027a 0x2b34361407980f2) (w 0x1d2424b82730a92 0x66416885670cd2 0x6440e9826b103a 0xa942938723083e)) (q (w 0x88405a80a70b32 0x2c004813d00f2 0xbac005c06b0162 0x13a42bc406b80d6) (w 0x1604a800480f3 0x1612043c0950b05 0x2542bd4093812a 0x29e04a8b38813b))) (q (q (w 0x348a054c0951931 0x2546a340af812a 0x10e04a80428163 0x26200ac0950029) (w 0x2540474099812a 0x2d604a8120811f 0x18d204ac0950135 0x70c011409b824a)) (q (w 0x1ac00640238142 0xad2011c0230143 0x2de050846100be 0x25b43e483c50885) (w 0x7c4230805f083e 0x2dc050823300ce 0x1692011c4450046 0xa5a011c02308c2)))))) (q (q (q (q (q (w 0x5a419a85eb06ce 0xfdc3b889950d52 0xfcc00f853d06f2 0x210200fc44503e2) (w 0xb44282857107c2 0x1fa4225878f084e 0x8c29e81f1088a 0x2bec3d386330ee2)) (q (w 0xf4391801f0d86 0x48c3c6401f8046 0x109c16885050ae2 0x1dc43f4844b0f1e) (w 0x169c3d387b90c66 0x30406e815b0d86 0x1c8c36f853d003e 0x4940878023007a))) (q (q (w 0x18fc18c82d6803f 0x9dc070844b0a2a 0x22436187710f1a 0x30406e8427139e) (w 0x10942d2841f12da 0x2400f81f10a7a 0x111401e87230046 0x107c060805c803f)) (q (w 0x8e0f884450b4a 0x18cc07681350895 0x2bec2d387a70b36 0x17e13980c71ae2) (w 0x19e11780e304d1 0x11cc4ef89c70f1d 0x1b0c111864307ee 0x43c09286df00be)))) (q (q (q (w 0x1dc400f87490046 0x249c03387230a7a 0x11141cb844503e2 0x6200fc06b03e2) (w 0xf45e44023852a 0x19e222868680bf 0x23fa044c03d017d 0x111411e40b7888a)) (q (w 0x1c740178698817f 0x50c022402f8e46 0x1ddc6108989070e 0xa5400184450032) (w 0xf43a7827d0d92 0x298c0af404584d6 0x3861bf80c90f2a 0x15dc1c3878f00a2))) (q (q (w 0x64364803d0e9e 0x6436480c91592 0x6f41e040eb852a 0xa2c3fb88c1001a) (w 0x11bc39e40ed8006 0x5f445d40ed81da 0x225c03f847703ee 0xdfc18783150f1e)) (q (w 0x2b4c5a888ab092a 0x15dc0e880030d92 0x1dac39480d50eee 0x15dc05e8dc080ff) (w 0x1b2410f85ef08c6 0x362c31540bd8ed6 0x1ca4630811a8243 0x1fc55480bc8247))))) (q (q (q (q (w 0x1e3a09ac7770e52 0x1e9c32d8633155e 0x11143b5870d037e 0x48c09a8acd0eee) (w 0x1ca4028807f017a 0x1fe3bb84450ed6 0x1fc076818f0929 0x3843c7407f888a)) (q (w 0x1b240648ad31156 0x1ddc3b585770006 0xe1c07082fa817b 0x15dc36480eb15a6) (w 0x38601e874f0ed6 0x11ec6348c670095 0xba429d82470e16 0x1bec3c087cd05ca))) (q (q (w 0x12e01e874f0f2a 0x26cc2dc829b0e79 0x170c15b80c11462 0x1fdc0ca8b9b170a) (w 0x18dc3dc804b04d6 0x18fc2fe863310be 0x3843b58387155e 0x1fc01e874f017a)) (q (w 0x1e22025c4450eee 0x2abc319804b00ae 0x12e3bb84450ed6 0x2f43bb8cd901c1) (w 0x111403f803d0e9e 0x217c6108c2680af 0xf43a780bd01c2 0x1dac3c4877700fe)))) (q (q (q (w 0x22e400640eb888a 0x15c3fb873d01ae 0x11ec29d826b008a 0xdfc0c0821509de) (w 0x15dc3198673089e 0x1d3c05e80e10f2a 0x1e3c3bb807f007a 0x11143b58c610096)) (q (w 0x854694404581d6 0x343d38c3b0c66 0x336406b80db15ea 0x12c3c78045032a) (w 0xf43a780bd01c2 0x111403f87770aee 0x11ec3dd82c0808b 0xdfc0c0821509de))) (q (q (w 0x11143b580d50aee 0x1e5402287290eee 0xc5c112404b80fe 0x113c3e686330c6e) (w 0x1ddc13a804b00af 0x1ca406a807f0f2a 0x12e222876b008a 0x1dac39480d500ad)) (q (w 0x60414685f080af 0x1dac39487771b82 0x3866c5867c817b 0xdfc277847b0a76) (w 0x2f4364827700ae 0x15dc025874f0426 0x1fc3ca87770ed6 0x12e0228729088a))))))) (q (q (q (q (q (q (w 0x26c452984ff0449 0x1b242e382770b4e 0x1e3a02bc0d50006 0x1dac02b804b0bde) (w 0x111403f87950eee 0x309a025c0450e52 0x35402587890242 0x11143b580450e52)) (q (w 0x12e0f8841e808b 0x117a02bc2770129 0x11447b407f84ba 0x1d3c11783730f1e) (w 0x241a04ac73d007a 0x2540e880bd837e 0x1142bc40958e7a 0xb746cd809a81d7))) (q (q (w 0x1564132817d0182 0x74401e822f012a 0x100c13240ed852a 0x254090c22f0aaa) (w 0x512076c29501da 0x1e9c2f982e703ee 0x43c006815b00aa 0x6fc15b86350b8a)) (q (w 0x155413281210182 0x3b401e874f045e 0x2ec202ac295012a 0x3b63b5809581aa) (w 0x2d40e884d101d5 0x1bec3c08a610c36 0xf43a7876b0712 0x14e205ac0ed0e52)))) (q (q (q (w 0x2e12075c27509f2 0x31142254027804e 0x17ec42f883107b6 0x2742bf40ed8be6) (w 0x48e1c38104813b 0x4d636182110901 0x264a09ec1c11c45 0x304597414386fe)) (q (w 0x40414482be8303 0x64605d84bc8203 0x19a066c20f0199 0x256c186419587ee) (w 0x11141f941bd888a 0x36606c810a8383 0xd2a085c2390565 0x29c2002c0050c1e))) (q (q (w 0x27bc6f441d386fe 0x152c02241ef8666 0x964110814c8427 0x57a0a6c17f1bb2) (w 0x87613e805d0cc2 0x355c0e88c3f0ec9 0x64547828513de 0x1dac13e821d0182)) (q (w 0x11143b4803d0e82 0x8ce3ec87de843f 0x337c09b840b0ae6 0x1d9441384bf0616) (w 0x87c3b18459129e 0x152c3b5821d0182 0x643af874104fa 0xf422285770ed2))))) (q (q (q (q (w 0x8de124878c843f 0x18cc2278aaf06fe 0x1143ba8d130f4e 0x158c319423d8a96) (w 0x14e2123c44b0cea 0x9363dc88590b7e 0x9f412685a71a25 0x8f6044823d049b)) (q (w 0x1e1c689831510b9 0x91c2138a5684bb 0x115402780f9184e 0x972027c54f130a) (w 0x4dc35040f9849a 0x17c5ed81d1144a 0x97402780f90e86 0xf4222823d08b2))) (q (q (w 0x156a027c54b008a 0xc2c09b8cdf0466 0x32402740f9897e 0x60c12a404f843e) (w 0x2a2c0c1c58910b2 0x1c9c68980410b4e 0x153c67580110e76 0xe4c13b8a52843f)) (q (w 0xc943a142338cca 0x8cc020824d047b 0x33ac2a58045043e 0x13e222804f0022) (w 0x69c4ae81d30bf5 0x2fa0e9c577097e 0xe7c2b240bf800e 0x19f450385390a2a)))) (q (q (q (w 0x9f411787b70c56 0x7a4455878c843f 0x1fc43c342338aee 0x11143b480c90466) (w 0x112123c04f0467 0x91e39d82470a9a 0x19040e882b71801 0x2bc04d8125037e)) (q (w 0x113c22583850d2a 0x344c3d385f30c66 0xf43a686f90efe 0x11422287690192) (w 0x8ce02782470466 0x8bc16d89fb0a49 0x91e22280190d02 0x30c4ae81130285))) (q (q (w 0x1b5c2a8821d097e 0x642bb85530bc2 0x9f422286ef0046 0x4945c38ab08047) (w 0x8c02289df0dae 0x91c3b1894f0eca 0x9f40278019045e 0x8cc222803d0e82)) (q (w 0x14543dd85388047 0x9f42de839f0c2e 0x50e04480c38192 0x1ec28a843d11f5) (w 0x25741bf824f0f9a 0x8762bb84bf09ce 0x135c1ee843d14ad 0x32413e821101be)))))) (q (q (q (q (q (w 0x50c123cad501bf 0x8cc011827d043a 0x2f6c5a8424d809e 0x50c01e8445049a) (w 0x50e02782330046 0x9f458b86551669 0x50c0228341049b 0x7420a1c233007a)) (q (w 0x87c02f802505de 0x8cc01e804f0286 0x204c18640238046 0x188c4cd83e1001a) (w 0x15dc16d80bf0c2e 0x45421e86d880bf 0x1d7c1ee815914ae 0x17c3b74143888a))) (q (q (w 0x16f41cf8143062a 0x32410f8731122a 0x9f4222875f009e 0xf401187430eea) (w 0x120414f88548047 0x2adc2d3830f13ca 0x32c2bb82db044a 0x19dc339405f84ee)) (q (w 0xb6c5b640cb8cfa 0x112c00980568287 0x179431980ef04ae 0x18ac42f81190b3a) (w 0x4e24089b7144a 0x1c5a02bc5770285 0xe1c06f40ef825e 0x91456480c3043a)))) (q (q (q (w 0x33ac008804f164e 0x37e0118727088a 0x4662bb81e905a9 0xdfc1c38a2d0e45) (w 0xc545d88a250d32 0x4bc08c8720825f 0x91402780df0e2e 0x8c222801119d6)) (q (w 0xe1c11b804481bf 0x1cec564854d06fe 0x74c06182468233 0x2c9c08c824d008a) (w 0x11146758011009e 0x1e32061c0df0046 0x1142bb81e90bde 0x28b43c641198a9a))) (q (q (w 0x2894356837f070e 0x4643c383151762 0x1d3439d854d008a 0x15c12083be8233) (w 0x4a02fc27700be 0x1bb43a2872b17b6 0x309c39a412f84ee 0x1bd400941438482)) (q (w 0x2aba009c2770422 0x11ec672801315e6 0x50c0658d950a76 0x9dc222805f025e) (w 0xc3c5a840138aa6 0x2d4202bc27700ae 0x46400980570f4a 0x111467580110186))))) (q (q (q (q (w 0x4e06f8023009e 0x174126842f0089 0x1c9c2228ceb0022 0x122c23882a280af) (w 0xb6c16a84450aee 0x30e3f8872080bb 0x13c02b871700ba 0x1114011801119d6)) (q (w 0x176106814480af 0x7a43d3879d0f19 0x15dc2a9805f1a26 0x17c6c380f080bf) (w 0x4d40a5870c8197 0x934022824103a6 0x13c59380cb04ba 0x8c2228ceb0022))) (q (q (w 0x32e02b8013052a 0x33ac008804f00bd 0x17e02b8023088a 0x964240817d0399) (w 0x8842d3858910b2 0x13c02f80f11a26 0x8c2228ceb0022 0x2f6c240405f80ae)) (q (w 0xa542a980410482 0x4663f8874681bf 0x18cc4af87e90db9 0x1fc45bd87a70442) (w 0x842097c0111a26 0x4bc08c4135955e 0x4406f804504ee 0x32c02f825d088a)))) (q (q (q (w 0x11146758011009e 0x4e02b80130046 0x3cc24084650edd 0x162442c82250a76) (w 0x57a02bc2770f72 0x1c743ba80570b4e 0x440278ceb0026 0x28c2009c4450046)) (q (w 0xbc2011ccc5004e 0x17cc01c84bf03ee 0x16a43d386c31096 0x8c0e8815f1156) (w 0x1afc2228a8f182e 0xdfc12440239322 0xc543618989004f 0x1af436386c10326))) (q (q (w 0x21c201cc013088a 0x198434884bf0cc6 0x30fc0af8d170d86 0x8c13580bd03a2) (w 0x1afc36389910072 0x3ac1ed40238026 0xe63dc858910b2 0x191a027c15f0b4e)) (q (w 0x1af402786b50046 0x8e00986c7088a 0x1b0a027c9af184d 0x1b0402bc1e91156) (w 0x111435e8577009e 0x329a02fc0130d7e 0x12342b280ab04b6 0x48413285b1001a)))))))) (q (q (q (q (q (q (q (w 0x2ae340822f0aaa 0x1b042258873184d 0x2ac13580f1162e 0x17c02284fb045e) (w 0x1afc22286bd0d8e 0x1b0a02fc0230026 0x8940f48637155e 0x112055c04f0d82)) (q (w 0x1ad454580ab0b3e 0x1b1c2bb802300be 0x1ae435f84450d7a 0x30a425a40238026) (w 0x63411684590b32 0x15dc17f8265151e 0x17e2228ceb0182 0x30fc36182851aad))) (q (q (w 0x1ae435f80bd03a2 0x9ac2228ceb0182 0x4c011899100be 0x64c07c86c28157) (w 0x264405586c108b2 0x4c35f86c70d7a 0x11140118ceb0182 0x32e05f8a3e8157)) (q (w 0xdfc1c382490d85 0x8c406586c11432 0x1af413582ff04ca 0x33ac06080130d7e) (w 0x32e05584450046 0x2fc31183d50019 0x87205fc57705b6 0x1ae435f86c70c42)))) (q (q (q (w 0x8c67580c10026 0x32e06580ab088a 0x1b0406588cd0d85 0x1afc35e80ab017e) (w 0x8c67580c10026 0x4c32340ab888a 0x2fc31084fa817f 0x8c0608ceb0156)) (q (w 0x15a011c013088a 0x33ac02786c11322 0x1afc01e86bd0aee 0x4c22280230082) (w 0xe240b3869080af 0x18cc3f4844f0d62 0x1b2427d815f0f4e 0xf422286bf19d6))) (q (q (w 0x4e00980570046 0x4c222818f0021 0x1dc4a380ba8047 0x111400c80110026) (w 0x1d7c01188bd08b2 0xa2402f4023888a 0x6400880130046 0x8e222840d088a)) (q (w 0xf7202bc0510025 0x2164319805f826a 0x344c4a385a70f4e 0x40422c80770322) (w 0x15c01180c90026 0x4043f8876e8157 0x84c01180130156 0x11dc03580808157))))) (q (q (q (q (w 0x2abc2bb848f0492 0x1e9c319844f06fe 0x284a040c0131a26 0x2a740408bc1097e) (w 0xc3c213837f06ea 0x112c2278aaf073e 0x20dc31983db07ba 0x169c2d487a710b2)) (q (w 0x20600980c91a26 0x344c13981830b4d 0x154c04082530e3a 0x3240558057088a) (w 0x742011c2130046 0x329c0d881bf0b9a 0x120c132817d01ce 0x8bc00982890b26))) (q (q (w 0x15e22280110032 0x6402b80c10c41 0x15e01184450022 0x6c403582010d95) (w 0x6840738ca70a7e 0x150c15b817d0272 0x48424181d10c42 0xa2402884370b26)) (q (w 0x8c00984450aee 0x1c8c17e87208103 0x18cc1ee8aaf062a 0x344c2d387a710b2) (w 0xb32055c0c90026 0x2ee2228577091e 0x101446181f7029d 0x124c2a2854907fe)))) (q (q (q (w 0x179c00984450aee 0x2b4a05fc0130176 0x6ac2bb85e715be 0x46405580bf0346) (w 0x15c00980810176 0xc5408d40ab8046 0x2ac05fc71d0ede 0x15c04080230176)) (q (w 0x61c24140578026 0x4c01180ba8103 0x4418085e68047 0x4c02b803d088a) (w 0x4401180bf0046 0x8e2228057007a 0x207c25f85291869 0x8c2228647090a))) (q (q (w 0x22a02bc013090e 0x2abc323863f0202 0x1afc00980570d86 0x2b6202bc023088a) (w 0x191c0098aa7128e 0x1314361408b8046 0x1b0422c83150116 0x1afc22286bd00ae)) (q (w 0x2ec00940578046 0x3674653408b80ae 0x345bf81d102fa 0x8bc04085930ab2) (w 0x20614480510d02 0x2292009c0570026 0x1b0418a801319d6 0x8c22286bd0116)))))) (q (q (q (q (q (w 0x310c0fb8b2e8027 0x40c0878d2d0182 0x22408e80bd167a 0x8e0098003037e) (w 0x1e9c2f985ab047d 0x8c00c40578e1a 0xc6a044c4450022 0x1cda011c0130046)) (q (w 0x17dc31b81a7155e 0x199417684550072 0xdfc066408b8a9e 0x2abc22784730157) (w 0x2ee2f98633047e 0x2ec22780ab0d41 0x22c0af87a70c66 0x1c8a045c54b008a))) (q (q (w 0x2ec44881a50936 0x35433280ef037e 0x22e2a584450116 0x8fc06a80390bed) (w 0x1d0c2d5871d0e62 0xc011808b0eea 0x8e044854f0026 0x1141998acd1551)) (q (w 0xc01180510a96 0x1ea411f40238026 0x76410d403982be 0xae466c40459366) (w 0xa1c69740898026 0x224008408b8026 0x61c0454089888a 0x2d5403987ec8117)))) (q (q (q (w 0x22c0df812b19b2 0x22e2f480130aee 0x1cd438a80950d35 0xbbc1a88522812b) (w 0x2ae0df84470832 0x2240458459012a 0x4c00184590bd2 0x2aa04ac0230a9e)) (q (w 0x4c00187310116 0x8c04a84590a9e 0x18c1a48a228117 0x1cd418a81b3104e) (w 0x11642f480890aee 0x235a044c0130006 0x377c1ca80ad033a 0x334c038812b1656))) (q (q (w 0x6fc09b81450262 0x8542f480130aee 0x153c0448730812b 0x8c22c8215012a) (w 0x22604580130006 0x336420c891d05f1 0x17a400984470256 0x116400980030292)) (q (w 0x1cec0c98736812b 0x2ed400540bb8e6a 0x111c1a484190a46 0x4c00180bb037e) (w 0x22404a801108b2 0x2e22280230116 0x1d0c39880570e39 0x111404a80110016))))) (q (q (q (q (w 0x22c01180130006 0x1a62005c54f0112 0x8345a340579706 0x22e2bb806b001a) (w 0x7ba04ac0510015 0x11245d58acd14ce 0x2c0448095037e 0x116400980030aee)) (q (w 0x984009400b8046 0x4a044c00b0047 0x334404440959aa6 0x4c001800b012a) (w 0x2ee3068012812b 0xc0058d530111 0x2ec05540898026 0x4c0018459007a))) (q (q (w 0x2e00580950112 0x1c742d580fb0db1 0x2560cd80128113 0x139c2bb82150189) (w 0x2f621e856c8157 0x2c22282db04a1 0x32600980030316 0xc106899d0019)) (q (w 0x61402240cb8026 0x1a745d88746808b 0x2e6414d8a14819b 0x1dbc3518771062a) (w 0x10f402287430e62 0x30a4065807b030a 0x26f404a80c101ae 0x64009800319b2)))) (q (q (q (w 0x11206fc0c9088a 0x32c09e89151356 0x30406b800d1852 0x37c66c89bd012a) (w 0x6400980030aee 0x5040834095888a 0x1cc21180210276 0x4f45b78c410a0e)) (q (w 0x92457e8be505b2 0x1bfc10785c9097e 0x4c00184450aee 0x86005807b087a) (w 0x20a051c0d50145 0x33417382e50412 0x2e40aa82b71a7a 0x1064614805300d6))) (q (q (w 0x2c00980a3008a 0x25406484450032 0x92029c18500f6 0x7d40f682b715de) (w 0x165424f84ab0ae6 0x1140048189082a 0xc2bb80a300a6 0x25422280190026)) (q (w 0x84005807b087a 0x1dc40518b0e808b 0x1143a185ab0d46 0x111400c800b0042) (w 0x12fc0554021812a 0x11600980030016 0x22fa029c85f00b5 0x2c051815b184e))))))) (q (q (q (q (q (q (w 0x18fc2d684450032 0x22c557863310be 0x84106899d008a 0x32404a80130006) (w 0x1ec044873080f7 0x111400c800b00d2 0x127c0db4069812a 0x1eaa03dc00b0ace)) (q (w 0x22c22280190146 0x47c1d98423008a 0x2c106899d001a 0x4c00180210d3e) (w 0x20e0348095087a 0x19cc18a889106f9 0x145404183b10ede 0x108c1a4807b017a))) (q (q (w 0x58c08f80b902a2 0x341d98069087a 0x114106869f133a 0x6400980030042) (w 0x2c04a80c9088a 0x18ac61384ae8043 0x28c222801912fa 0x32422280190016)) (q (w 0x165a010c021012a 0x1162008acd0986 0x82034c2290025 0x35c310402180a2) (w 0x8bc1e08bcf001a 0x1ee00980030016 0x20e02e80711a6d 0xdaa02cc05900b9)))) (q (q (q (w 0x2c02e807100de 0x1ec027801080df 0x22445ff4071888a 0x23202bc0570d32) (w 0x2c0df8083024e 0x1c8402b80130006 0x8403d84450022 0x1c435340578192)) (q (w 0xadc6c2407199c6 0x17402c82ad004a 0x2c0df807100de 0x35406480130006) (w 0x8403d801100ae 0x346401c4025888a 0x943a1871d0b56 0x8403d80130006))) (q (q (w 0xe2403486a6804b 0x2abc22783150f06 0x1e9c42c863307ba 0x94064870d0b4e) (w 0x1ec008805701aa 0x32405f84450042 0x1114010807b0022 0x962ec870c8043)) (q (w 0x82011c0230041 0x354c00140398176 0x8e01180210026 0x1944d581b90211) (w 0x17a409e8377153a 0x67c595807301d2 0xd440988cd30312 0xf9c5ef8ca10416))))) (q (q (q (q (w 0xf40058577037e 0xc01084450082 0xe01180390026 0xc61c400b8d0a) (w 0x8600188f68027 0x3542011c0031401 0x161c04740398006 0x74202cc27900af)) (q (w 0x2c43e9405d8026 0x264c099811313d6 0x29cc16382c30afe 0x1a6001857880cb) (w 0x62037c0d102bd 0x77c37a40718b4a 0x30e43fa407382e6 0xc011845900f7))) (q (q (w 0x17440be85128107 0x74400480db0402 0x1adc23e81490d16 0x1cdc39a83870996) (w 0x19438a40898006 0xdc36889310112 0x1bac39982ed070e 0xc01180830e6e)) (q (w 0x1aba032c9850a9e 0x1940d94083816a 0x138c0ea81d680cb 0x11f413d82e11816) (w 0x19603284548113 0x1a2a045c2c90cad 0x1cda046c00301c6 0xd2439886130a42)))) (q (q (q (w 0x16942048b670182 0xc39e810f03e2 0x1b440548550812b 0xc345800f0dd6) (w 0xe7c1a483a88153 0x2a421e88ad0842 0x25400c8315021e 0x1cc4001873d0e6a)) (q (w 0x2a601180650e76 0xc06a80ed034d 0x1c5400c873b0e62 0x11f407082c08157) (w 0x2a438a80ab0e6e 0x1cf439a80950032 0x43c03280230e76 0x2a604685a4812b))) (q (q (w 0xc4aa8afd0a2d 0x43c46c81f70157 0xe40e882a10536 0x23ec1d687f48163) (w 0x9ac23d86488173 0x1e8c172846708da 0x18fc31981f70bfa 0x25fc225894d006a)) (q (w 0xd245de40bb884e 0x2ec20f8421073e 0x1e941e9864502f2 0x3c00c80b5014e) (w 0xa6c087868b0152 0x45437286fb0f12 0x2c43ca87770006 0x644ec8774814f)))))) (q (q (q (q (q (w 0x10f4456804b073e 0x43c3c386e30f1a 0x1b7a058c003022a 0x1e0a05ac8bf119a) (w 0xe7c1a48bb5177a 0x2d421e88ad0842 0x45408780a90032 0xb243b840b58006)) (q (w 0x2c405a801303a2 0x2c4045878e8163 0x2540328023014e 0x354038408b8006) (w 0x29e42980718182 0x2e2058c3710d9e 0x10f445680ab041e 0x9d405340ab8006))) (q (q (w 0x1f5a053c795048a 0xf7c3138775106e 0x1e3439380d5062a 0x113a05ac3490f0e) (w 0x17f43198a73189e 0x2ee02d862b10be 0x2ec05187130e39 0x12c1cf8019016a)) (q (w 0x10f445680ab0842 0xa6c04580b1014e 0x43c04a8115053e 0x22e00180650046) (w 0x74164814703a1 0x29e43282de812b 0x184c124837f0cf5 0xa9c0de40b18006)))) (q (q (q (w 0xadc042834d093e 0x4b4539887111fa 0x117c2d2806712b6 0x21600181f1002e) (w 0x48a058c1f10161 0x1cdc39880b58006 0x2f60f880b10177 0x18c25881f706a9)) (q (w 0xdec1bf84bf0992 0x1a0c2d48349106e 0xc5401c81d102ba 0x2fe39a80bd0032) (w 0x5dc0bc86030b6d 0x2fc0ae85a7124a 0x1cd405e8019062a 0x2e420e40bd8e76))) (q (q (w 0x18c062887116de 0x12fc27384c915fa 0xa6417340638006 0x7dc03140b9858a) (w 0x5743d385f30172 0x2f4032803903a2 0x18e01180650116 0x2f041a4851b0839)) (q (w 0x74416482270422 0x216404a80190026 0x18cc2d488370b4e 0x2f4001815d0f4e) (w 0x194045802300c6 0xc3c14185ea812b 0x315c4ad83f312fe 0x7c434580a9011a))))) (q (q (q (q (w 0xe42054c7770006 0xd243bb80b98006 0x2a400c83150d06 0x169c3d388590c66) (w 0x2543ca878902ba 0x25604580650046 0x2a63c680b50ee9 0x21406080a70175)) (q (w 0x1e9c2f980a904ea 0x21600b81f102ba 0x1cc438e85ab014d 0x1e9c42c863300be) (w 0x64051815b0b4e 0x2540458023010a 0x18ba02fc06300ca 0x112c182863f0bfa))) (q (q (w 0xd342f584270876 0x1b2403383f70eee 0x30406a80c70032 0x1e543948275014e) (w 0x22c04a805f0e7a 0xd2405c405f80ca 0x216441b863306fa 0x18e2d385a90f4e)) (q (w 0x1a2c12689bd09f5 0xc2a9873b122a 0xd4c0248004810b 0x17a002ca6106fa) (w 0x12024c023010a 0x1534024400581a6 0x155c0cb404980be 0x1cec3988b170cea)))) (q (q (q (w 0x1240ee871500be 0x1b4a024c05f0a9a 0x1cac08781150156 0x645ed806280bf) (w 0x8c3a380b102ba 0x1cac2a6874f00be 0x1243a180650092 0x18e5ed84c480bf)) (q (w 0x1d2403281f10169 0x1a8450c80190092 0x1d0c011874700be 0x25140af40498092) (w 0x18cc448863f0b5a 0x144024405f8006 0xef42828c368093 0x12ea032c00303e2))) (q (q (w 0xa7440040858006 0x2b92045c3e302c2 0x43c0384095887a 0x1e9c3ce8782814f) (w 0x29c14f815f16d2 0x1dba055c54f0542 0xa8405380ab16d2 0x1b22053c54f053e)) (q (w 0x21424f83f7012a 0x2560f8897f0bd6 0x256c04a8c5716f1 0x1c422f81f100ce) (w 0x3040638023007a 0x153c00180d50032 0x2abc44940718a9a 0x56c3d386330116))))))))) (q (q (q (q (q (q (q (q (w 0x2ecc045409583a2 0xf40538071012a 0x1c6011801303a2 0x5c00c80a31155) (w 0x153c038871d0e46 0x1c600188f7007a 0x2a0a045c10f0b49 0x181418681690076)) (q (w 0x17441fb83af074a 0xdc226857d016a 0x1cec39b847d0e62 0x4c0e8817f00a2) (w 0x6406080230e6a 0x1c5406386b701aa 0xde0018071007a 0x12e418781f107e5))) (q (q (w 0x35400c8037089a 0x14439d87310182 0x4c0e8817f0e6e 0x1c439a803d0e2a) (w 0x1cc445580030046 0x6ca009c0710e6e 0xde001845900f6 0x7940d8865b0329)) (q (w 0x5fc0ae85a91096 0xdc0458d5103a2 0x35406380190d6e 0x1c5401187350182) (w 0xc0388013007a 0xe601c80128033 0x9640dd80010455 0x15fc2c485c10ba6)))) (q (q (q (w 0x17340e382710b4e 0x5fc45d885702be 0x6401b803903a2 0x8c39a86eb0e66) (w 0x14439d803d0e2a 0x2e22000c01300e2 0x1b7c34986dd0406 0x6600183f08027)) (q (w 0x109201bc0030841 0xc20e40398006 0x14600188068077 0x2552038c00312d9) (w 0xc4f0407b8006 0x2560018ace8117 0x145a051c0031211 0xc5b840a78006))) (q (q (w 0x2c600188fc8157 0x2fe205cc003149d 0xc5bc40bb8006 0x2fe0018934817b) (w 0x2f52064c00314d9 0xc2ee40cb8006 0x346001868a819b 0x2ad206bc0030911)) (q (w 0xc11140db8006 0x3860018c9a81bf 0xfa2074c0030579 0xc2c540eb8006) (w 0x3be001858e81db 0x1f2078c0030ca1 0xc1e4407d8006 0x3e6001810481e7))))) (q (q (q (q (w 0x55a016c0030059 0xc1c740fb8006 0x40e001895a8203 0x12a03cc00300f1) (w 0x76c03a40038006 0x1d60ed89688097 0x702082c1db05c5 0x95c474830f0182)) (q (w 0x41e0bf884f0f46 0x42618a82070901 0xea000c0010091 0x12dc197403b873e) (w 0x45618780188093 0x4663b883610edd 0x2041c0830f11 0x116c000411b852a))) (q (q (w 0x47e0e18000823b 0x2091c1290001 0x4940004127824e 0x4a61678000824b) (w 0x2095c2b10001 0xabc000412d8566 0x4c61698000825f 0x2099c2b50001)) (q (w 0x8b4000413585a2 0x4e61548000826f 0x16da04ac0950001 0x46c2a8413b8236) (w 0x1de03b8000827b 0x2051c0a30001 0x303c00041418f92 0x5165a080008287)))) (q (q (q (w 0x205fc0bf0001 0x2c64000414794de 0x52e2ac80008293 0x2065c0cb0001) (w 0x339c000415199d2 0x336066800082ab 0x20abc6210001 0x18d400040e181c2)) (q (w 0x5862fa800082b3 0x20b1c51d0001 0x6c00041678c82 0x5de29180008037) (w 0x208dc11b0b01 0xa4000418386e6 0x61e33f80008053 0x20c4c87d0001))) (q (q (w 0x104000418b8d02 0x63e2aa80008083 0x20c8c5090001 0x3ec000419593ce) (w 0x65e2cc800081f7 0x20cdc5930001 0x2dc000409b8136 0x4060808000816f)) (q (w 0x203cc0790001 0x7c000405580aa 0x4860908000803f 0x2c4a000c10b0001) (w 0x4060988101087a 0x42e39487e90d9d 0x61422780530c65 0x1fc079800c80a7)))))) (q (q (q (q (q (w 0xd8c2b9407f83e2 0x40c0de88710162 0xee1a4803a81e7 0x1dda02dc05b0021) (w 0x48c00640838106 0x2720cec1270207 0x29cc3c6406f80de 0x33204ec7230e92)) (q (w 0x97a066c3b302a6 0x1e9c46285f309c6 0x2405e41538b52 0x10411c81cf015a) (w 0x71435741898312 0x152c40e87290f12 0x25820cfc0f7081a 0x3ac01b847501b6))) (q (q (w 0x340b1803301e2 0x85c254811f0472 0x1740c4819f0c1a 0x35c15540eb80d2) (w 0x3ac05b801119d6 0x174254819f0c1a 0x9fa075c0690312 0xe401b863b01ee)) (q (w 0x67c30680690952 0x3ac0c4805d051e 0x31a413b810881d7 0x207432387290f12) (w 0x4430689370a96 0x2409980ad017a 0x45a084c14102ee 0x1abc6348c610406)))) (q (q (q (w 0x44084854b103a 0x240e780ad017a 0x50402e81770266 0x125c055400981d6) (w 0x28c29385451266 0x5dc09981cf051e 0x26075800902c2 0x28e07880df0019)) (q (w 0x1c5a02dc85900b5 0x17dc2d38d050e1a 0x19c202dc01100b6 0x28c545823d1066) (w 0x109c438805b016e 0x12a401c8037073e 0x6c415b811f00d2 0x1f1c0f2403780ba))) (q (q (w 0xdc449809d0be6 0xde0d8805d056e 0x8e406584a30ab5 0xde0048037025e) (w 0x16e0088bdb0785 0x1d3c63482750359 0x152c40e87290f12 0x28e07b8937081a)) (q (w 0xde01b800900ba 0x24941fb81151161 0x3542e586b90022 0x17340f280c1018e) (w 0x1d1c3a6871702fe 0x73c05440ad80ba 0x1ffc15b8275025a 0x2c1c3e385f31a0a))))) (q (q (q (q (w 0x236433380888153 0x1c84393804301fe 0x154c05486e90e3e 0x240cc80ad0402) (w 0x272044c03700ba 0x43e382b70be6 0x224449806b03ca 0x22601b805d0012)) (q (w 0x1d0c18783870971 0x4406083f70032 0x2c6c0d688570d72 0x11f402e871702fe) (w 0x2d40e78132813b 0x2a601b80090e86 0xce40bf89310edd 0x2b602e82750ffe))) (q (q (w 0x33cc44782b702c1 0xdc02e8201015a 0x313c38e40ad8152 0x10c23e866709c6) (w 0x2b438f87210e4e 0x2a4100808902ea 0x1ac0bb408980ba 0x2405180370112)) (q (w 0xa4c10c403780ba 0xfc18640898022 0x4456685690496 0x30406380d50d72) (w 0x16a01fc71700f6 0x162412c84ff0432 0x57c42b85a704d6 0x1d1c38b817f007e)))) (q (q (q (w 0x1ec01b800900ba 0x8643868010807f 0x16342f987ff04d6 0x1ec3f785cf0f8e) (w 0x1ba051c05d0402 0x9b416381110226 0x1b742c688d902de 0x2c1c08085cf01fe)) (q (w 0x6c405186f30ef2 0x17401f8201006e 0x41d780f280df 0x35415b80110172) (w 0x17445d888f0182 0x5da000c05d0402 0x2eca051c01101ea 0x1c34054c7a70f3a))) (q (q (w 0x5fc0a786c10146 0x80401b806f0002 0x21a000c05d007e 0x8640bd801101a6) (w 0x90c089809f058e 0x5bc0fe86cf04d6 0x6c408080ff11b2 0xfc100807b006e)) (q (w 0x438f86e900ba 0x236415b812a80df 0xdea051c05d0402 0x64308830f0706) (w 0x17cc0608047002a 0x8043ff88b30f6a 0x4410c826b008f 0x1c72056c6e900ba))))))) (q (q (q (q (q (q (w 0x186c05180ad100a 0x1c84026806f0086 0xdc00086e90e3e 0x17401f820100f6) (w 0x1b0c06a80888003 0xdc0d8810d0b9a 0x243a488930e46 0x5dc000805d00f6)) (q (w 0x33c2000c00100d6 0x1ca41e8878901aa 0x407b840d0a96 0x6010800900ba) (w 0x3541e384ff07c5 0x263948c6102fe 0x1e2201bc14d07bd 0x152c07b840d0012))) (q (q (w 0x26000810f00ba 0x12fc41381390719 0x116401fc4c919be 0x1ae0b48194809b) (w 0x13244138413028d 0x81427b88e680df 0x552035c06b0d82 0x7940d880898472)) (q (w 0x127420885728147 0x1041fa81610116 0x6c40b040ad826a 0x33cc035894b02de) (w 0x5fc0ce8069015a 0x1ee4425806f0146 0x1dc0ae85a70b52 0x43c22c805d026a)))) (q (q (q (w 0x144470406b824e 0x1be11c818280a3 0x49c02e87830e8e 0x4004803f00d6) (w 0x13f46ec40a388b2 0x174051817f07c6 0x27942d3892501aa 0x2c8a056c001021e)) (q (w 0xfdc01880df01b6 0x1d24006810d0d86 0xc602e872f03ee 0x106c4a485670965) (w 0x299c045830d02c2 0x22e22c807707ea 0x22c404e830f00a1 0x804006808b0e9a))) (q (q (w 0x7940d8806d0062 0x212c051817f03c6 0x5742d385a9124a 0xfc03b80ad0022) (w 0x494093812300d6 0x4087845900ba 0x49c04440318012 0x1c744a78726807f)) (q (w 0x7dc0a1826b051e 0x212c01f81b103c2 0x174087815d0b52 0x1740378722807f) (w 0x1c8c093803f0e2e 0x240188721009a 0x1cc37640018002 0x8c000400982ea))))) (q (q (q (q (w 0xd3c08f85b28003 0x9e013844e8063 0xd2421380e10d9d 0x186c5df89eb0862) (w 0x109c04a403f8c7e 0x14608e8144809b 0x3bc4f5804d0019 0x3e41fa83a500be)) (q (w 0x1d243a186a10322 0x4011864b007a 0x3bc19389da809b 0xfd400d8a670032) (w 0x17400e81910306 0x3dc0008023009a 0x1ae40c688b48033 0xe9418680df0cda))) (q (q (w 0x1d0c068808d016a 0x12a00dc03d0e9a 0x15a43df802d012e 0x3fc0878173008e) (w 0x9ac0d487b50672 0xa14667816d0c36 0x38c0c689bd0bda 0x192c01e800d00da)) (q (w 0xb602e820100a2 0x48c018856b0255 0x6a018c11f012a 0x640188191005a) (w 0x400e80230002 0x18c3a1401981ee 0x17200dc03d0e92 0x40cd81970306)))) (q (q (q (w 0xc400d819b0142 0x6e01180010032 0x1dac021861b1009 0x1e3c3a783d10eee) (w 0x6c3c486fb0f02 0x401e805d0a96 0x1d0200dc0190046 0x1d243a687430326)) (q (w 0x4643ba401d8e8e 0xed421a842c805b 0x26f401680b508ae 0xc40c18137032e) (w 0xb601e801d00ba 0x2a5428182270075 0xee30d862b0c7e 0x11e13d82c305c9))) (q (q (w 0x21c0238b3f0085 0x57c0ae80cf0226 0x3c01d85fd0b5a 0x1d943c186df0142) (w 0xb43bd86f50f1a 0x1740288031003a 0x640118001007a 0x64c3bb40018036)) (q (w 0x207449b840d0f12 0x6400d80010a96 0x1641ad40018046 0x18cc007c08f03f2) (w 0x8400040198be6 0x27c18a80048003 0xf40748742800b 0x76094893a8037)))))) (q (q (q (q (q (w 0x2622016c4ab0259 0x1d0c5ed8c4d0d42 0xc5401b403187ae 0x2fc1bb8132806f) (w 0x79c0c3800d023e 0x18201dc001077a 0x22cc415826b056e 0x402e83bd0e5e)) (q (w 0xec0598102808f 0xddc096403b8002 0x15bc24f84a10072 0xcf428f4039877a) (w 0x4c4189806d0576 0x1ec05380350072 0x1ad201ac0070002 0x9ac4bc8b7b0fe2))) (q (q (w 0x4467583bd00c2 0xe600081f30442 0x1b4266879f0a3d 0xcc0348c550932) (w 0xe409883130576 0x44018804703ce 0x42da806519d6 0x258a003c03b000e)) (q (w 0x1c1cf8035021e 0x33ac01880470076 0x16d40f380650022 0x39c0ab40078002) (w 0x8c03c80650336 0x31544a340318002 0x16d40328313000e 0xb2003c0010062)))) (q (q (q (w 0x3945188235019a 0x7c420485a5017e 0x4f2016c0070002 0x1741008001002a) (w 0x1ffc2f987c70012 0xb4004c3070cda 0x1c545855300ba 0x2f200ac001003e)) (q (w 0x456d8c7903e2 0x400f8009002a 0x1740038a8b0aa6 0x282c18788a48013) (w 0x4400084cf05b6 0x1c8c4498024802b 0x2a2c33682ab187e 0x240088ceb002a))) (q (q (w 0x26010800700ba 0x1ae438b8b210e8d 0xb610088b2802b 0x6c336826b031d) (w 0x6c408781588037 0x80400080ff0f6a 0x604090403180ba 0x804018826b02ae)) (q (w 0x6ba018c00100ba 0x400d8031003e 0x57c06081568037 0x8c00d40318002) (w 0x1e00380090042 0x1d0c35c86a115a5 0x6e675802c8013 0x1c3445987a70031))))) (q (q (q (q (w 0x1dec37a878f0e46 0x4400d87710d86 0x1240f5401b99d6 0x6c40e48243118a) (w 0x7f441585a902e6 0x118c000815f1176 0x6c57f805d0402 0x44003805d0012)) (q (w 0x14c40058adb19d6 0x4400d80088017 0xc2424585368013 0x2419682db0922) (w 0x1c02e800b1516 0x456d8ceb0022 0x2ecc01f87288013 0x1ffc2fe833919de))) (q (q (w 0x240038015005a 0x2e000801f00ba 0x109c41081250005 0x1d0c38b86b91596) (w 0x22ea001c001003e 0x6e02e815f0152 0x7c403380b516c9 0x804000801b0182)) (q (w 0xc000801f00ba 0xe00480070016 0x173431981c700ad 0x31c0bf87a71556) (w 0x1d1c00a85c704de 0x1d0c38b86b90e9e 0x1e22005c6ed0e8a 0x5fc3608779001e)))) (q (q (q (w 0x17cc45988571766 0x560af87a70c66 0x1c7435a800f0e51 0x18cc09f80150e3e) (w 0x16a43d3884b0be6 0xa007c8b302be 0x3c02e40038042 0x9cc01b86c0801f)) (q (w 0x249442c858900ba 0x6e06186b4802b 0x3c0af85a7002a 0x2c001801119d6) (w 0xe004800700ba 0x3f400680290381 0x1d04325818b03e2 0x1ae43a380010fe2))) (q (q (w 0x62004c0030046 0x49436c86b10db6 0xb9417482b702ce 0x4fc3d385f312f6) (w 0x401885a91096 0x6c404d400b80ba 0x4840be82dd03ca 0x3e02e80010296)) (q (w 0x212c007826b0015 0x402a80310b52 0xe00380030012 0x1dba003c1351275) (w 0x12642a04009816a 0x2e020806902a2 0x19cc6488b1b0d8d 0xbca007c17f020e)))))))) (q (q (q (q (q (w 0x1454007826b042e 0x1c0b580090016 0x7c409d860302f2 0x4d42a9805d00a2) (w 0x1040328021003e 0xc0008069099e 0xc020803d002e 0x129411a40078002)) (q (w 0x14f405d8c790812 0x7c4001803d00ce 0xcc048400b8002 0x340f180c903ee) (w 0x16a4225884b00ea 0x31c4be815b0c7e 0x1afa007c05d02fe 0x109c0078015816a))) (q (q (w 0xdbc1b3810f024e 0xfe41fa80ab010a 0x7c405f80090016 0x1a4010801f0046) (w 0xc01e80170002 0x312c3d6400b8002 0x31c4be864f08d2 0x114c00a805d02fe)) (q (w 0x7c405f800900fe 0x7c0118007007a 0x2c00080030042 0xc01e8001002e) (w 0x21641818480800f 0x1dba005cd130b4e 0x2164492800b006e 0x17468985a70b12)))) (q (q (q (w 0x2e001803d0022 0x1afc67d842701d9 0x4400586c30d82 0x8400d8003007a) (w 0xf40038ceb0022 0xc4a001c0230006 0xc00080450002 0x19c05f8330800f)) (q (w 0x400183fd03e2 0x1dc410088ba8017 0x33ea007c7431766 0x1ecc47440159042) (w 0x6610887830e1a 0x57c100838702a5 0x22cc135854908f6 0xb2a00ac0150402))) (q (q (w 0x9445d817904da 0x224c3bd80190037 0x3c00a87490dea 0x72a00ac05d0002) (w 0xd3406b810f1156 0x3540078015159a 0x2c008800300ba 0x26200ac023000e)) (q (w 0x1c7439487230862 0x1ba438f87170d9e 0x56003805d002a 0xa602d839f0169) (w 0x11ec0af838709bd 0x804459826b0a92 0x3c011805d0052 0x354011800b00ba))))) (q (q (q (q (w 0x6a016c00b0022 0x224c3bd801901aa 0x17400087490dea 0x6e21d80fa8033) (w 0x2c008802d0031 0x5400d8acd0046 0x80402140158006 0x1c743948723007e)) (q (w 0x54374871f0e2e 0x202003c00700ba 0x8400340158002 0xcc40334007802a) (w 0x40f880bf0006 0x23a43f5864e802b 0x3740e0801b861e 0x43c03f800d08a6))) (q (q (w 0xfec1a680710162 0x2fc004801507ee 0x40f8801f01b2 0x8c02e80070006) (w 0x9d467988ba805b 0x3c01482011166 0x64008805d01aa 0x1c011802d0022)) (q (w 0x313c2208010801f 0x1c9c39187210402 0x3c38b871d002e 0x1c011800100ba) (w 0x660278746801f 0xb04459802b0a71 0x37c43c382751b0a 0x57c2d387b902e2)))) (q (q (w 0x169c42c8c2701aa 0x4406a805d02be 0x4406a84d50032 0x8c003800f157a) (w 0x16ac5d988568033 0x4402e80d50032 0x8c003800f157a 0x7fc06286988033)) (q (w 0x9a014c05d03ee 0x139c01480430c7e 0x1324000805d097e 0x2922013c71f0dd2) (w 0x112c33a863f0aae 0x140ae4029962e 0x18fc31985ad1122 0xb)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,115),(1,152),(2,1589827299149365271),(3,2040000),(4,126457930981478),(5,2040023),(7,16107700406),(8,14362787926),(9,747788327763751478406345515036),(10,1769687),(11,118209714733110),(12,12886392887),(13,7342268065977781837850),(14,12953321629),(15,131955824672880),(16,241),(17,231),(18,47832514355238),(19,9335137968869297627190),(20,563016480384884792),(23,12987588791867315814454),(30,1581239),(32,16980295873),(39,6912925718),(41,72544035498885960405016658),(46,46),(56,14094540954),(60,12282126450),(62,115459056476240),(63,76171477238713923444752498),(65,1135033564297035900),(66,14765670605),(71,1837662170403078241),(73,1841990940500246534),(87,14942425704640249831496),(95,1720459),(108,1035946122064060530),(130,72544035498885960337907759),(133,12987642835063649607734),(141,34458075442046894512291858),(146,1286299),(164,136902150955161),(194,16107307089),(197,12282060914),(224,118211594469526),(248,14430134386),(285,30239925518358),(507,119311441690777),(707,1842027226665943074),(774,12953264273),(839,56630687973431),(902,19193847863),(979,3383583),(1061,3481903),(1117,26391433494550),(1126,62129319977047),(1132,292766964349526058),(1137,1585335794821365789),(1247,23623114825),(1374,1974487),(1439,122105197422654854925770786),(1496,463924093771759633),(1497,1035927976296177703),(1703,1585405617769676897),(1734,23690141751),(1751,100615582793866)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2569657 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x161c59f81b511b1 0x23c057855d0126 0x9ec00289bf0896 0x34c01387290052) (w 0x1c9c390804f019e 0x1ba438f87170e3a 0x17455e80110032 0x1e00780070046)) (q (w 0x1c0c580791b5d 0x212003c0030002 0x7c400a83f70872 0x46a007c0030002) (w 0x8ec13881fb014a 0x1c00780408033 0x1c3068002801f 0x18cc4718012804f))) (q (q (w 0x1c342d487a71096 0x10c4002802e8027 0x1a6439086cf1762 0x4408280130dd2) (w 0x840058083030a 0x1c01e80030292 0x1740138023001e 0x704087801a8017)) (q (w 0xfdc22980dd00e2 0x2400a807f001a 0x7c406c801f017e 0x3c0018001002e) (w 0xf4011800b00ba 0xe7c03e4009800e 0x6140098053024a 0xf402e8027020a)))) (q (q (q (w 0x1c82006c023000e 0x20c0068723119a 0x240088105001e 0x1c01e805d004e) (w 0x59400e40098046 0x353a001c0070006 0x64012400d9b1a 0x2ecc06a868f1176)) (q (w 0x1bc4351876f0eea 0x3c000800d0eda 0x2af4008805d004e 0xc01e800b0046) (w 0x13a000c0070012 0x1c74390810b000a 0x4400780010dd2 0xc01e8023157a))) (w 0x70012 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h15 h16 h31 h39 h44 h55 h59 h61 h64 h79 h84 h86 h90 h95 h97 h103 h109 h112 h117 h123 h125 h128
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569657 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1191,Z2269,Z3632⟩,⟨Z380,(R u84 Z1425 84),(R Z2670 u20 20),Z3868⟩,⟨Z609,(R u34 (R u1 Z1669 1) 34),Z2932,Z4019⟩,⟨(R Z938 u20 20),(R u39 Z2013 39),Z3324,Z4151⟩⟩,⟨⟨(R u65 Z125 65),Z1235,(R (R u109 Z2326 109) u125 125),Z3706⟩,⟨(R u1 Z420 1),(R u61 Z1467 61),(R u117 Z2733 117),Z3907⟩,⟨Z652,Z1782,Z2990,Z4044⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2067,Z3452,(R u84 (R u82 Z1000 82) 84)⟩⟩,⟨⟨Z194,(R u18 Z1297 18),Z2375,Z3765⟩,⟨Z512,Z1508,(R u117 Z2782 117),Z3934⟩,⟨Z703,(R u98 Z1838 98),Z3117,Z4068⟩,⟨(R u117 Z1065 117),(R u34 Z2137 34),Z3517,(R u117 Z1065 117)⟩⟩,⟨⟨Z244,(R Z1388 u95 95),(R u34 (R u18 Z2561 18) 34),Z3829⟩,⟨Z554,Z1617,(R (R Z2883 u55 55) u64 64),Z3958⟩,⟨(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47),(R u98 Z1936 98),Z3196,Z4116⟩,⟨(R (R (R Z1153 u7 7) u31 31) u55 55),Z2197,Z3577,(R (R (R Z1153 u7 7) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1202,(R u109 Z2303 109),Z3639⟩,⟨Z394,(R u84 Z1429 84),Z2679,Z3873⟩,⟨Z615,(R u98 Z1736 98),Z2948,Z4026⟩,⟨(R u84 Z949 84),(R u39 Z2020 39),Z3333,Z4157⟩⟩,⟨⟨(R u65 Z129 65),Z1251,Z2341,Z3722⟩,⟨(R u65 Z441 65),Z1481,(R u117 Z2742 117),Z3914⟩,⟨(R u109 Z664 109),Z1799,Z3003,Z4049⟩,⟨(R u84 (R u82 Z1010 82) 84),(R u109 Z2096 109),Z3464,(R u84 (R u82 Z1010 82) 84)⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1308 18),(R (R (R Z2457 u16 16) u44 44) u47 47),Z3787⟩,⟨(R u15 Z519 15),Z1515,(R u127 (R u117 Z2834 117) 127),Z3939⟩,⟨Z716,Z1852,(R (R Z3122 u123 123) u128 128),Z4075⟩,⟨(R u18 Z1081 18),(R u98 Z2154 98),Z3538,(R u18 Z1081 18)⟩⟩,⟨⟨Z288,(R (R Z1393 u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z3833⟩,⟨(R Z564 u79 79),(R (R (R Z1631 u16 16) u31 31) u64 64),(R Z2907 u128 128),Z3983⟩,⟨Z820,(R u98 Z1943 98),Z3222,Z4122⟩,⟨Z1167,Z2207,Z3585,Z1167⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1216,(R u109 Z2309 109),Z3670⟩,⟨Z402,Z1439,Z2690,Z3895⟩,⟨(R u15 Z619 15),(R u39 Z1751 39),(R (R Z2961 u123 123) u125 125),Z4032⟩,⟨(R u84 Z953 84),Z2031,Z3341,Z4165⟩⟩,⟨⟨Z172,Z1277,Z2345,Z3756⟩,⟨(R u65 Z449 65),(R (R Z1497 u95 95) u125 125),(R (R u117 Z2750 117) u125 125),Z3918⟩,⟨Z680,(R u34 Z1812 34),Z3071,(R Z4056 u112 112)⟩,⟨Z1023,Z2106,Z3489,Z1023⟩⟩,⟨⟨(R u65 Z226 65),Z1349,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3794⟩,⟨(R u15 Z529 15),Z1530,(R u127 (R u117 Z2847 117) 127),Z3945⟩,⟨Z720,Z1905,(R u61 (R (R Z3149 u45 45) u53 53) 61),Z4081⟩,⟨(R u18 Z1089 18),(R u98 Z2161 98),Z3543,(R u18 Z1089 18)⟩⟩,⟨⟨Z332,Z1398,(R Z2641 u123 123),Z3854⟩,⟨Z593,(R Z1653 u95 95),Z2912,(R Z3999 u112 112)⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1950 98),(R (R Z3226 u125 125) u128 128),(R Z4137 u112 112)⟩,⟨(R Z1179 u95 95),(R Z2221 u123 123),Z3613,(R Z1179 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u84 Z1226 84),(R u109 Z2317 109),Z3686⟩,⟨Z406,(R u61 Z1456 61),(R u117 Z2727 117),Z3901⟩,⟨(R u15 Z632 15),(R u39 Z1765 39),Z2968,Z4036⟩,⟨Z963,(R (R Z2059 u103 103) u112 112),Z3399,Z963⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z1285 u81 81) u90 90),(R u109 Z2363 109),Z3761⟩,⟨Z486,Z1501,Z2767,Z3925⟩,⟨(R Z695 u16 16),(R u98 Z1828 98),(R (R (R Z3094 u44 44) u59 59) u64 64),Z4062⟩,⟨(R Z1046 u53 53),(R u34 Z2122 34),Z3496,(R Z1046 u53 53)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1367 u31 31) u59 59),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3817⟩,⟨Z542,(R (R Z1548 u86 86) u90 90),Z2878,(R Z3952 u112 112)⟩,⟨(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),(R u34 Z1917 34),(R u61 Z3185 61),Z4097⟩,⟨Z1100,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3561,Z1100⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1406,(R Z2646 u123 123),Z3862⟩,⟨Z598,(R (R Z1657 u95 95) u128 128),Z2922,Z4013⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R u39 (R Z1982 u7 7) 39) u47 47) u55 55),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4141⟩,⟨Z1184,Z2257,Z3617,Z1184⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1192,(R Z2270 u112 112),Z3633⟩,⟨Z383,Z1426,(R Z2671 u20 20),Z3870⟩,⟨Z612,(R u34 Z1723 34),(R Z2936 u59 59),Z4020⟩,⟨(R Z940 u20 20),(R u39 Z2014 39),Z3325,Z4154⟩⟩,⟨⟨(R u65 Z126 65),Z1239,(R (R u109 Z2327 109) u125 125),Z3716⟩,⟨(R u1 Z421 1),(R Z1468 u31 31),(R u117 Z2736 117),(R Z3909 u112 112)⟩,⟨(R u109 Z653 109),Z1792,Z2992,Z4046⟩,⟨(R u84 (R u82 Z1007 82) 84),(R Z2089 u45 45),Z3460,(R u84 (R u82 Z1007 82) 84)⟩⟩,⟨⟨(R u1 Z199 1),(R u18 Z1299 18),(R Z2381 u112 112),Z3771⟩,⟨(R u15 Z513 15),Z1512,(R u117 Z2787 117),Z3936⟩,⟨Z705,(R u98 Z1839 98),(R (R Z3118 u123 123) u128 128),(R Z4070 u112 112)⟩,⟨(R u117 Z1069 117),(R u98 Z2145 98),Z3524,(R u117 Z1069 117)⟩⟩,⟨⟨Z247,(R (R Z1389 u95 95) u123 123),Z2594,Z3830⟩,⟨Z558,(R (R Z1628 u31 31) u64 64),(R (R Z2884 u55 55) u64 64),Z3959⟩,⟨Z814,(R u98 Z1937 98),(R Z3203 u64 64),Z4118⟩,⟨(R (R (R Z1154 u7 7) u31 31) u55 55),Z2198,Z3578,(R (R (R Z1154 u7 7) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u84 Z1213 84),(R u109 Z2304 109),Z3641⟩,⟨Z395,Z1430,(R u84 Z2680 84),Z3874⟩,⟨Z616,(R u98 Z1739 98),Z2958,Z4028⟩,⟨(R u84 Z950 84),(R u39 Z2021 39),Z3335,Z4162⟩⟩,⟨⟨(R u65 Z130 65),Z1260,Z2342,Z3724⟩,⟨(R u65 Z443 65),Z1490,(R u117 Z2745 117),Z3915⟩,⟨(R Z665 u79 79),(R u34 Z1800 34),(R (R Z3015 u90 90) u114 114),Z4050⟩,⟨(R u84 (R u82 Z1011 82) 84),(R u109 Z2097 109),Z3465,(R u84 (R u82 Z1011 82) 84)⟩⟩,⟨⟨(R u1 Z213 1),Z1311,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3789⟩,⟨Z522,Z1516,(R u127 Z2837 127),Z3941⟩,⟨Z717,(R (R Z1877 u45 45) u53 53),(R u63 (R u61 Z3125 61) 63),Z4076⟩,⟨(R u18 Z1082 18),(R u98 Z2157 98),Z3539,(R u18 Z1082 18)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1394,(R (R Z2619 u55 55) u59 59),Z3847⟩,⟨Z565,Z1644,Z2908,Z3985⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1944 98),Z3223,Z4123⟩,⟨(R Z1176 u95 95),Z2211,Z3589,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1217,(R u109 Z2311 109),Z3680⟩,⟨Z403,(R u84 Z1440 84),(R u84 Z2691 84),Z3896⟩,⟨(R u15 Z620 15),(R u39 Z1752 39),(R (R Z2964 u123 123) u125 125),Z4033⟩,⟨Z960,Z2053,Z3351,Z4166⟩⟩,⟨⟨(R u84 Z173 84),Z1280,(R Z2354 u45 45),Z3758⟩,⟨(R u65 Z450 65),(R Z1498 u125 125),(R (R u117 Z2751 117) u125 125),Z3922⟩,⟨Z681,(R u34 Z1815 34),Z3086,Z4057⟩,⟨Z1025,(R u109 Z2109 109),Z3491,Z1025⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1363 u31 31) u59 59),Z2488,Z3799⟩,⟨(R u15 Z530 15),Z1536,(R u127 Z2850 127),Z3946⟩,⟨Z721,(R u34 Z1906 34),Z3177,(R Z4085 u112 112)⟩,⟨(R u18 Z1093 18),(R u98 Z2163 98),Z3553,(R u18 Z1093 18)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1400,(R Z2642 u123 123),Z3858⟩,⟨Z594,(R (R Z1654 u95 95) u128 128),(R u61 Z2917 61),Z4005⟩,⟨(R u18 (R u1 Z833 1) 18),Z1955,(R (R Z3227 u125 125) u128 128),(R Z4138 u112 112)⟩,⟨(R Z1180 u95 95),(R Z2222 u123 123),Z3614,(R Z1180 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u84 Z1227 84),(R u109 Z2320 109),Z3688⟩,⟨(R u1 Z411 1),(R u61 Z1457 61),(R u117 Z2729 117),Z3902⟩,⟨(R Z643 u45 45),Z1770,Z2969,Z4039⟩,⟨(R u84 (R u82 Z997 82) 84),(R (R Z2061 u103 103) u112 112),Z3434,(R u84 (R u82 Z997 82) 84)⟩⟩,⟨⟨Z185,(R (R Z1286 u81 81) u90 90),(R u109 Z2364 109),Z3762⟩,⟨Z498,Z1502,Z2768,Z3926⟩,⟨Z700,(R u98 Z1829 98),(R (R (R Z3096 u44 44) u59 59) u64 64),Z4063⟩,⟨(R Z1048 u53 53),(R u34 Z2125 34),Z3498,(R Z1048 u53 53)⟩⟩,⟨⟨(R u65 Z237 65),Z1369,(R u34 (R u18 Z2551 18) 34),Z3823⟩,⟨Z546,(R (R Z1551 u86 86) u90 90),(R (R Z2880 u55 55) u64 64),Z3953⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u34 Z1922 34),(R u61 Z3186 61),Z4099⟩,⟨Z1129,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3563,Z1129⟩⟩,⟨⟨Z353,Z1407,Z2647,Z3863⟩,⟨Z599,(R u34 (R u1 Z1663 1) 34),(R u61 Z2929 61),Z4015⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R (R (R u39 (R Z1983 u7 7) 39) u47 47) u55 55),Z3317,Z4145⟩,⟨Z1185,Z2258,Z3618,Z1185⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1196,(R Z2271 u112 112),Z3635⟩,⟨Z388,Z1427,(R Z2673 u20 20),Z3871⟩,⟨Z613,(R u34 (R Z1729 u2 2) 34),Z2946,Z4023⟩,⟨(R Z941 u20 20),(R u39 Z2016 39),Z3327,Z4155⟩⟩,⟨⟨(R u65 Z127 65),Z1247,(R (R u109 Z2328 109) u125 125),Z3719⟩,⟨(R u1 Z426 1),Z1478,(R u117 Z2738 117),Z3910⟩,⟨(R u109 Z654 109),(R (R Z1794 u97 97) u103 103),Z2994,Z4047⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u109 Z2091 109),Z3462,(R u84 (R u82 Z1008 82) 84)⟩⟩,⟨⟨(R u1 Z200 1),(R u18 Z1303 18),(R u127 (R u109 Z2420 109) 127),Z3774⟩,⟨(R u15 Z517 15),Z1513,Z2793,Z3937⟩,⟨Z713,(R u98 Z1840 98),(R (R Z3119 u123 123) u128 128),Z4071⟩,⟨(R (R Z1070 u81 81) u86 86),(R u98 Z2148 98),Z3527,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨Z275,(R (R Z1390 u95 95) u123 123),Z2604,Z3831⟩,⟨(R Z559 u79 79),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2897,Z3960⟩,⟨Z815,(R u98 Z1938 98),Z3220,Z4120⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2203,Z3579,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u84 Z1214 84),(R u109 Z2306 109),Z3651⟩,⟨Z400,(R u84 Z1437 84),Z2681,Z3875⟩,⟨Z617,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2959 u123 123) u125 125),Z4030⟩,⟨(R u84 Z951 84),Z2025,Z3337,Z4163⟩⟩,⟨⟨Z139,Z1273,Z2343,Z3745⟩,⟨(R u65 Z446 65),(R (R Z1495 u95 95) u125 125),(R (R u117 Z2747 117) u125 125),Z3916⟩,⟨Z671,(R u34 Z1802 34),(R (R Z3016 u90 90) u114 114),Z4051⟩,⟨(R u84 (R u82 Z1012 82) 84),(R u109 Z2102 109),Z3467,(R u84 (R u82 Z1012 82) 84)⟩⟩,⟨⟨(R u65 Z221 65),Z1341,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3791⟩,⟨(R u15 Z524 15),Z1525,(R u127 Z2841 127),Z3943⟩,⟨Z718,(R u117 (R u109 Z1886 109) 117),(R u63 (R u61 Z3128 61) 63),Z4077⟩,⟨(R u18 Z1083 18),(R u98 Z2158 98),Z3540,(R u18 Z1083 18)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1395,(R (R Z2620 u55 55) u59 59),Z3848⟩,⟨(R (R Z588 u16 16) u44 44),Z1646,(R Z2909 u128 128),Z3987⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1948 98),(R (R Z3224 u125 125) u128 128),(R Z4133 u112 112)⟩,⟨(R Z1177 u95 95),(R Z2217 u123 123),Z3591,(R Z1177 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1218,(R u109 Z2313 109),Z3683⟩,⟨Z404,Z1447,(R u84 Z2692 84),Z3898⟩,⟨(R u15 Z621 15),(R u39 Z1763 39),Z2965,Z4034⟩,⟨Z961,Z2056,Z3395,Z4167⟩⟩,⟨⟨Z174,(R (R Z1282 u81 81) u90 90),(R u109 Z2361 109),Z3759⟩,⟨(R u65 Z452 65),(R (R Z1499 u95 95) u125 125),(R (R u117 Z2752 117) u125 125),Z3923⟩,⟨Z690,(R u98 Z1826 98),(R (R (R Z3092 u44 44) u59 59) u64 64),Z4059⟩,⟨Z1026,(R Z2114 u97 97),Z3493,Z1026⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1364 u31 31) u59 59),(R Z2513 u53 53),Z3800⟩,⟨(R u15 Z531 15),Z1542,Z2859,Z3947⟩,⟨Z722,(R u34 Z1911 34),(R u61 Z3183 61),Z4091⟩,⟨(R u18 Z1094 18),Z2166,Z3559,(R u18 Z1094 18)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1401,Z2643,Z3860⟩,⟨Z595,(R (R Z1655 u95 95) u128 128),(R u61 Z2918 61),Z4009⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z1959 39),(R Z3228 u125 125),(R Z4139 u112 112)⟩,⟨(R Z1181 u95 95),Z2252,Z3615,(R Z1181 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1228,(R (R u109 Z2323 109) u125 125),Z3697⟩,⟨(R u1 Z414 1),(R u61 Z1465 61),(R u117 Z2730 117),Z3903⟩,⟨Z650,Z1780,Z2977,(R Z4041 u112 112)⟩,⟨(R u84 (R u82 Z998 82) 84),(R (R Z2062 u103 103) u112 112),Z3439,(R u84 (R u82 Z998 82) 84)⟩⟩,⟨⟨(R u84 Z186 84),(R u18 Z1290 18),(R u109 Z2365 109),Z3763⟩,⟨(R (R Z509 u66 66) u90 90),Z1503,(R Z2778 u53 53),Z3929⟩,⟨Z701,(R u98 Z1836 98),Z3111,Z4064⟩,⟨Z1063,(R u34 Z2134 34),Z3500,Z1063⟩⟩,⟨⟨(R u65 Z238 65),Z1370,(R u34 (R u18 Z2557 18) 34),Z3826⟩,⟨Z547,(R (R Z1552 u86 86) u90 90),(R (R Z2881 u55 55) u64 64),Z3955⟩,⟨(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47),(R u34 Z1924 34),(R u61 Z3187 61),Z4101⟩,⟨(R (R Z1150 u7 7) u31 31),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3572,(R (R Z1150 u7 7) u31 31)⟩⟩,⟨⟨(R (R Z377 u7 7) u16 16),Z1413,Z2652,Z3864⟩,⟨Z606,(R u34 (R u1 Z1666 1) 34),(R u61 Z2930 61),Z4017⟩,⟨Z917,(R (R (R u39 (R Z1984 u7 7) 39) u47 47) u55 55),Z3318,Z4147⟩,⟨Z1186,Z2259,Z3619,Z1186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1197,(R Z2275 u112 112),Z3637⟩,⟨Z393,(R u84 Z1428 84),Z2678,Z3872⟩,⟨Z614,(R u98 Z1735 98),Z2947,(R Z4025 u112 112)⟩,⟨(R u84 Z948 84),(R u39 Z2019 39),Z3328,Z4156⟩⟩,⟨⟨(R u65 Z128 65),Z1248,Z2329,Z3721⟩,⟨(R u65 Z440 65),Z1479,(R u117 Z2739 117),Z3912⟩,⟨(R u109 Z663 109),(R (R Z1795 u97 97) u103 103),Z2997,Z4048⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2093,Z3463,(R u84 (R u82 Z1009 82) 84)⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1306 18),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3784⟩,⟨(R u15 Z518 15),Z1514,(R (R Z2805 u86 86) u114 114),Z3938⟩,⟨Z715,Z1850,(R (R Z3120 u123 123) u128 128),Z4073⟩,⟨(R u18 Z1077 18),(R u98 Z2151 98),Z3536,(R u18 Z1077 18)⟩⟩,⟨⟨Z282,(R (R Z1392 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3832⟩,⟨(R Z560 u79 79),(R (R (R Z1630 u16 16) u31 31) u64 64),(R Z2906 u128 128),Z3981⟩,⟨Z817,(R u98 Z1942 98),Z3221,Z4121⟩,⟨Z1161,Z2205,Z3582,Z1161⟩⟩⟩,⟨⟨⟨Z88,(R u84 Z1215 84),(R u109 Z2307 109),Z3665⟩,⟨Z401,(R u84 Z1438 84),(R u84 Z2682 84),Z3881⟩,⟨Z618,Z1746,(R (R Z2960 u123 123) u125 125),Z4031⟩,⟨(R u84 Z952 84),Z2028,Z3339,Z4164⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),Z1274,Z2344,Z3747⟩,⟨(R u65 Z447 65),(R (R Z1496 u95 95) u125 125),(R (R u117 Z2748 117) u125 125),Z3917⟩,⟨Z679,(R u34 Z1811 34),(R (R Z3017 u90 90) u114 114),Z4054⟩,⟨(R u84 Z1021 84),(R u109 Z2103 109),Z3488,(R u84 Z1021 84)⟩⟩,⟨⟨(R u65 Z225 65),Z1344,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3792⟩,⟨(R u15 Z525 15),Z1529,(R u127 (R u117 Z2843 117) 127),Z3944⟩,⟨Z719,(R u117 (R u109 Z1898 109) 117),(R u63 (R u61 Z3137 61) 63),Z4078⟩,⟨(R u18 Z1087 18),(R u98 Z2160 98),Z3542,(R u18 Z1087 18)⟩⟩,⟨⟨Z329,Z1397,Z2633,Z3849⟩,⟨(R (R Z590 u16 16) u44 44),Z1649,(R Z2910 u128 128),Z3995⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1949 98),(R (R Z3225 u125 125) u128 128),(R Z4135 u112 112)⟩,⟨Z1178,(R Z2219 u123 123),Z3602,Z1178⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u84 Z1225 84),(R u109 Z2315 109),Z3684⟩,⟨Z405,(R u61 Z1454 61),(R u84 Z2693 84),Z3900⟩,⟨(R u15 Z630 15),(R u39 Z1764 39),Z2966,Z4035⟩,⟨Z962,(R (R Z2058 u103 103) u112 112),Z3397,Z962⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z1283 u81 81) u90 90),(R u109 Z2362 109),Z3760⟩,⟨Z471,Z1500,Z2753,Z3924⟩,⟨Z691,(R u98 Z1827 98),(R (R Z3093 u59 59) u64 64),Z4061⟩,⟨Z1037,Z2117,Z3495,Z1037⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1366 u31 31) u59 59),(R u117 Z2525 117),Z3813⟩,⟨Z541,(R (R Z1547 u86 86) u90 90),Z2875,Z3950⟩,⟨Z723,(R u34 Z1916 34),(R u61 Z3184 61),Z4095⟩,⟨(R u18 Z1095 18),Z2170,Z3560,(R u18 Z1095 18)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1404,(R Z2645 u123 123),Z3861⟩,⟨Z596,(R (R Z1656 u95 95) u128 128),(R u61 Z2919 61),Z4011⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R u39 Z1979 39) u47 47) u55 55),(R u127 Z3260 127),(R Z4140 u112 112)⟩,⟨Z1182,Z2253,Z3616,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1232 u86 86),(R (R u109 Z2325 109) u125 125),Z3703⟩,⟨(R u1 Z417 1),(R u61 Z1466 61),(R u117 Z2732 117),Z3904⟩,⟨(R u109 Z651 109),Z1781,Z2978,Z4042⟩,⟨(R u84 (R u82 Z999 82) 84),Z2064,Z3445,(R u84 (R u82 Z999 82) 84)⟩⟩,⟨⟨(R u84 Z187 84),(R u18 Z1293 18),Z2374,Z3764⟩,⟨(R (R Z510 u66 66) u90 90),Z1504,(R u117 Z2781 117),(R Z3931 u112 112)⟩,⟨Z702,(R u98 Z1837 98),Z3113,Z4065⟩,⟨(R u117 Z1064 117),(R u34 Z2135 34),Z3505,(R u117 Z1064 117)⟩⟩,⟨⟨(R u65 Z239 65),Z1381,(R u34 (R u18 Z2560 18) 34),Z3828⟩,⟨Z548,Z1606,(R Z2882 u55 55),Z3957⟩,⟨(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47),(R u98 Z1932 98),Z3194,(R Z4115 u112 112)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2196 u47 47) u59 59),Z3575,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z378 u7 7) u16 16),(R Z1418 u20 20),Z2664,Z3866⟩,⟨Z607,(R u34 (R u1 Z1668 1) 34),(R u61 Z2931 61),Z4018⟩,⟨Z935,Z2011,Z3321,Z4149⟩,⟨Z1190,Z2265,Z3620,Z1190⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
