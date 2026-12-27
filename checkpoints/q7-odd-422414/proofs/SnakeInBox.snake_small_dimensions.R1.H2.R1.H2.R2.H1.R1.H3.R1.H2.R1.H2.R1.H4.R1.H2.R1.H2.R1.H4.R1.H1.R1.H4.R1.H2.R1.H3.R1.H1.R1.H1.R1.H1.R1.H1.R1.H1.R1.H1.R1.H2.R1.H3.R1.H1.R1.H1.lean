import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2452350 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11879669903) (lf 53331750412361) (lf 1121531562716496056)) (node (lf 9731956871) (lf 9002857885867424759956) (lf 8120901717) (lf 3408183)) (node (lf 1253401) (lf 103366643761306) (lf 1612345848116297766) (lf 3408249)) (node (lf 106113677893785) (lf 7047028807) (lf 13577380161132188794928) (lf 1523770))) (node (node (lf 13355835527) (lf 11879686289) (lf 114912858284177) (lf 1056833)) (node (lf 6493974569610265067656) (lf 1107986675685277862) (lf 123709622395033) (lf 3547567)) (node (lf 1946378251) (lf 106115557187757) (lf 62129454243913) (lf 3539327)) (node (lf 1368103) (lf 58829174317131) (lf 1666395641519816754) (lf 123159127523406))) (node (node (lf 2885902347) (lf 63225610002451) (lf 7718199315) (lf 3514795)) (node (lf 14161191059) (lf 35737953443865) (lf 1843297) (lf 3318163)) (node (lf 121506840682651) (lf 11806492703664571285536) (lf 1630362445917470794) (lf 102264782405656)) (node (lf 58827831877675) (lf 7315496973) (lf 8121131061) (lf 136354475212896))) (node (node (lf 95117487743115) (lf 1482805) (lf 14295916693) (lf 3326241)) (node (lf 1677910035) (lf 864792845495992472) (lf 1013431976714764448) (lf 3342697)) (node (lf 2214830105) (lf 14228750536) (lf 7584194605) (lf 126454307012636)) (node (lf 4094009387) (lf 1504246261309063182) (lf 66528305946681) (lf 4094009387)))) (node (node (node (lf 9799024774) (lf 11812552846) (lf 62127843434513) (lf 7852499005)) (node (lf 13892706439) (lf 1396146674501828646) (lf 6510288921) (lf 3211577)) (node (lf 84628054252200188107210760) (lf 35738222026797) (lf 128108608643239) (lf 3187075)) (node (lf 123708011454621) (lf 14027399367) (lf 132507057660081) (lf 131953878499386))) (node (node (lf 7305658333200028598407) (lf 16174686353) (lf 132506252353741) (lf 8657969249)) (node (lf 7674638256168252850312) (lf 1515577) (lf 1117012018828214424) (lf 3342661)) (node (lf 10404224881745549475850) (lf 106115557138589) (lf 66528037642281) (lf 102264245534736)) (node (lf 12282290311) (lf 113813212455051) (lf 135805995344051) (lf 133054732320846))) (node (node (lf 10403029131) (lf 100617462112403) (lf 14228807826) (lf 3244303)) (node (lf 12013756563) (lf 94300641405253634983526424) (lf 12987084341976316444752) (lf 3473761)) (node (lf 8117288054694580748428) (lf 106115557105825) (lf 130307900334251) (lf 123155503644696)) (node (lf 12550774955) (lf 13758980237) (lf 136905641074869) (lf 136354877866086))) (node (node (lf 112711552966797) (lf 7852204085) (lf 16443482325) (lf 3260709)) (node (lf 3691192343) (lf 33539064487963) (lf 1859683) (lf 3285391)) (node (lf 2214797329) (lf 6912860231) (lf 132507057873069) (lf 136349911810076)) (node (lf 11879686315) (lf 122609573945487) (lf 13872528070710125068344) (lf 11879686315)))) (node (node (node (lf 2617368583) (lf 35737416605713) (lf 53331750363153) (lf 1711438234930348092)) (node (lf 82209907429036952849072136) (lf 101717107957927) (lf 66526963769429) (lf 3506491)) (node (lf 6789122479188201341064) (lf 4094124085) (lf 127008828350631) (lf 3416479)) (node (lf 123708011454609) (lf 14564335817) (lf 132506990543024) (lf 1572928))) (node (node (lf 109960827576454) (lf 132504104607889) (lf 123709085524113) (lf 3187075)) (node (lf 1812111379) (lf 35737953558569) (lf 6510321693) (lf 3490127)) (node (lf 102265051635858) (lf 864795044384964764) (lf 132506789404873) (lf 123154966773776)) (node (lf 126456052375686) (lf 128656552321162) (lf 1108019665060905138) (lf 1917034))) (node (node (lf 11476787339) (lf 133602810945683) (lf 6241820755) (lf 3490077)) (node (lf 86321931657363) (lf 136901614297269) (lf 123710025212121) (lf 3162467)) (node (lf 8117414157133615890572) (lf 106115490054304) (lf 129758144512170) (lf 133051108442136)) (node (lf 129205167038635) (lf 15906611405) (lf 16712130791) (lf 133057014022256))) (node (node (lf 1140973579) (lf 12148170901) (lf 5973368903) (lf 3162411)) (node (lf 188423) (lf 1414163272302936090) (lf 194621209395299) (lf 3482023)) (node (lf 6509830161) (lf 127007486173319) (lf 130307833036972) (lf 1490998)) (node (lf 12685025453) (lf 999913480378728646) (lf 136905775456441) (lf 12685025453)))) (node (node (node (lf 10134560903) (lf 62126769446953) (lf 132505178595533) (lf 2015454)) (node (lf 114910844559501) (lf 135802102669479) (lf 136904298930389) (lf 3440961)) (node (lf 7969822190145161576584) (lf 4362575925) (lf 1108013067185733798) (lf 3408255)) (node (lf 1008911880453030032) (lf 14564270217) (lf 64329148555315) (lf 131954281152576))) (node (node (lf 2885787659) (lf 63225610018867) (lf 8855378520966094717072) (lf 3326211)) (node (lf 5570256915) (lf 66524279136281) (lf 123709890863261) (lf 3424599)) (node (lf 51131384602653) (lf 35738221944865) (lf 131957033582792) (lf 133050571571216)) (node (lf 3288670217) (lf 6241787981) (lf 2007157) (lf 126458870415456))) (node (node (lf 13624500363) (lf 133603213598867) (lf 7852433429) (lf 3440927)) (node (lf 117108525703317) (lf 106115288703129) (lf 123710025113761) (lf 3457383)) (node (lf 157232310468622) (lf 178126521466952) (lf 7584194667) (lf 105563585773596)) (node (lf 129205167022219) (lf 44535523139599) (lf 16577781943) (lf 129205167022219))) (node (node (lf 5301723143) (lf 16443187381) (lf 188022394503190) (lf 3277107)) (node (lf 83573018345606) (lf 102816351084699) (lf 16242262243) (lf 3309941)) (node (lf 53328528777233) (lf 126457663250566) (lf 62129722499121) (lf 131953610063926)) (node (lf 15906349229) (lf 999912930287337614) (lf 136904835801273) (lf 15906349229))))) (node (node (node (node (lf 1138823) (lf 11476983951) (lf 62127843434569) (lf 1121530463204868280)) (node (lf 113809185431687) (lf 1499191) (lf 5973385241) (lf 3424567)) (node (lf 48930482233367) (lf 102816283967642) (lf 1612345848116068390) (lf 3424633)) (node (lf 123705863938201) (lf 5973352521) (lf 13577380161131920359472) (lf 123157785346106))) (node (node (lf 11208417415) (lf 16174686381) (lf 132506252353743) (lf 8658034801)) (node (lf 7674566190327676371080) (lf 1107986675685277846) (lf 136904298930329) (lf 3178821)) (node (lf 3959660571) (lf 106115557187741) (lf 66527500755017) (lf 83572547584016)) (node (lf 56628540153895) (lf 58829174300683) (lf 1666395090623021106) (lf 126457662455886))) (node (node (lf 5033385995) (lf 11289668611578937106450) (lf 1522279351851835410) (lf 3547567)) (node (lf 10403111059) (lf 66524816023593) (lf 53332555800657) (lf 3375457)) (node (lf 103914386186389) (lf 11806492703664302850080) (lf 1630362445917470762) (lf 105563317338136)) (node (lf 58827831861259) (lf 14027432139) (lf 13724918087124272185396) (lf 128658296356966))) (node (node (lf 95118293049483) (lf 3825639475) (lf 14832836821) (lf 3178789)) (node (lf 1677910023) (lf 1116994424628740248) (lf 1013431976714698912) (lf 3391851)) (node (lf 2214830097) (lf 1630279) (lf 7315497005) (lf 128653330300956)) (node (lf 4094042157) (lf 1504246261309030414) (lf 66527500640313) (lf 4094042157)))) (node (node (node (lf 1105927) (lf 11812520078) (lf 62128917192781) (lf 7315628093)) (node (lf 927820697673220230) (lf 1396146674501828630) (lf 8120901705) (lf 3277113)) (node (lf 101715631349911) (lf 35738222026781) (lf 135805324288167) (lf 3219847)) (node (lf 106113677861009) (lf 14564270279) (lf 132506789224625) (lf 133053390143546))) (node (node (lf 1122313) (lf 106114751766673) (lf 123709085556881) (lf 8657969217)) (node (lf 7674638256168252833928) (lf 35737953558581) (lf 1810525) (lf 3342667)) (node (lf 102814874558611) (lf 106115557073053) (lf 13282196222757367775272) (lf 105562780467216)) (node (lf 15503646887) (lf 129206375243915) (lf 133605898215603) (lf 136353267253326))) (node (node (lf 11476770955) (lf 133602945179827) (lf 16242073746) (lf 3457297)) (node (lf 14161240211) (lf 94300641436780481642561560) (lf 12987084341976316444704) (lf 3490145)) (node (lf 8117414157133615939732) (lf 106115288670369) (lf 130307900137643) (lf 126454038577176)) (node (lf 11611234443) (lf 14832771277) (lf 134706416484532) (lf 131957099724906))) (node (node (lf 918828891648401546) (lf 4094074901) (lf 14832803989) (lf 3309861)) (node (lf 3691175955) (lf 32439015923739) (lf 63229100089443) (lf 3375473)) (node (lf 4362346521) (lf 5302181895) (lf 130307900154029) (lf 102266795671606)) (node (lf 12684992683) (lf 113813078204559) (lf 13872528070709319761976) (lf 12684992683)))) (node (node (node (lf 4764852231) (lf 62126769446957) (lf 62128917192721) (lf 1711438234393477180)) (node (lf 114908697059469) (lf 101717107957911) (lf 66526426865689) (lf 3522875)) (node (lf 7969714099905612644488) (lf 4094124077) (lf 1108013067185963206) (lf 3506557)) (node (lf 864779649611399312) (lf 15638077641) (lf 132506722107568) (lf 123158187999296))) (node (node (lf 109961364447366) (lf 1080969475564863632) (lf 132505178546321) (lf 3227907)) (node (lf 1812127763) (lf 35737953558553) (lf 6241820701) (lf 3260753)) (node (lf 102265051635850) (lf 1581121) (lf 136904835915977) (lf 126453501706256)) (node (lf 3825541159) (lf 5436448843) (lf 9076897096180008894642) (lf 1966192))) (node (node (lf 13624270987) (lf 102816619585683) (lf 6241853525) (lf 3522845)) (node (lf 99516071190675) (lf 106115288719513) (lf 123710025212113) (lf 3309923)) (node (lf 2214813711) (lf 106115489988768) (lf 129758144315562) (lf 136349643374616)) (node (lf 12550758539) (lf 15906480269) (lf 16712130743) (lf 136355548954736))) (node (node (lf 1140973575) (lf 16443154611) (lf 5973270551) (lf 3244331)) (node (lf 450583) (lf 1414162721943142426) (lf 133606435250403) (lf 3506545)) (node (lf 6510092321) (lf 126457663258823) (lf 131957301805228) (lf 123157516910646)) (node (lf 11879686285) (lf 936862535504150670) (lf 136905641238745) (lf 11879686285)))) (node (node (node (lf 11208302727) (lf 62126769446929) (lf 114912858316945) (lf 1056889)) (node (lf 97317584773257) (lf 100617327796375) (lf 123709622493337) (lf 3473729)) (node (lf 7969822190145161560200) (lf 4362575917) (lf 1108012517094375590) (lf 3441023)) (node (lf 160532187676712) (lf 15638012041) (lf 64329148424243) (lf 133053792796736))) (node (node (lf 1812062219) (lf 63225878454323) (lf 8855446076609772716176) (lf 3350935)) (node (lf 5570453523) (lf 35737953542169) (lf 121510263619740) (lf 3473751)) (node (lf 85837127663781805736280084) (lf 35737953509409) (lf 136355080093896) (lf 136349106503696)) (node (lf 7046832169) (lf 7315529805) (lf 8121131123) (lf 128657893703776))) (node (node (lf 7453250302387237781643) (lf 837769598330101906) (lf 14564368595) (lf 3473695)) (node (lf 954862087250813074) (lf 136902151184565) (lf 123709890961617) (lf 3506535)) (node (lf 157232310435854) (lf 1679561) (lf 7315742797) (lf 113260167282716)) (node (lf 1053944578930204810) (lf 44535523106831) (lf 1117028513516142774) (lf 1053944578930204810))) (node (node (lf 9961593089371192508422) (lf 12685058197) (lf 188021991850006) (lf 3309875)) (node (lf 100065759912082) (lf 846779546229620890) (lf 1892455) (lf 3342709)) (node (lf 53328528744465) (lf 1646665) (lf 62129454063665) (lf 136351656640566)) (node (lf 15906218125) (lf 1712209) (lf 1121531563521933528) (lf 15906218125))))) (node (node (node (node (lf 1204359) (lf 96768433111182) (lf 62128917192783) (lf 7852630109)) (node (lf 13892722831) (lf 31339772796967) (lf 6510288969) (lf 3473719)) (node (lf 48932092911641) (lf 1548349) (lf 1612345298024710182) (lf 3449251)) (node (lf 106113677893777) (lf 7047094345) (lf 132507057856721) (lf 126456320278586))) (node (node (lf 13355901063) (lf 12953460881) (lf 123709085573265) (lf 8658034785)) (node (lf 7674638247921714299016) (lf 1107986675685179542) (lf 136903761928345) (lf 3260741)) (node (lf 3959644179) (lf 103916399665309) (lf 66527500754985) (lf 85771570872336)) (node (lf 56628540137479) (lf 1486246156249423882) (lf 134706483716275) (lf 128656685744206))) (node (node (lf 5033517067) (lf 11289920815357093109778) (lf 133604958691475) (lf 3383707)) (node (lf 12013723795) (lf 66524816023577) (lf 53332555800609) (lf 3408225)) (node (lf 103914654638221) (lf 106115557171377) (lf 1630362445917274154) (lf 113259898847256)) (node (lf 1342104577746755594) (lf 14832738507) (lf 136905641320661) (lf 131956831289446))) (node (node (lf 95118293082253) (lf 4094074931) (lf 16443449557) (lf 3195173)) (node (lf 3691192343) (lf 1116998273120764056) (lf 1013431976446263456) (lf 3457387)) (node (lf 4362346525) (lf 5302198343) (lf 13429734148749316948012) (lf 131951865233436)) (node (lf 7315267629) (lf 114912858300615) (lf 13872528070710125199448) (lf 7315267629)))) (node (node (node (lf 1006706695) (lf 11409866894) (lf 53331750395921) (lf 1711438234930479196)) (node (lf 1187857) (lf 1396146674501730326) (lf 5973286937) (lf 3359035)) (node (lf 119307817394327) (lf 4362575931) (lf 128108608413863) (lf 3375485)) (node (lf 123705863905425) (lf 15638012103) (lf 132506990739664) (lf 136351925076026))) (node (node (lf 84122371432583) (lf 132504104607917) (lf 132505178579089) (lf 8657838145)) (node (lf 1204243) (lf 31339772813337) (lf 6510321749) (lf 3359055)) (node (lf 102814874558603) (lf 864795044787683500) (lf 13282196226605859799080) (lf 113259361976336)) (node (lf 15503515783) (lf 129206509461643) (lf 1108019665061036242) (lf 1835104))) (node (node (lf 13624254603) (lf 102816485367955) (lf 1744981) (lf 3490073)) (node (lf 14161436819) (lf 106115288719541) (lf 12987084341976316379168) (lf 3514795)) (node (lf 8117414157133615939724) (lf 869298094524989600) (lf 129207851638955) (lf 128653061865496)) (node (lf 15772000427) (lf 15906513101) (lf 136355885252788) (lf 133056611369066))) (node (node (lf 918828892453707914) (lf 12416622771) (lf 16443416725) (lf 3326245)) (node (lf 188435) (lf 1414163272303001642) (lf 194620672491619) (lf 3441009)) (node (lf 6509830169) (lf 127007486189767) (lf 132507057627309) (lf 105565330604086)) (node (lf 11611234445) (lf 122609439694991) (lf 136905775554793) (lf 11611234445)))) (node (node (node (lf 4765048839) (lf 62125695672337) (lf 101553901283135817486237712) (lf 3129472)) (node (lf 114908697059465) (lf 135802102669491) (lf 66526963769417) (lf 3350935)) (node (lf 7969822190145161576596) (lf 4094124061) (lf 1108013067185963174) (lf 3359103)) (node (lf 1008894837687255184) (lf 14027399305) (lf 1085497268139327664) (lf 126456722931776))) (node (node (lf 1006739467) (lf 1466419) (lf 132506252353681) (lf 3285391)) (node (lf 3422740499) (lf 66524816023607) (lf 6241755165) (lf 3342675)) (node (lf 102264984453258) (lf 35738222010417) (lf 136905372803273) (lf 128652524994576)) (node (lf 7046766631) (lf 6241755211) (lf 1099011914909499570) (lf 1982578))) (node (node (lf 11476885643) (lf 133603213631667) (lf 7852466261) (lf 3359007)) (node (lf 117108257235091) (lf 136902151184567) (lf 123710025179345) (lf 3342691)) (node (lf 1812127759) (lf 106115221553312) (lf 129207784521898) (lf 100066027552796)) (node (lf 15772115115) (lf 8707854109071898132620) (lf 16577880295) (lf 136355683172466))) (node (node (lf 5301739535) (lf 12685090997) (lf 188022394601542) (lf 3211569)) (node (lf 100615582834835) (lf 103916399648939) (lf 15705358563) (lf 3391859)) (node (lf 18143888220177) (lf 113263121064070) (lf 1974385) (lf 126456051843126)) (node (lf 15906250925) (lf 999913480378728590) (lf 136905641238713) (lf 15906250925)))) (node (node (node (lf 10134610055) (lf 11216124826914660876304) (lf 123709085573321) (lf 1056881)) (node (lf 114910844559497) (lf 135801968320663) (lf 136903762026649) (lf 3506497)) (node (lf 1269787) (lf 4362575901) (lf 1908841) (lf 3473791)) (node (lf 1482925) (lf 8560262142083443769480) (lf 63228563054643) (lf 136352327729216))) (node (node (lf 2885804043) (lf 32439284424723) (lf 1728595) (lf 3449251)) (node (lf 10403094675) (lf 66524816023605) (lf 15101321423) (lf 3490135)) (node (lf 85837127663781805736280076) (lf 11806492703664571351088) (lf 136355549880520) (lf 85772107743256)) (node (lf 7046897705) (lf 5436448781) (lf 7852679221) (lf 131956428636256))) (node (node (lf 9887797121270329483274) (lf 1089971177462849682) (lf 14832804051) (lf 3490079)) (node (lf 954862087519248530) (lf 136901614280857) (lf 123709622460577) (lf 3539303)) (node (lf 157231907782670) (lf 1745097) (lf 7315742765) (lf 1277980)) (node (lf 1417261) (lf 43435743043599) (lf 2039929) (lf 1417261))) (node (node (lf 9731956875) (lf 16443220149) (lf 1777753) (lf 3326259)) (node (lf 100065759912070) (lf 103366643826858) (lf 57731273482311) (lf 3252619)) (node (lf 87046201075363972785569808) (lf 5436416071) (lf 13577380161132188991568) (lf 105565599039546)) (node (lf 8707709976289488486540) (lf 53331750412365) (lf 1121531563521933496) (lf 8707709976289488486540))))) (node (node (node (node (lf 1204363) (lf 11812552870) (lf 53331750412305) (lf 7852630077)) (node (lf 13892706443) (lf 31339772796951) (lf 8120967257) (lf 3522871)) (node (lf 84628054252200188107210772) (lf 35738222026805) (lf 128108608643271) (lf 3539321)) (node (lf 123705863938193) (lf 7047159881) (lf 132507057856689) (lf 128655343566906))) (node (node (lf 13356032135) (lf 16174817457) (lf 132505178595473) (lf 8658034753)) (node (lf 7674638256168252850316) (lf 1107986125593821334) (lf 1008925627771322520) (lf 3293509)) (node (lf 3959644171) (lf 103916399599773) (lf 66528037642313) (lf 100065222246416)) (node (lf 1324114368224616454) (lf 129206509478091) (lf 134706483585203) (lf 131955220676686))) (node (node (lf 9597722763) (lf 102816619602099) (lf 16242082003) (lf 3244301)) (node (lf 14161207443) (lf 94298575369917379513745432) (lf 53332555735073) (lf 3440993)) (node (lf 6936696433977169445004) (lf 106115557171361) (lf 1630361895557480490) (lf 1245208)) (node (lf 1342130966025822218) (lf 15906480331) (lf 136905641320629) (lf 133056342933606))) (node (node (lf 112710479126669) (lf 4094107701) (lf 14564368533) (lf 3227941)) (node (lf 204823) (lf 1531963) (lf 1013430876934635680) (lf 3244397)) (node (lf 6509830173) (lf 6912811079) (lf 132507057873101) (lf 133051376877596)) (node (lf 7315234829) (lf 114912858300559) (lf 13872528070710125199416) (lf 7315234829)))) (node (node (node (lf 1543626759) (lf 1450033) (lf 62128917192777) (lf 1711438234930479164)) (node (lf 82209907429036952849072140) (lf 1396146124410372118) (lf 8120901657) (lf 3391803)) (node (lf 119309428007049) (lf 33539064504349) (lf 135805190037671) (lf 3391869)) (node (lf 123708011454617) (lf 13490512009) (lf 132506990739632) (lf 113262583201856))) (node (node (lf 110511187435657) (lf 132503030833297) (lf 132506252353737) (lf 3162371)) (node (lf 1543675923) (lf 66524279136309) (lf 6510321741) (lf 3457359)) (node (lf 85772310036618) (lf 851282596235411612) (lf 136905372803303) (lf 1179664)) (node (lf 127005875298439) (lf 113263389532298) (lf 1108019665061036210) (lf 1884262))) (node (node (lf 10403045515) (lf 133603213615283) (lf 5973385299) (lf 3244315)) (node (lf 7748434236364146507923) (lf 101717107974297) (lf 12987084341976047943712) (lf 3539297)) (node (lf 8117414155484147122316) (lf 106115490054320) (lf 129758144512202) (lf 131951596797976)) (node (lf 102815948431499) (lf 14027432077) (lf 16712130803) (lf 136355146301546))) (node (node (lf 1171471) (lf 12685058227) (lf 9003002018649834406036) (lf 3309863)) (node (lf 3691175943) (lf 1414163272303001626) (lf 194621209362531) (lf 3457393)) (node (lf 4362346513) (lf 113812943986823) (lf 131957302051020) (lf 113261912113206)) (node (lf 15906218155) (lf 122609439662223) (lf 136905775456473) (lf 15906218155)))) (node (node (node (lf 9597689991) (lf 35737416572945) (lf 123709085573325) (lf 2023647)) (node (lf 114908697043081) (lf 101717107859607) (lf 66526963769369) (lf 3375425)) (node (lf 7969822186296669536392) (lf 35738221977629) (lf 1044962122311188646) (lf 3383707)) (node (lf 1008911880453062800) (lf 15638143177) (lf 1990771) (lf 128655746220096))) (node (node (lf 1812045835) (lf 32439284441139) (lf 8265082710607389065360) (lf 3293443)) (node (lf 3422773267) (lf 66524279136297) (lf 123709890928797) (lf 3359063)) (node (lf 33537051025421) (lf 35738222010401) (lf 136355549880550) (lf 131951059927056)) (node (lf 3825606697) (lf 7315497035) (lf 1108019114164240562) (lf 2031736))) (node (node (lf 13624369291) (lf 133602945163411) (lf 7852499029) (lf 3408159)) (node (lf 99516339658901) (lf 136901614297241) (lf 123710025179297) (lf 3424615)) (node (lf 157232310468630) (lf 869298094524989600) (lf 1941613) (lf 102265050841116)) (node (lf 15771984011) (lf 1695823) (lf 16577880247) (lf 15771984011))) (node (node (lf 5301723147) (lf 12416622741) (lf 188022394601494) (lf 3162419)) (node (lf 100615582834823) (lf 103916399583387) (lf 16242229475) (lf 3424627)) (node (lf 53328528777241) (lf 126457260597382) (lf 62129722695729) (lf 128655075131446)) (node (lf 12684992653) (lf 999913480378695822) (lf 136905641107641) (lf 12684992653)))) (node (node (node (lf 11208351879) (lf 12953460909) (lf 132505178595529) (lf 1056865)) (node (lf 114910844690577) (lf 828762948696850582) (lf 136904298930377) (lf 3522881)) (node (lf 1946378259) (lf 106115557187765) (lf 66528037642343) (lf 3506559)) (node (lf 1474732) (lf 1663051) (lf 1666395641519816786) (lf 1687630))) (node (node (lf 5033287691) (lf 63225878470707) (lf 7718215763) (lf 3482023)) (node (lf 12013707411) (lf 66524279119897) (lf 15034212558) (lf 3539287)) (node (lf 103914654638235) (lf 11806492703664571351072) (lf 1925227) (lf 100065759117336)) (node (lf 1400875) (lf 7315628109) (lf 8121131093) (lf 133055940280416))) (node (node (lf 86321394720907) (lf 1089973376486105234) (lf 16443416787) (lf 3522847)) (node (lf 1237015) (lf 136902151184537) (lf 1013431976714764496) (lf 3178857)) (node (lf 1318945) (lf 1745101) (lf 7584194637) (lf 123155772080156)) (node (lf 3288703019) (lf 1504246261309063238) (lf 66528306077753) (lf 3288703019))) (node (node (lf 113809185431691) (lf 16443154581) (lf 6510288981) (lf 3359031)) (node (lf 100065692762246) (lf 103366643826842) (lf 1612345848116297798) (lf 3375481)) (node (lf 88521223381137) (lf 5973286983) (lf 13577380161132188991536) (lf 113262180548666)) (node (lf 11879669927) (lf 62127843434573) (lf 1121531563521802424) (lf 11879669927))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfd23ebc39106c1 0x19523ecc3f90712 0x1f6e34b86558e2e 0x147c3e047dd82ae) (w 0x125c3a547df8f72 0x1f8e38b86968fc3 0x1f4c3de84970e9d 0x1a7e321869e8fcb)) (q (w 0x1f863e487e10f71 0x19741a186410d39 0x1fa608e82fe8fcf 0x1a643f5c7050e05) (w 0x1c0c38286ec8fdb 0x1fbe27985128ddb 0x1c0e38187050d8d 0x17923f8c173099d))) (q (q (w 0x1c5430a47f38a3e 0x1c5c38a46458c8a 0x18543fbc6c30feb 0x1a323fdc4cf0ff3) (w 0x104c399468d8e2e 0x1b0433547fd8f8a 0x1ffe1ac819b0d4e 0x1414400c63f0db1)) (q (w 0x1fd63fa86fe9007 0x1baa402c7f30c2a 0x160c38a88078e2e 0xd6c1d848098c2a) (w 0x106c21083609017 0x1086321865e8837 0xa92406c1d50419 0xbf2407c0f70352)))) (q (q (q (w 0x1c7c30a481184aa 0x185432187209027 0x1d7232fc65f102b 0xa8a40bc33f0616) (w 0x5bc398481981be 0x121c3fd481b82e6 0x207e0d68518903b 0x19da410c2590011)) (q (w 0xad414446778e12 0x2096186833c9047 0x154a413c2790b99 0x15a4414c20900a6) (w 0x1fa2415c1cd0446 0x3940ad47e9860a 0x9b412d482d82da 0x6040c18792905f))) (q (q (w 0x20ce297858e9063 0x20d638787110d89 0x46a41bc42309c9 0x1b3436548398552) (w 0x1aba41ec69d1077 0xbac147483f8de2 0x210621784e485d7 0x1a0a358c6cd0d61)) (q (w 0x1c44347463d8c7a 0x22347c6570d07 0x1e04421c12b025a 0x1c6e38d8614908b) (w 0xd4a40ac8150d0d 0x6ac103484783ea 0x4cc00381309093 0x4ce20b83608263))))) (q (q (q (q (w 0x19fe34b87170cfd 0x196435cc7050d71 0x1ada426c4791097 0x1c5e37f86b78e2e) (w 0x3fa427c63d0cb1 0x72c10448518186 0x215610f835290a7 0x1b0a42bc1ab054d)) (q (w 0x1c4438748598d6e 0x1906320865c90b7 0x66c344870b0cc9 0x217610f819e8cbb) (w 0x19a412286350cf1 0x217e35183588c6b 0x18ee0cd863b0cd9 0x832336c5d70c31))) (q (q (w 0x7a417e4861809e 0x67a431c321069e 0x219e2ff88658b8e 0x21a617f805505f9) (w 0xd3a41ec83d0681 0x1a0c340486b844e 0x21b627985508d03 0x196a437c4bd0c31)) (q (w 0x186c3e0465b907e 0x18a43e048718c3e 0x200435d48738c46 0x21de13e819e90eb) (w 0xd4a43cc1f10bfe 0x18743a7487b845a 0x128c2e9887890fb 0xb4c0c7835106aa)))) (q (q (q (w 0xfc41e2836090f3 0x9bc150487f89c6 0x21fe20b887e9103 0x22060d5888110b9) (w 0x832441c1ab0a31 0x1f8c38a48858356 0xc7438ac6150682 0x221e0e9820c8fc7)) (q (w 0x88c2c881ef040d 0x147c28148898846 0x1f9e3f3815a9117 0xc02164c65d0591) (w 0x1eea430c1d310c2 0x9c406e488d89d6 0x22460e98208911f 0xe4c29d4893810e))) (q (q (w 0x1d8244ac5910b1e 0x1c7a44bc7850246 0x197c0ad471f8d9a 0x1ef431287d29133) (w 0x91c17e487390e6 0x94c151489b863e 0xe5c2c9489d81ea 0x18fc377489f8722)) (q (w 0x7ac0fc85529143 0x22961e685729147 0x229e1ae835f0875 0xec237bc7050ded) (w 0x22a61fb83f90786 0xbfa455c275065d 0x1c02456c26d04ea 0x1c24317470190b6)))))) (q (q (q (q (q (w 0x66c0008663115f 0x1bd638886f49163 0x3720a1c1430221 0xe64018446788ce) (w 0x18c431780009167 0x18c61c483768c5f 0xa3a45ac02507ed 0x22de11f82ed0d02)) (q (w 0x18c61fc863107e9 0x83410581e903b5 0xacc15a87529173 0x22f620f83609177) (w 0x1842321c6430d25 0x15c2aa46938b76 0x14c2aa48bf80aa 0x201c35648c180a2))) (q (q (w 0x18fe31f869a8d5b 0x1bba34dc1d50411 0x104c2c1463f8c7e 0x1a063408288900f) (w 0x230e2e885cf09ed 0x23162eb85d909ed 0x822372c6f10dc9 0x822463c1ef03ea)) (q (w 0x6c2464c1eb03e2 0xbba465c20d0046 0x1c4437148cd847e 0x233e27585468dc7) (w 0x13fa468c64305d9 0x108c26f48d38a3a 0x235e2ac861291ab 0x160246cc2b90f39)))) (q (q (q (w 0x1c1436b48db8ab2 0x1c1618a87588daf 0x8ca46ec46306c1 0x14ec2c648df833a) (w 0x238e24f836091c3 0x172a472c38b06c1 0x239e2fd860104f2 0x1e5a474c48f0bd1)) (q (w 0xb82475c79509d6 0x14e42fd48ed84da 0x23c60eb820c91df 0x211a099c41d0265) (w 0xfc2423c8a503f2 0x9d41a948f38846 0x22bc35148f586aa 0xd42351c3590002))) (q (q (w 0x22be417825b04de 0x8f611b823d1161 0x1382217c42f06c1 0xd7c25484e50796) (w 0x95418148f786b6 0x23ee190830091f3 0x23f61aa81f106a1 0x133a41ec83d0995)) (q (w 0x1b3437948ff8826 0x9542eb82a68de7 0x240e23485ac9203 0x55a31ac6350335) (w 0x9542db490581ce 0x242612482a2920f 0x242e30a87f50bd1 0x1fe4265490d8b76))))) (q (q (q (q (w 0xe4c1c48518921f 0x244e34782f09223 0x56a48ac123120a 0xcfa48bc28b109e) (w 0x15c248cc621063a 0x15642a0491b87a2 0x23ce25e88f2923b 0x133a48fc52f0b25)) (q (w 0xd42490c47910b2 0x1c7430a49238302 0x17f2492c6f10e3b 0x126c1b049278ba2) (w 0x14742c949298942 0x238e24c88e29257 0x246a217c429085d 0x24b62c9858d03ea))) (q (q (w 0x227c2c7856d06c1 0x9cc13e82fc925f 0x24ce09181569263 0x24d639181630e79) (w 0x2ac05380170065 0x15c02783f4926f 0x1bce37986ca9273 0x15f249dc2550b5d)) (q (w 0x1732290c521081e 0x24f62d685b704e6 0x1aba40ac8150515 0x197c0ab46af924a) (w 0x55c427828a927f 0x250603a8898909f 0x2136079884d02ad 0x133a4a1c1d911f1)))) (q (q (q (w 0x1c6430a49458802 0x25263878711128f 0x1bc44c494b8c1e 0x185438f86bc929b) (w 0x253e1b4871f88f2 0x4524a8c4b1121d 0x2524306495381be 0x1c3c388871892ab)) (q (w 0x1aa635483588e1f 0x1862388c0f30e3d 0x16142fd47198b9e 0x1bbe49286ee92af) (w 0x1b3435e49258afa 0x185438786128d7b 0x256632187208e1f 0xfc2343c6a10d0d))) (q (q (w 0x13224adc3f50042 0xb5c2ff44c98ff2 0x11e437886ba8ff3 0x257e211895a92bb) (w 0x184a4b0c18f06a1 0x1b2e36586cd0e26 0x1c4e1f8895b06ed 0x256e01380250549)) (q (w 0x1b624b1c37707e5 0x3cc0ab46d992ba 0x259628f84fe92bb 0xa9a4b3c0c70545) (w 0x16ba4b4c51b004a 0xdd24b5c5c70496 0xa2a4b6c3af0006 0x9c1ba496f81e6))))))) (q (q (q (q (q (q (w 0x25ce28989718a2a 0x144a4bac3710a35 0x9f417f49778a7a 0x25ee29785fa92f3) (w 0x1c4a4bec0f308ed 0x25fe1b08133074e 0x16c24c0c5390c01 0xd624c1c5c70496)) (q (w 0x1fd42f546a78d4e 0x1c0c2f247f58c2a 0x261621685908e07 0x13fc28281b50a59) (w 0x262624e85fe930f 0xeba4acc9590c29 0x262e2a8854f00b2 0x13324acc95905dd))) (q (q (w 0xd3a3fbc6150fee 0x118c272498d860a 0xc8c17f498f89c6 0x235625e88d49323) (w 0x16324c9c5d50c31 0x1d40ac49958a5e 0xa8c01182a0932f 0x266e16a85fe9333)) (q (w 0x220a447c0bf111d 0x175c48348838bb2 0x25ee2e8897a920f 0x1fc23f9c6230fe5) (w 0x12f44af47f18c5a 0x23fe31488fe92bf 0x20f21a2c3451101 0xd6c43f483d8c5a)))) (q (q (q (w 0x1f8e31087e290ff 0x231bc6370001 0x18cc00046398c72 0x18ce331819a8003) (w 0x66a331c6650335 0x19a40cd46658cce 0x66e335819a8ccf 0x18521acc6a506b1)) (q (w 0x1bc432546158e42 0x1936366864c8c97 0x194a328c6cd0ca1 0x1c2436846538d42) (w 0x19ae38486708cd3 0x2331c70b0cc5 0x1bf433240018dfa 0x19c637486b28ccb))) (q (q (w 0xd62333c6e90ccd 0x1b0431b43598dd2 0x1a8636086a68c6f 0x19f2330c6950cc1) (w 0x1a5431c467d8d2a 0x1a5631088248c73 0x24521a2c5d90689 0x21d427f46a582c2)) (q (w 0x122c24086a08d4f 0x7d429d85928d67 0xcd42f346c18ae2 0x216c37f857f0c1e) (w 0x1c744a386451142 0x1b46185833e8d9b 0x16ba374c3d10b21 0x1ffa378c449019a))))) (q (q (q (q (w 0x14943ff46fd8706 0x191434b47098a46 0x1bbe37785808e17 0x240a390c6370cf5) (w 0x117c2db482588ba 0x14c1d848758b5e 0x15c2440c3f707e2 0x240e2c6859303ea)) (q (w 0x56c07880ed0c71 0x267618d863a922b 0xd4a4cfc5c512f5 0x31c22449a18656) (w 0x250607389409347 0x138a4d2c1af0549 0x12e421589a7830e 0x26ae38583429353))) (q (q (w 0x14741a187ed0bd5 0x1fb62c8858d041e 0x5624d6c6390d69 0x7043ff49af80de) (w 0x26ce28482a09363 0x26324dac52f1259 0x1564377498d8552 0x26de32f89048ddf)) (q (w 0x18624dcc499133d 0xc141a949bb89a6 0xaa41a849bd841e 0x27062e88618937f) (w 0xfda385c70b067d 0xec4029800306ee 0x15f435683de9387 0x27160f785728d5b)))) (q (q (q (w 0x7c00449c78aaa 0x206611a88189393 0x11da4e5c6bd08ed 0x16e42cf49cd81ce) (w 0x27462ec8618939f 0x45a4e9c07502b5 0x197c4cb49d58062 0x15842af87fe93af)) (q (w 0xd54107858293b3 0x1bfc2f582a90bbe 0x276e37f85e50dd6 0x2776116832106a5) (w 0x25ca4efc0e71131 0x16e42ff49e18a5e 0x1c524f1c6110552 0x2f406d49e5861a))) (q (q (w 0x153a4f3c151029a 0x13224f4c98b078a 0x6dc2f349eb880a 0x15924f6c5290b06) (w 0x13cc49e45658dce 0x13cc2a746e78baa 0xee41da83de93df 0x27ce0c2835293e3)) (q (w 0x27d62c081e30c1d 0xe924fbc329033d 0xe961f183df007e 0x27e61df83b50a81) (w 0x132a4fdc63b0dc1 0x145241ac611106a 0x17324fec51b071a 0xf144c549ff84fa)))))) (q (q (q (q (q (w 0x972500c4f313de 0xc0c1808a0384de 0x281e0968300940b 0x10bc2714a0983b2) (w 0x283607389d29417 0x1842507c36908e9 0x17543f745e18bc2 0xb0c10c833c8fdf)) (q (w 0x18442e085bf13b2 0x157c2be4a118c26 0x240a50ac3ff1427 0xa8250bc35b0a62) (w 0x271250cc5d704aa 0x27162a7855507a2 0x71e3328673038d 0x97a339c2d5069d))) (q (q (w 0x286e15382a504da 0x287622080ed08f5 0xd8250fc5670a9d 0x14cc2894a218a6a) (w 0x144c1c589729447 0x129424e8360944b 0x28a616f8354944f 0x1f5a515c46911cd)) (q (w 0x239a3ebc4630796 0x1632516c35d0a6a 0xb7c3004a2f8ace 0x28ce186833e9463) (w 0x289251ac30d0681 0x972512c5d10a5e 0x28de17e83010192 0x28e61ae839311cd)))) (q (q (q (w 0x1dc03c86390d55 0xda450e83e3074a 0x18cc33581c49477 0x1c6c37b859e947b) (w 0xda427588d2947f 0x290e16885fe9483 0x2916192824705fd 0x28ba523c27d0b95)) (q (w 0x171c5214a2f885e 0x3dc4d24a438b9e 0x292612a82fe934b 0x292e2e3824f0b61) (w 0x1aec274880109fd 0x293e2e785fa949b 0xbf2528c0650141 0x1bc42d64a5383e2))) (q (q (w 0x2956190834e8de3 0x1c4a52bc56706c1 0x17fa52cc3f10716 0x198c33a4a5b8b92) (w 0x8bc2c8421d843a 0x9cc4bc46758ad2 0x297602883f492f3 0x18ea50fc3a7143d)) (q (w 0x140252fc2130432 0x56a292c5250346 0xb541a84a6181e6 0x1a8437c85c294c7) (w 0x23761e288dc8df3 0x1632532c5c50b59 0x106445e4a67878e 0x1b061e386c0917b))))) (q (q (q (q (w 0xd42534c26f04b5 0x29ae2e6882704fa 0x8b42c881f906a5 0x299e533890294db) (w 0x23821abc30506ad 0x96418146c18d82 0x70e0e1854694df 0x14624bac1af12e9)) (q (w 0x133a538c1af06e2 0xdb451147038e06 0x29ce1e683609447 0x133c2f5857b0685) (w 0x191441d87eb0d2e 0x160a2bdc8130e36 0x1bce20988ff0de6 0xbfa53ac36f07ed))) (q (q (w 0x39c0ad4a779042 0x29ee1c5888094f3 0x29f6121867d0d51 0xbc248bc0e5122d) (w 0xd2c3004a7f8c86 0x2a0e20b88e29503 0xd44523c469148d 0x1b2c2654a858bfe)) (q (w 0x17f423285ca8d97 0x2a262e98618950f 0x2a2e2e085bf13b1 0x160a1e4c3c900d5) (w 0x1802546c8a10a3a 0x13cc4bb4a8f8ba6 0x8c06380089523 0x2a560eb85529527)))) (q (q (q (w 0x1dea54bc1d30601 0x7541814a99858a 0x2a7627985549537 0x2a7e293852913b1) (w 0x18e231fc63f11b5 0xcfa550c125024e 0x1842551c2bd0632 0x2a9618c833f04d2)) (q (w 0x2a9e25c84b706c1 0x2aa618382bb067d 0x2aae180826f0605 0x16b2285c50b040d) (w 0x82a556c46508b6 0x75c02d4aaf8102 0x2ac6114820880b7 0x2ab2559c1d50601))) (q (q (w 0x88c1044ab589e6 0x231e463858e956f 0x83255cc45b0891 0x6c410645118a22) (w 0x144628885549577 0x1fc255ac5d51569 0x9c10647f190b2 0x2afe0ed8206957b)) (q (w 0x28be24c8a2f11c5 0x268a560c2290415 0x16d42ed49a388b6 0x93c17e4ac389ea) (w 0x15441e383ae958b 0x10942714ac78aaa 0x2b2e16c83509593 0x8ac4d04acd8652)))))))) (q (q (q (q (q (q (q (w 0x2b3e12c82fe9343 0xfd41fb83c511c9 0xca41a848e58c2e 0x2b4e19589f695a3) (w 0x2b560a680bd02a1 0x271e4f784f3138d 0x2b5e18080c905f9 0x67a56cc3d111c1)) (q (w 0x28ac2fd4adb85b2 0x2b7629c88e69457 0xcc256fc2231129 0x3140044ae184de) (w 0x16b4139825a95c7 0x15743074ae58b6e 0x2ba60e98a0495cf 0x18fe10d863f1469))) (q (q (w 0xbba575c1ab0549 0x8b452a46818d02 0x4323805c95db 0x7c010851a80bb) (w 0x2bbe2dd85e68c8f 0xfda380c7010c1d 0x107e20f8903071a 0xbb2481c3fb1255)) (q (w 0x4ca578c2370622 0x2bd62728af3896e 0xdda52bc89f14ad 0x7f40cf4af7871a) (w 0x2bee2ac860e95f3 0x168257ec26f04bd 0x14d42c64aff89d6 0x15441e385549603)))) (q (q (q (w 0x2c1620485829607 0x2c1e3c981710e55 0x2c262e78aad0de1 0x2c2e3c481230ec9) (w 0x1542586c4b10995 0x191c1044b0f8ad2 0x155418080570012 0x23bc2a881f503f2)) (q (w 0x9b40cf81d1161e 0x16bc06685ff105e 0x2c262e785ad1612 0x1bc240dc81b160d) (w 0x2c1e2e78b0906ba 0x12ea584c61d0af9 0x50626f84e50282 0x1852588c40507c1))) (q (q (w 0x1e32468c30d11a2 0x1dac3be878310f2 0x7ac0ed4b138e82 0x13c4e44b15840e) (w 0x7244e4c209040e 0x72418081c915ae 0x2c660e98008962f 0x2b5c4e44b1b8602)) (q (w 0x7240cf4b1d8602 0x2c8611189c8963f 0x2c8e2d78875104d 0x164c592c3cd0ae1) (w 0xc40894b278b1e 0xc0c0f582fe9653 0x2cb62ec851a9657 0x146a597c9fd06e9))))) (q (q (q (q (w 0xda43ca4b3189e6 0x2cd627985149667 0xbf259bc8c5158d 0x11742244b3984ea) (w 0x8340e688b89677 0x7244648300967b 0x2ce61368b38967f 0x2d0620384130f4d)) (q (w 0x164a5a1c1a90419 0x9b41534b45885e 0x2d2616d819e968f 0x1ea25a5c4b10eb9) (w 0x16ec3e647a98b76 0x1ce62dd8738969b 0x1dba5a7c5bb0f69 0x13ac3ba4b5186d2))) (q (q (w 0x464233811096a7 0x2d5618f835088cf 0x67c18f824d05f5 0x2b1a5abc201043e) (w 0x7542aa4b5983aa 0x2b0e2ea8ac296b7 0x2d762ea84f90a2d 0x2d7e190831f033d)) (q (w 0x2d861ad835d0975 0x13d25b1cb4b0f59 0x16d42d881d50baa 0x2d9656780cb15ae) (w 0x82a5b3cb3b0b69 0x2dae3238b69835a 0xd825b6c0810409 0x82a5b7c42b0862)))) (q (q (q (w 0x2b8c5b8c01d0046 0x185c15282a116e7 0x2dde0e68b0e96eb 0x17fc5bcc3970a71) (w 0xd744c04b7b8bfa 0x2df65bd85cb08ca 0x6dc13383b90df9 0x183c306857d03c6)) (q (w 0x10da37ec61d0afe 0x15417f443786be 0x2dfe139827d1262 0x2e060f781f5040d) (w 0x15fa5c1c4050999 0x169427b4b858a3e 0x2e260178112970f 0x2e2e1ae842f142d))) (q (q (w 0x8225c6c509040d 0x10bc26f4b8f80de 0x2e4e21983609723 0x249630e85591249) (w 0x17e45cac3970a79 0xe5c1c587ee972f 0xdd400284489733 0x2e76152825a9737)) (q (w 0x2e7e2b3853106c1 0xfd25d0c0570269 0x2e8e25e8425010a 0xa825d2c2d514a9) (w 0x200c38e4ba785aa 0x123c3a0480389d6 0xe4c29e4ba98f1a 0x2eb60fc88949757)))))) (q (q (q (q (q (w 0x1d225d7c2d5151d 0x1f025d8c487091e 0x2ec65d887530912 0x10e25d9c1cb0419) (w 0xa825dac35d06be 0x1bac2be4bb784e6 0x2eee02882069773 0xa9415080c504bd)) (q (w 0x2efe0d58894977b 0x2f060f581f9040e 0x20a25e1c3950061 0x2eec105482983ae) (w 0xd6c49488409777 0x17f42328a56978b 0x107a52bc601164e 0xec43ec441f86b6))) (q (q (w 0xb7c4b04bc786b6 0x11f43008bb09793 0xb7c19183509797 0x2f3e0ea8930979b) (w 0x46a5e8c0190061 0xe6c08d4bd381ae 0xf225eac53b072e 0x174451143c9809a)) (q (w 0x2b360c08acc9447 0x260a5e6c1811799 0x188451a49838ba6 0x236e30e88da946b) (w 0x235a349c61b0d25 0x174c4cd4bd78c3a 0x2f660e68ab69337 0x2e0a551c61b1545)))) (q (q (q (w 0xd7c43f4b838c52 0x18fe315863e90ff 0x2012472c46311c9 0x186c48648058c46) (w 0x25fe25e897e921b 0x27b24f5c62913d5 0x175454849ed8c46 0x2a963108aa49523)) (q (w 0x276a381c6250e05 0x186c36649db8c46 0x1fb631387ec8d9b 0x3ee07d800501f9) (w 0x285207ec6290a41 0x9645b245218c3a 0x21fe25e887e84b3 0x2ba2472c7d711c9))) (q (q (w 0x18844f24a15800e 0x234631088d093cb 0x1ea574c18b01f5 0x16ba5b2c0010c92) (w 0x286a5edc8750b9a 0x17e42c74bdd8352 0x1754279897097bf 0x13ac28049718fde)) (q (w 0x9c28681b097c3 0x1c94203875a8a1b 0x2f960f781da97c7 0x2f925f3c54b00b2) (w 0xd3a5f2c2071776 0xb340cf4be9859a 0x2fb6471899a97d7 0xa8a5f7cb611721))))) (q (q (q (q (w 0x231430c4bf181f2 0x15c61ad857097e7 0x82a5fac3690a05 0x2fe60378bf78342) (w 0x2bf25fdc3c3075d 0x74152829f0bae 0x23040454afd800a 0x15c62b8853a97fb)) (q (w 0x2f5a5ffc4d70c31 0x2dea600c6c510b6 0xa94601c5d30356 0x27f429e4c058ba6) (w 0xd8c44145158a2a 0x20943784c078a3a 0xa6614c86189813 0x17f2295c9fb0a55))) (q (q (w 0x22445a49fb84fa 0x17f413982a2916b 0x17645754c0b8ba6 0x303618a869295d7) (w 0x15ca607c24b0541 0x1f52608c5511606 0x21723eac7c70a3e 0x2cbc28d4c13859a)) (q (w 0x30560ea8b1c965f 0x81a60bc0c3025d 0x108c0ca4c19839a 0x2140524c1b884e) (w 0x2e961168ba4983b 0x2c8a60fc0c305fd 0x2c5c5f54c2184aa 0xd4a611c34b068e)))) (q (q (q (w 0x308e6118b5f10ba 0x1542612c299040d 0x6ac28a4c2783aa 0x91c0cf4c298bb2) (w 0x295610f8a549857 0xd3a616c5bb0fa1 0x30be18f889b03fe 0x4ba0f0c1e11479)) (q (w 0x28f656b830100ae 0x29625ffcbff0bfd 0x179a618c4bd09ba 0x47c31c4c338a3e) (w 0x175c2d84c358242 0x30e6040820c986f 0x95450c80230545 0x8c61582a29877))) (q (q (w 0x30fe52f86a8987b 0xa92620c4a909bd 0x1802621c01f003a 0xfca622c3930722) (w 0x91c2e5436f86de 0x13c4644c4784aa 0x2eea624c2fd0606 0x1bac2bf4c4b83e2)) (q (w 0x30440fa8550989b 0x15c62b88b26989f 0x1764628c1ab0541 0x186c4a4869298a7) (w 0x315e211859298ab 0x179262cc487121d 0x186c4ec8a9f0916 0x316e11f828a8917))))))) (q (q (q (q (q (q (w 0x249a62ecb39033d 0xb440cf4c5f9692 0x318e30b8b6a98c3 0xa82632c1c915ad) (w 0x48c3ae42498492 0x1eba634c15918cf 0x18943fb4c6b89d6 0x5e40bb872298db)) (q (w 0x52c024806a82ef 0x18943fd417982a2 0x7c0ed820898df 0x39c3a04c718006) (w 0x3cc073873e98e7 0x5a40b6873098eb 0x31e6079876a98ef 0xa3263dc61d0e39))) (q (q (w 0x5ac19f4c7d81e6 0xf4c2b94c7f8566 0x6cc134819a9903 0x314630b8c509907) (w 0x9f45bf8c1f0011 0x9e415082a30046 0xc2642c2730c2e 0x2be2643c395012a)) (q (w 0x24a2028c051008e 0x1c12d4af98972 0x322e0b5874a9913 0xd4a646c2b51355) (w 0x32460c88c8f844a 0x30da649c2dd033d 0x8ac1a94c3784aa 0x325e1b483e2992b)))) (q (q (q (w 0x2e0264cc19d05c9 0x7d40534c9b8356 0x12b43504c9d83f6 0x267618c899c993f) (w 0x2c72509c40b1425 0x297c37d4ca183f2 0x12bc25686a89947 0x9a465185c2994b)) (q (w 0x251624a89449947 0xa9264fc4af193d 0x165c5de4ca781ee 0x32ae12682fe9953) (w 0x32b615b82af0c75 0x183a624c1d31891 0x15fa657c57f0bbe 0x822303c5e70c0e))) (q (q (w 0x32ce4608cb183ae 0x150a448c07d1121 0x21c1044cb58dca 0x32e63238b2e996f) (w 0x32ee248849513b1 0x82a65ec0891171 0x33060448cbf8352 0x249a661c1270c5d)) (q (w 0x128c2ff4cc58a5e 0x15963328564998f 0x1c4a332cb9f0b21 0x32d463d4b9f8a96) (w 0x10d42c84cc98ab2 0x29fe53f86149997 0x154a666c1730e15 0x1392667c567074e))))) (q (q (q (q (w 0x139a668c4bd084a 0x12dc5b74cd38956 0x24a466ac4e509c2 0x86c5824cd79352) (w 0x16dc43a844899b3 0x33760eb855499b7 0x82a66fc9b9085d 0x9dc0bc4ce180de)) (q (w 0x33960d0820699c7 0x812673c423123d 0x33a603782058342 0x1a3c0ae4ceb851e) (w 0xb6c2ff4ced85e2 0x3bc3174cef8b8e 0x105e20b892899e3 0x2bc00783830d45))) (q (q (w 0x18441de803508b2 0x5640ab84cb099a 0x20ec386813d0276 0x1a4434686510c82) (w 0xc5409184b105de 0x8944f940358c3e 0x9bc136886a815f 0x82c1f7851a8277)) (q (w 0xe6c1ca85928707 0x46c06880fe877b 0x102c61f40d18232 0x19463138c8c88b3) (w 0x454088801b1165 0x6c2346c27504f6 0x35c14049f3803e 0x32365138600987f)))) (q (q (q (w 0x2d12679c12305dd 0x12642704cf58a6a 0x126c5b74cf79416 0x258267cc4e109c6) (w 0x188c619496185b2 0x14141c0852c99f7 0xf441b045058a02 0x33f62c8889f0a5b)) (q (w 0x18cc661c1251985 0x33c60758cf099ff 0xd4241bc4bd106d 0x238c2724d0185b6) (w 0x340e25b84b90266 0x138c27284b911c5 0x341e066825a9a0b 0x2b224d3c435134d))) (q (q (w 0x118c67e4d098322 0x16d40658b6699fb 0x342e16f8cc696cf 0x2cba666c62d1999) (w 0x7342a94d0d89e6 0x25ae2e9896a9a1f 0x34460f481f50aa5 0x16442c9856d1441)) (q (w 0x344c2168b929a27 0xa845dd8b72885b 0x2dd25b9c1ab15d6 0x2eec55f4b759776) (w 0x2e4e0d08502957f 0x10ce29884330b25 0xb5c29984a5151d 0x251c37185468a63)))))) (q (q (q (q (q (w 0x9bc13a82a08a8f 0x345e47184e09a2b 0xa7a67cc18d19f1 0x163a68cc26f0d1a) (w 0x79c02e4a5794ae 0x38407183c10072 0x24cc09e82f10c26 0x1084329864310b6)) (q (w 0x48c18a86cf0d8a 0x1762dd87668073 0x91209ec2b50ea9 0x1d453041e78e42) (w 0xc94193819e8783 0x1b160e48b268ca7 0x281a390c1a916e9 0x185c4074a0783a6))) (q (q (w 0xc0c0f58330901f 0x193c094433185fe 0x7bc18041298002 0x224105464f83f2) (w 0x34760d58b2e9a37 0x79a68fc20f17f1 0x2245b441e7816e 0x34861b183f296d3)) (q (w 0xac4691c2170685 0x213e079884e9a4b 0x292693c56b0aa5 0xaac31940a5805e) (w 0x1dc03c81289a53 0xc0457083029a57 0x34b659f8ae183aa 0x2c1a61cc1d51871)))) (q (q (q (w 0x20ca2d3c5a70b56 0x24822d5c1f903e2 0x24861b284850802 0x832697c1d11a4d) (w 0x2d7c4354d318112 0xe6e1cd80309a67 0x2d0439684050e6d 0x2d065bf819e8e5b)) (q (w 0x129a5bfc61d0f79 0x17fc2fe8463072e 0x34d6110820888c7 0x2a6439f4d378392) (w 0x23643a1473f9176 0x185c4cc48bb9176 0x2666167819e91b3 0x4ba54cc6170546))) (q (q (w 0xc7462a4d39809e 0x2a666158a989a77 0x34f60d082a90549 0x1dc269fc52f0c01) (w 0x185c4d24d4181e6 0x73e0e783009a87 0x35160018005025d 0x351e32781d10aa1)) (q (w 0x32920e7c327039d 0x9cc0cf4d49933a 0xc00281349a97 0x353e018811a9a9b) (w 0x2e861ea8ad51741 0x4426a8c0d90291 0xe1437c4d5381ae 0x355609580088df3))))) (q (q (q (q (w 0x185c15180f519b5 0x356662385fe9aaf 0x25625d0cba10299 0x185c65c4d5b847e) (w 0xb742e385fe9973 0x26162b389849abb 0x17fa6afc24f05fd 0x4f43b44d6184fa)) (q (w 0x121420087fa827b 0x163c0fc8b269ac7 0xcb40fb81489acb 0x16bc066882e865b) (w 0x359e30b882f8b5a 0x185c2d68d070b5d 0x35a60fc85509a0f 0x17f232ec65d0595))) (q (q (w 0xd6c5484d6b8b8e 0x35b621f86a29523 0x67a6b7c1670eb1 0x59c3ab4d7183d2) (w 0x35d609181589ae7 0x1e143c48c330f19 0x59c0b887249867 0x35e601181129aef)) (q (w 0x185c137827d0b5d 0x35f6079876e9af7 0x1e22565c31f1595 0x58c3af4d7f960a) (w 0x360e07a80089b03 0x361630b82a311b2 0x4ba64ac3211929 0x1d0a434c2ff10d2)))) (q (q (q (w 0x1cf26c3c17302da 0x1c926c4c16d02ce 0x5de0bb873d02f6 0x1da20bdc4c11761) (w 0x12c43b24d8b8962 0x363e1d8836e9b1b 0xd526c8cc1b0b21 0x5b43914d93830a)) (q (w 0x34545de4d9582e2 0x53423580da977b 0x744804d97828e 0x366e20287fa9b33) (w 0x1da24d0c1851341 0x1f4201ac78d006a 0x12c402e4d9d921a 0x1fcc3b04d9f9216))) (q (q (w 0x367c6c54da180ba 0x16ec3074d9f8996 0x36966ce87d29b47 0x1ff439b87390fe5) (w 0x30042654da78e76 0x1d9e3e687670962 0x97a3e6c51f0fe9 0x18145dc4c0184e6)) (q (w 0x147c40289eb0c8a 0xcac0cf4bb9880a 0x67a6d5cacd1b53 0x36be6bb8dad959a) (w 0x2df2484c0f51211 0x15645c24db18ba6 0x2bfa6d9c7350e6e 0x36d63e887cb185a))))))))) (q (q (q (q (q (q (q (q (w 0x2bea5a6c5591699 0x1f143e387c30b76 0x36de499875c95f7 0x25526dccd8d121d) (w 0x104c6c64dbb8ab2 0x1bfc48787fb1b4e 0x36362ee84870c8a 0x67a3fec7fd11b5)) (q (w 0x12c45f14dbd8642 0x1d3a6dfc90f0ff6 0x2f5c3d94dc18912 0x371624487409b87) (w 0x20126e3c4890e79 0xc408c4dc98b76 0x29c1ca80329b97 0xcac43d40a18142))) (q (q (w 0x21ee00b8c86872b 0x2e9a640c1fb1901 0x4b40e74ba78ba6 0x321e3158cd8839f) (w 0x302a66cc4bd1a11 0x7c57e4c0b85a2 0x3160628c1e95fb 0x2e12509c61d1425)) (q (w 0x9d468c4b858c46 0x33d61ae8cf4983f 0x1bca66bc17f19ad 0x12f468146f38c52) (w 0x28463158a109a07 0x24ea61dc5d71875 0x173c525493b8bae 0x251631289449497)))) (q (q (q (w 0x28e25b9c5d916e5 0x175c61043918722 0x30861668c2e9473 0x10b2377c61d0ddd) (w 0x226c0cf422f845e 0x10de1ae8436885b 0x1e9c3d187a90fe5 0x1f4c6da87c48f4f)) (q (w 0x226e2098da68f53 0x1d3c3e98c2d11d1 0x34260f7819e985f 0x1eea68cc3630739) (w 0x2a7c3074da78ab2 0x1fac42d84b30bca 0x1c6c4a38c55057e 0xafe2dd8315121a))) (q (q (w 0x48c3a488310ebd 0x57c44c815901ce 0x24ca418c8130c82 0xc543524db581ce) (w 0x373e1668b549b9b 0x12a214ac29505f9 0x1d1a254c4e5131e 0x5a43a34dd1891e)) (q (w 0x5a43924dd38e5e 0x375e0b087649bab 0x13926ecc1611265 0x5846ea4ddb9252) (w 0x126c5054dd5926a 0xda43d7449b89c2 0x12a26eec4791417 0x2e1253dc4e514f6))))) (q (q (q (q (w 0x102464b4ddf8ab2 0x29ee47b8a7a9bc3 0x1d326f1c1f91821 0x1bb43f94de5891e) (w 0x1c043f946ed970a 0x379e12980088e03 0x1bb62ac85bb0dd9 0x1fec6ce86ff1135)) (q (w 0x2ec4154815f0c8a 0x19143618d9e9b3b 0xaa40af8d9d030a 0x1efa0c2c2d31762) (w 0xaa40c28d9d921a 0x10b20c2c2d31762 0x226c3d9442d83aa 0x57c32287fb0dfe))) (q (q (w 0x37243dc4d9f9762 0x367c6f4c7bf0f7a 0x121c3c14deb9762 0x37be6c687ac9bdb) (w 0x37ae0af8deb1246 0x1fdc5d889231b15 0x1f4c39d84130ff6 0xd3c1128deb0f82)) (q (w 0x27443db818502be 0x4bc061829e830b 0xbf417f81ff03a6 0x37ae247874e9247) (w 0xd2c491cc2b1245 0x24343ea4df1843e 0x123c3a547d58fea 0x123c2dd87509be7)))) (q (q (q (w 0x1f546f9851f0bce 0xd3c1548df5985e 0x62432286ff1be2 0x248a6f8c185031e) (w 0x2e3a491c34f14aa 0xd2c5f588990392 0x37c43a980e71246 0x6140c7818902be)) (q (w 0x1e1424786ec9247 0x1e1c3a0878b0f12 0x37c618a8afa8ddb 0x37c45c28b4d1009) (w 0x377c6f94b4d9b42 0x24125a6cb4d1bca 0x2d345c2c74f1616 0x1bac37f870d0c82))) (q (q (w 0x1bb637686451026 0xaa432286ff1be9 0x2d36376820f069e 0x39c6efc123127d) (w 0x1d4c3c68df18ed2 0x6240af8923169a 0x3052491c185031e 0x2012216c42d043e)) (q (w 0x1ecc3d78b4d969e 0x1cf460687509beb 0x137c2558c0d891e 0x1bac386858307f6) (w 0x37de23e851f0c8a 0x1e046fa8df31bd6 0x67c0e68c249bd7 0x37ac1078be9069e)))))) (q (q (q (q (q (w 0x37c66f88752984b 0x248c2168781184a 0x6140c7818902be 0xafc3c1418593a2) (w 0x1efc3de87490ebe 0x16ec3b387be885b 0x36e43de4767900a 0x1c3457d8bb10ece)) (q (w 0x1bf42f347678c8a 0x16ec2ac84b3100a 0x1d7c3dd87df18aa 0x62c6c687bf0f7a) (w 0x1bfc3868afb0ece 0x2b4c0af86450dd6 0x362c3874767860a 0x1f3c2ac8ad30f82))) (q (q (w 0x1d9e18287670fa6 0x1f7e19081d51821 0x10b65d88d9f0859 0x25443df82bf0e91) (w 0x248e32286ff1b42 0x1d9425880390995 0x1e0449187bd0e9e 0x57c5d8842d011a)) (q (w 0xe40c58dee8073 0x1f7c3db8ad302be 0x6144e884f70ece 0x2ea42dd87008073) (w 0x1e2c3c487850ab2 0x36d4163442d8f0e 0x9a410a86630d12 0x20146d081b70e72)))) (q (q (q (w 0x190432286ff0faa 0x11cc4b242c79026 0x1cf43a8893309d6 0x1b5c1638de5091e) (w 0x11ce40986410e36 0x11cc3a78db50ec9 0x204c386864115f6 0x2d7c376842d0c8a)) (q (w 0x1e32216c3050666 0x1d4c0738b5f1bbe 0x1d2a216c42d0ed2 0x368416387c7057e) (w 0x1e046e886450dfe 0x1d3c58589b6857f 0x1e046f88deb057e 0xccc27b842d0fbe))) (q (q (w 0x63c0c88b73057f 0xd1c1a480390312 0xe60af8283030a 0x21aa0c2c2950c31) (w 0x1fec6ce429585a6 0x1fd428e859307f6 0xb1c4ef8752858f 0x67c0f7820900de)) (q (w 0x89c15482cd112a 0xa545d8815f10d6 0x2d7c14ac9d10072 0x10b62b88894858f) (w 0x36fc3868da30f7d 0x362c36544738c8a 0x17430745718f82 0x17632289510e1a))))) (q (q (q (q (w 0x1d243af86a50f05 0x155c10481bf00ba 0x17441887828cc7 0x155c0af866300de) (w 0xccc44a85570ae2 0x2ec41a4830502be 0x2b4c01c8295058e 0x360a02ec29513a2)) (q (w 0x82c5dd829f15fa 0x8242a586308cc7 0x14ec1ae84468d13 0xf9c0988593019e) (w 0x2427b80f50aaa 0x11cc3448203010e 0xc142b886630352 0xcbc13d842d0aae))) (q (q (w 0x33e4e8889503f2 0x18621dec3bd0061 0x6a41de8117053a 0x9ec067847d0cc6) (w 0x22540fc832f0276 0x274402e818b0302 0xa541a38349058e 0x61202ec03902be)) (q (w 0x21ac5f4819f0392 0x191a067cb5f044e 0x22c56f84f90bb2 0x2eec44481ef039a) (w 0x67c14c82070416 0x89c0c8886b17d2 0x164a0c2c03900ba 0x22c4798c1b15ee)))) (q (q (q (w 0x82c5dd854b15fa 0x227c5f74295840e 0x164c14ec53b06ba 0x2d3c30742c79836) (w 0x111e322870d0693 0x1da43a986a50f19 0x111e2ab81bf088e 0xb1c2238bfd0411)) (q (w 0x7e421682950352 0xd1c4e884f7112a 0x89c0678185060a 0x1740c4818f0322) (w 0x2fac1a840398072 0xd4a02ecb5f043e 0x174067c8f51b7a 0x5dc6c6405d8072))) (q (q (w 0x2ec411287b71bd2 0xd14166835082ef 0x24ca0c2c21f033e 0x204c3af87830c82) (w 0x360439842959b1a 0x1edc14a82c79aee 0xd441978c1f01be 0x87c0c2817705a6)) (q (w 0x362c46b4177844a 0x1c343ea87c10f9e 0x13dc2a886451b4a 0x2ec40f581f9060a) (w 0xaa416981eb1092 0x23d41a98355065e 0x27dc1a8417782ee 0x87c0bb8c13052b))))))) (q (q (q (q (q (q (w 0x23d46d48352888f 0xe402e8177088e 0x1f44255869282ef 0x111e23e8df709c2) (w 0x375c5a681610ec1 0xa0c11282bf126a 0x5dc0c28c1306a2 0x111c5d444738072)) (q (w 0x5dc2398df31292 0x304c1a88305041e 0x111e01c805d030a 0x1d4c39d8175057d) (w 0x5dc14184470ed2 0x6146098351044a 0xca442e41758072 0xe4609835102ea))) (q (q (w 0x296425088dc82eb 0xfec3d384e309ca 0x1bac37f89db160a 0x147c40286450e72) (w 0x111e0b1893e857f 0xafc3b287371616 0x13945e1811a857f 0x1ccc44b844688e7)) (q (w 0x11cc23e82bf0ec2 0x9ec60f80df01ee 0x87c112820f065e 0x5dc6d582d306a2) (w 0xb4c1a8805d030a 0x377a15fc03902ea 0x307c3b480df02c6 0x2c4c0cf873b0652)))) (q (q (q (w 0x4041698351057e 0xa0c112821f02ea 0x5dc26080390666 0x1f546d2417580ba) (w 0x25246068ba8857f 0xafc23e84e10956 0x19040b08db4888f 0x1d4c3c687691026)) (q (w 0x5dc0cf832b088e 0xaa41a988f500ba 0xe40ba835505a6 0x23d40cf405d93a2) (w 0xd4a0bbc22702eb 0x111e0bb822d1782 0xe6336803900ba 0x215202ec9510ead))) (q (q (w 0x375c3a744738656 0xd4c5dd8b148943 0x10b20c2c1850356 0x5843af4571975a) (w 0x1a26209872e8cc7 0xfd201ac0350f81 0x1b2e2a986938402 0xd3a376c1cd0411)) (q (w 0x1d9e1958701843e 0x67a37ec9d90df9 0xc5467947bf9342 0x1f7e1668ad08fab) (w 0x20c618281bf05d9 0x2f8244acded0f19 0x24cc3b048d78342 0xa840ff82fc91e7))))) (q (q (q (q (w 0x201c6d949239856 0x1ff43e148078a3e 0x226c3fd47c3900e 0x1e2a3fec71b0fd6) (w 0x1e2e3c487851b92 0x2bba44dc07d1961 0x1f9437f87510a3e 0xafc32284970fc2)) (q (w 0x8240f680a0892f 0x1e646e4879a8fc3 0x16ec3f947e58f2a 0x1bfc3a7874b0ea2) (w 0x2ec424b8645058a 0x13045d887e50982 0x348224bc66d0072 0xc1417d475187f6))) (q (q (w 0x34dc1078c2b0e2a 0x1f43d388931272 0x1ff46cd86ff07f6 0xe43f2864518de) (w 0x34c08b42fb83a6 0xddc1c5838f033e 0x1e9c0428d3707ee 0x366c37f82a907f6)) (q (w 0x191415f8c6f0ffa 0x125c17d800901ea 0x1ecc01c87e502e6 0x183a17dc66d090e) (w 0xc344f285bb0af2 0xc2438a438f8f8e 0x1a84354819b14be 0x103c1c7880508ae)))) (q (q (q (w 0x1c3416182bd0816 0x191415f8c6f121e 0xbec3f2878b02e6 0x5cc38a438f8072) (w 0x1794307870903ca 0x1c3415e84af095a 0x191415f8c550dfe 0xc343e88c2d0f8a)) (q (w 0x1e2c1c780390fca 0xbee336848705f6 0x9544a184f519b5 0x210c3ac438f8bae) (w 0x1c1c7449782ce 0x1e2e6f382fe871f 0xc0a3d3c17f028d 0x35ba3e3c1d504a6))) (q (q (w 0x5cc3c747d182e6 0x1ff60b987948fcb 0x22ce08a88b30221 0x28a24bc173092d) (w 0xbec3db40a3805e 0x24d6138814e85f7 0x24e624389510eb9 0x167c29180bb14f9)) (q (w 0x12b42dd85e50b42 0x1bdc37189f91546 0x251c48786970dfe 0x1ec432284eb0e36) (w 0x121c3d782e70506 0xc142dd894a9287 0x7642a88a090aae 0x1e443da89391286)))))) (q (q (q (q (q (w 0x76601c838f09ee 0x2ac21c7c05914b9 0x2d8c69d493980fa 0x1f1c00449438eba) (w 0x16842918a7c8f8f 0x16ec55184ad0bca 0xb9c141890f13f2 0x1bdc3f584eb015a)) (q (w 0x1b8c32286970e36 0x1ec424387af128e 0x76400487b50f8e 0x76633680390f22) (w 0x52a4a4c2c31a45 0xf1c47049518332 0x276e44083f106b6 0x1c224efc2c511d1))) (q (q (w 0x2a8c2f2860f03ca 0x12b42dd830d13ca 0x191438686ff0d2e 0x1e443fd890f0772) (w 0x1ed43c087af0072 0x2b7a504c48713ef 0x7645044a5d8ad2 0x2a5c3c541d98cda)) (q (w 0x259e06689668f17 0x250a504cb330f1d 0x13043c887b5108a 0x27dc0ec803905ce) (w 0x13c31841d9890e 0x19b40ec494380ae 0x32406585b683b3 0xf9e1f383ae93ef)))) (q (q (q (w 0x2ac253ec1730f21 0xe453e4a97810a 0x11046b641d983b2 0x2bee0ec87b695df) (w 0x30ea57ec01d1171 0x6a465e4a399472 0x2c4e0b58744960b 0x1e0258acb1f0419)) (q (w 0x28f42aa463f8c7e 0x1c9c64387789667 0x11a42d94b4d8ede 0x74c55d445d88ba) (w 0x2d3e2e78a368b67 0x372561cac30b61 0x376089811904ee 0x1ec245dc8bb0ed9))) (q (q (w 0x2f942c84bad9b86 0x186c30e87d29783 0x5bc0b287249787 0x2fae03a872e97cb) (w 0x1d225f7c79f1132 0x1e825fecd9518ee 0x5cc3cb47e58fca 0x1d22609c7bb181b)) (q (w 0x340260fc79302d6 0x26f45eb4c258652 0x30ee34f8a34937b 0x1d0a63bc1650eb9) (w 0x1cf2658c75902c2 0xc345d64d2182d6 0x26f446d4bad8f22 0x348e2e3897a937b))))) (q (q (q (q (w 0x243c666885b0bc1 0x29f43d645e1928e 0x1ba61e586e8999b 0x1ba21e5c3cb15b1) (w 0x67a56cc3c51a22 0x68c1464c25984a 0x6246824d3b856e 0x34860b28d209adb)) (q (w 0x1eca6b7cda70f79 0x16c26c0c79f080a 0x11cc0cf48af915e 0x6046c5cacd1b07) (w 0x1e4c0b2875e9b1b 0x8a42194d958fa2 0x366e15e86328867 0x32c26cec68f05e5))) (q (q (w 0x18843c84cb19a42 0x2c7e1278b1e9a43 0xbfa53bca0714ed 0x2aba58fc301163e) (w 0x1546aa4aaf835a 0x1e826cfc8111492 0x355453b4da18c3e 0x73c0cf4a77940e)) (q (w 0x83c1828b1c9aab 0x187c5bf4da3867e 0x1d410d87e696ff 0x368e6d183428fcf) (w 0x33a26d2c1730f81 0xd0c0ad828d041e 0x33a634f84210d0e 0x67c6158b390545)))) (q (q (q (w 0x2d0e00e8b429b4f 0x296a430cc4b10c1 0x31844764a5b85b6 0x13d42978cc518be) (w 0x67a476c56d0ace 0x3a436c4c4b8446 0x1d0c3b6879509fe 0x312c12586211412)) (q (w 0x89c27484a308fa 0x163427a851d12fe 0x238c4768591132a 0x127c2d885ad085e) (w 0x11d236cc5cf0946 0x188450487950d4e 0x159c28e8591044e 0x11f427a8a2f12fe))) (q (q (w 0x238c21784e9093e 0x15b462f8d208d4f 0x238c35389950a5e 0x1bc436c843d085e) (w 0x18843b646a78b9e 0x23b631087428db3 0x67a62fc6210f29 0x10bc471858d0ada)) (q (w 0x15b635385f30b8e 0x2a02353c42f09cd 0x219a540ccf50a6a 0x159c2c8822d0696) (w 0x1a9c2178a8106c2 0x8b468946a78b9e 0x173c43286f090cf 0x348e691819e9503)))))))) (q (q (q (q (q (q (q (w 0x10bc4338a8109ea 0x17ea353c56d0d4e 0x2c0429a81f510ca 0x344a432c5cf19ea) (w 0x171c0cf88678446 0x18843c74b01885e 0x31d421e847a9a27 0x318413682dd0b62)) (q (w 0x36a62e78c61833e 0x13fc36d86bd0446 0x13d42b3859106d2 0x1bc462f851d09d2) (w 0x2c044bd85fb0bfe 0x10bc2e7886506c2 0x15b446a86a71a26 0xebc4158da88adb))) (q (q (w 0x13a427f86db0d7a 0x34442c846a786d2 0x1af43538c610ad2 0x13a427a84ff0db6) (w 0x23b2353c3690b9e 0x3cc07386d905ae 0x2cfc5bb8bc08db3 0x1bc08e81a10446)) (q (w 0x20040ad81570a06 0x11ec35f86bb0842 0x9b421e819f0db2 0xda435385af0b5a) (w 0x1aee2e78d1318be 0x15a427a8b1d1acd 0xd1c2c88d09033e 0x1aec52d899b0696)))) (q (q (q (w 0xd7c26f84e702be 0x17fc2fd851d1372 0x126446a85cf0b8a 0x20a41d743478ada) (w 0x341c0f584f50aa6 0x13640cf89dd06a6 0x266c30c88d506be 0x17ec2c589b914b6)) (q (w 0x12642e2834712ae 0x1ed21a3c5cf0ada 0x5a4395434b8e32 0x1ed41a38d208adb) (w 0x171435385fe868f 0x1a9e2e784bb104a 0x1bc427a8ad91b51 0x171c1af85cf0bfe))) (q (q (w 0x2a0235dcad9033e 0x1aea36cc4f50446 0x1ba436c854f149a 0x1a9c1af83d1078a) (w 0x1a9e6898c5f06d2 0x17ec2c685c50a59 0x14bc353452d8b9e 0x2194553852d0a3a)) (q (w 0x1ed425e84d309a2 0x14b63da8719068e 0xe560cf81890729 0x14d42fd85c716c2) (w 0x1ed41a3852d0b9e 0x1aee2e78cee8d4f 0x13d42b489bb0b21 0x67c11689b9104a))))) (q (q (q (q (w 0x1ed429685cf0d76 0x8b43748361068e 0x14b435d86a7033e 0xd2a116c7b5068e) (w 0x8b61a3822d09a2 0x82a1a3c9f30411 0x14b60d88bbb0116 0x1d6c3a28dcd0efd)) (q (w 0x1e1435287608d4f 0xfec0378c968db3 0x15a427c89728db7 0x2d144718a5b033e) (w 0x20cc6738593079a 0x1ba667a85d10a5e 0x163c26c85f10c31 0x7bc1a783530b22))) (q (q (w 0x2d2469945f183d6 0x7c10485f118e2 0x34ca3a2c6e90362 0x17c40cf81db05b6) (w 0x17c63a28bbb040e 0x1d1621485851315 0x33b236cc6d90e95 0x6fc63a878118ce)) (q (w 0x185c26b85fe90cb 0x108c5cf8d9091db 0x26ee517860292af 0x1d743a38db50f01) (w 0x68428186dd0842 0x1474432806f0416 0x255c35389bb06d2 0xcbc13e88ed0db2)))) (q (q (q (w 0xc140af8189031e 0x1ba467a886b06aa 0x165c2f881d5037e 0xd1c10346a7845a) (w 0x1ba45a486a7068f 0xd1a353c22d0b2e 0x17c435386d9839a 0x17c611685970dd2)) (q (w 0x22c003825f17e1 0x29542f888c91886 0x63c113819f10d6 0x2ffa353c5970322) (w 0x1ba643586dd84fa 0x172c23488d50d4d 0x8b42cb85ff0dd2 0x24aa353c2d50ba6))) (q (q (w 0x27443d78501044e 0x137426b84770b3a 0x2e9c0d086a708fa 0x1f5446682350ee2) (w 0x196434186b90dae 0x36d418a80e70cae 0x8b4633875d0e8e 0x1e040af8189031e)) (q (w 0x67c18f80c48b3b 0xa8c5d38c3d01f2 0x174c16a8ba51856 0x31411385f0818b) (w 0x1eca062c18f0b3a 0x1a9e06285f18c3a 0x2cca374c6bb033d 0x7240fe486583aa)))))) (q (q (q (q (q (w 0x255e03c89ac9257 0xaa44ddc20f16e5 0x17fa4eec341067e 0x13e24f9c2d1176e) (w 0x2abc1038b2f039a 0x1f6c0ac4a2f8442 0x296e67e84e4949b 0x1bac26683bf0b01)) (q (w 0x24aa205c40b0d86 0x3062495c32700ca 0x10c31c4ad9843e 0x2c0626683e1194a) (w 0xfcc28d854d09f1 0xc00380f89667 0x114405c86a2973f 0x26540fa891e8d47))) (q (q (w 0x41c0588156932b 0x121c26440b181c2 0x197c0ae44c98c4a 0x1a7c3868a10976f) (w 0x188418686150c8a 0xce1cc80329423 0x2ffe0c6892909cd 0x2cca1f3c3c307cd)) (q (w 0x18ea599c20103fe 0x6a44064c5f83c6 0x1ade35b847698c3 0x34da32dc65b1bc1) (w 0x21c0044c7180fa 0x1d0a676cd3119cf 0x2d0c07c4cef82d2 0x344e1488c4899eb)))) (q (q (q (w 0x6a46f34d9190c2 0x2aea6d4c2a50546 0x6ac5964dab83aa 0x36d62dd88e89b67) (w 0x36e630b82cf0545 0x12f45ac8a0710c9 0x185c0d7896890cb 0x8fc091884e92d3)) (q (w 0x7c40fb80aa909f 0x2fde1148bf69b7b 0x36fe23d884b13a5 0x1fe26e1c3c5075d) (w 0x2f640cf47f98ba6 0x231e11188c697b3 0x1a4a6dfc0f31b7d 0x67a1c7c38f0762))) (q (q (w 0x17fc13a869383d6 0x373659c8a369b93 0x11da6e8c2dd0c05 0xe344404dd79096) (w 0x16c44628ac29bbf 0x1cfc45d4ac38b6a 0x1a0611f86808e7f 0xd1a45dc5d113c1)) (q (w 0xaa44d549e18b0e 0x37ae6db87809bd3 0xf0c4c54ded8cbe 0x88c58b4def8a9e) (w 0x168437b871a9be3 0x37d60ea8da29be7 0x144e4b983890a25 0x13fa6fbc1cd033d))))) (q (q (q (q (w 0x2a9c273436786ce 0x2ac017810f1bf3 0x6441aa40ab80ca 0x273624789cc821f) (w 0x67a6fdc4bd0f3d 0x219402988c91af6 0x12f42798a9d158e 0x22946f7486583aa)) (q (w 0x34d60e68d349bfb 0x24126ffc85d0415 0xcfc3f48e0182d6 0x1fa60b5869f0842) (w 0x2cfa701c6bd08f5 0x336a702c11d00de 0x9bc2d84e0793ee 0x382e30b8e0984fa))) (q (q (w 0xd3a6b4c1cd1ad1 0xc7c52a86171246 0x1f7e0c487de9247 0x63c3928a0d0e79) (w 0x23f2506c15f0322 0x275a47ec4bf031e 0xc8c0574e0d82c6 0x384621385909c1f)) (q (w 0x7541138b5f1639 0xccc6908df49c27 0x385e2c58b8c9c2b 0x3866040802d0151) (w 0xf4c0178aa717fd 0x126a1e9c0a70152 0xc0224dcbc5154e 0x9d44fd4bc58646)))) (q (q (q (w 0xc8410f8b1c93f7 0xb6c6b54b1d8392 0x156430e894a9ad7 0x386e06584489297) (w 0x93c6bd8e0705fd 0x7e40fa8c149af7 0x336066825c9c0f 0x18d270ec4130999)) (q (w 0xa241468265016a 0x84c34f8687067e 0x84e4d586150432 0x34c270fc2650c69) (w 0x32845934e21835a 0x60c24d4ca18b1e 0xde01b81288937 0x9641278b3b1585))) (q (q (w 0x16dc4fb84489c47 0x75427a4e2585fe 0x1b146504e2785fa 0x328616c886a8d8b) (w 0x1db2714c325033d 0xd6c6ef4b4d969a 0xf144e14ddf8c2e 0xfc24e1c6170e26)) (q (w 0x205c3c843f1878a 0x70445848179a42 0x564178803d001e 0x1a0c4098641127e) (w 0x1214354403d928e 0xffc35442f188fe 0x35c41a943ff8806 0x187c25887f68807))))))) (q (q (q (q (q (q (w 0x38ae10d87148963 0x340f1826b1161 0xd0c05881070372 0x1c3a006c15b0212) (w 0x16ec4aa40b1861a 0x84410b8d9a820f 0x217a084c341067e 0x23720dcc40d0822)) (q (w 0x9ae1fa83f70716 0x323c47a88c9033d 0x23f443b470f844a 0x13cc56348dd9792) (w 0x215e2ec88569793 0x67a6cdc1650ec9 0x2c740cf4e2d83e2 0x3419f4e2f848e))) (q (q (w 0x83403e8232801b 0x2f0c01c4e319776 0x2a1e5438a8e9c67 0x300a71acc2b0541) (w 0x34844a34e3784fa 0x38ee63b87909c73 0x1094042826b19a1 0x12f421284e3097a)) (q (w 0x1d8c0b287969c7b 0x39066a084789c7f 0x390e3c682b50ef9 0x205e3c08e3b102d) (w 0x39160cf831f12c1 0x1592723cd870f25 0x174469f4e49877e 0x392e0798c5a9a7f)))) (q (q (q (w 0x1f52726c1c9068d 0xb34491468f8d1e 0x248e2ea8b348fab 0x19fe62d867f1465) (w 0x11e423d844f0885 0x183c22b85c2966b 0x1914386830d0162 0xc2467f81589c9f)) (q (w 0x108407782ab0562 0x185444c89ab0e2a 0x18ca728c3331a42 0x55467882ef060e) (w 0x20546618d28860f 0x190c11e8307127e 0x8f61998d210c2a 0x3922183c3ad19b9))) (q (q (w 0x1e411e4cdd83ca 0x394418482b100ee 0x191434b83410686 0x2e22184c3331a42) (w 0x230c2a84b8982fe 0x34e60648d389a53 0x39261a8826d0805 0x33f21f3c05307cd)) (q (w 0x174c54347d78fae 0xd741cb8d58950f 0x9542e98a870a72 0x312c1034397848e) (w 0x21840cf4cfd848e 0x37ca6acc29b048e 0x10143774df389d6 0x1c846b88b429ca3))))) (q (q (q (q (w 0xa4e1498de7048e 0x1ee260fcd87183d 0xa4c544488d911a 0x26a40c38d168527) (w 0x74c67e49a9954e 0x2bfe57f87b099fb 0x253c3994d178f6a 0x37066e087bc9ca7)) (q (w 0x21ba149cd590525 0x1840504d598ba6 0xa441cb40618006 0x74c0438885041a) (w 0xe5e55b819e8143 0x28412381d3010e 0x17fc08884a68143 0x65c21b8c47111e))) (q (q (w 0x1eba088c2930ba6 0x38e421bc6f51a2e 0x10a447185ff0b72 0xef429a85910222) (w 0x88c4158a870c9e 0x6ac1488aed1642 0x24e467e8da71aaa 0x95411a85d303a6)) (q (w 0xc149824704a6 0x6ac5be40a18142 0x369c2e988611b22 0x91c12a85d303a6) (w 0x67a050c0a10526 0x38bc43181118faa 0xef41668c22877b 0x193e30b8c08877b)))) (q (q (q (w 0xb4c1aa82251aed 0x36e23eacd8902be 0x13d459148638496 0x8240d58291039a) (w 0x87c0ce86171bfe 0x2bb60d58c18950f 0x1f560af84730fa9 0x2c8643887b718b2)) (q (w 0x133c1fd85910e59 0x14742f587eb0d8e 0xaa404080211106 0x2d2a363c1ab16ea) (w 0x326c363808b1342 0x6ac6ff821f1776 0x33243d946c7833a 0xe0c3d8859109d2))) (q (q (w 0x326c3ea86c707d2 0x7340df819d1bfe 0x2dd4169817b040e 0xe0e0d58617043e) (w 0x35d2363c61f0cbd 0x12c2604c8c900de 0x31cc0c58729080e 0xd54604877f02b6)) (q (w 0x3026464806f043e 0x2c0439e818b17c5 0x39c078883f0d86 0x49438e86451ac6) (w 0x1d5c3ad815902b6 0x187c10f83551812 0x2c063b388c900de 0x11f408b839b175d)))))) (q (q (q (q (q (w 0x355c41a888f0536 0x2df427a85b90b8a 0x6542c888a31806 0x2141f483ed16c6) (w 0x81c0d5861f1602 0x7ac0fc88c90faa 0x1d9c1aa8721060a 0xef430b82d50ce6)) (q (w 0xe6e363821f033a 0x1d1a3b3c7671695 0xb4c3ea883594f2 0xe6c3638b210ece) (w 0x7bc5df82be8d8f 0x1bc6ff8209150e 0xaa4169817b0d8e 0x21c459083830ece))) (q (q (w 0x87c0ce839b0f6e 0x306c25f417b8f5a 0x5dc1138591021a 0x5ec30b8b7b1336) (w 0x92c27c8c288707 0x6ac62889f311e2 0x1ea21cdc2cd0c2e 0x1c6c45086f70f86)) (q (w 0x8940ff8c110e3a 0x13dc3db8873041e 0x9bc1258c0517d2 0x2bac11a813b04e6) (w 0x5ec30b82a50546 0x160a137c2cd0f5a 0x22843d9851f0d12 0x1edc43987af0e3a)))) (q (q (q (w 0x894113820f0f5a 0x2f2c5468c7a8d8f 0x2b345bf86171b82 0x2dfc3fb87fb1696) (w 0x1eb410787b30d12 0x57c1128227059a 0x1b0c586875c8d13 0x1d9e2438db70caa)) (q (w 0x57c3b3889500b9 0x1eb41de87b710e2 0x37c344834f0652 0x307202ec2cd04de) (w 0x2dec1c184bf0b0a 0x2e7c1af806d0c2e 0x43401984a7032a 0x27ec5bd899b0a6a))) (q (q (w 0x1c84137817b00ba 0xd3c13e86170652 0x12fa019c2cd0d12 0x434004839b010e) (w 0x89c124826f101e 0xcc0d5861716e6 0x1bcc616405d859a 0xdbc39687030e72)) (q (w 0x1edc5d8853d1756 0x1ca2036c51d0f5a 0x2284179877f1afe 0x133c36786c90c86) (w 0x2ccc0a7872d023a 0x129c1af88a700d6 0x266c231853308fa 0x14742a68b7f00da))))) (q (q (q (q (w 0x22e40df8883165a 0x2e7c67a8c43004a 0x1eb40bd83bd01f2 0x89c1078249068a) (w 0x92c1388273046a 0x9bc02e819518a2 0x185c5b9822502be 0xce16680330356)) (q (w 0x9f41a28b7b0d8d 0xcc0bb835506a2 0xce0bd8617059a 0xce019817b033d) (w 0x267c662849d05c1 0x1760ce822f0b8a 0x67a036c40907c5 0x128c547410d915a))) (q (q (w 0x191c59e417785ae 0x5ee0d58b2f0006 0x6560c8822506a9 0x9be1be83810af9) (w 0xbce0998a7512fd 0x250a1a2c8e30c01 0xe21b7c055110a 0x18641c0c6170ba6)) (q (w 0xa8c52a8c2a8707 0x19042c18b848737 0x161632288130dd6 0x2f0a344c68f1265) (w 0x1a22347c3831512 0x2e9c152823501be 0x35aa363c2d50ba6 0x1b262e986bb16f2)))) (q (q (q (w 0x1bce1668d1506a1 0x1c862e988710701 0x1eaa396c8710071 0xe0a39cc0390c36) (w 0x20644ac47679b42 0x167439c47a9927e 0x1d9c347822706aa 0xb5439c43838706)) (q (w 0xa6444443838706 0xe443882cd033e 0x1c8430c403985aa 0x159c5f6829c8533) (w 0xa76211859118ae 0x9f414e8a890859 0x6242c881f9033e 0xd545b982990846))) (q (q (w 0x89c1c1803910d6 0x37ec01942998d1e 0xe0214cc299053b 0x1862166c5d310e6) (w 0xb3614c82cd077a 0xa4c1508c21033d 0x174c16a8a550736 0x37ec14c8e330703)) (q (w 0xa4c15242cd859a 0x2e9408886188527 0x44616682990ba6 0xa661668d330531) (w 0x44416680390e71 0x366201cc29d0532 0x7ac0864111803e 0xcfc3c8410d91f2)))))))))) (q (q (q (q (q (q (w 0x292214ccd21149a 0x9542eb82a3021a 0x1e546f9879a821b 0x1fca14ecd210f2e) (w 0x121c26542cd890e 0x3c409b80368707 0x1d44e9808f0166 0xa4c1504037932e)) (q (w 0x1adc34b408f8ba6 0x1d640b1872a826f 0x314690429397ca 0xe6e1678908818b) (w 0x34821dec6211465 0x18a470e459d9692 0x1ade1c98dde8d1f 0x27ca0ecc62503b1))) (q (q (w 0x186c6da47218ba6 0x102e314840a8e73 0x38f23acc6171af5 0x189c4a44767831a) (w 0x1e6e7038c268c4f 0x2e123e1c5d3169d 0xd6c1e544a18942 0x1f5631587e68797)) (q (w 0x19fa353c6a71a41 0x17640bd467f8c42 0xdbe027836e82f7 0x36ea3f3cbc3185d) (w 0x18ac4ee48198c3a 0x117622e8e248c57 0xd22314c6291771 0x18b42bd43498c36)))) (q (q (q (w 0x181e31186068af7 0x201a2f0c62d0bc1 0x186c15f462d8c4a 0xccc6908340857f) (w 0x21c62ce8bc2900f 0x762439c5cf1ad5 0x188c3e641d98bba 0x1f360b787d48c47)) (q (w 0x2c2083c61b020d 0xc1b740b18c42 0x1886211874486df 0xbca3a2c2210fc1) (w 0x5fc1e942f3897a 0x2ae0bf80aa87a7 0x298215fc5dd057d 0x11ea3eac1290076))) (q (q (w 0x14bc52b447b86c6 0x247c02e8b248fc3 0xda46df405d9066 0xec00881e69107) (w 0x257463e896f062e 0x1084343833f14c2 0x83c67043178d3e 0x1f6453983f49113)) (q (w 0x223e1898ae68fb3 0x1cba396c0330e59 0x57c01c87471282 0x23c63968191031e) (w 0x23c430dc61b0f6d 0x1bb603786ec91e3 0xe2484ca0b07c5 0x23241a9494197d6))))) (q (q (q (q (w 0x123c3114943843e 0x267e4a181749293 0x23c44a0806f0e1d 0x111e47884468e1f) (w 0x2506478832110a9 0x67a4eec1630eb9 0x25064788dcf1282 0x360a4f9cde10f5d)) (q (w 0x1f7e478872d0fbe 0x27ce39789f30f65 0x67a4fdc71d107e 0x6140d586f315b2) (w 0x1c3c478803913f6 0x111c5e186171282 0xafc2ac8de4830b 0x13dc3db8d690692))) (q (q (w 0x2f0c4a3885b060a 0xebc1ad8936857f 0x2f6c27a88a307ce 0x204c32084a1057e) (w 0x81c03e81ab0522 0xaa416981eb1286 0x1f7c47a832f03ee 0xf5c1128c8f032a)) (q (w 0x2f0c39686170072 0x23c40c28941088e 0xafe6338780830b 0x61622381851c65) (w 0x38dc37942d39512 0xd2630e8764865f 0x7c42e9832f033d 0x61453182d506aa)))) (q (q (q (w 0x1ccc44b8e0c865f 0x6442f8894f0ec2 0xcbc23e80390312 0x1cf47068722888f) (w 0x17c42238c6701ce 0x6240c8818510f2 0x2832223c039065e 0x204c3d486410246)) (q (w 0x61416a85d30072 0x1c04182818902be 0xb542f886c9033e 0x23ca250c32f030a) (w 0x190440080df17ea 0x204c38e82a30342 0x174c6d882730e42 0x14744cd80390be2))) (q (q (w 0x12840c282d5151e 0x111c197818902be 0xc5618a87a8888f 0x1d4639865b13a5) (w 0xe422387290f0a 0x6440af818510f2 0x2c2c18a4447865e 0x174c22387650f12)) (q (w 0x57c2f8818505aa 0x1b1a18ac32f0312 0x1d943c484478356 0xcbc0c4815f030a) (w 0x135c4e044a1862a 0x17c42c2851d175e 0x6240af818510f2 0xcbc0c282d51376)))))) (q (q (q (q (q (w 0xe42508409062a 0x1c9422387288943 0x57c0c283150942 0xc5619781890322) (w 0x612197c1ab011d 0xc5618a83818702 0xc54019c03305a5 0xc56357890885a7)) (q (w 0x266a223c5ab0fc1 0x164426e842f0b8a 0x4ec12f819f03f2 0xd541c0886b0066) (w 0x61416a82d3044e 0x654045800717e2 0xcc43c803907ae 0x61416a85d31886))) (q (q (w 0xb5411383548073 0xb4a12fc2d3030a 0xe455b4381844e 0xe0433981eb05a6) (w 0x1b740cf4039830a 0xe04339803304be 0xe40c282d50ba6 0x362433187488067)) (q (w 0x6165bb819e8073 0x1e6c5e48c8917b5 0x6140cf8c29039a 0x2fec2a9425f89e6) (w 0x73441582230b22 0x15cc4c542d38ad2 0xe06627820885ab 0x52c65844a19182)))) (q (q (q (w 0x22fc18044dd82be 0x1240a84573958e 0x52a024c1350262 0xb143c64131865a) (w 0x604239432d8e82 0x196e0e68bc88b0b 0x1e02331c6d9033d 0x22fc09a467398d2)) (q (w 0x12862508ac68d5f 0x13c09a46c7839a 0x1b765d988b88d93 0x37fa379c9f70d91) (w 0x1c045470180de 0x4c406d870f800a 0x1bc0e4820c81b7 0x1d9638a87908e5b))) (q (q (w 0x1daa3efcda50f39 0xad43e947e19c86 0xbf2415c7790f32 0x34da43cc3210806) (w 0x21e424b881b0102 0x173244bcb2b02be 0x1424300446588ca 0x23ce0af847291e3)) (q (w 0x1cba49bc2b50779 0x250603a86ed0442 0xd1a4cdc2211135 0x119a2a4c5910a92) (w 0x9644344467832e 0x82a434c24f063e 0x1d5a4ddc01b002e 0x52a4fdc30d063a))))) (q (q (q (q (w 0x33b410640498092 0x2ff456682c69417 0x153c6848554941b 0x27a64f484e69467) (w 0xb3c1cd880f0011 0x3cc3ba4a498c2e 0x295e5138a30949b 0x2c1a531c4f31465)) (q (w 0x2e4a4b5c5c712d6 0x173c6ae4a738a3a 0x11dc4258dea94eb 0x25f45a88a4c9097) (w 0x38c223ac47708ea 0x253c3c7497d83ae 0x329253ccd210f2a 0x100626584cf0802))) (q (q (w 0x184c55281e50c65 0xd061a0833f036e 0xbb402081df038d 0x10c44d441c785de) (w 0xb452849a99a0a 0xb5c6634a518102 0x173c4774a878ba6 0xe4c2c58538951b)) (q (w 0x1e7c1848780954b 0x2c2256cc7710f22 0x190401b4ae78ab2 0x1c7440987150c96) (w 0x14740158d18806f 0x20fc643809100da 0x86c20488a10c96 0xc0469c82fc8057)))) (q (q (w 0x14e0298dc28123 0x1cf2015c02b0e51 0x31cc34f87430da2 0x348449f861501ce) (w 0x2592325c2bf1962 0x1ebc3db86d186d2 0x1dbc4cb87269603 0x24fc40980f30c82)) (q (w 0x316c4c688cc9617 0x196431e86570d06 0x1d1c1598790919b 0x1db40b78726931b) (w 0x1e440b7872e961b 0x2c96010820a9643 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(6,435608955239042172246866945141269950808074),(21,4739202393216782223704139282840364512258031630),(25,1581239),(26,74961665795207331362258976),(27,316936831488327972468616855569),(28,123155772538913),(30,2596413366571885129873384928395282),(36,66497856892333821558685842),(40,8707709978488712847499),(41,121509860958351),(45,8670879526440144044171),(46,5050921703014773378821449644900497),(48,53199119357152700186869899),(54,12322933991431280402446),(71,1121499123901980838),(72,846779545692635279),(80,1121499123834839179),(81,62871558931738411075223692),(82,62871559003796005113151628),(85,557135888647129120346935074961),(87,106115489833105),(88,59379802447931),(98,1121528813467213953),(102,1089987120515678387),(103,106115422879904),(104,534845714274322056791045767302),(109,2453370565517033076059532979362225556053688463),(110,534854175943384603354314457224),(125,12215058583),(126,13577312604388663763017),(131,66528171884636),(132,960738189273935717818408632337),(134,1094477526070411414),(135,1013416031379914897),(136,1094477526070321287),(148,2139948428184489377798),(152,544751652587908354480348020884),(153,123709286916303),(155,176477522509846),(157,132504104640691),(158,9150404801458388541468),(160,68010268680585699823026331),(161,467996951341241270804879163528),(186,106114684649632),(187,1121523865665069209),(188,544755279439118145865691332752),(189,8523413688831779987629),(194,132506923581620),(202,123708011643025),(205,222104838832168),(220,1747449987371507729),(225,13355924648406880313355),(227,777458383419313630123598946344),(231,102815948316811),(236,8486502173637977514081),(240,2250764014361141116938),(243,34456525915544701768908806),(258,96768432914471),(265,2596430713750923623050349996458016),(270,4132304886632550826000),(278,1121528813466951794),(279,1121528812594897041),(286,1318502717786347765770225310580742),(292,9076626847213997572243),(300,1099011912359174291),(303,74962477708695191502307508),(309,8191349783555661750414),(311,13577380161132188737607),(329,105563586428961),(330,869295894696296605),(332,7083819971070583324686),(334,73148646198845036336513074),(351,12483526683),(355,123155772473377),(356,36269877760486248263516184),(358,13872496542763753201761),(361,132506923417773),(362,8855495625551656878252),(373,93693927983656080322551830),(376,224306882355276),(377,71032878418059848691335303),(381,614090803521227667738425557089),(387,129207784562827),(388,2914878330061172637728),(394,1035898288408748046),(395,8782600305488014547905616107798557),(406,9150422813657874776121),(407,1121523313359126711),(408,7084391996402779259034),(416,960756330244811201601631387680),(418,9187586561774139834552),(419,126456052449450),(420,131951865372700),(421,16711925874),(427,869295894964731965),(428,220457719136328),(435,1612345848116297801),(439,999912929011916939),(448,1080993118353178766),(449,12987084355170791555104),(455,70730351738687069399425195),(456,1121531563387527369),(458,1085491218207899805),(459,132503232135310),(461,1107986125795041427),(466,100957481266335730660638790),(478,1441187618846343200),(480,1288072927828508689),(484,111611974123661),(485,1117025214175879373),(489,586851588373261827712784408718),(499,14027415695),(504,8191349778607792300230),(511,1837530776011939919),(512,123323420685034151867965472),(513,869298094256513184),(517,15200626076826045120544),(523,1013429227197423769),(525,116562259992721),(527,8892384607900492439694),(528,3547423),(534,9150670556728430821548),(535,132506252378321),(537,132506654941329),(539,15385674557241886146610),(547,75264709154589447699234992),(556,279803768429039432424491483185),(558,74357904041854541525115058),(561,75264709168096400438132888),(562,136355885293748),(563,37222278560237887437003879249375002760),(569,106114483224733),(570,12618608887593540714578),(573,188029843685398),(581,930967483828802901044206403624),(587,7084391982655930638369),(589,1085491220153868441),(592,1080993118353473706),(596,74961702850853658038632600),(600,53331682918429),(612,66526963794000),(622,66498004475290311619412001),(642,891425031574052344718489354278),(645,1112517216568737962),(646,128106460790951),(648,8671010157221442306190),(649,9076843046387410673870),(650,9150693078025170075814),(656,1657386792259280973),(658,13208413748962376736809),(661,36271648864101102147436584),(662,8486430115497002532998),(664,1121523314298642585),(675,576519582752784426),(676,72846451637448774090408112),(690,33853944816841031007174696),(694,864770297587572761),(696,9150670556728430928048),(697,8670987641421590651050),(701,36574175444400737622622240),(706,106114483200153),(718,136901614207105),(723,9187573052623585460403),(725,1121528813870096557),(729,8486344547101800751238),(752,4464548965583463874592),(760,1966209),(771,931042135182631542382517485616),(778,3539072),(781,2031745),(784,8892389117548709028049),(785,544997684231733304),(787,11806461178465904492561),(788,4464621029226963468367),(789,96722588789153246367678496),(790,7464521016090145353291259355865136),(791,213856219643910),(792,8486502186836680622214),(793,213308745809960),(794,34456525915544702910005266),(795,222652312666118),(796,224851335921670),(797,224853617901608),(798,3449143),(799,56219220058170059938594833),(800,3514655),(801,3547451),(802,3383424),(803,1108012517093924999),(805,864793393506746424),(806,3514649),(807,1099011914909606109),(808,544971292731113504),(809,12685107357),(810,3383583),(813,8966176092742693003402),(814,36270136028414079079350296),(815,2351232),(816,3350817),(817,1058472368484548784),(818,72846451650961772264423600),(819,220455571390504),(820,3187043),(821,3186987),(822,16309272759),(824,3285329),(825,1288131758478589966),(826,1085496716772614289),(827,3186995),(830,3350835),(831,34759015656393339046199318),(832,34758831188952601950732314),(833,3416379),(835,3547447),(836,265739867953274902),(838,57128423450335020332531856),(839,12987016787981905428497),(841,12685050027),(842,1441187618846343216),(845,129205167063182),(847,3547457),(848,222656742391880),(849,28110587807869520008265734),(850,270248416054059033),(851,136904298471553),(852,224306009833544),(854,316946806196426601916638249030),(855,1058470169729523858),(856,3514703),(857,222659225526348),(859,1112517766459023561),(860,3449175),(861,1121529912375124149),(862,3514711),(864,74962293200719307437859016),(866,1085496168627527856),(867,1080993118353473709),(868,102264984453263),(869,71335294326891245175652529),(870,4464634545524142047297),(872,13208413754460270772303),(875,3449191),(876,1058472368484516013),(877,1504317184104259663),(878,1053944578997272718),(881,3416427),(882,3481963),(883,9150679564477508780242),(884,1121529912375124140),(886,129204428840975),(887,62129588273200),(888,1108019665061036244),(889,9076892583231847882895),(890,3416435),(891,3449203),(892,297140974715045566830726447156),(894,517290344560671890502310452308502714417192),(896,106114953035791),(897,36574286156395326617550880),(898,864776894657568827),(900,36573880323514957748928556),(901,576496490458316832),(903,113259563843727),(904,70374650331191),(905,8486502187386772472008),(906,576496490458251296),(907,3088727),(908,16712098014),(909,3440768),(910,3473536),(911,70374650331158),(912,1121515066753458342),(918,102815948390415),(924,1693419988062765081),(927,1116998272919207993),(930,6383294109016499798150),(936,932356183070220359),(940,1094498969231777973),(946,864761501226237984),(947,123708950913169),(965,846779546565034118),(973,129207784399021),(979,56825306493165181198278796),(980,609122116668194192911713435674),(991,106114952962193),(993,9187591041181961060522),(995,8670811988389457379462),(998,4169319980766807113745),(1000,105563586043937),(1002,708119233924907908056433704966),(1003,132505983983792),(1004,8744756606617729450126),(1005,2629919),(1006,176473763954710),(1007,1117015865776078881),(1008,9150449853955188408377),(1009,35737349390365),(1010,1008919579114192929),(1011,113648177718838763780440120),(1012,130873119857278282312908825),(1013,3449209),(1014,596758433233301074223644999712),(1015,1094503917638443206),(1016,1544788004408262721),(1017,13872496542763753201752),(1018,576527279736946744),(1019,576514084792041504),(1020,1121530462130856089),(1021,576514084523606048),(1022,1035933474257379361),(1023,3099395317540793450536),(1024,3481959),(1025,4722884455657577693222),(1026,544999334170386520),(1027,1441187618913386528),(1028,576522881690370096),(1029,128656485195914),(1030,129205166981262),(1031,1004403884255551623),(1032,1094478076094898346),(1033,3506304),(1034,576491542320398358),(1035,1441257446358351928),(1036,63779258589276),(1037,123158188392481),(1038,576527279267119136),(1039,1108013067185733767),(1040,1094477525801844870),(1041,11437526296992653131814),(1042,1108019114164330709),(1043,136355885252793),(1044,129758144102539),(1045,9150666030035837517881),(1046,1288082823433101326),(1047,74357941011906631254352054),(1048,1414234198319259698),(1049,1121528814205984944),(1050,157240363581454),(1051,1085491219751624864),(1052,7969714099905478328377),(1053,3514721),(1054,29319845722916825407553568),(1055,3481935),(1056,8892344075504450085024),(1057,102814874558598),(1058,86322065752122),(1059,1080994216724144288),(1060,127005875372202),(1061,6862891405345837809686),(1062,396355253806825498),(1063,4243016880121228558365),(1064,100065961238662),(1065,96768634241163),(1066,106115489964192),(1067,127005875388566),(1068,2892119),(1069,3416445),(1070,12953485489),(1071,213310893555784),(1072,102815948390539),(1073,8966122023157207605398),(1074,8966176092743968481467),(1075,1121528812595183789),(1076,9003105588795135139996),(1077,132504104698040),(1078,1094504467595583658),(1079,16510623951),(1080,131953811882113),(1081,1121529913448865973),(1082,1108019114164265138),(1083,16443220140),(1084,7121285484550198501536),(1085,14026924169),(1086,131951596937240),(1087,1013423729370775712),(1088,8634076139976448901318),(1089,3800398617788012560401),(1090,127005875323022),(1091,102815478431883),(1092,11140472847),(1093,13208413754460270542886),(1094,8634112177563386011744),(1095,14020102020550418194477),(1096,102816149545099),(1097,113812004274315),(1098,1117015865373171770),(1099,67706745791448602228039713),(1100,70370891841550),(1101,129204428611723),(1102,9076640358562769608851),(1103,132505715417264),(1104,3481969),(1105,129206173802669),(1106,131957301846188),(1107,1080987070167130256),(1108,8634076139426088599690),(1109,851282596570955932),(1110,102816753819802),(1111,4990076950687474233261849843073170),(1112,1918659564040838266886),(1113,55616491349509745386061958),(1114,999913480378310791),(1115,34758831188952051322503190),(1116,1053944578527314058),(1117,9187564043226314293448),(1118,132505379938511),(1119,129207784136843),(1120,129207784038539),(1121,16712130787),(1122,16577749175),(1123,132506721820814),(1124,12684992654),(1125,1035927981263085710),(1126,710635919714376543991970873366),(1127,13355960682153647882282),(1128,35738087735338),(1129,1612416766616289350),(1130,1085491220020134095),(1131,13208620921142909927527),(1132,1004403884255756423),(1133,1657386792460615728),(1134,616568194572610022085567643801),(1135,1080969475833340048),(1136,9150670557827942711496),(1137,136904298930380),(1138,1112510618559701134),(1139,9187586567272167833812),(1140,13872528070710124806169),(1141,8634112159971199967296),(1142,9187577550726460014753),(1143,75264709168105197135397064),(1144,75264709109551254214213799),(1145,106114483200033),(1146,106115020226720),(1147,9150598492535645274264),(1148,1094477526070542490),(1149,869297544030929050),(1150,8228175704512919871641),(1151,12987016787981636993041),(1152,1094477526070509718),(1153,132502963167313),(1154,157232310468633),(1155,1094498968359362743),(1156,1504328724748296206),(1157,576527280542253112),(1158,66528171720760),(1159,576514084792107040),(1160,1108012515953549478),(1161,1292566082363932698),(1162,1842129479904903178),(1163,2066283061724913541134),(1164,1441187618644819997),(1165,130307833176236),(1166,1630365194696540234),(1167,1121528813870252208),(1168,4722803375469108658198),(1169,1094503917638443174),(1170,62129588469840),(1171,1121530463204991160),(1172,123709622419609),(1173,8707705472689861009553),(1174,1085496168627806416),(1175,8892375597952793968813),(1176,134702725243050),(1177,1288061931168702486),(1178,66497856869826268782346380),(1179,11806461178467112640544),(1180,132502560841867),(1181,1099011914909311159),(1182,9150693079674101858514),(1183,70370891874326),(1184,129204226744335),(1185,106114483224718),(1186,12987052816778052313120),(1187,3408000),(1188,544997684231471129),(1189,63779258589244),(1190,78623671582742),(1191,576517383058481174),(1192,4543804502870635766708869174296720),(1193,7969822190145161560087),(1194,70376529690716),(1195,1526763705595977738),(1196,576493741612089370),(1197,1107994922089635975),(1198,157233854021658),(1199,1085491219147604103),(1200,1013416031648391321),(1201,69520909405732027682111622),(1202,13208413754460270772294),(1203,1108001519159402643),(1204,8523413698177427456135),(1205,1121529913650462901),(1206,927853687049093319),(1207,170428060852274),(1208,8966176093294126809288),(1209,9076843046387410649288),(1210,9076838540037728952455),(1211,74962477695182193261347014),(1212,134702725243034),(1213,1121530463808970968),(1214,8855495606857677193355),(1215,8671005666267071373512),(1216,75264709150085300128121016),(1217,1121529911972389045),(1218,1085496716571312273),(1219,891425031574052344718489616454),(1220,9187586568370404130969),(1221,1062978719843991756),(1222,105563317280823),(1223,1013431976244936864),(1224,869297544366366874),(1225,16309346526),(1226,1121528813870252205),(1227,1288072926284955665),(1228,101717107900569),(1229,129204227285131),(1230,224854490456104),(1231,106114684551310),(1232,106114483200145),(1233,14564352151),(1234,9076838516946373910663),(1235,8892344075504718160017),(1236,9187491980680044454033),(1237,576496490189815840),(1238,186368428949510),(1239,157239759601690),(1240,264944558653512676857186967592),(1241,74357535129494363737350322),(1242,9187564044875917402320),(1243,70370891874329),(1244,9187573055923462873301),(1245,11812282503),(1246,940945658153457405329261953104),(1247,106115489857593),(1248,16711999710),(1249,74659803473379271898685640),(1250,1080993118353596618),(1251,8966198612941531087050),(1252,96768433021074),(1253,235851150409750),(1254,188024609194009),(1255,1666466560019808338),(1256,15503966391),(1257,1288072926284922897),(1258,534850550051355962556565028998),(1259,576504185160417297),(1260,4169455099202062680104),(1261,614091105900292574227858055366),(1262,10469253137),(1263,13872528070710124879897),(1264,8892398124748231852202),(1265,940909694565930951748989976633),(1266,35738087718944),(1267,544757697290793403921059741836),(1268,584378731273543599210492444832),(1269,508960090381549647),(1270,113652604392412726822567977),(1271,1094504467595583690),(1272,1504253408134668358),(1273,12323506031602050916366),(1274,940945655755182517363482951725),(1275,1108019114163789971),(1276,1630361895557636173),(1277,102265050898493),(1278,1108012517094400166),(1279,136355885252797),(1280,8966180598543021744334),(1281,1089975025887764626),(1282,8929066404872709161106),(1283,103366643654795),(1284,1035941176878358592),(1285,113810863341714),(1286,1008912431550955553),(1287,1540287703315791951),(1288,4464621023177971605563),(1289,1657386792259428429),(1290,1089973926375932043),(1291,1085496168560591049),(1292,1094477526137757862),(1293,74357866968201516813566098),(1294,188024206442515),(1295,1085496717980852429),(1296,1121528814004502732),(1297,1121523315976560841),(1298,9187564043226314383566),(1299,136903761952921),(1300,1121502421899804825),(1301,9187586567272167874776),(1302,9187586567272771813577),(1303,74357867170876144898850961),(1304,9187586561773535764633),(1305,129207784521908),(1306,1441187618846277664),(1307,8929070911221921120426),(1308,9150679559526753427591),(1309,846851936420366504711005265996),(1310,914334090999971996),(1311,576524531696156754),(1312,13208918158718316372047),(1313,1121529912375042229),(1314,842273747780214938),(1315,134706416558269),(1316,1004403334365520010),(1317,1121529911972421813),(1318,126456051843095),(1319,1121530463943196888),(1320,53199119357155449502834823),(1321,842270998732841130),(1322,106115422945453),(1323,9187586561772730458265),(1324,8486502192334641946826),(1325,72846082666535204345479328),(1326,1117025214511497389),(1327,1842034374364004401),(1328,157233854021646),(1329,1094503917571096756),(1330,9187586567821520969938),(1331,1085496168627699915),(1332,851282596369686674),(1333,1117027411990945952),(1334,1085481872359006368),(1335,1094477525197996179),(1336,9076843046386135392391),(1337,1612416770911297606),(1338,1121529912375025817),(1339,1094478076094685318),(1340,8486430120988654436374),(1341,614088989948030818806362538136),(1342,12885696545),(1343,576493741612023834),(1344,1121529913046368428),(1345,1121520016837714127),(1346,616568497431245222547289473184),(1347,1121530462734835865),(1348,16711925943),(1349,4464639049123836264488),(1350,75264635376625302669820104),(1351,1121523865061097655),(1352,74962367014719950362878150),(1353,116009685147786),(1354,129758144315531),(1355,132505044074641),(1356,8228090130621636223126),(1357,129205167079578),(1358,1094503917571096746),(1359,4464621032526035189812),(1360,224854087524358),(1361,1441218405574549536),(1362,128108541386929),(1363,123709890822301),(1364,96718788228419618550841369),(1365,102816485294234),(1366,1108019114164297941),(1367,127005405356167),(1368,132502560841870),(1369,129205234262170),(1370,1094503917571219669),(1371,132502762373262),(1372,14564352146),(1373,1035927981263011974),(1374,109412816633991),(1375,1053944579198648486),(1376,132502292406414),(1377,9150684072475383972018),(1378,1094478076094881962),(1379,1058470171071824010),(1380,8302034753246746378385),(1381,869297544567718041),(1382,106115020071065),(1383,1094478076094660755),(1384,869295895300276381),(1385,12953559197),(1386,8117414157133615882380),(1387,103366643761299),(1388,7600923351763585990688),(1389,106115288629401),(1390,616568497431330798638334640328),(1391,1117025214578606253),(1392,8670834508587825594522),(1393,98416425255046),(1394,74357904041848494076903570),(1395,1657386792460812368),(1396,869294794446397585),(1397,127005942538390),(1398,1058472918307438765),(1399,4243124977508542398470),(1400,1414162722278776874),(1401,1013431426220679325),(1402,68010268703105896915665053),(1403,128108541304966),(1404,1013431426757140633),(1405,74961887318280646809354337),(1406,8633913987296360743047),(1407,13651644520637265666098),(1408,13208985775935048138831),(1409,129207784546474),(1410,8634008573885799284871),(1411,9187577560622870315190),(1412,1657386792527921232),(1413,7600878292673944092698),(1414,864791193677381665),(1415,1085496717980573866),(1416,12322934001327489499150),(1417,927825091357057057),(1418,102816418152590),(1419,103366643810477),(1420,102815814008966),(1421,846779544618811526),(1422,12953542829),(1423,133603280773274),(1424,12886081569),(1425,9150693079674101637298),(1426,109413219483783),(1427,1085496168627437740),(1428,534850549165912247018506551430),(1429,102816283992218),(1430,1040455772025577638),(1431,9076838540037661704326),(1432,9076892588182670459046),(1434,12619095225768245116946),(1435,9113750031586930540682),(1436,102816753819818),(1437,14832787602),(1438,837764649587949706),(1439,102815948292238),(1440,134702725169291),(1441,100616723685511),(1442,1085495068646342832),(1443,9076631350813624942742),(1444,136902151184556),(1445,10469777501),(1446,911196412064140109638250856502),(1449,8486321992267675230262),(1450,869297544769216672),(1451,7121285482899320234127),(1452,1058470171071963274),(1453,129207784521915),(1454,9113745542284175786150),(1455,12953559227),(1456,14832705692),(1457,15033663581),(1458,2877773149089082458118),(1459,9003105606939358675099),(1460,127007485984903),(1461,1108012517094195335),(1462,792727004046827655),(1463,123709286916241),(1464,11812397191),(1465,127005942538416),(1466,1004403884255740070),(1467,132506923581613),(1468,131957033582809),(1470,75264709159097997880393908),(1471,16107962497),(1472,15906218150),(1473,12987016787981905813536),(1475,134705611301043),(1476,65289410557456870878118033),(1477,1085496168560730313),(1478,1049465722005487786),(1479,11812552719),(1480,8892344075504718643412),(1482,136355549880537),(1483,131957033476281),(1484,1094503917571219657),(1485,954879133305340103),(1486,609122721168231740982466625682),(1487,10201784459),(1488,4787193422950786419182440184782988),(1489,123708951314577),(1492,1116994972370542650),(1493,136355549880529),(1494,14020606488585574252603),(1496,136354475475033),(1498,1080981022584717456),(1499,70370489188366),(1501,11812520075),(1502,74357866981713966171349158),(1503,9150670557824788332711),(1504,8892384600202501554342),(1506,869297543829495962),(1507,8634076139426289926282),(1508,8966176092742692978826),(1510,1121502422637977753),(1511,134705946517685),(1512,109961297395849),(1513,65288783476248604570755208),(1514,74961998034774437586477204),(1515,1711429987989159996),(1516,132506923204750),(1517,9150693079674101596338),(1518,74357866968201515739791495),(1519,9187564045974489211056),(1520,13208386729564038815782),(1523,130305752514731),(1525,9664323599),(1527,927820696665718806),(1529,15235530935),(1531,132500883095591),(1532,11811479567),(1533,114912791191690),(1534,123155504037921),(1535,8302025739450220486801),(1536,1103514962096447634),(1538,9187577558970179969174),(1539,127005874790471),(1541,1121523862846480534),(1542,1053947873035296801),(1543,9076892560141902586022),(1544,1080993118353195178),(1545,1053965470992777249),(1546,129205234262192),(1547,85772310077578),(1548,129204428841126),(1551,123158188458017),(1554,1121502421631369373),(1555,129758144512187),(1557,102816619585708),(1560,8486515703133456908449),(1561,7626800101776549144912080545464376),(1562,224852074258438),(1563,1099011913835569335),(1564,1058448727910523015),(1565,1950094376739143712),(1566,74355837817346209910939783),(1567,73751411801025943633633433),(1568,614086269754247216448298090648),(1569,1107986675684991111),(1570,1121531561172869304),(1572,102816283992203),(1573,16174710961),(1574,15200693639618629533744),(1575,1080993118353236138),(1577,127005942538418),(1578,66528171753532),(1579,1085495068646301872),(1581,11437499272096421175318),(1582,102816753746090),(1583,1842005786189242408),(1584,1058448729051349127),(1585,1040455773703241863),(1586,103366643785875),(1587,10469466139),(1589,126451555590243),(1590,544988887400448032),(1591,544988887132012576),(1592,102815948218507),(1593,102264782405655),(1594,12215058455),(1595,10469515297),(1596,102266795671575),(1597,3473521),(1598,170428060852262),(1599,11806492703664571342873),(1600,16108069005),(1601,1819518574713471015),(1602,1103504516803125429),(1603,13577312602188029632529),(1605,1035911484024561697),(1606,9187586561772730384537),(1607,106115489857681),(1608,123708011675793),(1609,136901614207129),(1610,869297544030847121),(1611,1504258905759932430),(1612,1116998273120706712),(1614,8744693534779314937998),(1615,222657614946376),(1616,1085473625686319257),(1617,297140974715081595626671513649),(1618,224306882388040),(1619,9076626847212990832775),(1620,74355800923858063028699251),(1621,846779546430816403),(1622,1842038771873669164),(1623,7708226811946639649682388093968432),(1624,105563586494497),(1625,129207784308875),(1626,1914089222441812010),(1627,113811266027659),(1628,8523413698178970861711),(1629,36574175498448882563973160),(1630,8634008573884658434183),(1631,100617126264967),(1632,113811735838855),(1633,213858971246598),(1634,1121530463808970936),(1635,9187586568371209437337),(1636,62129588420650),(1637,1085497267669303441),(1638,15033958433),(1639,1085496716705767594),(1640,1013428677307007121),(1641,1013428677374115933),(1642,8302034751044568981649),(1643,1013431972486389905),(1644,1013430876330533009),(1645,1108019114163978386),(1646,33853944816850376856051752),(1647,9187573055923462873297),(1648,11812519951),(1649,4462635249165735560861499163648144),(1650,11812552743),(1651,113809252540550),(1652,1072107458091132187438007713814),(1653,93698245039689883380269071),(1655,864774695634083857),(1656,213858702778378),(1657,1414163272303001629),(1659,9187564039927511089312),(1660,1013431976714248337),(1661,13872496542763753201720),(1663,2176950012070290743302),(1664,1121502422705283232),(1665,9187491980133442781341),(1666,9187491980683265704093),(1667,73753441132048326315131060),(1668,15906275499),(1669,9187586568371209511065),(1670,74357904082392436937375878),(1671,129758144315565),(1672,129206173704365),(1673,6899915550115360989323),(1674,1107989424464371878),(1677,113811265994887),(1678,9076838540037661843590),(1679,3288653839),(1680,1572993),(1681,9187573055923462799532),(1682,96718788228417418722279441),(1683,1058458625931321514),(1684,1121532112740901034),(1685,2914846787819471519759),(1686,8670834508586751836302),(1687,1058458625931436205),(1688,113810863341703),(1690,129204227285134),(1691,102815948218510),(1693,11437526317883373985814),(1694,1107986123713880103),(1695,1121528813870317752),(1696,1490967),(1697,8523400165938068398215),(1698,10470252679),(1699,1058470169796780186),(1700,3579087224651779645480),(1701,16443138220),(1702,12483518599),(1703,534850550051387489403224064134),(1704,66498779112442267255906444),(1705,55617266144289887205113992),(1706,102816418078859),(1707,73450582474313923336487065),(1708,136904298848439),(1709,4722884429816101527578),(1711,1094478076094881946),(1712,9187586552975630729397),(1714,1085496168627544240),(1715,73753441132048326315155638),(1718,9187491980683265974429),(1719,1080992568462647392),(1720,12081045675),(1721,837755299107913761),(1722,1288061931168702478),(1723,85771571437601),(1724,65288156192370657376403591),(1726,113261912113175),(1728,131955220553809),(1730,8228076619823156764810),(1731,105563317608481),(1732,85772108308513),(1733,106113610784921),(1734,12953297049),(1735,579418810166048820720061988999),(1737,869295894964707473),(1738,123158188490785),(1739,465519862336850895076083253388),(1741,1080949679992610849),(1742,1292565532004139034),(1743,8965964399369407144070),(1745,96720965417136211108495392),(1748,9076640358562769584266),(1749,8671005645374336647302),(1750,106114416091289),(1751,7121217915710098645025),(1752,75264561576132708304085172),(1753,127008761233591),(1756,8228072115124017766550),(1758,7674696810111240904840),(1761,121509860958346),(1762,837753100084912186),(1763,702645111263797276),(1764,9187586568370605498539),(1765,534850550051387489403358281862),(1766,8929070911222122463402),(1768,9187577554574280925337),(1769,10201727009),(1770,85772108693537),(1771,157785824837654),(1772,1288061930967343126),(1773,8302034746649475285145),(1774,1540357522304131094),(1776,12322934004626023915534),(1777,8855504637700055998634),(1779,842273747645841542),(1780,833236304170188832),(1781,1288131758478589974),(1782,837755301188075542),(1783,1062978719844016334),(1784,132503769145517),(1786,96722736381128480890748960),(1787,15772057771),(1788,8302007725051442626717),(1789,15101321294),(1790,8855495625551858221228),(1792,157234525061145),(1793,235850747658262),(1794,102815947251727),(1796,1108019113090326709),(1797,1094497319091937461),(1799,106115422724241),(1800,1085497266461343889),(1801,132506923311291),(1802,11806974655895244832800),(1803,8892380109250009637034),(1804,7674638256168789745799),(1805,14228807835),(1807,34456636623030742931537938),(1808,127007485935751),(1809,614092012926716692373922341045),(1811,1035952721482965170),(1812,103916399591581),(1813,4722875425365692776465),(1814,12685050033),(1818,9076640358562769764518),(1820,3408064),(1821,12886179873),(1823,1053947876390813729),(1824,188028702883910),(1826,1013416031581208729),(1827,1008911879848329249),(1828,869298094189404320),(1829,1396179110363332663),(1830,1035930730847666349),(1831,921066079282282640084342104116),(1832,508965588275159088),(1833,69518547866643542013296656)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2452350,get4 s2452350 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2452350 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cce0028d451409 0x2d3e5808c6b0f61 0x277c3a34b518f6a 0x277e69087910f6e) (w 0x15ce17e85a50ae5 0x2dee5ca8bab09c9 0x1e3a4d2c5d91349 0xb5c4d24b139626)) (q (w 0x7dc0f68810970b 0x164470b855083ef 0x165c5164b938b1e 0xc041278402945b) (w 0xb6c5aa4ba585fe 0x127c2e8897e96ab 0xeec2a044998932 0x6cc28043b38766))) (q (q (w 0xf3448f41bd837a 0x48c6ad43bb9066 0x1c9439487270c3a 0x20bc2ff491f8e6e) (w 0x187c4aa482f8b9e 0x1e1c275878492ff 0x2d4e5a98776974f 0x357a598c5d51661)) (q (w 0xc7c5624baf863e 0x2ece61582a6958b 0x2ee63cc816f0e6d 0x33ba5e1c2d7194d) (w 0x1c8a5e5c72b0936 0x2f2c0b5816f0936 0x2ad45cc83609797 0x2e660168d78956b)))) (q (q (q (w 0x1e425dfcbbf0415 0xcc60f4be38066 0x10940c3898e97cb 0x2fb60448c6097d3) (w 0x44a4bac5d912e9 0x83c65f4bf188b6 0x25d45f684f897eb 0xe4c6c74c038cda)) (q (w 0x14ea604c00306b6 0xc6018a89178e 0x206a601cbed0112 0x7241194c1b8066) (w 0x2240d48d310416 0x10dc4a34c1d8066 0x30863fd87ac886f 0x306c4af842314cd))) (q (q (w 0xaa4615829e92bf 0x308e0198d211356 0x83c69881c917c6 0x22a401281a90416) (w 0x2fb44af80890006 0x346a4afcc03183a 0x185c1538c2b0446 0x2c525f6c1a912be)) (q (w 0x74011808f05a2 0x1eca5f6cc1d17da 0x1cbc41d88ff1896 0x91c0198d211026) (w 0x37a45d888d90f5a 0x82c10780331a42 0x3dc54c48ff8352 0x6a469881c911fe))))) (q (q (q (q (w 0x306c5f18bed0112 0x1d4a47fc95f097a 0x302429e495f82d6 0x29c62ec8a7097db) (w 0x2f944d582a91c69 0x82c1078d3717c6 0x20c0d480331a42 0x22d45d94c0391fe)) (q (w 0x34dc0d48425097a 0x23fc6018bb38106 0x2f8c5f28c229807 0x94105820f1a6e) (w 0xc60186171152 0x23fc04181a91872 0x270c1af8c409813 0x2f1c6048425071e))) (q (q (w 0x34c40018c030c2e 0x2b045f68a710416 0x23fc04181a91872 0x30ac167829e871f) (w 0x34dc1c780f71ae2 0x20c0d48d310416 0xb5c6d4438f91fe 0xe3c2e9800301ee)) (q (w 0x83c5f28de894e3 0x6a41058bb3011e 0x20c1c785d314e2 0x2f8c0198d2111fe) (w 0x20c59e819e8107 0xe3e04481a90006 0x2d8c4fd883d0f59 0xf24640854e91ff)))) (q (q (q (w 0xa8413985fc8793 0x6a42e9838f05a2 0x27c04c81468a9f 0x1c844ba8b78828f) (w 0x8cc0a383f30a9a 0x2241058d310066 0xa84138895b1a2a 0x51e2e981a905a2)) (q (w 0x51c560846312a1 0x9cc68a8b3d0066 0x22e46a682a104e2 0xe3c16880890352) (w 0x51e04180030ba6 0x1eb46e386891b89 0x2f8c2a7814711fe 0x37c5f2820b041e))) (q (q (w 0xb441508235054a 0x6a404185d3071e 0x174c0d48bc30112 0x2564639893e828f) (w 0x118e0028bdc871f 0x354a0a3cd59028d 0x22f44ed454f859e 0x25462308bf091ff)) (q (w 0x4324acc0031609 0x241c66d80cb018e 0x2a52483c2550bae 0x21c2d94975875a) (w 0x88c10345b38006 0xa4a538c1a90392 0x2a566588d950ece 0x86c01b4b058066)))))) (q (q (q (q (q (w 0x12b424889ea96f3 0x2f0e0d685149767 0x1bf25eec4271169 0x178e15e82c30bc6) (w 0x32b237ec0f708c5 0x2ecc6528a9f13ea 0x1bac157840513d6 0x1bfc2f285270e1a)) (q (w 0x99c62f49eb8c8a 0x25ba4fac60f0b02 0x378c2a84bb3856a 0x7543cd8c1097cb) (w 0x138c20b84e097db 0x159c3658590882f 0x24d2365c419074e 0x336a49ac25b14d2))) (q (q (w 0x2b1427b4a698496 0x1a6c113885d0702 0x16ac1a3469b83aa 0x2d7c650819e8b57) (w 0x300e37d8e4e97e3 0x150c4688a5f0b32 0x31ec372855915e2 0xc344a586150c86)) (q (w 0x300e52f8c029813 0x30242cc86f90afd 0x2284578854311a2 0x18543218c7b0dca) (w 0xee4186894b08ae 0x26c22ccc5590162 0xac41dc8599070a 0x228434a86ef0afe)))) (q (q (q (w 0x115c30a869f18f6 0x1564058830d1296 0x55c0398cc28163 0x32ec381459982b6) (w 0x32922bcc5770af2 0x1a564878c6f081e 0x100a37ccaa919fd 0xc144df47039a02)) (q (w 0x26fe52d84e29363 0x296e1b4848708f1 0x2032554c2e903cd 0x2bf2604c023003a) (w 0xb746464afd8046 0x63c20b4c118c2e 0x9ac2724c1b897a 0x174c151426b897a))) (q (q (w 0x39244c84c1d85ae 0x2e4a191cbc50646 0xfb42aa49918ad2 0x9b442b4b938412) (w 0xfe402c88a8978b 0x252c134870a9847 0x243a52fca5f133a 0x66c64f86a10922)) (q (w 0x189c1088411081a 0x103632286971546 0x10460d481ab03b1 0xfde105850d07ed) (w 0x164a614c5891149 0x6ac07f43f787ee 0x30b65b480071776 0x20ec25681b9099d))))) (q (q (q (q (w 0x28d4186869d107a 0x1a760d68c388373 0x1f5e3eb8841154d 0x24fc38582e91029) (w 0x376a420c3331a42 0x12ac4de4c2f831e 0x310615c86229873 0x274a623c5c516dd)) (q (w 0x3d464c4c5182d2 0x316601981db0012 0x312a603cc0708f1 0x317e6298b730496) (w 0x301a630c1e90465 0x1f540ab4c078d7a 0x31a62dd894a8fab 0x31ae10d816f13c9))) (q (q (w 0x278e18689e30779 0x1c3403c862f0681 0x185432288990d3e 0x2cc659887b498df) (w 0x1dba612c9a11849 0x1d223b7c72700ea 0x5c43e047498c3e 0x3a43bc4c738e76)) (q (w 0x18942674c898e9e 0x123e24787b68c4b 0x326623c8c8d8e8e 0x326e25b842f1a09) (w 0x185c3018aa509c9 0xd441aa8a85148e 0x18743bc4a479a42 0x1ee2552cd210066)))) (q (q (q (w 0x264c3da4ca78c3e 0x32ee5af8d20995b 0x1dca676c61f0f75 0x33be69080330c3e) (w 0x1d7a67ac61f0f05 0x108c1fa461f8c3e 0x1d7e2db87b487eb 0x23fa0abc8cd02ad)) (q (w 0x233629d835d071a 0x322228bc3630a2d 0x23fe69080330c3a 0x180a644c1231b39) (w 0x17445234cfd85be 0x187630e8788948f 0xbba680c4f30a71 0x272a11dc30f0476))) (q (q (w 0x28043da42ef887a 0x272e03a8de0861f 0x1382500c8750f69 0x186c35d85ff148e) (w 0x291e690835104fa 0xd541a985ab1691 0x89c01983469a2f 0x111c1a74d199a42)) (q (w 0x196431e828d0552 0x295c3a480e502b6 0x34642e8852f0776 0x81c0d0861b02be) (w 0x3484113820900de 0x16ac2ce43bb99de 0xcc1dd835506a6 0xeee69082270c36))))))) (q (q (q (q (q (q (w 0x89c1dd80c51a2d 0x17c430d8d210066 0x186c3538b7e8777 0x16ae54087b4888f) (w 0x13846b886171ac1 0x2dfc30d8d2106aa 0x1a9c1dd81eb10e2 0x2a122f8cb7f0c36)) (q (w 0x35c452386bb0c2e 0x21c42f8844706aa 0xeec30d8d2103d6 0x32246ec444796fe) (w 0x17c61dd81bf047e 0xeec523c6a70e05 0x348430d8b7f088e 0xd4c0f58b48888f))) (q (q (w 0x89c1dd861b06aa 0x20bc3da4a579a42 0x724019882e9913 0x7ac435858f0bea) (w 0x89c0f7883309ea 0x73430d84471a42 0x68459e4d178776 0x245c400806f17c2)) (q (w 0x57c62d823f0d0a 0x33b40e48cf50396 0x163c28e82a9039a 0x89c0f78833194e) (w 0x21ac16f874901ca 0x33bc69083bb03d6 0x1a1630d8a57018a 0x111c3428d170f69)))) (q (q (q (w 0x186c3748d208d0b 0x29845fc88b68dd3 0x8fc17686910c82 0x348411383bb037e) (w 0x31467780f302be 0x33d2176c61b14ae 0x1ed4176c2ed1976 0x16741a783050dd2)) (q (w 0x31469082270d0a 0x111e30d844714ae 0x7ac0f78bdf10d5 0x111c1dd861b1a42) (w 0xd3c704819e8d0b 0x129c22d86850b3a 0x111c690889f045a 0x116e30d85cf0b2e))) (q (q (w 0x129e1a486a50c39 0x2dfc69086a706a9 0x135c38c46918c36 0x21c416d81eb0806) (w 0xeec30d8b7f0d22 0x24ca352cd21088e 0x32ec67a81231226 0x3cc1a7861f060a)) (q (w 0x57c677859d0302 0x295c116868508b6 0xeec0df861b0d4a 0x129a0c0cd210b2e) (w 0x6fc1828329063e 0x128c43e8d210776 0x8b630d844716fe 0x8b438184d71325))))) (q (q (q (q (w 0x67c24f88730a72 0x3484113821f16fe 0x60422383bb0c36 0xd3c18282ec8303) (w 0x295c34280c50b3a 0x6043da861b1a42 0x6244278348818b 0x724201861d02be)) (q (w 0xaa443882db03d6 0x3145bf8aa50d22 0x1ed41dd861b1a42 0x17c41a440c58302) (w 0x2a940c087b50312 0x2dfc25188ff10fa 0x314113861b088e 0x8b41a841819a42))) (q (q (w 0x21c40cf861d0302 0x34840628227043e 0x60418f8a468303 0x89c10f8b7f033e) (w 0x348430d83bb018a 0x25740c0c65f018b 0xbb6062894c845b 0x18543438ceb1131)) (q (w 0x30521a4c0f3018a 0x2cfc0cf43bb96be 0x116e0ea8aab088f 0x1ed224fc227019d) (w 0x31a43cc44a794de 0x265469144d78f2e 0x17c615f815c8b3b 0xaf416189d9195d)))) (q (q (q (w 0x2a6230dc0c5067a 0x1cbc3d487811a6e 0x265c06f8d4100de 0x190430b893f02b2) (w 0x2cd230ec0c51026 0x12cc35a86a906ca 0x55403c8c6f186a 0x48418e871b0d72)) (q (w 0x35021b2c0c5023e 0xd9444c80df021a 0x3142cb811d057e 0x241430e8746821b) (w 0xd9606288130c82 0x43425a855b0c25 0xc7448c82a906ca 0x314322870d0d2e))) (q (q (w 0x38ec3c887b10eba 0x303a086c4bd0f3e 0x22141058d7105a2 0x12ce30b806f0356) (w 0xd9638582a906c9 0x12f43cf87911c76 0x75447c461d818a 0x2cd44ab815a8c3f)) (q (w 0xc5c34b86bf0caa 0x1dc46a082b51232 0xafc090811f0c3e 0xda430e811d0246) (w 0xc743cf87af0f6e 0x12f43c88e3b0b2e 0x37d208fc0c5021a 0x47415f861f027a)))))) (q (q (q (q (q (w 0x1a5c08687911c76 0x67a090c0c50c8a 0x1c9443183179a6a 0x37c03787550e7a) (w 0x5644ae8905132e 0x204c3208121127e 0x43471d811f0eb6 0x352a08fc0c5097a)) (q (w 0x1c945438c1d1a6a 0x5644cb873d00de 0x24fc32080df01ce 0x486062875b1026) (w 0x48418e83650f3d 0x43425e87911c76 0x24fa090c0c5023e 0x3146a083659c76))) (q (q (w 0x2e1c6a38ae08c3b 0x128c6638a750662 0x1c2c30b82a9131a 0x1dc430e811d057e) (w 0x4343c88e3b063a 0x34b208fc0c5023e 0x226408e82bf00de 0x47c3aa80f3127e)) (q (w 0x47e062810d1c76 0x43408e861f057d 0x48408f4331823e 0x92c4b4411f8662) (w 0x6ac0bd8d0d033e 0x13cc25e8617120e 0x262a090c10d023e 0x11245e1835f0b0e)))) (q (q (q (w 0x336c57289230b4e 0x185c0028b6b035a 0x161c104433189e6 0x75c46089771316) (w 0x1bc4004835d06be 0x13cc12f827304a2 0x97e30b8d0d0a1a 0x2c1c29786c71a95)) (q (w 0x128230ec4f304be 0x1bc413981851a12 0x25c41ad835d1316 0x61630b84f30c3a) (w 0x25c45a2835b05a9 0xb5230ec4f3097a 0x199230fc4f31522 0x1874286861f0c42))) (q (q (w 0x2f2432d81ff1502 0x61443a8cdb000e 0x12f430b83311a1a 0x47c090886509e6) (w 0x93c0cf411f821a 0x391c23980388243 0x2944410403982be 0x206c3e88c710442)) (q (w 0x57c0908039163a 0x67a090c1730982 0x225c0cf41859286 0x30fa198c1210982) (w 0xb742e387d1064a 0xb1a090c1210662 0x4845148bcd044a 0x2ff2090c4c102be))))) (q (q (q (q (w 0x307c2608d891c1e 0x2ff2090c4c10242 0x13040af8d89184a 0x8840cf43319b0e) (w 0x14360b98be288e7 0x206c6bb88f31b5d 0x28a230ec3310982 0x19146264621844a)) (q (w 0x5cc60987990ab2 0x17f428e80c50982 0x8a423982dd0b8e 0x18743108617041e) (w 0x67a32fc15f0662 0x8be2e385c5045e 0x20bc21e847d08ed 0x1ae411786858b5a))) (q (q (w 0x185c02e84f50e36 0x185c342405d818a 0x684175815c845f 0x6fc104820700de) (w 0x13f4137852a85d7 0x1bbc49287110376 0x223c40c84c7098a 0x3324274822f0b72)) (q (w 0x1bac31e82eb15e2 0x190435e868310b6 0x156471c86450e36 0x3cc02e87991026) (w 0x5cc609876d0efa 0x48426085dd0cbe 0xcc430e86210a1a 0x12fa02ec0c502be)))) (q (q (q (w 0x311c4774121810a 0x10c421a861714c6 0x2dbc02b8d50845f 0x9be21583af009a) (w 0x73c06c88c90091 0x29d4685819f021a 0x135426986170b8a 0x67a0e7c00709b2)) (q (w 0x72c6498cc70b92 0xbae5b786170412 0xcc616e85c9198d 0xbaa262c61708e6) (w 0xbae5b784c500fa 0xfec3cf8beb1211 0x31425e88130d62 0x23240f6815089fb))) (q (q (w 0xb5c07f450d8412 0x21ec089811b003a 0x14340cf452b8e1e 0x13f2286c0d90a56) (w 0x2ed41ae84f91176 0x1434086461d897a 0x185c19884d30c3a 0x136451484d5097a)) (q (w 0x1ccc0b78794821b 0x434169819e8a1b 0x12f45da86170662 0x11b42958396821b) (w 0x4342c58d710bf6 0x12f430b8331176a 0x1dba086c4d509b2 0x242439681a10512)))))))) (q (q (q (q (q (q (q (w 0x1c6c409863d0d62 0x144c2db8ae5046a 0x3141fd84bd0c2e 0x2c2c63e8b0c8513) (w 0x684062871b0c7a 0xbf4198c6c90dba 0x37ec25e82890b4a 0x15c5fd4289823a)) (q (w 0x53422482891a22 0x67c0f981f115aa 0x29d408f82a91ae2 0x239c51886010bf6) (w 0x134c25e861702ee 0xa2608684d509b2 0x8d43b880f31029 0x31422486170b62))) (q (q (w 0xe5c51b8330872f 0x2ca2198c11d097a 0xcc400280c3017a 0xf0c2a984d909aa) (w 0x12f41c98439079a 0xc041498ad88663 0x8cc0f88331029a 0xb7416f85f51ae2)) (q (w 0xf3c10784d909a6 0x10bc14483930872 0x1b72198c4bd021a 0x185c3648ae50a12) (w 0x6b4323820c8a57 0x14ac17e8a770b4a 0x47c56a814d0892 0x35c42e581f11a22)))) (q (q (q (w 0x134c30b88df0466 0xf3c1e1853909b2 0x237425e83930872 0x10bc25e8617198e) (w 0xcc2295c289021a 0x36ca198c52b0552 0xdd462985cb0b4a 0x2a1c16b8d4311be)) (q (w 0xe4c29c83310066 0x43425e842f0512 0x185c2d289b28513 0x16dc14d8b2c8663) (w 0x372c07a84490662 0x12f430b8d4306ea 0x14e41c984d909aa 0xb5c543810d0b96))) (q (q (w 0x353a295c1770726 0x16de139827f11b2 0xe4c2db842f0a55 0x13640bb8a8705ae) (w 0x462295c10d09aa 0x13641448b711376 0xc406845b789aa 0xa24514811f0b6e)) (q (w 0x185c622852b09b2 0x2f4408d40d189aa 0x3442e5827f022a 0x135430b8cc7188a) (w 0x13e2068c10d09b2 0x67c63181ad1832 0x16de06882dd0512 0x1bac31e8c7d1699))))) (q (q (q (q (w 0x18760d086450e36 0x188606284bd1776 0x1884045861d0415 0x10bc2db80c5097a) (w 0x135430b88e70a3a 0x13641448a29021a 0x16de06882a90a56 0x14241cb870f0415)) (q (w 0x12f430b85f50de2 0x18f463e43978552 0x6843b880c50e36 0xd6c1ba85190c3b) (w 0x2442310c617097a 0x185c31083610c3a 0x185c59285188c43 0x16dc1cb8621035a))) (q (q (w 0xaa42958289021a 0x1124572439781a2 0x14b41a380050392 0x198c25e861709ea) (w 0x10bc56e45b7833e 0xb741cb85b70722 0x434144852b01a2 0x6c2068c4d50c2e)) (q (w 0x1bc484410d9732 0xa221cbc20b0513 0x13141cb428987f6 0x37ec26c83fb021a) (w 0x10c456e88ef08da 0x204c358861709aa 0x43606280d1086a 0x4321cbc6171301)))) (q (q (q (w 0x10d426a839705ae 0x34d2086c0d10862 0x1a5c40b4095812a 0xc0c06283978c8a) (w 0x214457180930292 0x7345b8889b1a6a 0x67c04a81130442 0x185c2fa851309f2)) (q (w 0x34426c84d3097a 0xb7415484d5021a 0xe5a04ac2d705be 0x32c0cf8b2b0262) (w 0x254237844b019a 0xaa426a84d909a6 0x31416b82df05ba 0x13146318008812b))) (q (q (w 0x25406a84f905d6 0x10c4215810d06c2 0x7d444d40cd81a2 0x67c5198def17f6) (w 0x142451740d5897a 0x17ec066819f01aa 0xb741b0809508da 0x10ac21884bd0c2e)) (q (w 0x25626a810d01a2 0x2cac0a482bf06c9 0x2b8c0cf80090186 0xb404b8a2905d6) (w 0x45408d80df013a 0x136426985cb08da 0x135404a8cc701a2 0x2dba066c0c50c2e)))))) (q (q (q (q (q (w 0x25466380cd0b92 0x331a04ac0d10c2e 0x2540688617188e 0x1b240e78134819b) (w 0x5240a88445064e 0x2dbc2e280d908de 0x47c1378065045e 0x29d406682df033e)) (q (w 0x134c25e80d1012a 0x2e3204ac4d509b2 0x32541a98d071b92 0x25426c82e10456) (w 0x10d421888ef0bf6 0x33626a8617033e 0x185c0f88dc91091 0x35343a240d189aa))) (q (q (w 0x34456a814d0d92 0x23bc04a84d909a6 0x135430b84350862 0x346019811f00ca) (w 0xc9c61b846102a1 0xcc08f806501a2 0x134c2e2819f019a 0x2ed2066cb6f09b2)) (q (w 0x67c06684bd05a6 0x1bc42178d0081a3 0x185c2fd839301a2 0x215408f40d189aa) (w 0x18c0a640d589b2 0x154a02bcbfb00ae 0x15c4f381ed03f6 0x136426984bd01aa)))) (q (q (q (w 0x7e44148bfa80af 0x12f402b81f11146 0xc9c190811e80af 0x12f40e8857300c7) (w 0x171404a805681ab 0x279a02bc0d1033e 0x7dc27a8cdf176a 0x12f408f82e1120e)) (q (w 0x33404a84d909a6 0x21540cf806300ae 0x34626c819f00c6 0xcc30b8449115d) (w 0x7ac30e820681b3 0xcc26c821f06a6 0x2c841c7410d8552 0x4c4024811d060a))) (q (q (w 0x16b411a825708c2 0x17144dc84f510ea 0x134c25e8617176a 0x34402b80cd09b2) (w 0x25408682e1023e 0x39c3e64113818a 0x1cd43e58797039f 0x18fc3d941ed8e9a)) (q (w 0x7b43c88dd30e5e 0x434089842f1bf6 0x334154809507f6 0x15e0cf80d100ae) (w 0x349a066c4bd02f5 0x67c06684f9039a 0x23bc17084390786 0x135425e85cb085e))))) (q (q (q (q (w 0x15c30b8391012a 0x13544bd84fc819b 0x34625e80cd176a 0x1ac43cf8289118d) (w 0x43606284bd1026 0x43428982d309f1 0x15c30b80d10bea 0x67c25e80cd176a)) (q (w 0x34619389e6819b 0x2adc1038d130115 0x72425e8a710446 0x221427c8cb8821b) (w 0x2b741e18d2f0356 0x7240868bb50872 0x185c1c884d5097a 0x25406682e1033e))) (q (q (w 0x100c6e640cd80ae 0x612086c0330642 0xd4c1958dd5129a 0x25463a84d9043e) (w 0x67c06280cd0066 0x2fec1f38060819b 0x61403785f080c3 0x4344d088130c82)) (q (w 0x13640198c75033e 0x3140668057012a 0x1ac44248288821b 0x7ac0f882e11bf6) (w 0x5ee06288128227 0x44e0bd81131191 0x7b626c8cbf0e89 0x23ba0fbc1c90c95)))) (q (q (q (w 0xbe4236800912d2 0x2b540a681510d92 0x1440fe81f713ce 0x136426981ed0126) (w 0x13e417082a909aa 0x44c21a842b0ade 0x185c1c880cd021a 0x334110809500ae)) (q (w 0x28cc57684f680a3 0xb84028822100c2 0x15c04a84d9097a 0x1460cf810d019a) (w 0x68402bc28d0ee1 0x160c1078b6b165e 0x1c6c375863d0f66 0x31d430b84f90c8a))) (q (q (w 0x22030c0c5097a 0x24c04b80cb0052 0x52c284850700be 0x47c2d785b102a2) (w 0x24e26c84d30c2e 0x37b204bc0c51011 0x32c0a584dd05fe 0x24c5b7846f0896)) (q (w 0x1364269843511de 0x9d413b826d05b6 0x2541688c7501f6 0x14413c85fb0726) (w 0x24e06284d50c2e 0x82a066c0c51131 0x1846fe850905da 0xf3c0a88dd5023e))))))) (q (q (q (q (q (q (w 0x12f446f843911de 0xaa426c84d307f6 0x9d413b82db033a 0x147404a82d118ea) (w 0x14413c85fb0726 0x43604984d50c2e 0x47c22580050a59 0x10bc2c5817908de)) (q (w 0x24c086842912f6 0x9dc13a82d10bf6 0x1440ce82db04f2 0x135426984bd0c2e) (w 0x10d427e405189b2 0x24e02884d51a7e 0x311404781ab0a71 0x185c26a80510c02))) (q (q (w 0x194c658410d8126 0x24c451b8b8f1132 0x44e062820f18ea 0xcec0f6c95d0ee1) (w 0x9f417f8061023a 0x147429c819f1a96 0x204c32081130392 0x15f42ab8def018a)) (q (w 0x2541fd84bd012e 0x180428e8c450bfe 0x24c30b84d500a2 0x19143758791021a) (w 0x18604987b3018a 0x67c1f388a3146d 0x14245e7880d03aa 0x43403084f909ee)))) (q (q (q (w 0x135402885ff0c02 0x1be43c340618c2e 0x249410585091bde 0x226429c806f00f2) (w 0x12f4073816b1c02 0x204c3208697188a 0x15f40f28557041e 0x25c10c86450dd6)) (q (w 0x180428e80931bf6 0xfec30b84d500a2 0x1ecc3c88747018a 0x18604a809300c2) (w 0x21da04bc1e50ac9 0x1841aa835103e2 0x135402885ff09b2 0x38b41a840618c2e))) (q (q (w 0x1842e384d906aa 0x185c26a80510bfe 0x7cc0f889e6821b 0x1a403284388227) (w 0x1bcc5b780da83e7 0x7ac10382090a12 0x44c0f989e701a2 0x134c25e8539033e)) (q (w 0x3114300809509b2 0x17fc2e285c70126 0x47c30b84d500a2 0x5e2028c061021a) (w 0x9dc13a8151079e 0x5bc0b5872280c3 0x25663587808127 0x10bc3c8872f0f66))))) (q (q (q (q (w 0x31d46ea8dec81a3 0xd4408a832901b7 0x304063803309aa 0x36430b82510b62) (w 0x1364068805114d6 0x18406d40c1818a 0x134c0ce80c105b2 0x31426c80d10066)) (q (w 0x36438781848183 0x30425e84d914d6 0x572060c05101a2 0x2c2c03a8dd512a6) (w 0xca413d82bf123e 0xd4418281f1033e 0x136426a84bd06aa 0x19043da842f1bf6))) (q (q (w 0x30406880331026 0x37546f540d9818a 0x67416c806118ea 0x25041f140618066) (w 0x15c0d0851906c6 0x1ac438d863d0c2e 0x2eac6a080c51026 0x3641548061033e)) (q (w 0x134c1fd84f909ee 0x3042178dfb09b2 0x34401988130c82 0xc5206cc0c500a2) (w 0x15c0d085150e02 0x134c30b82a900c2 0x190438d863d1bf6 0x136421780d91a82)))) (q (q (q (w 0x34401980511026 0x2d4202bc0c507f6 0x83c2c1851d0a26 0x37bc3d9805706aa) (w 0x1c6c37586d701b2 0xfec25e86170c8a 0x10bc4238dfb00a2 0x31406084d901a2)) (q (w 0x18606289d680af 0x1a5c0788cc30211 0x1843db864517de 0xcc3c880c5061a) (w 0x14439780331642 0x1e0425e879f097a 0x1904530877080c3 0xe52060c0c51026))) (q (q (w 0x1e446e9875d159a 0x1d4060816f02c6 0x12f402b8bb50f3e 0x1d7202bc72f00c2) (w 0x58c590811d0646 0x35040628899176e 0x1cbc02b84d900ea 0x3145bc40619bf6)) (q (w 0x66c021863681a3 0x3c4551899707c2 0x1ac4108821701da 0xdc44c86970c82) (w 0x31403a86451026 0xfec3db872f1642 0x184019805705ce 0xcc3c880511bf6)))))) (q (q (q (q (q (w 0x14429e403780c2 0x15e01b84350862 0x674356839f1465 0x1ec46f78dfd0aae) (w 0x1ebc1b4851f124a 0x1edc3d980570a26 0x1441fd84bd0c2e 0x31401b84351bf6)) (q (w 0x27c41db895480af 0x1e431c86ab074a 0x1ac41ef83e3007e 0x1e4201fc0c51026) (w 0x183c1078335021e 0xaa4131848b0b02 0x110401f8471121a 0x16ec51f85a113da))) (q (q (w 0x1bdc58084f30f6a 0x1bac37f870d0dae 0x1edc3d986450e36 0x15c5b7844d09d2) (w 0x14401b84351bf6 0xfe062853f07f6 0x23a409c831902f9 0x24544fa894b1032)) (q (w 0x1aa45c785c10cc2 0xe8c1d081bf0ffe 0x15042a1820f03be 0x190437285290a4e) (w 0x1bbc37586ff0e1a 0x204c38e89250ab2 0x13043db87b10c8a 0x2dbc22684e9011a)))) (q (q (q (w 0x14401b8dfb00ae 0x1ecc062803f07f6 0x71a01bc037086a 0xfe0db823f0556) (w 0x25aa028c86d0f69 0x175c3da405789e6 0x36e2e787b481b3 0x1ed2076c24b0f69)) (q (w 0x9443da410d849e 0x44e2e387b4821f 0x1ed209cc5af0f69 0x16c43da417d8b5a) (w 0x71e2da87b4830b 0x1ed20f9c4f30f69 0x165c27c41f79042 0x7f62d287b483f7))) (q (q (w 0xd0a10bc5a90f69 0x31419e422b818a 0x92e2cb825c845f 0x132a127c0c5099d) (w 0x3142f44251818a 0x9be06285ea84bb 0x179a144c0c50bc9 0x11143da42e1818a)) (q (w 0xbb62cb844a85d7 0x184a191c0c50c19 0x3142bf433b818a 0xd0e062860e867b) (w 0x18421b2c0c50999 0x17543da438f818a 0xe4e2cb85da8723 0x1ed212ac2550f69))))) (q (q (q (q (w 0x95c3da43958b8a 0xcfe062833e84af 0x239a1cbc59709ed 0x31448743a58b2e) (w 0xf0e49e87b4876f 0x20521e7c66d0f69 0x24043da43df818a 0x10ae4c187b48853)) (q (w 0x1ed2218c0c50e21 0x26e43da44398dce 0x112e3f787b4888b 0x242a226c0c50c89) (w 0x31430a446d818a 0x132e062871a898b 0x1c72266c0c5128d 0x20943da44cf818a))) (q (q (w 0x1356062893e89a7 0x1ed226cc0c5136d 0x1bc43da44f393de 0x13e652187b489ef) (w 0x2a1227ecaad0f69 0x165c50d45138b2e 0x14a606287fa8a4f 0x2852295c9c70f69)) (q (w 0x165c51545418b2e 0x15f65b387b48ae7 0x2df22bfc0c51005 0x2b3c3da45818b2e) (w 0x16960628a3e8b07 0x1ed212cc2590f69 0x2f6c3da45a99646 0x16be4b887b48b5b)))) (q (q (q (w 0x1ed22d8c0c50fed 0x20443da45b59276 0x170650c87b48b6f 0x25522e2c0c511d1) (w 0x30dc3da45c7818a 0x173e52587b48b97 0x31fa2eacae50f69 0x31438a45d7818a)) (q (w 0x179666d87b48bb7 0x29fa2f3ca9d0f69 0x31469245e9818a 0x17c606289208bd7) (w 0x30ca306c597146d 0x355c3da460f818a 0x184e6b387b48c23 0x356a30acd070f69))) (q (q (w 0x165c3f3461d818a 0x18fe2cb8db08c43 0x1fd2322c5971779 0x31417d464b818a) (w 0x197e51c87b485f7 0x1ed2330c0c515f5 0x29dc3da466393ee 0x1a166cf87b48cdb)) (q (w 0x33a2348c0c51b45 0x2c7c3da46a5818a 0x1aae2cb8a028d4f 0x1ed2356c0c517dd) (w 0x23e43da45a78b4e 0x1b9e2cb8dcc8d93 0x1ed2374c0c51355 0x1aec3da46f19586))))))))) (q (q (q (q (q (q (q (q (w 0x1bce2cb8a2e8d77 0x1ed2380c7590f69 0x31401e470390ca 0x84e0628212807b) (w 0x422006c0c50019 0x3144a74109818a 0x1c4606287e88e1f 0x1ed22a3c0c50a8d)) (q (w 0x11743da47159c46 0x1c6670587b488bb 0x2eda1c1c0c50705 0x31438f471b818a) (w 0x1c7e0628e528e3b 0x1ea2327c64f0f69 0x165c14e4723818a 0x1c962cb8a04853b))) (q (q (w 0x223a088c1110f69 0x29943da472d818a 0xc5606283148e7b 0x2c2a32dc65b0f69) (w 0x165c5994749818a 0x1d664b587b48eab 0x38aa3b7cba50f69 0x31438547a9818a)) (q (w 0x1f3643487b48e17 0x10023b2c0c50ec9 0x2a343da4401818a 0xd0606283408fa3) (w 0x1ed23f3cbaf0f69 0x29a43da47e9958a 0x1fd655a87b48fdf 0x10da058c0c50161)))) (q (q (q (w 0x118a21bc597018a 0x165c37e44638b2e 0x1be606286f88dfb 0x27aa2cbc5971801) (w 0x31460147f7818a 0x200e48387b48ff7 0x308234ac0c50d29 0x31452f4809818a)) (q (w 0x1036062840c9023 0x1ed20dcc0c50371 0x317c3da4813949e 0x205e062881c902b) (w 0x1ed2062c0c513c5 0x29d43da459d8b3a 0x208643187b4903b 0x1ed2259c4b30f69))) (q (q (w 0x187c3da425f84be 0x47e08f87b48c3f 0x1ed202ec05d0f69 0x18c3da43318662) (w 0x35606a87b480c7 0x139a02bc0570f69 0xa82030c4e100c2 0x67430b82791a96)) (q (w 0x160e2c18b1a8f6b 0xe3a412c44d0e19 0xfec1b248298b72 0x133c2758cb4905f) (w 0x1eb424387b69067 0x37c42b8d40908f 0x214628f8be0909f 0xa7222cc40f08b1))))) (q (q (q (q (w 0xf7a42ac76d047e 0x59c3b14863847e 0x21962518c748ec7 0x1de2434c11d09a9) (w 0xdc67c486d98d2 0x113434b487197fe 0x9d40cf422f845e 0x21d6112834c90e7)) (q (w 0x207243bc15f1b15 0x8d40c2487b8946 0x223e21e817c90fb 0x18244bc18719a9) (w 0x6246b68a8315ea 0x7cc5f64061897a 0x227e10786e89133 0x3932457c1cb196d))) (q (q (w 0x158c19d48b78446 0x1ff63fe87b891bb 0x2b02473ca0d1035 0x121c31148e98242) (w 0x23ce11f878091df 0x16e443e48f987be 0x10fc22b85a490fb 0xd9e1c28366887f)) (q (w 0x3864053805f0011 0xae4486405f8452 0xe160e681fa814f 0x67c10582071972) (w 0x216431248ff8356 0x2cbc0eb81fa8c4b 0x7ec65c48598012 0x2406103820b03aa)))) (q (q (q (w 0x34fc4bd8279033d 0x1a7400449078446 0x242615a833e8d3b 0xd3a485ce0302f5) (w 0x135c3ce490f84da 0x22ec5128a2c9223 0x14cc1d245d18ba2 0x27ec38248bb86ba)) (q (w 0x20964128bd68e0b 0x1c8a489c5591065 0x11f414447238552 0xad4243857a922b) (w 0x245e17683ce8af7 0x9be23b871704dd 0x1c5e03f841b07e5 0x6645d881491095))) (q (q (w 0x4da0ccc06b10de 0xaa45d1822b1762 0x3b43f782a10a9a 0x2cf41078199033e) (w 0x353410589591686 0x3e40a38083003a 0x2a4c019843d01be 0x11841af8b3b17c6)) (q (w 0x31c17680d90892 0x66607b8008826f 0x225a09bc0c7026e 0x32c404984bd1572) (w 0x4dc0cc80c7183e 0x4de01980c717c6 0x11cc04e82cf0235 0x67c27a87ee813b)))))) (q (q (q (q (q (w 0x274457889b185a 0x1b7204ecb9f01b2 0xa5c58a819f17b2 0x229c018811b059e) (w 0xd7455c8003013a 0x31c176844908c2 0x4dc25e8b9f010e 0x51409f805a813b)) (q (w 0x3b43f7828109ea 0x205429d88c7033e 0xd7401988a7032e 0x13d42f2405b81b2) (w 0x226c5b9813f8536 0x17fc02d809f1776 0x2ae41f9809d0216 0x364224845f08c2))) (q (q (w 0x2e7c04380c705da 0x83202dc137097a 0xeb402c8885027e 0x36409b808700b6) (w 0x135202dc0c705da 0x16c48b409d857e 0x634273405b818e 0x5cc3cc410b884a)) (q (w 0x37c21e890a826f 0x1df202dc05b06c6 0x11da09fc70513f6 0x229a0a2c4870c4a) (w 0x6661f983f9097a 0x8c5b88c611a61 0x31c59d80ff1836 0x375a140c05b01f6)))) (q (q (q (w 0xd46f587ad090e 0x28044738235126a 0x153430a813500d6 0x2dc46988c0903d2) (w 0x10ec45a86170fa2 0x6641d88b310502 0x8c001843d01be 0x16c07f801d004a)) (q (w 0xd741768b3b1572 0x31c224845f06be 0x2f9c64488e080d7 0x2cc400e83f30a9a) (w 0x1eda0ccc0250046 0x204c3d68145828a 0x206c0cc83fb0b16 0x37c5b88d31044e))) (q (q (w 0xd7421e8c090046 0x117c0358ab911aa 0x3fc1768b3b0892 0x1c020ccc05b018e) (w 0x35c428c828189ea 0x2dc46988cbd0b16 0xec41fc83f30c2e 0x7401280230006)) (q (w 0x16c07f806b0332 0x31c224835f05da 0x8c4748bdc80d7 0x121c3f884768333) (w 0xa5e3db87ad0f22 0x147c574883904dd 0x1ebc3db8297090e 0x1f443d687b301be))))) (q (q (q (q (w 0xfe41fd83b11662 0x8c001843d116a 0xbb400e8019004a 0x117c230835f06ba) (w 0x2cec08581990892 0x3fc07d806b1572 0x32f2137c05b018e 0x20f2140c0030502)) (q (w 0x1e4409f8035090e 0x46c0af817f16c6 0x185c5008613046a 0x52471d4035903a) (w 0xfec04c809f028a 0x83c01a854d07e6 0x42c239881d044a 0xa0460481350f5a))) (q (q (w 0x11cc40e853d0a32 0x9bc30b8b711a62 0x117c035810b0332 0x1124176835d08c2) (w 0x6400e8ab91676 0x3ec0018023004a 0x31c21e80df01fe 0x166442f401980b6)) (q (w 0x1cbc32084af0f02 0x16c40bd852908a6 0x16e0b68746806b 0xea402680a306c1) (w 0x13620d807f0e2e 0x1ae21e80df08f5 0x10b203fc585033d 0x26b42214099844e)))) (q (q (q (w 0x1c3c485844f0172 0x135401d807906d2 0x884495409f819a 0x176c22b8ca28147) (w 0x3ee4a588250e16 0x174c1688c3d011d 0xba44b7410b833a 0x46e15985d71c02)) (q (w 0x1ba209ac6531829 0x1b5c265414582de 0x6662b48d0e8293 0x33ca137c4fd09ed) (w 0x22240ad42818616 0xa5e34f84210456 0x97a174c1ad1661 0x7cc2ea85e50b4e))) (q (q (w 0x199430f425f8722 0x7fc08780571402 0x1c32d8ac7033e 0xdc25e870304be) (w 0x112c0f98391195a 0x2cc40d582e91662 0x97e12b8008821f 0x27f414883450871)) (q (w 0x7cc1c88b0306c2 0x10e42ce8bec8523 0x179422482910baa 0xe241c683af000e) (w 0x179c1c8836106da 0x43c0f98b030fea 0xf3c0a7811e8523 0x16d464080330d5e))))))) (q (q (q (q (q (q (w 0x2f9417585a708c2 0x144222873d072a 0xe4414884d31402 0xeb42d742e983e6) (w 0x145429e80270012 0x25b21c4c1f30722 0x179c175838911aa 0xd740878b030fea)) (q (w 0x7cc1c8829109a6 0x2c3c6a542eb85d2 0xe440be82911402 0x179c1c482eb03e6) (w 0xba4148835d021e 0xfac46a838085d3 0x179c1748007075e 0x134c0878b030fea))) (q (q (w 0x1e0f983910522 0xd82148c1331bdd 0x16ba174c36d074e 0x2e6c0be84390be6) (w 0x5f608781f30722 0x9c01285f51739 0x16bc06a875f000a 0x67c27b8b9b06ea)) (q (w 0x7cc1c8875909be 0x10e206ac17d021e 0xd6c06ac0d51736 0xa44174898b061e) (w 0x5f6279810f03e6 0x262c25e83e509bd 0x5f41af84fd09a6 0x43c0f9839109e6)))) (q (q (q (w 0x9c2c3820a82fb 0x43c1ba85af0c8e 0xd7c29588d506ba 0x134c003817d0a96) (w 0xa461c881f309fa 0xd841e883cd01a9 0x356148817d021e 0xe3429581ff1689)) (q (w 0x7cc1c8835b13fa 0x1c0be854b021e 0x80c3ec410f8522 0x152c08780d5097a) (w 0x80e148800702fa 0x80c1c885ab0a29 0x43c1b080d5143e 0x1c0be81ef0522))) (q (q (w 0x12c3d3400783e6 0x2aac239404b80aa 0xc946554055971e 0x43e71486a681ab) (w 0x5120bec22116d9 0x17241b041458436 0x15c6fb8b928407 0x121401a421b83e6)) (q (w 0x1a8c23b42918a52 0xbae0b5874685d3 0x15b43a1430f8f22 0x1c3c64540938126) (w 0x1ef4635878286bb 0x9ba1afc7930e62 0x1e6c0cf426f8c2e 0xdfc144436d8e02))))) (q (q (q (q (w 0x67a1bac52309fe 0xc1458b410b8216 0xef4385820f0f02 0xdfe262869f0456) (w 0x16e42ad84af0645 0xac415585ff0ffe 0x185c02e837f0552 0x133442d87b103ba)) (q (w 0x7340fa805080bb 0x1e42028c05d0436 0x7f42ff405d80ba 0x1ba401a82a905fa) (w 0x1cbc2a887b30826 0x8840fa822303e2 0x1740e686d9041e 0x29f46a0819f00a2))) (q (q (w 0x185c25f87710f22 0x121423f881d0982 0x194c342403588fa 0x176111859080a3) (w 0xb4c0cc83ed156d 0x5242804199839a 0x185c391870a8437 0xdfe244824e8647)) (q (w 0x116a124c2491951 0x29844ae806f023a 0xc9c0e8860c8703 0xe260fb8a9a83a3) (w 0x14a21c6c0f307bd 0x18da1c8c71d07b6 0x25bc1478c83034a 0x20c41a643a981e6)))) (q (q (q (w 0x185c45d434d840e 0xec657c8416875f 0xf362728af309c1 0x2a9a1d8c1830762) (w 0x2b221e8c4e71712 0x87c36c43db897a 0x105e1b1887e87cb 0x106e236887d07bd)) (q (w 0x1cf21a0c3050681 0x12f45f4443981b6 0x110e64d8cf68877 0x13d20e8c19d03a1) (w 0x3643f744458a92 0x112e2ba862c8893 0x149a22fc2a90455 0xa4a230c5d9035e))) (q (q (w 0x235a236c81b1796 0x174c30082490a3a 0xb444b38ab888f7 0x2f82215c4f90856) (w 0x1bc14c41498292 0xa66182811d1192 0x134e1be83b90d45 0xdfc1db803b0026)) (q (w 0x1b0c0b6882d12ba 0x3a423b8641089a 0xa2a1bfc17b0d7a 0x97615a825d0b36) (w 0x1792145c3910199 0xa6e0d0829b0afe 0x321c3948a110e75 0x2f8c3d9844d0dd6)))))) (q (q (q (q (q (w 0x139c1bd84ab0102 0xdc6fd8b970a7a 0x60c01085190a3a 0x310c153826d05ca) (w 0x7400f8527023e 0xdee0198617000a 0xdc1bd82231781 0x73c397437b803e)) (q (w 0x2f8c0e7c7b30e8e 0x37ec55384e7030e 0x14bc2fc82d70a66 0xdc27a851906f6) (w 0x47c62182a90042 0x1400e801f0a4e 0x365a1bdc0330c2e 0xe4603281871b7a))) (q (q (w 0x83c5e081cf1bf5 0xe4404987910dd2 0x1ac44f941cf806e 0x209c32744f382f6) (w 0x36f43d3814d08d6 0x13cc6fd446b80ca 0x11ac5c08adf09e7 0x146c0e7818305ae)) (q (w 0x1bc6a6803706f6 0x9b415480170042 0x149c08f8c43054e 0x185c002801d003e) (w 0x370c68841cf8066 0x1940558dbd029a 0x60c25e80370006 0x11ae0cc84f286f7)))) (q (q (q (w 0x1bc6a682e506f6 0x310c153826d002e 0x149c0e78007023e 0x185c002801d003e) (w 0xe4423542e58066 0x73c00382e505ae 0x5c0378d4d006e 0x47c62182a704da)) (q (w 0x1400e801f0a4e 0x9b40cf80330c2e 0x7c00e8c43054e 0x2fd4374401f8c2e) (w 0x2a20e7c033061e 0xb4167818d08e6 0x147c30340a9806e 0x8ac117895f1916))) (q (q (w 0x113437f86eb0d2e 0x25243ce418d97ea 0x1ecc0c687950e86 0x272c395422f8066) (w 0x1cba172c7950f32 0x2a417287b3028a 0x7c01982a9045e 0x8be0bd86b11bf6)) (q (w 0x73c3a382c50f6d 0x1e44117801f101e 0x2a44d241cf8066 0x1a5c397862b061e) (w 0x1ecc186844d18d6 0x73c00f80330f02 0x2c844f240a997c6 0x6a41058ac1041e))))) (q (q (q (q (w 0x2a400f80330f22 0xc6c16186328153 0x1a5c55185db0dd2 0x2a43c041cf889a) (w 0x2a416b880e8153 0xa9c076819e845f 0xc0d48b3d08c6 0x1d921bdc01f0c2e)) (q (w 0x12426e8391827e 0x23b446c84d104e2 0x34543da82d10e42 0x353430b80050066) (w 0x83c0cf822f0152 0x7c0018b3d16e2 0x2cb200fc37b0046 0x256c011cc0903f6))) (q (q (w 0x8a054c1af15d6 0x1ba2011c1af004a 0xa9c61582211642 0x83c05482a90046) (w 0x12f430b80331202 0x8e5f181af003e 0x139c0af87dd0455 0x4740c287151346)) (q (w 0x345452287b505a2 0x185c5b88b15041e 0x44412a8be3006e 0xaa421480df000e) (w 0x47c00f81af0b82 0x27ca011c0330046 0x37ec106817d00de 0x1ac40d48a710392)))) (q (q (q (w 0x96011801f02f6 0x37ec054cb4f0f65 0x13d440184cf1002 0x7c012810b0046) (w 0x5f60408ac08217 0xbfc04980df10d1 0x30ac68a8a49054e 0x185c0018033033e)) (q (w 0x9408581a902fa 0xe5c0884025803e 0x6a40128b59101a 0xc25e801f0046) (w 0xc5f98b58803f 0x1a011c089003e 0x53a012c00508c2 0x9dc04986730972))) (q (q (w 0x42e0198275059e 0x1dfc3c289cb0f65 0x1ac4019879111a2 0xa4a088c72f02f6) (w 0x53e0af80930a9e 0x42c14f82350221 0x1bc0cf82d50792 0x6fc1cb8d4d0102)) (q (w 0x10840018b37039a 0x149c0448025098a 0x8c002801d0352 0x1a5c1de87808217) (w 0x8d44684111889a 0x444154832d053e 0x6bc24d8672835f 0x10842e980330f22)))))))) (q (q (q (q (q (q (w 0x42c0cf814f098a 0x149c59b81bf039a 0x7c00280030066 0x20400b806f0352) (w 0xf3c00e80230112 0x16ec67d401d803e 0x18840c687950f3a 0x8e22686ff0066)) (q (w 0xa404d802d11ed 0xb616a835b06e6 0x10ec658813f0bb5 0xb4179876717c6) (w 0x67c46f820f003e 0x82c0198003167a 0x203446285d3004a 0xb60d482a5003a))) (q (q (w 0x9b4153802301b1 0xb415482cf05a2 0xc59e819f004a 0x8e0d4801d101a) (w 0x9621185891bdd 0x12a41cc838b0051 0x6bc3c8402989ca 0x57c10681bf0066)) (q (w 0x11841cb80250052 0xf3c29385d30416 0x74011880d000a 0xe42012c01f0352) (w 0xcc012849b0526 0x2034105817d041e 0x7c00e81a90046 0xda450e8d2a8047)))) (q (q (q (w 0x2794544832c804b 0x83c00f8be30dd2 0x203401180f70416 0x2f8a00ec1a9003a) (w 0x8c07b801d05d6 0x283c2dc888e803b 0xe8c0e140238fe6 0x1ef466b874e8053)) (q (w 0x366c5dc817302d6 0x23d4171402d8f32 0x1cda04dc22706aa 0x5cc3be40f782e2) (w 0x53e25581068217 0x6360f481f10601 0xa920d7cbc515d5 0xa3a0e1c617168e))) (q (q (w 0x1a1c11f83091a3e 0x1f402f41e9898a 0x206a02fc17f0012 0x67a117c221043e) (w 0x206c004847314a2 0x36ba13ac15f1b2a 0xd4c117c225045e 0x319c340429382be)) (q (w 0x7ac10381a11ae6 0xd540cf82a90656 0x57c18280cf11ea 0x33e11780330ee2) (w 0x8fc30e89b107bd 0x9e41368184845f 0xa9e2dc834284db 0x832085c10b0f05))))) (q (q (q (q (w 0x1872171c20b1ae2 0x5943ab42eb98ce 0x187419b886285e7 0xb540298c9c8657) (w 0x14e27389e9138a 0xdce1628be30e7d 0xcea1bdc08312b1 0xcf40cd84c703c6)) (q (w 0x284c54586a11612 0x1814584433d8b7e 0xa2419e840f0992 0x1bac37f82b7055e) (w 0x1334226864b10b6 0x2b4c60642af890e 0xadc0af8874856f 0xb643df42b7981a))) (q (q (w 0x1d3215bcc0d056e 0x1cd215bc2b702da 0xade3b182b702e2 0x1a2c18988dd06b1) (w 0xe3a165c2cb0cba 0x1214165826704d2 0xe0c12881b308fe 0x18f43618c5b051e)) (q (w 0x195c32c865510b6 0xdfc2184267847e 0x44009857e8597 0x10402185468627) (w 0x17ec2e483a48083 0x8fc147433d8c2e 0x2860508de686b3 0x185c1688c850bfd)))) (q (q (q (w 0x1eb4244874686ff 0x135470280cc8717 0xe6643c819e8723 0x1cbc1d1c0750f3d) (w 0x158c18d8342874b 0xb04317885f0c66 0x1e4401d80790222 0xcc48280cd0f3e)) (q (w 0x5ec320844d0e1a 0x37c07c837f015a 0x17fc2dc8d4b0546 0x185c0ce826105a2) (w 0x7c64684bd08fa 0x2b6241848d0716 0x1cbc062818719a5 0x1e7c3c880750f02))) (q (q (w 0x185c07380cd1bd6 0x190401984bd006e 0x1134386869702f6 0x3e61c58c8d08fa) (w 0x2caa088c391033d 0x241408e819f0142 0x3e40bd8641003e 0x1d1c1c58c8d015a)) (q (w 0xaa428984e68143 0x46c62d81870f22 0x1d43b887810e5e 0x185c0668deb0f3e) (w 0x5ec32084bd006e 0x1314343844d0d2e 0xe2c63a8c8d08fa 0x25e42ff40ad8142)))))) (q (q (q (q (q (w 0x444130c617115a 0x11f405684d9023a 0x1d1c0508c75191a 0x1d5c3df87288143) (w 0x144c16d877118b6 0x57c30b87910066 0x1e42056c4c50d0e 0xe64187411196aa)) (q (w 0x1dc41ef82350222 0x5840b480ad17c6 0xdc0af84e702d6 0x40c646847d0716) (w 0x2863a380a1020a 0x1e42056c09f0f5d 0x2a8427383ff1872 0x61c3d987b10236))) (q (q (w 0x1c343438c6700f2 0x1c32086970dd6 0x135406686ad0b3a 0x2b40bd844d098a) (w 0x3e46fd87710f02 0x12f401b847d01ce 0x123c1c580a10906 0x67c08e826081f3)) (q (w 0x39c081c39109aa 0x1d1c23e848f01f2 0x1d7435d87be81f3 0x3e423e830f1ba6) (w 0x123c07c81610142 0x29c3b840a18e8e 0xec00640f98f6e 0x20d41628905020b)))) (q (q (q (w 0x39c05087910f6e 0x5ec320864d0066 0x3e4088c44d0d2e 0xcc07c42c18142) (w 0xb0605082c1183e 0x17142dc843d0b95 0x1c4435f8707139a 0x1be2168c2c504aa)) (q (w 0x1a5c0dd81e300f2 0x1ba438580cd09aa 0x78e162844d0c96 0x4460198c1f0221) (w 0x284165c2cb0ee1 0xbbc20d437f8222 0xe02177c61702f6 0xbba1c5ce150fb6))) (q (q (w 0x1f043b982b901d2 0x44416080a106fe 0x44615c82ee81d3 0x43e08783270d4d) (w 0xcc37f85bb13bd 0x1ce207cc0f9089a 0x3e43db42c18e0e 0xd7453c40f98142)) (q (w 0x4443b8435d9626 0x26840c482948223 0x78c1688780852b 0x78e25e879f0f22) (w 0x78c168c2ef0ee1 0x3e405087b706e6 0xdcc3db41e381d2 0x5ec603864a85df))))) (q (q (q (q (w 0x78c1ae82ef05a2 0x3a43db80f9097a 0x442074c0e70142 0x31d405087b701f2) (w 0x3a63a380e90066 0x18f435c825d08ed 0x44632c80f98fd6 0x5620f1c7f71219)) (q (w 0xee417440418082 0x1af41be80130076 0x1c7426a80cd076e 0x97640487ad02f6) (w 0x4c1db84d30a51 0x11dc26a80cd0076 0x922168c17b0d7a 0x22140d58859011e))) (q (q (w 0x1e7c0068ddd0552 0x1af434b803b00de 0x12f400f864d0c82 0x5ec22684d5019a) (w 0x3a430b879104ba 0x412006c0a101ce 0x263432686410d2e 0x5ec22684d5019a)) (q (w 0x39c00687910ee2 0x185c215400d8142 0xba61ca88bc8493 0x1d12177c0a104b9) (w 0x1d4259871f030e 0x284066879f00de 0x9240cf801f097a 0xdce177811f01d2)))) (q (q (w 0x1af43d082d108f1 0x1ee2168c17b0e1e 0xa2e16887a30516 0xb4600680e706e5) (w 0xf7a177c0e705dd 0x1e408d82b303ce 0x1a5c34387910076 0x13540668dfb0c82)) (w 0x39c0bd844d098a 0x11b8ee2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,218254266155014),(3,129208120254578),(6,8228112631573516648473),(12,14161666199),(14,129207717257351),(15,123710024900743),(17,62480652995110302999604781916407660623),(18,846785747288899124062220148751),(20,13355924648407215857675),(21,4739202393216782223704139282840364512258031630),(22,1080985969245421601),(25,1581239),(26,616561544262932356033193713753),(27,15101321425),(28,1008901434487865377),(30,264937304471315608136763785234),(31,6368961373794592717348336134709297),(32,10552019549200209526795),(36,66497856892333821558685842),(37,56825823015510043947835531),(38,64080706283422559432220811),(40,842273746169413746),(41,39881606799421242133939348386352464017),(42,842266599142596623),(43,1121525515335147634),(45,10201341985),(46,132506990543021),(47,72845455184465334885294214),(48,75263934238195073376559248),(49,8302039239802601447538),(53,188030649950359),(54,12322933991431280402446),(63,106114952962201),(65,113812004331655),(71,1121499123901980838),(72,846779545692635279),(73,105563317993505),(74,102262165217297),(75,33853944816841031007215656),(76,9150670556728430960812),(77,9150670534185221095576),(78,102265050628118),(79,513466987670929430),(80,14966521945),(81,1062952328007753873),(82,62871559003796005113151628),(83,544998782736457753),(84,108208011521562439939153999),(85,557135888647129120346935074961),(86,1035890591759859734),(87,106115489833105),(88,297139765530791377438882824240),(96,12214075406),(98,7708108006277486446398923562508320),(102,2147663886),(103,67706967192896135601332257),(104,34155106238985176296456209),(106,842272646657949843),(108,16577388658),(109,16712130674),(110,534854175943384603354314457224),(116,16644825240),(118,100617462112370),(123,1080943082923106337),(124,127243907144467898371072022),(125,36271980955053267146473504),(126,13577312604388663763017),(129,9187482970184065744918),(130,435608955238943130092068502452693658419215),(131,66528171884636),(132,117277610963797497126060049),(133,1008911882129981473),(134,102816485367922),(135,102814874550386),(136,86744892187377821018415126),(137,136905640812658),(141,557140422377234081393397727257),(143,1013432524591038578),(144,123160268775567),(148,2139948428184489377798),(152,544751652587908354480348020884),(153,123709286916303),(154,129205167063197),(155,1080969471202172961),(156,1108019663919792242),(157,132504104640691),(158,9150404801458388541468),(159,105565599793213),(160,68010268680585699823026331),(161,467996951341241270804879163528),(162,62126769504273),(163,136903090692231),(164,517972787999858726),(167,121504155983980),(171,477898052143236709364678213654),(186,106114684649632),(187,1121523865665069209),(188,544755279439118145865691332752),(189,428),(190,132502292406407),(192,287),(194,1108019662846050418),(198,102816216883354),(202,123708011643025),(204,132506923557037),(205,222104838832168),(215,127005875413142),(220,960670790183500471466681696273),(222,1612345298024603689),(225,1004403334365626518),(227,1099002567986659442),(231,1747463180235702304),(232,8670811987840976789619),(236,8486502173637977514081),(240,2250764014361141116938),(241,299616552599090947814964453431),(243,34456525915544701768908806),(244,284750087718917324351973015567),(246,157242376847386),(249,129208120270962),(251,842271545871089778),(253,15705333875),(254,134705409581170),(257,1121531011081502901),(258,96768432914471),(265,282284483509808785101831847968),(267,135804921208946),(269,57181517660198),(270,4132304886632550826000),(277,1441187618644951072),(278,3691249690),(279,58336574272455841167917078),(285,11585073224685896048666),(286,1318502717786347765770225310580742),(292,1121518915044155506),(293,819754100241612915),(295,1585320401054597152),(296,1585320401323098144),(298,102816619585650),(299,100617327632498),(300,1098981675721973874),(302,123151208153110),(303,824257147361607794),(304,9187482970184066965658),(307,47688387066076452159186726074458505238),(309,8302030243050049241230),(310,1108000969470681202),(311,1099002568859394162),(314,67706930258875593616605217),(320,1414166021082071069),(324,1693419988130267224),(325,8486511193478528237590),(328,6862837367097977470998),(329,8265010643114323091489),(330,1013416031379759249),(331,15975628001108501463062),(332,7084400999752198979616),(333,4990032366710586056188997216821318),(334,70730646814484620961644594),(339,208923651833916),(343,4464621029776719011873),(347,128649974784033),(351,12483526683),(352,1945621567195512857),(355,123155772473377),(356,36269877760486248263516184),(357,100062068408345),(358,13872496542763753201761),(360,8228112648618429906969),(361,132506923417773),(362,8855495625551656878252),(368,1693419988130267192),(369,12080955534),(370,100954161410910393748545600),(372,9187582063121241071730),(373,702624767815409719),(374,14161166451),(375,1008928922278297625),(376,224306882355276),(377,837755296960430113),(381,74962256289212361784475745),(387,129207784562827),(388,2914878330061172637728),(391,12886147105),(393,517972787932028935),(394,126449206550542),(395,129204697047182),(401,67404366244613519273361434),(405,34759015656392787813941270),(406,9150422813657874776121),(407,1121523313359126711),(408,606661047702247088627119480946),(413,208914457788476),(414,9187523506430950154355),(415,1441187618913452064),(416,117279825469370839987658784),(417,208914994790460),(418,9187586561774139834552),(419,126456052449450),(420,792726996596965408),(421,16711925874),(422,777484682131209762424064794674),(427,869295894964731965),(428,11437499272096353927190),(430,69520835551174243125567510),(431,8855446067262715461728),(434,1585320401323032608),(435,1612345298024800329),(438,1058470172212813938),(439,999912929011916939),(442,113652235457531251960594505),(445,128656753483911),(448,1288158698594033696),(449,1585333595798208544),(450,124806180986995),(452,8670811972445465002098),(453,8670811923511693991968),(454,3758546994),(455,208914994659388),(456,102815947292694),(457,1117028512710443123),(458,136905641074802),(459,15436898419),(461,1107986125795041427),(465,13824565263),(466,13825605647),(468,767558189237436502995233816586),(471,9187519002831322947699),(472,1013431975841865881),(473,1630361895557537869),(475,53332488683552),(477,129205569806512),(478,1441187618846343200),(480,1288072927828508689),(481,9150693070327313481842),(485,1117025214175879373),(486,8302034751047723122845),(487,14899667058),(488,4564077013788643414880456306491537),(489,586851588373261827712784408718),(493,1013430876330262673),(495,30790016974870),(498,1058472369222762669),(499,14027415695),(504,8191349778607792300230),(506,8892344075503846113422),(507,72845971923012668978757774),(512,15054128484548048707616),(513,869298094256513184),(517,15200626076826045120544),(518,36573585076520139421384721),(520,999899733798363233),(523,1013423729370464327),(525,609129972398562387859543089174),(527,8892384607900492439694),(528,3547423),(532,842273746773524594),(534,9150670556728430821548),(535,132506252378321),(536,5906153527),(537,132506654941329),(539,1053968764427460658),(540,1121520566325100658),(543,63228496027733),(545,9187564039927510597789),(546,8892366596250828980400),(547,102816418054286),(548,1017914133247574130),(549,911194596387694629045058412592),(550,413),(556,34155733450810477121011761),(557,129205166882958),(558,74357276830019895254466674),(559,1441253589946597408),(562,136355885293748),(563,37222278560237887437003879249375002760),(566,1085489568873054241),(569,12081045649),(570,12618608887593540714578),(573,59488003666212613389503346504907972711),(581,930967483828802901044206403624),(583,16643727385),(587,7084391982655930638369),(588,9187591067023034753231),(589,1085491220153868441),(591,132504104689824),(592,1080993118353473706),(595,842266599142613106),(600,53331682918429),(610,432),(613,420),(614,416),(615,424),(618,2147696662),(619,72544183117861903179186236),(642,891425031574052344718489354278),(645,1112517216568737962),(646,1035933477075992609),(648,8671010157221442306190),(651,1044962122310926407),(656,1657386792259280973),(658,13208413748962376736809),(660,53332220182560),(662,8486430115497002532998),(664,1121523314298642585),(672,842273196212314227),(690,33853944816841031007174696),(696,9150670556728430928048),(697,9187586561773871497331),(700,2454458798287142560720491316052000),(701,4464621025926280831008),(702,9003029042994028437618),(703,517972787932479526),(704,75264709150085297980473459),(705,846779544618713202),(715,1103484175300837491),(716,14352854951277199802385),(718,9187564043225643221106),(722,63779392733266),(724,9150693070325501280370),(726,9150693070325165736050),(728,53332488618016),(729,1035941726299537547),(731,846779546565165170),(739,7785513052),(743,1121511768487010418),(744,9187564043226314293363),(749,35738154827808),(752,4464548965583463874592),(753,63145794026134200302842725932959539257),(754,1108009765093654642),(756,32989308600346),(757,11806208971389213605905),(760,436892599463444502),(774,6936818044912748806259),(775,931005871798895159290219675704),(776,68312536884846371527663730),(778,73752813929218680074698866),(781,63145794518835847095676069033602940976),(785,544997684231733304),(787,11806461178465904492561),(788,4464621029226963468367),(789,96722588789153246367678496),(791,213856219643910),(792,8486502186836680622214),(793,213308745809960),(794,34456525915544702910005266),(795,222652312666118),(796,224851335921670),(797,224853617901608),(798,3449143),(799,75264487744095128357601395),(800,3514655),(801,3547451),(802,74355911613330254497890419),(806,3514649),(807,1099002568859426930),(808,544971292731113504),(814,36270136028414079079350296),(815,9150602976892342558834),(816,9150621010532305518689),(817,1108009763550158962),(819,220455571390504),(820,3187043),(821,3186987),(822,846779544820039794),(824,3285329),(825,1288131758478589966),(826,1085496716772614289),(827,3186995),(830,3350835),(831,34759015656393339046199318),(833,3416379),(835,3547447),(836,265739867953274902),(838,57128423450335020332531856),(839,12987016787981905428497),(840,11806758473767282212896),(841,12685050027),(842,15053088161830823198752),(845,1058472369222803598),(846,8671010148971548123274),(847,3547457),(848,222656742391880),(850,130872492159033435205402646),(851,103366643630194),(852,224306009833544),(853,851280397144834163),(854,113259361599510),(856,3514703),(857,222659225526348),(859,1112517766459023561),(862,3514711),(864,74962293200719307437859016),(866,1085496168627527856),(867,1080993118353473709),(868,842273747041992818),(869,1085496717712416973),(870,4464634545524142047297),(872,13208413754460270772303),(875,3449191),(876,1058472368484516013),(877,1504317184104259663),(878,1053944578997272718),(881,3416427),(882,3481963),(883,6936818046562150465651),(884,35737886392352),(886,129204428840975),(887,62129588273200),(888,9150684067525970772082),(889,74357461229898390192660595),(890,3416435),(891,3449203),(892,6490532023206920968054703158140934),(894,9076635854411373011059),(896,1017936123883069554),(900,36573880323514957748928556),(901,35738154893344),(903,56630755057686),(905,8486502187386772472008),(908,1004418178309595250),(909,1745010702),(910,5906153494),(912,1121515066753458342),(914,6899902032168378056819),(918,1711431637256331309),(927,1116998272919207993),(932,927841588460388378),(936,932356183070220359),(938,6899902032168512184435),(947,123708950913169),(951,7121289991996908454002),(965,846779546565034118),(980,508942496047562769),(993,9187591041181961060522),(995,8670811988389457379462),(998,9002880405514828873842),(1002,708119233924907908056098160646),(1003,72846082666535202197864605),(1007,1117015865776078881),(1008,9150449853955188408377),(1009,35737349390365),(1010,1008919579114192929),(1011,869297544567668850),(1012,869297544567799922),(1014,596758433233301074223644999712),(1017,13872496542763753201752),(1020,1121530462130856089),(1021,297140067983800868063471370289),(1022,1035951072483262497),(1023,3099395317540793450536),(1024,3481959),(1025,124257364795506),(1026,544999334170386520),(1027,1441187618913386528),(1029,128656485195914),(1030,129205166981262),(1031,1004403884255551623),(1032,123616834501677389017579552),(1033,1121530463204868210),(1035,66526963695648),(1036,63779258589276),(1037,123158188392481),(1038,1121515066619011186),(1039,1108013067185733767),(1040,8228072115122340020338),(1041,11437526296992653131814),(1042,62129588371516),(1044,208923651702844),(1045,9150666030035837517881),(1047,1585381974309830688),(1049,517973337956999210),(1051,1085491219751624864),(1053,3514721),(1054,29319845722916825407553568),(1055,3481935),(1056,2398342472750273396758),(1057,102814874558598),(1058,86322065752122),(1059,16644833369),(1060,127005875372202),(1062,396355253806825498),(1063,15503605783),(1064,108203325485551235583762470),(1065,96768634241163),(1066,579425458704555253046377447483),(1067,127005875388566),(1068,609136322395318605259088117875),(1069,3416445),(1070,12953485489),(1071,213310893555784),(1072,102815948390539),(1074,1121520016837492759),(1075,1121528812595183789),(1077,132504104698040),(1078,72542264336719364770725942),(1079,16510623951),(1080,1013430876128878737),(1081,12685090988),(1083,106113409425441),(1085,1121520014421336178),(1088,8634076139976448901318),(1089,3800398617788012560401),(1090,127005875323022),(1091,102815478431883),(1093,13208413754460270542886),(1094,8634112177563386011744),(1096,102816149545099),(1097,113812004274315),(1098,1117015865373171770),(1099,1013431976445845649),(1100,1080993118688862322),(1101,129204428611723),(1102,9076640358562769608851),(1103,97311141593120),(1104,3481969),(1105,129206173802669),(1106,131957301846188),(1108,8634076139426088599690),(1109,851282596570955932),(1110,102816753819802),(1111,113811266052235),(1112,1918659564040838266886),(1113,55616491349509745386061958),(1115,1085493966584332461),(1116,1053944578527314058),(1118,132505379938511),(1119,129207784136843),(1120,129207784038539),(1121,16712130787),(1123,132506721820814),(1124,12684992654),(1125,1035927981263085710),(1126,74962293200720958181851343),(1127,13355960682153647882282),(1128,35738087735338),(1129,1612416766616289350),(1130,1085491220020134095),(1131,13208620921142909927527),(1133,1657386792460615728),(1135,1080969475833340048),(1137,136904298930380),(1138,1112510618559701134),(1139,123157450194977),(1141,8634112159971199967296),(1143,544997684231807032),(1144,75264709109551254214213799),(1145,102262299353139),(1146,106115020226720),(1147,9150598492535645274264),(1148,837732756368056342),(1149,869297544030929050),(1150,8228175704512919871641),(1151,69823694258443849932603507),(1153,132502963167313),(1155,1121528813870317745),(1156,11806461178467179749408),(1157,5503500310),(1158,66528171720760),(1159,869298094323687600),(1160,74962256307210263055564860),(1161,517976086736068650),(1162,1693472765024043112),(1164,1441187618644819997),(1165,130307833176236),(1166,1630365194696540234),(1170,62129588469840),(1171,1121530463204991160),(1172,123709622419609),(1174,1085496168627806416),(1175,8892375597952793968813),(1176,134702725243050),(1177,1288061931168702486),(1179,11806461178467112640544),(1180,132502560841867),(1185,106114483224718),(1186,12987052816778052313120),(1189,63779258589244),(1192,7859263322892843270280),(1196,1053956124741918855),(1198,157233854021658),(1200,1013416031648391321),(1201,69520909405732027682111622),(1202,13208413754460270772294),(1207,170428060852274),(1209,9076843046387410649288),(1210,129758144356491),(1213,1121530463808970968),(1214,8855495606857677193355),(1215,63778922963036),(1218,1085496716571312273),(1219,891425031574052344718489616454),(1220,9187586568370404130969),(1222,105563317280823),(1223,1013431976244936864),(1224,8892389116445841531050),(1226,1121528813870252205),(1227,1288072926284955665),(1228,101717107900569),(1229,129204227285131),(1230,224854490456104),(1231,106114684551310),(1232,106114483200145),(1234,1040432681274515591),(1235,8892344075504718160017),(1236,9187491980680044454033),(1239,157239759601690),(1242,9187564044875917402320),(1246,940945658153457405329261953104),(1247,8892344075503913009312),(1248,16711999710),(1249,74659803473379271898685640),(1252,96768433021074),(1253,1504264404861575185),(1255,1666466560019808338),(1256,15503966391),(1257,1288072926284922897),(1258,534850550051355962556565028998),(1261,614091105900292574227858055366),(1262,10469253137),(1264,8892398124748231852202),(1266,35738087718944),(1268,584378731273543599210492444832),(1272,1504253408134668358),(1273,12323506031602050916366),(1276,1630361895557636173),(1279,136355885252797),(1280,1108009767442727026),(1283,103366643654795),(1284,1035941176878358592),(1285,113810863341714),(1289,1657386792259428429),(1291,1085496168560591049),(1295,1085496717980852429),(1296,1121528814004502732),(1297,1121523315976560841),(1299,136903761952921),(1302,9187586566721338155123),(1306,1441187618846277664),(1309,846851936420366504711005265996),(1310,914334090999971996),(1312,13208918158718316372047),(1316,1004403334365520010),(1318,126456051843095),(1321,842270998732841130),(1322,106115422945453),(1324,8486502192334641946826),(1325,12618117938603604172822),(1326,1117025214511497389),(1328,157233854021646),(1331,1085496168627699915),(1334,1085481872359006368),(1337,1612416770911297606),(1340,8486430120988654436374),(1341,614088989948030818806362538136),(1347,1121530462734835865),(1348,16711925943),(1351,1121523865061097655),(1354,113812339654689),(1355,132505044074641),(1356,8228090130621636223126),(1357,129205167079578),(1359,4464621032526035189812),(1360,224854087524358),(1361,1441218405574549536),(1363,123709890822301),(1364,34456636596009144026218502),(1365,102816485294234),(1367,127005405356167),(1368,132502560841870),(1369,129205234262170),(1371,132502762373262),(1372,14564352146),(1373,1035927981263011974),(1374,109412816633991),(1375,1053944579198648486),(1376,132502292406414),(1381,869297544567718041),(1382,106115020071065),(1384,869295895300276381),(1385,12953559197),(1387,103366643761299),(1389,106115288629401),(1391,1117025214578606253),(1393,98416425255046),(1395,1657386792460812368),(1397,127005942538390),(1399,4243124977508542398470),(1403,128108541304966),(1406,1053944577520648327),(1407,13651644520637265666098),(1409,129207784546474),(1410,113811735674913),(1412,1657386792527921232),(1416,12322934001327489499150),(1420,102815814008966),(1422,12953542829),(1424,12886081569),(1427,1085496168627437740),(1429,102816283992218),(1434,12619095225768245116946),(1436,102816753819818),(1437,14832787602),(1439,102815948292238),(1440,134702725169291),(1444,136902151184556),(1445,10469777501),(1447,108208011494538635434139727),(1449,8634112154473641828406),(1451,7121285482899320234127),(1452,1058470171071963274),(1453,129207784521915),(1454,9113745542284175786150),(1455,12953559227),(1456,14832705692),(1457,15033663581),(1458,2877773149089082458118),(1460,127007485984903),(1463,123709286916241),(1465,127005942538416),(1466,1004403884255740070),(1467,132506923581613),(1469,9150666052578712469664),(1472,15906218150),(1473,12987016787981905813536),(1474,1121523313090437255),(1477,1085496168560730313),(1480,8892344075504718643412),(1481,8670987650768714465450),(1482,136355549880537),(1488,4787193422950786419182440184782988),(1491,8634112156672665083962),(1492,1116994972370542650),(1493,136355549880529),(1494,14020606488585574252603),(1497,1396182409300860978),(1498,1080981022584717456),(1500,1080969473349779489),(1501,11812520075),(1503,9150670557824788332686),(1505,9150693078025170075783),(1507,8634076139426289926282),(1511,134705946517685),(1513,65288783476248604570755208),(1514,74961998034774437586477204),(1515,1711429987989159996),(1516,132506923204750),(1520,13208386729564038815782),(1521,1499200),(1526,131957167767739),(1528,1085473625619136665),(1531,132500883095591),(1532,11811479567),(1538,9187577558970179969174),(1540,129205166858375),(1541,1121523862846480534),(1544,9187523506430144848025),(1547,85772310077578),(1550,1121496924475826326),(1551,123158188458017),(1553,8634076139426088837262),(1555,129758144512187),(1556,130306155094188),(1557,102816619585708),(1559,8302034746649475555481),(1560,8486515703133456908449),(1562,224852074258438),(1565,1950094376739143712),(1568,4464621029226359218201),(1572,102816283992203),(1573,16174710961),(1575,1080993118353236138),(1576,1288072925815160849),(1577,127005942538418),(1578,66528171753532),(1579,1085495068646301872),(1580,5030616993865876554747850454548614),(1581,11437499272096421175318),(1582,102816753746090),(1586,103366643785875),(1588,544998784414605372),(1590,544988887400448032),(1593,1117015862554853409),(1594,12215058455),(1595,10469515297),(1596,102266795671575),(1597,3473521),(1598,170428060852262),(1601,1819518574713471015),(1607,106115489857681),(1608,123708011675793),(1609,136901614207129),(1611,1504258905759932430),(1612,1540367422203674646),(1615,222657614946376),(1616,1085473625686319257),(1618,224306882388040),(1620,74355800923858063028699251),(1622,15503966322),(1625,129207784308875),(1627,113811266027659),(1630,8634008573884658434183),(1632,113811735838855),(1633,213858971246598),(1634,1121530463808970936),(1635,9187586568371209437337),(1637,1085497267669303441),(1638,15033958433),(1639,1085496716705767594),(1640,1013428677307007121),(1643,1013431972486389905),(1644,1013430876330533009),(1646,33853944816850376856051752),(1648,11812519951),(1649,4462635249165735560861499163648144),(1650,11812552743),(1651,113809252540550),(1656,213858702778378),(1659,9187564039927511089312),(1662,9187577554574281023641),(1663,2176950012070290743302),(1665,9187491980133442781341),(1666,9187491980683265704093),(1668,15906275499),(1672,129206173704365),(1677,113811265994887),(1678,9076838540037661843590),(1679,3288653839),(1684,1121532112740901034),(1685,2914846787819471519759),(1690,129204227285134),(1691,102815948218510),(1693,11437526317883373985814),(1694,1107986123713880103),(1695,1121528813870317752),(1696,1490967),(1698,10470252679),(1700,3579087224651779645480),(1702,12483518599),(1706,102816418078859),(1714,1085496168627544240),(1719,1080992568462647392),(1722,1288061931168702478),(1726,113261912113175),(1728,131955220553809),(1730,8228076619823156764810),(1733,106113610784921),(1734,12953297049),(1737,869295894964707473),(1738,123158188490785),(1749,8671005645374336647302),(1750,106114416091289),(1753,127008761233591),(1756,8228072115124017766550),(1761,121509860958346),(1768,9187577554574280925337),(1769,10201727009),(1770,85772108693537),(1774,1540357522304131094),(1779,842273747645841542),(1781,1288131758478589974),(1784,132503769145517),(1788,8302007725051442626717),(1789,15101321294),(1800,1085497266461343889),(1801,132506923311291),(1805,14228807835),(1807,34456636623030742931537938),(1808,127007485935751),(1811,1035952721482965170),(1820,3408064),(1821,12886179873),(1823,1053947876390813729),(1824,188028702883910),(1826,1013416031581208729),(1828,869298094189404320),(1829,1396179110363332663),(1832,508965588275159088)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2452350 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x190434b81050f21 0x135406682ad0c9a 0x28408d817b089a 0xb44177877101ce) (w 0x684146400d801a 0x7dc52940e7852e 0x4160e48861040e 0xb2a006c30f0019)) (q (w 0x1eb4050800d0066 0x46e6ee879e8143 0x32440ca88c91691 0x334628806f0e5e) (w 0x3a4262879f0842 0xcc0508c75097a 0x2b43cf42ad801a 0x26845a482948597))) (q (q (w 0x3a46e981610eba 0x3605082ad001a 0x1d1a050c03307c9 0x2274004400d801a) (w 0xa5c03782a9110e 0x3a6006861702b6 0x269457580f510b1 0xa5c03782a9110a)) (q (w 0x6ac006861702b6 0x23fc154889e852b 0xa5406f8aeb035e 0x5ec32084c517c6) (w 0x36cc1c28848855b 0x67c37483ef041e 0x2bac0d782a905c6 0x37c6a08be30356)))) (q (q (q (w 0xb4642384bf04ba 0x37aa088c1110701 0x331411982710096 0x19143208a0b0396) (w 0x3d457185971952 0x23c0bd82ad01be 0x2e145758c5316e6 0x3430b82d70356)) (q (w 0x9e45ec404b85a2 0x19ba047c97b1a7e 0x111a0d3c1a70c6e 0x23cc2d041cb84c2) (w 0x284c42f866909da 0xcf42ff851d0b72 0x1bac006861705ba 0x8ce26686f5089a))) (q (q (w 0x7d415488f10aa1 0x73410682090d4a 0x1ecc3b88233033e 0x14fc22d808f0f22) (w 0x47426284fb0c2e 0x23e066806f09aa 0x14bc48388c7164d 0x25fc2618b0883eb)) (q (w 0x17fc2ac851d0b72 0x185c16e8233067a 0x11f422686eb001a 0xa3a119c48508fe) (w 0x67c36e81a111e6 0x1a1c3b887b30466 0x8ce066806f098a 0x11f423f8485011d))))) (q (q (q (q (w 0x23c0fa8232811f 0x47403781cb0f5a 0x12c27d84d5019a 0x12c6a082d108fa) (w 0x72e6a0825c811f 0xfa025c04b011e 0x23e62d803f866a 0x442025cccd0095)) (q (w 0x1eda088c79101e6 0x1afa07cc79101f2 0x24da0fac4791876 0x3e43db87910d32) (w 0xfb4688426181e6 0x9c60e68207041a 0x2322156cc4f1725 0x28d2168c8a307da))) (q (q (w 0x1a7c3438643011e 0x35609580d4811f 0x67a177c2d7065d 0xcbe006830f9492) (w 0x28ea19ac0f306b1 0x2e0c202836913e2 0x17fc29a8202867b 0x289c0cf82dd1822)) (q (w 0x1cca101c00d0c2e 0x29821acc7750782 0x1e543ba8a4d03d2 0xc3a1b9c17b0c82) (w 0xe5c5bb84bf060e 0x1dc21bec00d0096 0xdf43c0884704c2 0x2ddc25f8a1f0406)))) (q (q (q (w 0x1dc2101c04b072e 0x35c08b847d0222 0x1d54604801b0f6e 0x27846d5880d1822) (w 0x309c0cf8b3907da 0xdf410181d516b6 0x3425f8a1f16ee 0xab2088c04b072e)) (q (w 0xc1c19741cd839a 0x350404784c48407 0x1e44130c7810ee2 0x4440e682030a7e) (w 0x2fb40258397097e 0x44602583970222 0x185c3008a730e41 0x1fe2101c00d05ae))) (q (q (w 0x3423e8471139e 0x325c4818502855b 0x1474463437d86d2 0xda41be850300de) (w 0x177c374437f8446 0x1ec421b8be1041e 0x68421687b70f22 0x1b5c6dc81c3046a)) (q (w 0x211c12e80df0996 0x444025800d0f5e 0xab427587b0870b 0x133437a847d0406) (w 0x1ec2156c4cb0dae 0x302c0d0851d17c2 0xab412e80df0386 0x132c36b819f070a)))))) (q (q (q (q (q (w 0xe1602581110f5e 0x1ec21ccc04b0f5d 0x164c28e83c18292 0x7bc0d08ab707d2) (w 0x12c1118adf1702 0x127449743c98222 0x245f0847b0a3a 0xb5c65481a10f62)) (q (w 0x44426586d70792 0x22bc0ce86170dfa 0x3425f83850446 0xfa42c843858732) (w 0x7246f8820903f2 0x2d0400443998446 0x11f424387b70ff2 0x9740068a9901ea))) (q (q (w 0xdee1bd8a9901be 0x12fc1cc800d097e 0xe1608883850f5a 0xdce3d183730f09) (w 0x28b455f858b12c5 0x211c64981b10c02 0x164088861708fa 0x3402580871576)) (q (w 0x6c61c284bf0006 0x6c429487511c81 0xc0438abb00b2 0x12c0bd86bd070a) (w 0x37c0664059897e 0x2416e80d3022e 0x2aec0cf803100de 0x4440ed804b001a)))) (q (q (q (w 0x45c06b81968363 0x2bf400d82dd0232 0x8a40d88cbd033e 0x11f44238347145a) (w 0x12c1c2800d0c2e 0x44402c81db097e 0x1e9202cc3850396 0x5ec358837f0292)) (q (w 0x33208bc4cb0dae 0x82c0378c971afa 0x1ac41b981170342 0xfec2c7851d02f6) (w 0x88c1a381ef0b22 0xe14025811100b2 0x1b7446b8a4c822f 0x38441f487b10522))) (q (q (w 0x164428e83fb022e 0x88c1a381ef0b1e 0x12c26580590dae 0x33202cc3850222) (w 0x1643d6411783d2 0x4665fb857e80b3 0x11f44238d410205 0x1641c281cb0207)) (q (w 0x1ebc156884680b3 0x526088804b033e 0x30143db88510f61 0x70c13981a10f66) (w 0x52412e80df1b72 0x132c36b819f059e 0x44402c87af001a 0x6841e041498096))))) (q (q (q (q (w 0xb5c5478ca90a3a 0x3430b847d108e 0x67402581110f5e 0x320c42841b18292) (w 0x1a843d988ef100a 0x1ec4275843f06ce 0x14a41dc84cb0dae 0x8d421b41c3876e)) (q (w 0xb5c6028c1d0b72 0x37c0e1c1c30f6e 0x5240ee81b104ba 0x44402c800d0f5e) (w 0xdec00641498096 0x76e16b85808363 0x3430b84870f6e 0x70c3d741e9833a))) (q (q (w 0x7740f4825d01be 0x3425f81490362 0x1eb4088804b00b2 0xec2058aee8293) (w 0xcd40d285a31a3e 0x1dc411f8a6112ba 0x11343d884eb0f02 0x1314343817b0c82)) (q (w 0x1ecc3d784cd0dea 0x12c08880590292 0x121420785288097 0x1eb402c87b30096) (w 0x16631786de8097 0x72c0a481030095 0x164a025cccd0292 0x40e1148ac10db6)))) (q (q (q (w 0x5ec26286410529 0x6640cf81af01be 0x4465f1804b097a 0x34204ac0950e5d) (w 0x18ac397830d0812 0x34622686970f66 0x1bcc06f899915d5 0x131432080d1052a)) (q (w 0x2f8c0888dfb02f6 0x12f400686170356 0x83c65940d18096 0xe6c3c0800913ca) (w 0x7c0068617033e 0x22fc54d411196ee 0x52625e8b591856 0x2ddc0a481110f21))) (q (q (w 0x44602580d1072e 0x128436381d7061d 0x4440a4c4bd001a 0x34602580d1072e) (w 0x12f4088c6171a39 0x7ec02581af803e 0x46439741b181a2 0x3344e987b100de)) (q (w 0x34f41de411986d2 0x185c3d887810afe 0x1e441b4844d0d2e 0xdfa0e1c0d10f5e) (w 0x2a640e4822319ca 0x3408c80df0386 0x1ac432080d10f5e 0x6c426586d702f6))))))) (q (q (q (q (q (q (w 0x18fa0e5c04b1bf6 0x2d3c23e82d70406 0x340e180df0e1e 0x1ecc1b484cb0dae) (w 0x12c6fd81b10f5e 0x3a20e1c1cb01a2 0x2a643d880f50536 0x7ec00686170722)) (q (w 0xda40bd8641098a 0x6740ed8b4e81d3 0x37ec3d9800d0c2e 0x37c074879083b7) (w 0x7c00681db1532 0x37ec3d784cb0dae 0x12c06881b10396 0xf4c66540d18386))) (q (q (w 0x1bc04787290452 0x37ac4e987710f22 0x131401b800d019a 0x344025817b0c82) (w 0x1dc2047c0d11a82 0x5ec320808f0702 0xef2047c53f01a2 0x113434b89e5007e)) (q (w 0x1e4201fc4cd0d06 0x16ec1708771056a 0x3443db844d0dfe 0x2e2c2e889730a3a) (w 0x12f430b808f03f6 0x12c25e879f0096 0x1ebc6a0811881d3 0x3440bd8641011e)))) (q (q (q (w 0x12c25e879f01d2 0x1e4401f8780811f 0x190429f87710702 0x1e02074c0d102f6) (w 0x1dc40798791022e 0x45e068804b1bf6 0x242c573838715dd 0xf741ec83a11c82)) (q (w 0x156402a81bf0a8a 0x47408b87b10e5e 0x25744e9807700f2 0x1bac3b880f314c2) (w 0x133437186bd089a 0x3a43d9817b0c82 0x344047804b1bf6 0x67c1cd805e80ab))) (q (q (w 0x185c71d8b210cea 0x12c01b8055003e 0x25f4571405f801a 0x1bcc4cc8aeb18a6) (w 0x12f400686170356 0x154590804b003e 0xe5c0a4408f80be 0x17e025805f011e)) (q (w 0x147427385bb1229 0x17444b98aa70f6e 0x12f401b86171716 0x1474081408f83f6) (w 0x13ac2bf84ff0342 0x1bfc04787af06d2 0x1b5c0bd86b1089a 0x12f43cf87b10996))))) (q (q (q (q (w 0x7ec00f8110811f 0x346025805f097a 0xda427588d302ed 0x1ecc06887af169e) (w 0x2c843d8879f011e 0x12f4006805f1c76 0x15426586d702be 0x2a9c438405f8096)) (q (w 0x341148433130a 0x1540258b211c76 0x28b408387b681a3 0x27a42558aa70aae) (w 0xe5c6ee847d09ce 0x1af40af861701a2 0x17c3b880f302f6 0x1e7c02a8e3b006e))) (q (q (w 0x37e2068c04b097a 0xdc00684a3075e 0x8e454f814e81d3 0x11f44b782e109ce) (w 0x3e415a85bb0902 0x113437f84cb0f6e 0x1e4407984c50d0e 0xe5c25c80528207)) (q (w 0x40c25180e909ce 0x38ec59080d10f66 0x57c25e8037001a 0x15402f87710096) (w 0x1ebc520857280a7 0x40c25180e909ce 0x1ec43cf808f0f66 0x1dc40298e3b1642)))) (q (q (q (w 0xdc006861700be 0x132c36b815f097a 0x1e02025c04b00aa 0xafc3b88d4102ae) (w 0x346c682270776 0x154a029c04b0066 0x28f428883f3114a 0x36340cf831f0122)) (q (w 0x12c00681d5163a 0x3504344875c80ab 0xcc3b88781047e 0x15402fcd8d0096) (w 0x14c025800d097e 0x1566c6800c80a7 0x89409088f5062d 0x239c03f82c6811f))) (q (q (w 0x57c0478091801a 0x5d2029c04b00a6 0x63c01b822714da 0x8943a4408f801a) (w 0x63c25e803311ea 0x34615f804b001a 0x87c37681810ce5 0x12c02a80d1033e)) (q (w 0x2c7472240d180a6 0x58c39740e9801a 0x63c47a82250eba 0x1c6a081c04b001a) (w 0x40c0cf821f0dda 0xafc068877101e6 0xcc029805501d2 0x99c4ae40538096)))))) (q (q (q (q (q (w 0x2d8c3b88d410f02 0x1eb401983330202 0x12c0068d8d057e 0x32840e4860c81a3) (w 0x340688b5f17e2 0x211a068c04b0066 0xcc6a0825d0466 0x12c02987ad09f6)) (q (w 0x104c2d8405381a2 0x2b2c0c587b30e5e 0x4460258b63001a 0x295419081c90dcd) (w 0x67a08bc04b0066 0x12c0068dad0222 0x34402981170223 0x33c14940538f5a))) (q (q (w 0x12c00687ad00a6 0x12c08b8e4480a7 0x8bc3c040cf801a 0x33c15f877101e6) (w 0x34029818f00aa 0x1352029c04b0066 0x17c02540cf9a82 0x1a4c1a3405f801a)) (q (w 0x89464780d191ea 0x466019815f0122 0x3408b8bf10095 0x52408887ac8293) (w 0x14c08c805f022e 0x36346f541118096 0x5ec320877101e6 0x40a08cc00d0066)))) (q (q (q (w 0x444025800d159a 0xb7c054405f80be 0x17c0cf88fd0142 0x23c6fd84cb0dae) (w 0x44400684bd00a6 0x45c0cf40538096 0x340c780531596 0xa82025c1110096)) (q (w 0x185c0d582cf01da 0x33a029c04b001a 0x44c662405f857e 0x23e025800d05ba) (w 0x231a054c30b0645 0x40e4ca852f07d2 0x2564457825f0b59 0x67c0cc822309ea))) (q (q (w 0x1d72088c04b0c2e 0x17c15f87810152 0x95c42740a98f22 0x1bc0438009019a) (w 0x12c13886dd12b2 0x45e029819f0356 0x5263c8884703e9 0x5241b18c2907e5)) (q (w 0x75c65b820f0f02 0x13d44ba8087075a 0x1124407800901be 0x674167839b1042) (w 0x21e006804b0c2e 0x182420784590c35 0xe0c311826908ae 0x211c3d982cd102e))))) (q (q (q (q (w 0x1bfc3d687af0f6e 0x216c34b86c30dd6 0x21c0888e39089a 0x21e3c884bf022e) (w 0x13d4457825f0c21 0x3416b81990446 0x12c124819f028e 0xc3407d87b08223)) (q (w 0x2540908d35028f 0x67c2ee81110f66 0x45c04387810492 0x21e3c8804b097e) (w 0x1e043db82b51081 0x4463c887711a82 0x67a073c68701cd 0x45e02581f3039a))) (q (q (w 0x67a088c0870221 0x22e2047c08f0206 0x237c0bf8121009a 0x249c2838509157e) (w 0xb7402b849d04de 0x23c0ce881d0226 0x136006804b097e 0x1ef43dd830d01f5)) (q (w 0x51c3d940578f26 0x23c02681170f22 0x2a408887810bba 0x1dc2026c04b097e) (w 0x18bc0dc408f909a 0x1e4409381250e5e 0xd8c005808f0f5a 0x8a410083f312c6)))) (q (q (q (w 0x159c45e8591041e 0x13d429c8ccf074e 0x1274513826f0bfa 0x44c16e847d094a) (w 0x12c30b800d103a 0xba430a408f8f02 0x1b6468484f500ba 0x2a60258223068e)) (q (w 0xd7c081c2210db1 0x97202bc04b00ae 0x2a402b8d41006a 0x1e04026808f033e) (w 0x3404381110bba 0xaba01ac04b097e 0x333401a404d8a3e 0x34566805e806b))) (q (q (w 0x17a02bc0350066 0x1fc01a805f8066 0x15e01a800d00ae 0x2441128121133d) (w 0xd402b807f82be 0xb8c07a8ce6806b 0x6ac02980830852 0xeda02bc04b001a)) (q (w 0x38ec043cb63108e 0x2460cb88b2811f 0x121c3f682b50ee1 0x161c2c5881b0f6e) (w 0x2da40d685190452 0xc943c8866d06e2 0x23c01a80570c2e 0x37c202bc04b097e)))))))) (q (q (q (q (q (q (q (w 0xd402b819f064e 0x202c1f94057811e 0x6b428c8bab0a7a 0x281c33683710112) (w 0x12c44c8617064a 0x3d6710866c8153 0x12c0cf81c9064e 0x12fc04780570152)) (q (w 0x12c0874057806a 0x2460428090811f 0xc1441e820f0416 0x1412c80d30a12) (w 0x11f455c85fd16c6 0x207408982dd0032 0xd430b85cf0e02 0x12c25f87911c76))) (q (q (w 0xbf2054c00d00ae 0xaa40fe8b2b0532 0x38ec30b86011026 0x2322069c1c90096) (w 0x305c09780bd0122 0x7f45958c4905fa 0x1a7c34882a9124e 0x34c23e82510d9e)) (q (w 0x1e4471d81050a12 0x12fc0cf81c91c42 0x340548b630096 0x10e2048c03500ae) (w 0x3407f80dd12a2 0x198c25340d38096 0x9ba06ec04b0c2e 0xc406984670bee)))) (q (q (q (w 0x72406e80ff032e 0xd4006804b033e 0xc40908d368063 0x72471080911446) (w 0xbbc25f80a9033e 0xc602b800d006a 0x173c06a8ab91039 0x12fa048c04b001a)) (q (w 0x67c19381c901ea 0x15c01a80310122 0x2a642d940318096 0x6140658019025e) (w 0x43427a8bcf1536 0x3430b819d0e02 0xb4427a40198096 0x72402588030b6e))) (q (q (w 0x7c4632812e80af 0x15c2d98347031a 0x12fc00c819f0392 0x389a00cc031006a) (w 0x12c380810d064a 0x47413a80ce8153 0xc9c02b86a718ca 0x640548d55033e)) (q (w 0x12fc00680350062 0x21a00cc7ad0096 0xd402587cd0226 0x2c740cf801900fe) (w 0x1543d680350032 0x95c42b40198032 0x2124557800918b2 0x67c1108bbb16ea))))) (q (q (q (q (w 0x2c2018c04b0356 0x226c19740358ff6 0x361202bca5d0452 0x12c4cd800904ae) (w 0x1eaa03fc00d101e 0xa2c24387c9013e 0x11cc429819e810f 0x14c0cf407d80fa)) (q (w 0x133c4f2802a8163 0x5342688aa70f66 0x83c11181f11bf6 0x22c023804f1776) (w 0xdc05886dd00de 0x3408f8183097a 0x6400f804b000e 0x14c0188be30356))) (q (q (w 0xae0258019000e 0x1e4407382b50f6d 0x11e3b880f3098a 0x994554402b8056) (w 0x25744b7807700f2 0x1904343838f14c2 0x38e40bd84c510b6 0xd142fd82a90b72)) (q (w 0xd8429885330ee2 0x12ac25b84b91bf6 0x185c01584a309ce 0x12c08f8183006e) (w 0x67a015c019001a 0x1e2406f82d31042 0x1e1439489cb13a6 0x12f4025800d0efe)))) (q (q (q (w 0x640bd86b10c82 0x3c43178108809f 0x49409387b70e5e 0x13c18683230d5a) (w 0x131434f84bd0f22 0x1b4a027c0190056 0x13a427880230d66 0xda428f89650a42)) (q (w 0x185c3c687850f66 0x8e00c8dfb0096 0xaa444d807f061d 0x344f283bd041e) (w 0x13c02b80230f22 0x1a7c37586ff0dae 0x131422684cb0d7a 0x8e29f802b02f6))) (q (q (w 0x3b412b807d0011 0x1ebc1be89f2809f 0xa943cf81550342 0x37c191820f0552) (w 0x1ab418689e5077a 0x1a7c25e86170f22 0xac26586d7098a 0x12c02740578032)) (q (w 0x1842027c019003e 0x12c00686170b52 0x1e04027805680fb 0x1f402bc17b0d62) (w 0x11c015802309ea 0xa8c06f86ac8047 0x66436381fd00fe 0x185c43d819f097a)))))) (q (q (q (q (q (w 0xb5c00c8a870096 0x1842023c023001a 0xac02384f500ae 0x8c00682d70096) (w 0x19411080a48057 0x1d43c880c50e52 0x37ec42d869f00de 0x67c71c84c5019a)) (q (w 0x185c55384ab10f6 0xdc01184a309ce 0x3cc08f800d0306 0x64025802b0ee2) (w 0x7c02840238232 0x23a015c0190096 0x1dc407984d5023a 0x6408f80230056))) (q (q (w 0x22dc0cf40478096 0x15e074801880a3 0xc2011c023008e 0x14c00c804b000e) (w 0xcc2018c0231642 0xc4543817705ae 0x64025800d035e 0x30c03388b28063)) (q (w 0x52c02481511a9a 0x11dc21e871904da 0x185c273847d1252 0x57c00c80370096) (w 0x11e00680d70046 0x285c024cbad0f01 0x47c01b84ab154e 0x12c71c885b000e)))) (q (q (q (w 0x32409840538032 0x10f4378825b017e 0x11c23e846508ee 0x47c0af803709ce) (w 0x19601180190096 0x1af4079800700a6 0x64025877102f6 0x1674255804880a7)) (q (w 0x216c02984a309ce 0x57c01b800d1c72 0x12c00c80070046 0x208406f804680a7) (w 0x14a023c04b001a 0x155c2e340318062 0x2f540c2858d0b72 0xe6c07680d71676))) (q (q (w 0x185c0cc819f059e 0x6401b804b001a 0x14e255802302be 0x14dc1ce802f1641) (w 0x8c00c8037001a 0x47c2688aa700a6 0xc400f83790096 0x1fa029c019097a)) (q (w 0x7c4464808b0156 0x1a41ea8ba10756 0x24a400f84bd0ad6 0x8c0af803709ce) (w 0x11c0cf800d0032 0x1af4025811f00a6 0x1cea00fc01902f6 0x2ee40b787330da2))))) (q (q (q (q (w 0x193a023c02305ca 0x6402584b70b9a 0x139c232826e80a7 0x1f4076806780a6) (w 0x57c00c80370096 0x7c27a40698046 0xc4025811f00d2 0x8a4590401f8032)) (q (w 0x9e432740698046 0x1a42c9844517aa 0xc4011815f006e 0x47c00680d7003e) (w 0x9b203ec04b0032 0xf445e9839d00d6 0x14dc2748047005e 0x67406b807d05aa))) (q (q (w 0x57c25e8037001a 0x5ec35e86b10046 0x134401884cb0dae 0x47c30b8aa70972) (w 0x1112035c0190096 0xc400c803700d2 0x40c0cf4069803e 0x13a4034804700fb)) (q (w 0x5ec358806b00a6 0x7c01884cb0dae 0x1a600c804b023e 0x10f43e482b50835) (w 0x11f423a8a790e1e 0xdc30b806909ce 0x5ec35e815f097a 0x7c3b880f30062)))) (q (q (q (w 0x1a601180190096 0x452035cdfb0031 0x9e41e185e5018e 0x134425b827304fe) (w 0x13d4032864f00a6 0x1dc4079806b00d2 0x185c0bd86bd003e 0x47c011815f001a)) (q (w 0x7e01880190096 0xa840d0821b0a19 0x1b1c27481fd00fe 0x12f4025861705a6) (w 0x21ec0cf80230032 0x147416b8a870096 0x14e006801902ee 0x1844011804f1641))) (q (q (w 0xb5c018805309ea 0x13e025801f001a 0x21ec0cf81031641 0x12c011800d003e) (w 0x13e0188019009e 0x171c2ab805d0091 0x13c27a864f0b72 0x139c255887b033e)) (q (w 0xdc006801f0946 0x216c025802302be 0x7e00c80311c72 0x210c0d6817d1641) (w 0x12c08f801f021e 0x8a018c0230032 0x9b45e940499642 0x185c087819f1c36))))))) (q (q (q (q (q (q (w 0x8c0af804b001a 0x15bc02480a3005e 0x134425b84b9154e 0x1c00f811f001a) (w 0x210a017c04b0032 0x12c0878b95103e 0x11f421883630c2e 0xdc018802f09ce)) (q (w 0x7c015877102be 0x8c00c804b023e 0x1ac436b80468063 0x1f4018817b0996) (w 0xac1b684e900a2 0x12c00c811f0152 0x19a023c031003e 0xdc054804709ea))) (q (q (w 0x6408f802302be 0x37ec018801f0096 0x26d401740318032 0x3425184e7000e) (w 0xc4011815f006e 0x4d2003c04b0032 0x35546e1819f1a22 0x12c08f801f0122)) (q (w 0xc425184e7097a 0x8c0af8037001a 0xcdc1c7402f8032 0x8d442d83df0f22) (w 0x193c22e8e390b72 0x3cc003802f09ea 0x139c255802b0ee2 0x57c01b800d0946)))) (q (q (q (w 0x185c0cf80630046 0x7c08f80310122 0x1cba003c04b0032 0x250c0cf82d9032a) (w 0xafc38d806f00ea 0x1dc4079815f001a 0x37ec01180070066 0x154003400d8032)) (q (w 0x1e0038057001a 0x1c4e8400d879e 0x7e0038cac8033 0x38ec0b5849b0e8d) (w 0x2432011c0070f22 0x1862015c78d0fc2 0x9940f3402f800e 0x13541ef807100e6))) (q (q (w 0x2202018c70b019a 0x66a01bc00707e2 0x350433f40478d66 0x1e043db8771056a) (w 0x12e66680498032 0x38ec5908cd70e8d 0x12c024804f82d6 0x12600f8791000e)) (q (w 0xd92016c0070059 0x1002025c3fd095e 0x12c4a286a90922 0x14e077815a80a3) (w 0xf202ac06f177d 0xa044998263016a 0x176c09e81b70246 0x5ec320813f0e16))))) (q (q (q (q (w 0x2d9201ec4c50c86 0x24a02bc03b016e 0x1c0af83b107b6 0x1c6c1b58cc280bb) (w 0x85403a806d0c66 0x249446d872b0376 0x228407983fb16de 0x1eaa031cc7b107e)) (q (w 0x1b0c3e987c9067a 0x5ec35e86b1089a 0x19e04b834280cb 0xe3c1a182c319b9) (w 0xc341de89e51546 0x1a63c187c10b76 0xd0c16184af012d 0x27941de8aa30bc2))) (q (q (w 0x1c3434b85bb061a 0x14fc3db8781089a 0x113434b870d00d2 0xb82034c5750a7e) (w 0x1c3424884950bc6 0x113440286eb0dfe 0x1e243c2851f0b76 0x330417d406b8f1a)) (q (w 0x27943bd820f00ca 0x1eca032c007007e 0x16ec24387af100a 0x124035804900ca) (w 0x122a032c53f00d2 0x1bfc10c8453057a 0x11344f28c550e16 0x201428f830d0d9a)))) (q (q (q (w 0x1f043dc87bd0b76 0x12403480650f06 0x156c206841480cb 0x1440e781070b62) (w 0x19f433b8671193e 0x16c2034c6790cf6 0x352424887090766 0x149401582e10636)) (q (w 0x90c14182b51212 0xdd42d080bb00d2 0x1b5c37b86e31546 0x15d434f883b0dfe) (w 0x169422684cb1c72 0x1ac26285bb02f6 0x1e343c38785174e 0x7042ae85428057))) (q (q (w 0xaf4161806680d3 0x1784385870d095e 0x19e186844d13ca 0x1c2088adf157d) (w 0x1c3410783430aae 0x1ae186844d13ca 0x2d4c3ba83750ffd 0xad415e82c30e5a)) (q (w 0x1c3436b84af095a 0x178438580670dfe 0x16ec186844d0996 0x15d43db85bb00d6) (w 0x19e02480650056 0x20442ac80fd1949 0x1f243e787d317ae 0x1ae226870d0dd6)))))) (q (q (q (q (q (w 0xdd2036c5790f95 0x31a43e287ff09d6 0x12bc25681e500da 0x16ec55185e10686) (w 0x27941de81b700d6 0x1bfc38686d7061a 0x19c22684cb0d2e 0xae03280490056)) (q (w 0x6dc4fc84510ffd 0x315455183750e5a 0x1c3436b86e30e16 0x27942d286970dfe) (w 0x11342658e39061a 0x1e0c3e087b90b76 0x194015888d0f76 0x7942a1402b8092))) (q (q (w 0x126c3a540658382 0x562033c0070ec2 0x38437c863700e2 0x18cc10e859901c6) (w 0x1c4d3406b8336 0x41c1da83e080db 0xfec3bf855700ea 0x164c62b858f0e52)) (q (w 0x124c28e8709112e 0x4fc18d820f08fa 0x1c2c374890d05c2 0x1bfc015832d0e82) (w 0x2a8c2dd817b0d62 0x1243c2844d0d2e 0x12d404b4073800e 0x176c62a83430586)))) (q (q (q (w 0x126c09f87570e16 0x16ec386857500e6 0xac29f87b71546 0x1ce003844d0d2e) (w 0x31541a181b719b9 0x1cc18689e5077a 0x1c343db85bb1546 0x14fc2ba844d0d2e)) (q (w 0x1f6003849a80e7 0x1ae0db82bb00d5 0xa0c091823b0591 0x1d4c24d803d0ed2) (w 0x190c371806500d6 0x1c2c0db86410d2e 0x113427584c51c72 0x1f3c18689e502f6))) (q (q (w 0xac02487c90f1a 0x1ae00380730aea 0x19e41a1855d0ccd 0xb0c24d8243027e) (w 0x1fe003832d056a 0x1c242ad89f9020d 0x2434170831b089e 0x168405d807f0e16)) (q (w 0x1c3437b86e31546 0x38e42d286970dfe 0x1e1c5d3844d0996 0x1aa203fc5bb0f0a) (w 0x13ac31d8375087e 0x1bfc3a6874b0117 0x23e26586d7089a 0x165426f851d1229))))) (q (q (q (q (w 0x325c3ad4091800e 0xf402a8d7500ce 0x5ec35886410092 0x24424d842307f6) (w 0xefc0f2808f0aca 0xb1425583430aae 0x1c3410781b7057a 0x27943858c550dfe)) (q (w 0xc342dd8575089a 0xac039806b00fe 0x11a015c0070092 0x2a8c161855f0ac2) (w 0x1a5c37f82e10d9a 0x1e24402844d0a3e 0xa2201ec5bb0f0a 0x1f142bb819b0d66))) (q (q (w 0x114c245404783ca 0x1bfc02385650fe6 0xefc38582bd036e 0x1c341a181e518aa) (w 0x1edc2dd830d089a 0x22c3e2404793ca 0xefc0f280470ab2 0x1b5c0db82bd0686)) (q (w 0x1c2c62a86ff0e1a 0x16ec22684cb13ca 0xac3db803d061a 0xae00687910092) (w 0x1dc201ec0f314b5 0x1a5c0158781126e 0xfd2015c7b7089a 0x108c20f80070d82)))) (q (q (q (w 0x2dc6954047800e 0x387a02ac3df019a 0x18f418d80b71a76 0x19e265870b07be) (w 0x1e42035c4ab1051 0x1ce666802b8056 0x1c039804f0055 0x1c4e0802b8f22)) (q (w 0x1ce00389c0809f 0x1fe15882190455 0x2a22029c07900a5 0x22e0158079800e) (w 0x23e045853f04c1 0xaa048cd410159 0x23e003808f0696 0x2bfc2d184410751))) (q (q (w 0x8fc275802900ca 0x1e7c3b887b10612 0x1bdc31e87810f5e 0x13c71c86e30996) (w 0x1e7a032c08f0116 0x13c032808f8122 0x15426a404f8116 0x196003834a80ab)) (q (w 0x1ab462d82a90329 0x69a045c4cb0c7a 0xcc3b840918366 0x28e6c0824e812f) (w 0x37ac3978ad3015d 0x5ec32086ad011a 0xa3a046c09701e6 0x8fc62d81250122))))))))) (q (q (q (q (q (q (q (q (w 0x4c05387410123 0xec41e68c9908fa 0x18f40bd86bd0312 0x1edc15f803b0996) (w 0x121c12e40a5800e 0x13543db80a50f5a 0x3cc04684fb019a 0x1840c489a8811b)) (q (w 0x27040464061800e 0x2622046c097000e 0x23465640a5872a 0xd8c720408d800e) (w 0x126c0c48a7a814f 0xb02054c0070846 0x1d1c15c8c5b0d0e 0x8fc344875d0762))) (q (q (w 0x1edc3d6800701e6 0x87c473819e8157 0x2b60af8355044a 0x8fc1ef80af8552) (w 0xcc058c77101e6 0x1e040578c5a816b 0x1dc407984cb0c7a 0x67a057c08d0066)) (q (w 0xe616f82db0072 0xafc0ca83b11ba5 0x57c62d822f0552 0x132c31e80af01e6) (w 0x1c019808d0ee2 0x109413540b78f02 0xec205dc08519b2 0x18415f40bf800e)))) (q (q (q (w 0x16ec0f140c38066 0x1e243c1878d112a 0x2343b880b50efe 0x1c4e080b70066) (w 0xf8c569875a816b 0x1c7423e84e507f6 0xcd40488351002a 0x54c09181270552)) (q (w 0x8bc1ef86b10c7a 0x3cc0af817b0996 0x1c0198771047e 0x13ec04680b7016a) (w 0x1d046c58756802b 0x2de0af816902c6 0x1ca40ca82a911f1 0x3cc05a8015016e))) (q (q (w 0x5604680330ee2 0xcd40d082270699 0xf7c31e86430552 0x3cc0af84cb098a) (w 0x2340198771047e 0x10d439440b5802a 0x2d411380b7137e 0x2340af8015015e)) (q (w 0xadc3dd4015800e 0x1c00a8cac811b 0x2be1548356802b 0x1c1fc8abd1575) (w 0x2e0c347807a816b 0x431c8649194a 0x2b419980388003 0x1ee00a87ae8073))))) (q (q (q (q (w 0xcd424280110001 0x1ecc6a0825d14c2 0x11343618125024e 0x132c31e817b0c82) (w 0x601987710066 0x69406680131115 0x4e26586d701de 0x4c55082f10d29)) (q (w 0x1ecc3db851f1426 0xd2c22686eb00f6 0xcc3b880070002 0xcc3b8822d0f5a) (w 0x4e01980b10003 0x415f887700b5 0x17a4057828c80b7 0x82410581bf0342))) (q (q (w 0x3da03dc4cb0c7a 0x1ec1128c73009a 0x1bc0af834b0f5e 0xcc3b880f30e36) (w 0x54009805b000e 0xfda000c7ad0002 0x4e0038427010a 0x18f40668bf9051d)) (q (w 0x8fc079805b8996 0x14a2056c001044e 0x21c1fb83fb108e 0x3cc1a580cd00de) (w 0x41138033015a 0x1eb404b8007002a 0x89c0688352810f 0x40af80150066)))) (q (q (q (w 0x31e2000c781010e 0x10c58840878066 0x1d0203bc07702b2 0xec43c68ba91882) (w 0x40438deb00c2 0x5ec320876b0f0a 0x25e00380150066 0x65464780a110e5)) (q (w 0x21c4e987290322 0x5ec32080970efe 0x21e3c480150002 0x27204bc0331a81) (w 0x1304055409d817e 0x30c26a40ab8002 0x25c04380010156 0x272055c0330ee2))) (q (q (w 0x310204ec001012e 0x1ebc3db8747091e 0x2743b880ad8f66 0x2ac00a80330696) (w 0x22c3b8409d800e 0x27404b80010066 0x541654087810e 0x27404b80870157)) (q (w 0x624030809a810f 0x8b400082bf0066 0x421186cb185e 0xcc3b88007010e) (w 0x4079808a810f 0xcc3b88781010e 0x89c3eb806c8117 0x21c07980aa80db)))))) (q (q (q (q (q (w 0x8c44df40878116 0x21c3b8408b886a 0xe4c43740878066 0x1cbc1d889dc8137) (w 0x338a04ec0071ba6 0x2b4419488f711ca 0x1c0af83b1079a 0x22e003808a8157)) (q (w 0x40ca8873191d 0x54050808702be 0x2c605b8728815f 0x6fc465868d0419) (w 0x21744b083050bd2 0xafc38d806f00f6 0x2bc0588dd31b5a 0x3cc0af80010142))) (q (q (w 0x5401980870ee2 0x1841d880ac810f 0x5400080330ee2 0x17e02f80af800e) (w 0x1d7449481610e8d 0x10c41b183f3078a 0x10946688cd908fa 0xafc38d806f02be)) (q (w 0x4019877101e6 0x4057805f013a 0x335c4d480ac80bf 0x401987710312) (w 0x1ab204ec007002a 0x25e02f809d012e 0x25c04e8d8d1ba5 0x25c15f822c812f)))) (q (q (q (w 0x81204ec0330ee2 0xaa4455828d03d6 0x57c0ca8c8f044a 0x1c6c03784c50d0e) (w 0xcc3b882bf01e6 0xe9404e80970002 0xafc3b880f30e36 0x17e019805f012e)) (q (w 0x1b6003818900d9 0x1c0c484430151 0x89c03d80b0812f 0x25c6e986ac80f7) (w 0x1dc424d80f300da 0x17c0008033010e 0x22c000406d800e 0xfac52c409780be))) (q (q (w 0x20dc271803704d6 0x1d2201bc0070846 0xdc03682bf0066 0x54043800100be) (w 0x22c03d4015812e 0x1dc4079871b00de 0x17c0008033002a 0x33a000c06d057e)) (q (w 0x1b415f800102be 0x121c05140018066 0x1c27240158f6e 0x17e00384de806f) (w 0x138a036c00709c1 0x1c47b407b800e 0x22e0038712810f 0x2e4204bc0070281))))) (q (q (q (q (w 0x1c5e3409d800e 0x2a600386308147 0x3412056c007131d 0x1c66b40af800e) (w 0x2de0038a7a8163 0x276a061c00703b1 0x1c33040c5800e 0x32600388a8818f)) (q (w 0x2dea065c00706dd 0x1c4d440d1800e 0x35e0038cf681a7 0x308a06ec0071199) (w 0x1c22140e1800e 0x39e003841081c7 0xf32074c007112d 0x1c23640ed800e))) (q (q (w 0x3c6000802a800f 0x1ec05683cb0975 0x16ec307407b8846 0x3d60008790815b) (w 0x29844b781a500ad 0x1e143c4814512ba 0x84c26286870842 0x4467f40578f12)) (q (w 0x3fe530833512ba 0x1e0429f803f01e9 0x4160008ccc8207 0x34c39441078206) (w 0x4260af82f302de 0x43e0af8d0300b9 0xc3417580d30129 0x41c000802d0212)))) (q (q (q (w 0x40c0af80f501e2 0x4084877c812b 0x3c404a80648213 0xacc0728296812b) (w 0x40c03280f081cb 0x29451086008207 0x4a088ca2701b6 0x13c3be40138452)) (q (w 0x41c03241138002 0x424078410781e2 0xbaa08ac103020e 0x38c0008115027e) (w 0x3c4083810302be 0x2560788065012a 0x2a52081c0010215 0x7044674107821e))) (q (q (w 0x2a411e8091073e 0xcd403781270022 0x10840798a6112ba 0x133437184c50d0e) (w 0x8f427580688023 0x29844ae81270122 0x1314343842101e6 0x1a5c03f84cd0dc6)) (q (w 0x44005803f089a 0x3d401f87b300fe 0x463c0844d0d2e 0x44000804f01e9) (w 0x1974093832a8023 0xcd44b781b30752 0x8fc262868701e6 0x16ec03485bd007f))))))) (q (q (q (q (q (q (w 0x11042d084cd0dc6 0x132c37b84eb0b46 0x33340084091847e 0xc640f040a98002) (w 0x1e343f080ac8217 0x1bfc14181090002 0x2b600880a9089a 0x43e00081070055)) (q (w 0x11040da81a51161 0x168c2de857f09fe 0x215450480690052 0x1e543c7879711d6) (w 0x133437186d70506 0xa626586f7047e 0x38fc0b780d30e69 0x2443d7411582be))) (q (q (w 0x4014811502d6 0x2b4054810f01e2 0x122008c0950022 0x4403980110002) (w 0x331c09f82a68023 0xaa41598741017e 0xaa024c0010efa 0x24600081030212)) (q (w 0x20641db84550b85 0x14a41c389248153 0x1bec0548d49081e 0x177407d8319133a) (w 0x43be878301e2 0xf5c02480568153 0x3c406d870d0ab2 0x113434b807f0152)))) (q (q (q (w 0x1e1c3c480010efa 0x1dfa024c011012a 0x1e140798049013e 0x10c08540498022) (w 0x13bc48e854312ba 0x19042ac804909f6 0x1b5426686e302f6 0x3c42ee80fb133a)) (q (w 0x1a5c03f87870022 0x43be8095089a 0x51a021c0910f12 0x4407887b30bba) (w 0x12604a804301ea 0xd4155823712dd 0x1a1c0b987bd1ade 0x3d4024808d098a))) (q (q (w 0x4404a80f10bba 0x12ac19d40578086 0x128c031806d0622 0x34c2ac8093176a) (w 0x57c3cb878f015e 0x21941ef4063805a 0x12ac134823700da 0x156419d894b006a)) (q (w 0xb40318115061a 0x216c07885dd020e 0xa0c0008e3b1c72 0x57c02b80430022) (w 0x102008c0950092 0xd6262842100e2 0x18dc678824107bd 0x18cc3708505034a))))) (q (q (q (q (w 0xc6418d899d0336 0x1b5c2268697067e 0x8443f140418996 0x110418987d50752) (w 0x16842d180f314c2 0x1bdc26286870842 0x162021c0350996 0xa140ad85050626)) (q (w 0x1040218241050e 0x4c39485eb006a 0x1a5c2ba82830226 0x1b5c2628421089a) (w 0x4407885dd0996 0x2e9c000877d0f0e 0x1642020c785012a 0x20cc2ab860b105e))) (q (q (w 0x1ba41078347037e 0x11343618697067e 0x392c0de80fe8093 0x1e5447585bd00d2) (w 0x1a1c2108797053a 0x133437186d7098a 0xd1a02bc4cb047e 0x2794468820f037e)) (q (w 0x10411f828300ae 0x40c020c001012a 0x16f4220803e80b3 0x1a42d085a30b76) (w 0x1ff460f84eb0202 0x1bdc020808d0002 0x25426686e30996 0x15a01fc059047e)))) (q (q (q (w 0x43be8029021e 0x31da014c095007e 0x4078800701a6 0x57c014803f0022) (w 0x3ac31a40298082 0x113434b85eb0062 0x68c63c828c807f 0xc6c1c6803f043a)) (q (w 0xa0c19f86e90632 0x113434b80290aea 0x1e143be84c50d0e 0x97201fc0110002) (w 0x67c40e847d01e6 0x36c05288bd10ce 0xaa43be82b30e82 0xac0088029007e))) (q (q (w 0xa4141808f0002 0x3cc0188728807f 0xcfc09f80e3030e 0x113434b80290022) (w 0xc6000802b0efa 0x29409f806b0139 0x1d0403e84a3198e 0x36c01882a90566)) (q (w 0x113438680290056 0xfc00880010efa 0x16441e3808a8063 0x2634088835b0832) (w 0x44000804f0552 0xef44f2820f0052 0x3c4018844d0d2e 0xc6082802981ea)))))) (q (q (q (q (q (w 0x471d80e30055 0xc4014815f0022 0x63b880f100e6 0x6000807901e1) (w 0x4606480a306ed 0xa606180e702f9 0x46a015c407102d 0x2018c17b0d7a)) (q (w 0x85c017403f85ce 0x13e1c9802e8083 0x81c042820f0895 0x15e42881a1041a) (w 0x202cc2470001 0x4340004063849a 0x1ae18f800080d3 0x2038c3250001))) (q (q (w 0x7dc000407d83aa 0x22e17c800080ff 0x2046c12d0001 0xbf400040918256) (w 0x25618080008127 0x204ec2ff0001 0xfc122409f8606 0x29601f81c48147)) (q (w 0x2054c2550001 0x74c00040ad8392 0x30e1908000815f 0x2069c2530001) (w 0xc9c00040db85ea 0x39e17b800081c7 0x2078c03f1089 0x22b400040f59126)))) (q (q (q (w 0x3fe498800081f7 0x2080c4a70001 0x1504000410395ae 0x42647d8000820b) (w 0x2085cb590001 0x2cfc000410d901a 0x44659c8000821f 0x2089cb570001)) (q (w 0x28f400041179856 0x46e01f81e08233 0x208fcb5f0001 0xfc094412198ba) (w 0x49632f80008247 0x2093c78b0001 0x125c00041298f8e 0x4b633680008257))) (q (q (w 0x2098c6a70001 0x183400041358d92 0x4fe5598000827b 0x20a0ca9b0001) (w 0x309c00041459c26 0x5263628000828f 0x20a5cb1d0001 0x1c94000414d8f86)) (q (w 0x5464488000829f 0x20a9c76f0001 0x1fa400041578fce 0x5a61c4800082c3) (w 0x20b5c5b30001 0x1a6c000416f97da 0x5de401800082eb 0x2041c0830001))))) (q (q (q (q (w 0x2aac000417d9812 0x60658c800082ff 0x20c1c8b70001 0x160c00041858d3a) (w 0x62624f8000830f 0x20c5cde70001 0x116c00040d581aa 0x63e1c08000831b)) (q (w 0x20c8c1d10001 0xfc01240018716 0x19e01f8066804b 0x10a02ac03f00a9) (w 0x1ea4393403f807e 0x1de2021c76d0ef2 0x43c0cf419592ba 0x19a0cbc17f021f))) (q (q (w 0x1f4c415895d01e6 0x10843bc87990f8a 0xad41ef4067898a 0x66e18280928333) (w 0x346c013c0270191 0x15c3d7419d8112 0x6960ab819e80af 0x15ec3b841a7815a)) (q (w 0x19c3db81ab8f22 0x1ff2033c04f034e 0x69c01687df009a 0x19e02780670ee2) (w 0x5fc0048089021d 0x19c3d641018202 0x43e027816b0202 0x5622686c30029)))) (q (q (q (w 0x18a43f241af821e 0x67a0d8c02d0ffa 0x6c4084c17f0212 0x19c3db81af090e) (w 0x29a033c7ad021e 0x56403780c9090e 0x1af4262842102d6 0x47406740a782f6)) (q (w 0xd8c03780e0821f 0x1f4079843102ba 0x1edc2628421090e 0x6be0338771023a) (w 0x29c0d8c39702dd 0x29e3db8067023a 0x6ce0b0814b033d 0x1fc5058089004d))) (q (q (w 0x6aa013c0930206 0x131421081950366 0x1edc033811d014e 0x15c07b407f835e) (w 0xd4c3758801044a 0x1ec4569844d099e 0xe5c666816f0eba 0x15e3db816702be)) (q (w 0x22404280f1058d 0x68428f821a814f 0x5d408687fd026e 0x29e0b784e9014e) (w 0x4ac03884730339 0x9c0d98d951036 0x1edc03f8057014e 0x9e033816b035e)))))))) (q (q (q (q (q (w 0x5202bc8bf0215 0x5840cf4015804e 0x19e03e80a1004f 0x1edc3d9804d0f5d) (w 0x563d680150ee2 0x21406680f30085 0x414085404380de 0x12c4091404d80ae)) (q (w 0x1cbc05980ef0826 0x1bc0428159019a 0x6fc022839f016a 0x1ec42758913123a) (w 0x10843b887b30f5e 0x5bc26786e5098a 0x11600a8065072e 0x77c42f866b0149))) (q (q (w 0x156472884ad01fa 0x12c5c180771226 0x1e7c3d987af0f62 0x1bac36184c50842) (w 0x5bc0bd86b1089a 0x540228065072e 0x5401c8ccc808b 0x10840c74015808a)) (q (w 0x6c40324039898a 0x5600a87ac808b 0x89c0ba83e70b25 0x1de15a80008097) (w 0x1fe03e8227068d 0x1dc403f80770f21 0x53203bc7b7002a 0x16e407f8343060a)))) (q (q (q (w 0xaa44c68a270c06 0x34a42ab87910002 0x63c32b885b00fa 0x15544f0804b0ee2) (w 0x1dc01788c31a52 0x600a807d199e 0x40a28a971035 0x132000c07d002a)) (q (w 0xe43b8404d872e 0x20407881688073 0x365440d89391562 0x402681450072) (w 0x31b2000c01500fa 0x10344ce8375194a 0x242427585bb0c4e 0x1ec43c8872f0ca2))) (q (q (w 0x131434f87b70f5e 0x133c400844d0dfe 0x540c180130132 0x26201cc7710002) (w 0x400a80778306 0x4b45a5838280ff 0x24241078305033a 0x131434f87910ca2)) (q (w 0x1fc3db844d0d86 0x1dc401c800102d6 0x2d2408f886a8073 0xd8c03780c880ff) (w 0xa14143857f019a 0x1cbc2758049007e 0x1fc3c887af0f62 0xe40b581830026))))) (q (q (q (q (w 0x1943b880150002 0x206a01cc7ad0072 0x4c01c815f0312 0xf43ca4013802a) (w 0xe63ce876d0f1e 0x13ac02885251339 0x1edc3d787b11212 0x131434f87710f3e)) (q (w 0x133c400844d0d86 0x540c180990f22 0xe201ec0010026 0x208a01cc17b0d7a) (w 0x19f407581a30146 0x2a8c48c8055133a 0x1ebc15a890900a2 0x1a1c34f879f0f6e))) (q (q (w 0x1dc422686c3098a 0x5401e80770072 0xe63d680010026 0x944c38c350dc1) (w 0x14c1b484eb0be2 0x1ebc3d88d4114c2 0x200435e87710f3e 0x131421081ed099e)) (q (w 0x1942ee857502f6 0x4c00a80390f5a 0x62466640018002 0x600a800102be) (w 0x31a009c083018d 0x1eb4009810b0006 0x40068001072e 0x400987ac8007)))) (w 0x20045a7879e8027 0xac7b3099e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15436873910),(1,136355214311648),(3,132504037228577),(6,1499250),(8,8634112168219349434502),(9,136354878718159),(10,9150666053128803696755),(12,1892535),(14,129207717257351),(15,1892466),(17,132506252214305),(18,103367400792101941841977359),(19,106114416197746),(20,8892366572057344811105),(21,544988886527639569),(22,131954281152545),(23,246),(24,126457662341142),(25,1581239),(26,481939038346027019),(27,123709555343520),(32,15235178610),(33,72543186993715459847061536),(34,136905305710822),(35,74962293200719308578742414),(37,8892389116999221469377),(38,1058472370095177843),(39,136354878374003),(43,129207784554651),(44,12282405043),(45,792663774342676502),(46,8302025738899659399201),(47,123709823844560),(48,9187491972435922043037),(49,12148170899),(50,2039922),(51,129208052883570),(52,12148170866),(53,12953559221),(54,123709823844512),(56,12685058205),(57,2040039),(60,2039991),(61,74962293182702160081846428),(62,1925291),(63,136905372475564),(65,13893034119),(67,1117016416404635800),(69,12013887643),(70,10537361547),(71,1035941176207622176),(72,10537361555),(73,12617924778),(74,12617859226),(75,8302007727251003113627),(77,9150621012183183966323),(78,12617924762),(79,11946770586),(84,12282388594),(85,337601152463995541368482800903237770788897),(86,1417387),(87,1400971),(88,123705595469969),(91,74962034905757784162435224),(93,1013423728565158033),(95,123708950945945),(96,12214075406),(97,12953559213),(98,74962293200719307437891782),(101,113811735666827),(103,12214075418),(104,1117024664621424800),(105,12282388627),(106,12147990675),(107,1121528813467697312),(108,16577388658),(109,12685041835),(110,9150670556728632590543),(112,1053956125547126926),(113,12684992669),(114,15975628001108434354201),(115,12684976283),(116,123709554925713),(118,1013428677307007133),(120,10537361542),(122,13892976779),(124,127248592964254636855189526),(125,12416622746),(128,932338591689949298),(131,1121520016166486049),(132,12953403546),(133,129207784554634),(134,15771943054),(135,12215083040),(136,12416622762),(137,869292045197533327),(138,75264266360652638584315937),(139,12282388652),(140,111613048078492),(141,274748167457931274),(143,1581245),(144,12416549034),(146,1117016964683849842),(147,103366375194758),(148,1058446528081903750),(152,12617728114),(153,123709286916303),(154,100616723710066),(156,1108019663919792242),(157,132504104640691),(158,846776797584769139),(159,15772123290),(160,15772041370),(161,467996951341241270804879163528),(163,15839617250),(164,132506856521904),(165,1581229),(167,819748601005752435),(168,11812348043),(169,869298092914196594),(171,106115020046450),(176,106115020177522),(181,126457730220171),(183,16108052706),(187,15168102514),(188,544755279439118145865691332752),(189,428),(190,15771820167),(191,12148097178),(192,11476811910),(193,132506587676845),(194,1058472915824156810),(195,103364428873842),(196,16174817440),(197,100617327558790),(198,15771844750),(200,1058445979601313907),(203,11409768590),(204,544971292731129878),(205,11946770493),(210,106114416066674),(211,106114348957810),(216,131957167800435),(227,1099002567986659442),(253,15705333875),(293,819754100241612915),(374,14161166451),(387,129207784562827),(394,126449206550542),(416,117279825469370839987658784),(419,126456052449450),(420,792726996596965408),(428,86446682424454196249616416),(430,69520835551174243125567510),(442,113652235457531251960594505),(459,15436898419),(465,13824565263),(513,869298094256513184),(523,1013423729370464327),(534,9150670556728430821548),(535,132506252378321),(550,413),(559,1441253589946597408),(588,9187591067023034753231),(610,432),(613,420),(615,424),(618,2147696662),(619,72544183117861903179186236),(645,1112517216568737962),(651,1044962122310926407),(662,8486430115497002532998),(696,9150670556728430928048),(702,9003029042994028437618),(749,35738154827808),(791,213856219643910),(796,224851335921670),(800,3514655),(817,1108009763550158962),(835,3547447),(847,3547457),(850,130872492159033435205402646),(853,851280397144834163),(859,1112517766459023561),(862,3514711),(882,3481963),(887,62129588273200),(891,3449203),(901,35738154893344),(909,1745010702),(910,5906153494),(927,1116998272919207993),(947,123708950913169),(1009,35737349390365),(1024,3481959),(1027,1441187618913386528),(1037,123158188392481),(1042,62129588371516),(1069,3416445),(1070,12953485489),(1078,72542264336719364770725942),(1079,16510623951),(1081,12685090988),(1089,3800398617788012560401),(1120,129207784038539),(1130,1085491220020134095),(1135,1080969475833340048),(1137,136904298930380),(1141,8634112159971199967296),(1156,11806461178467179749408),(1157,5503500310),(1159,869298094323687600),(1160,74962256307210263055564860),(1161,517976086736068650),(1165,130307833176236),(1172,123709622419609),(1174,1085496168627806416),(1198,157233854021658),(1200,1013416031648391321),(1224,8892389116445841531050),(1227,1288072926284955665),(1239,157239759601690),(1246,940945658153457405329261953104),(1249,74659803473379271898685640),(1252,96768433021074),(1258,534850550051355962556565028998),(1264,8892398124748231852202),(1276,1630361895557636173),(1279,136355885252797),(1280,1108009767442727026),(1328,157233854021646),(1331,1085496168627699915),(1355,132505044074641),(1367,127005405356167),(1368,132502560841870),(1373,1035927981263011974),(1384,869295895300276381),(1389,106115288629401),(1399,4243124977508542398470),(1403,128108541304966),(1409,129207784546474),(1410,113811735674913),(1424,12886081569),(1434,12619095225768245116946),(1454,9113745542284175786150),(1456,14832705692),(1497,1396182409300860978),(1505,9150693078025170075783),(1547,85772310077578),(1560,8486515703133456908449),(1573,16174710961),(1578,66528171753532),(1594,12215058455),(1595,10469515297),(1598,170428060852262),(1607,106115489857681),(1612,1540367422203674646),(1648,11812519951),(1662,9187577554574281023641),(1698,10470252679),(1714,1085496168627544240),(1737,869295894964707473),(1738,123158188490785),(1768,9187577554574280925337),(1770,85772108693537),(1820,3408064),(1821,12886179873),(1828,869298094189404320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2452350 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xa43cf802b0e5d 0x543db80291036 0x4c00180010066 0x1e4000800d0f5a) (w 0xe04d80018002 0x1ec2009c09b0099 0x3262014c7af1226 0xa43d9402b98ea)) (q (w 0x1aac487824a8053 0xd1c089814e8073 0x140a7403d9576 0x13c0d2403d807a) (w 0x10c008403f815a 0x2bc0278187060a 0x2cd201fc07d007e 0xec05c86390d6a))) (q (q (w 0x3cc4ae8a611216 0x1dc40bd86bd0c82 0x2c04480e106c6 0xfe03e804f007e) (w 0x23a021c9ff0271 0x1caa01fc04f007e 0x1e543b6878f1106 0xc140e385db087a)) (q (w 0x67c098806904fa 0x8041148227008e 0x13d401f842d041e 0x13c000807d015a) (w 0x11e0b58100807f 0x113434b89090f21 0x8d41a487708093 0x21740244051813e)))) (q (q (q (w 0xc140bf877100a2 0xfe01f87b7012a 0x1463c789970e55 0x14e3bd886d0eed) (w 0xfa02acd450021 0x6c086403f821e 0x10c0494017802e 0x4e00980008037)) (q (w 0x11c02088c10215 0x4c03e818d0282 0x1cfc0a180928083 0xa3c63e82350552) (w 0x1a1c037810d0342 0x47403e84c50e36 0x38c0cf404381e6 0x57c021406980e2))) (q (q (w 0x3c400b817d0ee2 0x4c02080671c76 0x136c05b4013807e 0x57c02e80ed017e) (w 0x69c020ce3b002f 0x401f8013008e 0x2ac02a40438006 0x39c1a984030402)) (q (w 0x9c000815f0176 0x104000814b10de 0x40b580030086 0x67a001c013007e) (w 0x57c0ab81530186 0x2c423e835c804f 0x1dc40798b2101d2 0x2b40cf40419c76))))) (q (q (q (q (w 0x401380408087 0x9e0278003007e 0x3754043857d02f1 0xd444b0827904ee) (w 0x22c0738c8f0806 0x822023c15f015a 0x87c1044055844a 0x1bc0238161033e)) (q (w 0x5ec32080f302ba 0x13d401f87710002 0x9c08e804f0026 0x401f80030082) (w 0x51c4f0804a8007 0xc03e80450aaa 0x1fc0144013872e 0xf400181bf015a))) (q (q (w 0x43c00180650026 0xac408d88068027 0x824352820f0556 0xec0378029037e) (w 0x1dc406780c101e6 0x6c43c884c50d3e 0x5fc62540278026 0x24b201ec07d068e)) (q (w 0x299a01fc9c30d6e 0x35c46a8c310bde 0xc4378423007e 0x46201fc0270002) (w 0x12dc234860310e6 0xf404b89e111aa 0x2c0c0a3802f0932 0x108c01f807d0aaa)))) (q (q (q (w 0x60c1cb80010006 0x9ec237403d804e 0x1411a82ed013a 0x14b40cf805b0bda) (w 0x10bc01781830292 0x33c0aa8771086a 0x9c01e804d0182 0x1d1a002c0010006)) (q (w 0x67c07285c91ba2 0xd0201fc58b03fe 0x904255809d0c5e 0x16c002800b046a) (w 0x65c3c8803f0a5a 0x1dc401d815500de 0x216c0c180cf0182 0x38e400184c50d3e))) (q (q (w 0x10d42178013007a 0x92002c001004e 0x8a43cf83590fc6 0x1e4448d8591041e) (w 0x4c0c1800500be 0x11f40bd86bd0c82 0x30406781550062 0xf40008027009a)) (q (w 0xc03280cf023a 0x11a429c8cfc800b 0x2ec099841d1baa 0xdc08380610846) (w 0xc002815f00da 0xce4412400b8002 0xb43c881150dde 0x1ecc4de87b08027)))))) (q (q (q (q (q (w 0x12ac01b83fb0026 0x1c34375815f00da 0x1fc0114013889a 0x2c02680130306) (w 0x2e0008003000a 0x31d401884170e39 0x2c23e84a311c6 0x140af80010006)) (q (w 0x2752001c00300ca 0x17c05e811116c2 0x1d9c60b812f033e 0x1621180bf1252) (w 0x2a5c078819300f5 0x24c0fc816f000a 0x2c0c183818b0252 0x341cb8079028e))) (q (q (w 0xc000801d0066 0xe5c460400580fa 0x6340a081350316 0x1f40018001003a) (w 0x15c1cb800c8017 0x1600580050006 0xa2005cce102b5 0x62c04f8013837e)) (q (w 0x24442ed820f01ea 0x20c0198127060a 0x76001800d000a 0x72012c0790005) (w 0x2c1200ec00300f2 0x400e8107002e 0x5e00180050066 0x4457b82010b25)))) (q (q (q (w 0x3140018083015e 0x27a008c0010846 0x3742c98223022e 0x421180030022) (w 0x5e0028017004a 0x83c14f80df0015 0x190438585db0552 0x4c0bb400b82f6)) (q (w 0xc5200ec4f50006 0x72012c0750812 0x88408b401d800a 0x81c0d4818a804f) (w 0x94397802702a2 0x5c00e809f0f3e 0x10b200bc0030f66 0x27200ec0ad03fe))) (q (q (w 0x10b2005c00b060a 0x7400580591896 0xcc01180ad0f22 0x140018001002e) (w 0x176c10785708017 0x1e4404a8025860a 0xcc01180050016 0x1e40018001002e)) (q (w 0x3c26a400b8006 0x3e0bd864102b2 0x82c14f820f08bd 0x4e0028012802f) (w 0x36409286630011 0x1427a80030026 0x142004c00b015e 0x135403780df002e))))) (q (q (q (q (w 0x5ec320803302b2 0x10b2009c4c50d3e 0x7400880130452 0x2b404580090046) (w 0xc00280330002 0x822004c00b023a 0x24442ed820f135e 0xcc0cd817b0c82)) (q (w 0xc002800b023a 0x1a404940118012 0x1e4400881650eba 0x4600180090066) (w 0x2c04180cb0315 0x1400a80030022 0x2a4500801a8023 0x13d4001801101b2))) (q (q (w 0x1caa008c009000a 0x27e45588aef006a 0x31541ba806f0b3e 0x23ac00781590b76) (w 0x943ca87970f3a 0x190408e8033060a 0x200422686ff02f6 0x132c37b84cf0dca)) (q (w 0x8c0058093001a 0x1400480330022 0x2722000c0010006 0x402c80d31896) (w 0x2c00180090022 0x67a000c00300f2 0xe04e80ad00d6 0x14c48889090f6d)))) (q (q (q (w 0x1418e8790800b 0x1c402140098eba 0x131434f80090017 0x260018141013a) (w 0x24440b2800b0eb9 0x27418280030012 0x27c000801f0282 0x8041b880e08007)) (q (w 0x3ec031834f0302 0xc06d80ad033e 0x302004c07d0002 0xe4112872f0746) (w 0x67a004c0090006 0xc056800900c6 0x3922004c001003e 0xc06d800902be))) (q (q (w 0x1edc5d987708013 0x8d426286870f22 0x424001c0090006 0x81c287802e8013) (w 0x5fc09f819f03e2 0x2e000800302de 0x2404a83050009 0x2c262869f0006)) (q (w 0x67c0c88e3a800b 0x38c63b400b82fe 0xc140cf87b709ae 0xc005809502fe) (w 0x400f80050012 0x47c09d809c8007 0x160568003033e 0xc143b880490f6d))))))) (q (q (q (q (w 0x662004c005013a 0x143c8877101e6 0x1600487b7046a 0x2abc0c080d5033d) (w 0x8c6ca881b0452 0x2b4002815f0312 0x2642002c0030002 0xc0bf819f1896)) (q (w 0x3592004c0050002 0x5fc625802f0a16 0x140008003012a 0x1608780038012) (w 0x1cbc56d82251b25 0x5c40b6875d0e8e 0xaa004c0ad02ce 0x7fc56d80d10a2e))) (q (q (w 0x243d6835306a2 0x1f40af81fb015a 0x1d740748b208013 0x5cc0b2847d0f5a) (w 0x3cc004879101f2 0x1dc40bd84cb0d7a 0xc0738001000a 0x8a455781808013)) (q (w 0x8c6ca881b0122 0x24002815f0312 0x400f80030002 0x48408f83508013) (w 0x4f2005c15f0296 0x27240c288df00d2 0x2c0008091011a 0x24001800b1c76)))) (q (q (q (w 0x444568400b800a 0x3604889c910ba 0x1c6c397806f00a9 0x1dc408e80f302c6) (w 0x57c004800d0eba 0x38ea006c003000a 0x34440d400f81e2 0x834010808116ba)) (q (w 0x3400781ad1786 0xc000800b03f6 0x2e002815f0012 0x365411480911391) (w 0x2c0c48023000e 0x24001800502be 0x400c8001003e 0x100e6))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h15 h23 h31 h43 h45 h55 h59 h61 h79 h84 h95 h97 h107 h109 h119 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u87 := (R (R (R Z4024 u23 23) u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have u62 := (R (R (R Z4132 u45 45) u109 109) u126 126)
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have good : Claims4 f s2452350 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u87 Z1158 87),Z2016,(R Z3122 u128 128)⟩,⟨(R u87 Z332 87),Z1337,(R u43 Z2226 43),Z3574⟩,⟨Z565,(R (R Z1497 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3859⟩,⟨Z815,(R u34 Z1802 34),(R Z2883 u55 55),(R (R Z4055 u45 45) u109 109)⟩⟩,⟨⟨(R u65 Z127 65),(R u87 Z1211 87),Z2044,(R u63 (R u62 Z3268 62) 63)⟩,⟨Z400,(R Z1389 u95 95),Z2267,Z3620⟩,⟨(R u15 Z620 15),Z1528,Z2653,Z3886⟩,⟨Z917,Z1855,(R (R Z2934 u59 59) u61 61),Z4105⟩⟩,⟨⟨(R u1 Z211 1),Z1251,(R u43 Z2080 43),Z3337⟩,⟨(R u65 Z441 65),Z1411,Z2435,Z3756⟩,⟨Z701,(R Z1630 u31 31),(R (R Z2721 u55 55) u61 61),Z3924⟩,⟨Z1032,(R u34 Z1924 34),(R u62 Z2978 62),Z4139⟩⟩,⟨⟨Z276,Z1288,(R u98 Z2152 98),Z3475⟩,⟨(R u15 Z513 15),(R Z1441 u84 84),(R Z2484 u128 128),Z3800⟩,⟨(R u15 Z778 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u62 Z2768 62),Z3955⟩,⟨(R u18 Z1081 18),(R (R Z1982 u47 47) u55 55),Z3087,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R u87 Z1179 87) u95 95) u119 119),Z2021,(R u62 Z3196 62)⟩,⟨(R u87 Z345 87),(R (R Z1363 u31 31) u59 59),(R u43 Z2230 43),Z3582⟩,⟨Z590,Z1502,Z2624,Z3866⟩,⟨Z819,(R u98 Z1826 98),Z2901,Z4061⟩⟩,⟨⟨Z139,(R u87 Z1218 87),Z2051,(R u63 Z3272 63)⟩,⟨Z404,Z1394,(R Z2273 u107 107),Z3641⟩,⟨(R Z643 u45 45),Z1538,Z2665,Z3902⟩,⟨(R u87 Z960 87),Z1882,Z2953,Z4111⟩⟩,⟨⟨(R u65 Z225 65),Z1264,(R (R (R Z2112 u97 97) u107 107) u109 109),Z3385⟩,⟨(R u65 Z449 65),Z1418,(R Z2456 u47 47),Z3761⟩,⟨Z719,Z1646,Z2733,Z3931⟩,⟨(R u87 Z1051 87),(R u98 Z1938 98),Z3007,Z4156⟩⟩,⟨⟨Z293,(R u18 Z1303 18),(R u98 Z2160 98),Z3493⟩,⟨(R u43 Z522 43),Z1453,Z2488,Z3823⟩,⟨(R u15 Z782 15),(R u43 Z1763 43),Z2783,Z3959⟩,⟨(R u82 Z1103 82),Z1993,(R Z3094 u59 59),(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1196,Z2029,(R u62 (R Z3200 u61 61) 62)⟩,⟨Z378,Z1369,Z2235,Z3595⟩,⟨Z612,(R u62 Z1507 62),Z2636,Z3875⟩,⟨Z823,(R u98 Z1836 98),(R (R Z2909 u119 119) u128 128),(R (R Z4069 u45 45) u109 109)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1228,Z2055,Z3318⟩,⟨(R u1 Z411 1),Z1399,(R u62 Z2345 62),Z3686⟩,⟨(R (R Z667 u79 79) u109 109),(R Z1552 u126 126),Z2679,Z3909⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z1903 u97 97) u109 109),(R Z2961 u125 125),(R (R Z4128 u45 45) u109 109)⟩⟩,⟨⟨(R u65 Z232 65),Z1271,(R u34 Z2122 34),Z3456⟩,⟨Z486,Z1424,Z2462,Z3765⟩,⟨Z723,(R (R Z1655 u95 95) u128 128),(R (R Z2748 u119 119) u125 125),Z3937⟩,⟨Z1058,(R u98 Z1948 98),(R u127 Z3049 127),Z4162⟩⟩,⟨⟨(R u15 Z302 15),(R u82 Z1322 82),(R u43 Z2172 43),Z3517⟩,⟨(R u43 (R u15 Z530 15) 43),(R (R Z1471 u31 31) u61 61),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3830⟩,⟨(R u15 Z786 15),Z1791,(R (R Z2804 u114 114) u126 126),(R (R Z4040 u45 45) u109 109)⟩,⟨(R u82 Z1113 82),(R Z2005 u119 119),Z3106,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1200,Z2040,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨Z395,Z1376,Z2261,Z3616⟩,⟨Z616,(R u62 Z1513 62),(R Z2645 u119 119),Z3882⟩,⟨(R Z828 u79 79),(R u98 Z1840 98),Z2921,Z4075⟩⟩,⟨⟨(R u1 Z200 1),Z1239,Z2060,Z3327⟩,⟨(R u1 Z424 1),Z1404,Z2370,Z3719⟩,⟨Z687,Z1620,(R (R Z2696 u84 84) u114 114),Z3915⟩,⟨(R u18 Z982 18),(R u34 Z1916 34),Z2965,Z4135⟩⟩,⟨⟨(R u65 Z239 65),Z1280,(R u34 Z2137 34),Z3463⟩,⟨Z498,Z1432,Z2470,Z3789⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u62 Z2755 62),Z3946⟩,⟨Z1069,Z1962,(R u127 Z3062 127),Z1069⟩⟩,⟨⟨(R u15 Z318 15),(R u82 Z1329 82),(R (R (R u43 Z2195 43) u47 47) u59 59),Z3559⟩,⟨(R (R Z560 u79 79) u107 107),Z1490,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3848⟩,⟨Z792,(R (R Z1798 u97 97) u107 107),Z2875,Z4046⟩,⟨(R u82 Z1120 82),(R Z2010 u119 119),Z3117,(R u82 Z1120 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u87 Z1167 87),Z2017,(R Z3123 u128 128)⟩,⟨Z333,Z1341,(R u43 Z2227 43),Z3575⟩,⟨Z572,(R (R Z1499 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3860⟩,⟨Z816,(R u34 Z1810 34),(R Z2884 u55 55),Z4056⟩⟩,⟨⟨(R u65 Z128 65),(R u87 Z1212 87),Z2045,(R u63 Z3269 63)⟩,⟨Z401,(R Z1390 u95 95),Z2268,Z3632⟩,⟨(R u15 Z621 15),Z1529,Z2655,Z3895⟩,⟨Z926,Z1868,(R (R Z2938 u59 59) u61 61),Z4108⟩⟩,⟨⟨(R u1 Z212 1),(R Z1256 u17 17),(R (R Z2089 u33 33) u45 45),Z3339⟩,⟨(R u65 Z443 65),Z1412,Z2446,Z3758⟩,⟨Z703,(R Z1631 u31 31),(R (R Z2722 u55 55) u61 61),Z3925⟩,⟨Z1043,(R u98 Z1932 98),(R Z2989 u50 50),Z4153⟩⟩,⟨⟨Z281,(R u18 Z1290 18),(R u98 Z2154 98),Z3488⟩,⟨(R u15 Z517 15),(R Z1444 u84 84),(R Z2485 u128 128),Z3803⟩,⟨(R u15 Z779 15),Z1746,(R u62 Z2773 62),Z3956⟩,⟨(R u18 Z1087 18),(R (R Z1983 u47 47) u55 55),Z3091,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨Z88,(R (R (R u87 Z1180 87) u95 95) u119 119),Z2025,(R u62 Z3197 62)⟩,⟨(R Z348 u79 79),(R (R Z1364 u31 31) u59 59),(R u43 Z2231 43),Z3585⟩,⟨Z597,Z1503,Z2629,Z3868⟩,⟨Z820,(R u98 Z1827 98),Z2904,Z4062⟩⟩,⟨⟨Z141,Z1222,Z2052,(R u63 Z3273 63)⟩,⟨Z405,Z1395,Z2329,Z3670⟩,⟨Z650,Z1540,(R Z2671 u50 50),Z3903⟩,⟨(R u87 Z961 87),Z1888,Z2958,Z4112⟩⟩,⟨⟨(R u65 Z226 65),Z1265,(R (R (R Z2116 u97 97) u107 107) u109 109),Z3395⟩,⟨(R u65 Z450 65),Z1420,(R Z2458 u47 47),Z3762⟩,⟨Z720,Z1649,Z2736,Z3934⟩,⟨(R u87 Z1052 87),(R u98 Z1942 98),(R (R Z3016 u114 114) u126 126),Z4158⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1305 18),(R u98 Z2161 98),Z3495⟩,⟨(R u15 Z524 15),Z1464,Z2499,Z3826⟩,⟨(R u15 Z783 15),(R u43 Z1764 43),Z2789,Z4034⟩,⟨(R u82 Z1107 82),Z1997,(R Z3096 u59 59),(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1197,Z2031,(R u62 (R Z3201 u61 61) 62)⟩,⟨Z383,Z1370,Z2239,Z3596⟩,⟨Z613,(R u62 Z1509 62),(R Z2641 u119 119),Z3878⟩,⟨(R Z824 u79 79),(R u98 Z1837 98),(R (R Z2910 u119 119) u128 128),Z4070⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R Z1234 u84 84),Z2056,Z3321⟩,⟨(R u1 Z417 1),Z1400,(R u62 Z2348 62),Z3692⟩,⟨(R (R Z668 u79 79) u109 109),Z1606,Z2681,Z3912⟩,⟨(R u18 Z972 18),(R u34 Z1906 34),Z2962,(R (R Z4129 u45 45) u109 109)⟩⟩,⟨⟨(R u65 Z233 65),Z1273,(R u34 Z2128 34),Z3458⟩,⟨Z488,Z1426,Z2463,Z3773⟩,⟨(R u15 Z726 15),(R (R Z1656 u95 95) u128 128),(R (R Z2750 u119 119) u125 125),Z3938⟩,⟨(R u87 Z1063 87),(R u98 Z1950 98),(R u127 Z3051 127),Z4163⟩⟩,⟨⟨(R u15 Z305 15),(R u82 Z1323 82),(R u43 Z2179 43),Z3521⟩,⟨(R u43 (R u15 Z531 15) 43),(R (R Z1473 u31 31) u61 61),Z2525,Z3831⟩,⟨(R u15 Z787 15),(R (R Z1793 u97 97) u107 107),(R (R Z2805 u114 114) u126 126),Z4041⟩,⟨(R u82 Z1114 82),(R Z2007 u119 119),Z3111,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1202,Z2041,(R u63 (R u62 Z3265 62) 63)⟩,⟨Z396,Z1381,Z2262,Z3617⟩,⟨Z617,(R u62 Z1515 62),(R Z2646 u119 119),Z3883⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1841 98),Z2922,Z4076⟩⟩,⟨⟨(R u1 Z205 1),Z1242,Z2063,Z3328⟩,⟨(R u1 Z426 1),Z1406,(R (R Z2380 u109 109) u126 126),Z3721⟩,⟨Z694,Z1623,(R (R Z2697 u84 84) u114 114),Z3916⟩,⟨(R u18 Z983 18),(R u34 Z1917 34),(R u62 Z2966 62),Z4136⟩⟩,⟨⟨Z244,(R Z1282 u81 81),(R u98 Z2145 98),Z3464⟩,⟨(R Z509 u66 66),Z1433,Z2472,Z3791⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u98 Z1735 98),(R u62 Z2761 62),Z3949⟩,⟨(R Z1074 u81 81),Z1965,(R Z3068 u107 107),(R Z1074 u81 81)⟩⟩,⟨⟨(R Z323 u23 23),(R u82 Z1331 82),(R (R (R u43 Z2196 43) u47 47) u59 59),Z3560⟩,⟨(R (R Z561 u79 79) u107 107),(R Z1494 u95 95),Z2594,Z3849⟩,⟨Z795,Z1799,Z2878,Z4048⟩,⟨(R u82 Z1121 82),Z2011,(R Z3118 u128 128),(R u82 Z1121 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u87 Z1176 87) u95 95),Z2019,(R u62 Z3194 62)⟩,⟨(R u87 Z336 87),Z1343,(R u43 Z2228 43),Z3577⟩,⟨Z584,Z1500,(R (R Z2620 u55 55) u59 59),Z3861⟩,⟨Z817,(R u34 Z1811 34),Z2897,Z4059⟩⟩,⟨⟨(R u65 Z129 65),(R u87 Z1216 87),Z2046,(R u63 Z3270 63)⟩,⟨Z402,(R Z1392 u95 95),Z2269,Z3637⟩,⟨(R u15 Z630 15),Z1532,Z2656,Z3896⟩,⟨Z937,(R (R Z1877 u33 33) u45 45),Z2947,Z4109⟩⟩,⟨⟨(R u1 Z213 1),(R Z1260 u17 17),Z2100,Z3341⟩,⟨(R u65 Z446 65),Z1413,Z2448,Z3759⟩,⟨Z711,Z1643,(R (R Z2724 u55 55) u61 61),Z3928⟩,⟨(R (R Z1044 u17 17) u23 23),(R u98 Z1936 98),Z2994,Z4154⟩⟩,⟨⟨Z287,(R u18 Z1293 18),(R u98 Z2157 98),Z3489⟩,⟨(R u15 Z518 15),(R Z1446 u84 84),(R Z2486 u128 128),Z3806⟩,⟨(R u15 Z780 15),(R u43 Z1751 43),(R Z2776 u50 50),Z3957⟩,⟨(R u18 Z1089 18),Z1985,(R Z3092 u59 59),(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R u87 Z1181 87) u95 95) u119 119),Z2026,(R u62 (R Z3198 u61 61) 62)⟩,⟨Z353,(R (R Z1366 u31 31) u59 59),(R u43 Z2232 43),Z3589⟩,⟨Z598,(R u62 Z1504 62),Z2630,Z3873⟩,⟨Z821,(R u98 Z1828 98),(R (R Z2906 u119 119) u128 128),Z4063⟩⟩,⟨⟨Z172,Z1223,Z2053,(R u63 Z3274 63)⟩,⟨Z406,Z1397,(R u62 Z2341 62),Z3680⟩,⟨Z652,(R Z1548 u126 126),(R Z2673 u50 50),Z3906⟩,⟨(R u87 Z962 87),Z1894,(R Z2959 u125 125),(R (R Z4124 u45 45) u109 109)⟩⟩,⟨⟨(R u65 Z227 65),Z1267,Z2117,Z3437⟩,⟨(R u65 Z452 65),Z1421,(R Z2459 u47 47),Z3763⟩,⟨Z721,(R Z1653 u95 95),Z2745,Z3935⟩,⟨(R u87 Z1053 87),(R u98 Z1943 98),(R (R Z3017 u114 114) u126 126),Z4159⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1316 82),(R u98 Z2163 98),Z3496⟩,⟨(R u43 (R u15 Z525 15) 43),(R (R Z1469 u31 31) u61 61),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3828⟩,⟨(R u15 Z784 15),Z1778,Z2795,Z4035⟩,⟨(R u82 Z1108 82),Z1999,Z3099,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1198,Z2034,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨Z386,Z1371,Z2240,Z3613⟩,⟨Z614,(R u62 Z1510 62),(R Z2642 u119 119),Z3880⟩,⟨(R Z825 u79 79),(R u98 Z1838 98),(R Z2911 u128 128),Z4073⟩⟩,⟨⟨(R u1 Z195 1),Z1235,Z2057,Z3324⟩,⟨(R u1 Z420 1),Z1401,(R u62 Z2349 62),Z3706⟩,⟨(R (R Z670 u79 79) u109 109),Z1617,Z2690,Z3913⟩,⟨(R u18 Z974 18),(R u34 Z1910 34),(R Z2963 u125 125),(R (R Z4130 u45 45) u109 109)⟩⟩,⟨⟨(R u65 Z237 65),Z1274,(R u34 Z2131 34),Z3460⟩,⟨Z489,Z1427,Z2466,Z3774⟩,⟨(R u15 Z735 15),(R (R Z1657 u95 95) u128 128),(R (R Z2752 u119 119) u125 125),Z3944⟩,⟨(R u87 Z1064 87),Z1955,(R u127 Z3055 127),Z4165⟩⟩,⟨⟨(R u15 Z309 15),(R u82 Z1325 82),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3546⟩,⟨Z541,Z1478,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3835⟩,⟨Z788,(R (R Z1794 u97 97) u107 107),Z2859,Z4044⟩,⟨(R u82 Z1115 82),(R Z2008 u119 119),Z3112,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1205 u23 23),Z2042,(R u63 (R u62 Z3266 62) 63)⟩,⟨Z398,Z1387,Z2265,Z3618⟩,⟨Z618,(R u62 Z1516 62),Z2647,Z3884⟩,⟨(R u82 Z910 82),Z1850,Z2932,Z4077⟩⟩,⟨⟨(R u1 Z206 1),Z1247,Z2064,Z3333⟩,⟨(R u65 Z437 65),Z1407,(R u127 Z2416 127),Z3722⟩,⟨Z695,(R Z1628 u31 31),(R (R Z2699 u84 84) u114 114),Z3918⟩,⟨(R u18 Z985 18),(R u34 Z1918 34),(R u62 Z2972 62),Z4137⟩⟩,⟨⟨(R Z270 u2 2),(R Z1285 u81 81),(R u98 Z2148 98),Z3465⟩,⟨(R Z510 u66 66),Z1436,Z2479,Z3792⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1736 98),(R u62 Z2762 62),(R (R Z3951 u45 45) u109 109)⟩,⟨Z1076,Z1971,Z3071,Z1076⟩⟩,⟨⟨(R u87 Z329 87),(R u82 Z1332 82),Z2223,Z3561⟩,⟨(R (R Z563 u79 79) u107 107),(R (R Z1495 u95 95) u125 125),Z2597,Z3854⟩,⟨Z803,(R u34 Z1800 34),(R Z2880 u55 55),Z4050⟩,⟨Z1126,Z2013,(R Z3119 u128 128),Z1126⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R u87 Z1177 87) u95 95) u119 119),Z2020,(R u62 Z3195 62)⟩,⟨(R u87 Z342 87),Z1344,(R u43 Z2229 43),Z3579⟩,⟨Z588,Z1501,Z2623,Z3864⟩,⟨Z818,(R u34 Z1813 34),Z2898,Z4060⟩⟩,⟨⟨(R u65 Z130 65),(R u87 Z1217 87),Z2047,(R u63 Z3271 63)⟩,⟨Z403,(R Z1393 u95 95),(R Z2271 u107 107),Z3639⟩,⟨(R u15 Z632 15),Z1534,Z2664,Z3901⟩,⟨(R (R Z940 u17 17) u23 23),Z1881,Z2948,Z4110⟩⟩,⟨⟨(R u65 Z221 65),Z1262,(R (R (R Z2111 u97 97) u107 107) u109 109),Z3375⟩,⟨(R u65 Z447 65),Z1415,Z2450,Z3760⟩,⟨Z718,Z1644,(R (R Z2726 u55 55) u61 61),(R (R Z3930 u45 45) u109 109)⟩,⟨(R (R Z1046 u17 17) u23 23),(R u98 Z1937 98),Z2995,Z4155⟩⟩,⟨⟨Z288,(R u18 Z1299 18),(R u98 Z2158 98),Z3491⟩,⟨(R u43 (R u15 Z519 15) 43),Z1447,(R Z2487 u128 128),Z3813⟩,⟨(R u15 Z781 15),(R u43 Z1754 43),Z2782,Z3958⟩,⟨(R u18 Z1095 18),Z1988,(R Z3093 u59 59),(R u18 Z1095 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1182,Z2028,(R u62 (R Z3199 u61 61) 62)⟩,⟨Z377,(R (R Z1367 u31 31) u59 59),(R u43 Z2233 43),Z3591⟩,⟨Z611,Z1506,Z2635,Z3874⟩,⟨Z822,(R u98 Z1829 98),(R (R Z2907 u119 119) u128 128),Z4067⟩⟩,⟨⟨Z185,Z1224,Z2054,Z3317⟩,⟨(R u1 Z408 1),Z1398,(R u62 Z2343 62),Z3684⟩,⟨(R (R Z666 u79 79) u109 109),(R Z1551 u126 126),Z2678,(R (R Z3908 u45 45) u109 109)⟩,⟨Z963,(R (R Z1900 u97 97) u109 109),(R Z2960 u125 125),(R (R Z4127 u45 45) u109 109)⟩⟩,⟨⟨(R u65 Z231 65),Z1268,(R u34 Z2119 34),Z3445⟩,⟨Z455,Z1423,(R Z2460 u47 47),Z3764⟩,⟨Z722,(R (R Z1654 u95 95) u128 128),(R (R Z2747 u119 119) u125 125),Z3936⟩,⟨Z1057,(R u98 Z1944 98),(R u127 Z3045 127),Z4160⟩⟩,⟨⟨Z300,(R u82 Z1319 82),Z2166,Z3505⟩,⟨(R u15 Z529 15),(R (R Z1470 u31 31) u61 61),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3829⟩,⟨(R u15 Z785 15),Z1779,(R (R Z2800 u114 114) u126 126),Z4038⟩,⟨(R u82 Z1109 82),Z2002,Z3105,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1199,Z2039,(R u127 Z3258 127)⟩,⟨Z392,Z1375,Z2242,Z3614⟩,⟨Z615,Z1512,(R Z2643 u119 119),Z3881⟩,⟨(R Z827 u79 79),(R u98 Z1839 98),Z2912,Z4074⟩⟩,⟨⟨(R u1 Z199 1),Z1236,Z2059,Z3325⟩,⟨(R u1 Z423 1),Z1403,Z2368,Z3716⟩,⟨Z679,Z1618,(R (R Z2695 u84 84) u114 114),Z3914⟩,⟨(R u18 Z981 18),(R u34 Z1911 34),(R Z2964 u125 125),(R (R Z4131 u45 45) u109 109)⟩⟩,⟨⟨(R u65 Z238 65),Z1277,(R u34 Z2134 34),Z3462⟩,⟨Z497,Z1430,Z2468,Z3787⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R Z1658 u128 128),Z2753,Z3945⟩,⟨(R u87 Z1065 87),Z1958,(R u127 Z3057 127),(R u87 Z1065 87)⟩⟩,⟨⟨(R u15 Z315 15),(R u82 Z1328 82),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3553⟩,⟨Z546,Z1481,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3837⟩,⟨Z790,(R (R Z1796 u97 97) u107 107),Z2872,Z4045⟩,⟨(R u82 Z1119 82),(R Z2009 u119 119),Z3113,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u87 Z1210 87),Z2043,(R u63 (R u62 Z3267 62) 63)⟩,⟨Z399,(R Z1388 u95 95),Z2266,Z3619⟩,⟨(R u15 Z619 15),Z1527,Z2652,Z3885⟩,⟨(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u84 84) u114 114),Z1852,(R (R Z2933 u59 59) u61 61),(R (R Z4104 u45 45) u109 109)⟩⟩,⟨⟨(R u1 Z207 1),Z1248,(R u43 Z2067 43),Z3335⟩,⟨(R u65 Z440 65),Z1410,(R (R (R Z2430 u79 79) u107 107) u109 109),Z3724⟩,⟨Z700,(R Z1629 u31 31),Z2700,Z3923⟩,⟨Z1023,(R u34 Z1922 34),(R u62 Z2977 62),Z4138⟩⟩,⟨⟨Z275,(R Z1286 u81 81),(R u98 Z2151 98),Z3467⟩,⟨Z512,Z1439,(R Z2482 u128 128),Z3793⟩,⟨Z777,(R u98 Z1739 98),(R u62 Z2767 62),Z3952⟩,⟨(R u18 Z1077 18),(R (R Z1979 u47 47) u55 55),Z3086,(R u18 Z1077 18)⟩⟩,⟨⟨Z330,(R u82 Z1334 82),(R u43 Z2224 43),Z3572⟩,⟨(R (R Z564 u79 79) u107 107),(R (R Z1496 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3858⟩,⟨Z814,(R u34 Z1801 34),(R Z2881 u55 55),Z4053⟩,⟨(R u87 Z1156 87),Z2014,(R Z3120 u128 128),(R u87 Z1156 87)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
