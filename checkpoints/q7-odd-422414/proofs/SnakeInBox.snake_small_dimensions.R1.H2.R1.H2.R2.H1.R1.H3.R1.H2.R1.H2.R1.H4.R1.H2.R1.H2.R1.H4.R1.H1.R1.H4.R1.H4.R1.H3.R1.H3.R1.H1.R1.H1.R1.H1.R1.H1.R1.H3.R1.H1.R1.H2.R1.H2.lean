import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2576592 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 495421800352890894) (lf 1008925627771322520) (lf 10939924496)) (node (lf 3154239499) (lf 66524816023593) (lf 4353927054535982596166) (lf 15704809578)) (node (lf 972861642219094152) (lf 1876169) (lf 62129722499121) (lf 1876163)) (node (lf 1466531) (lf 62127843434513) (lf 8389615731) (lf 1466531))) (node (node (lf 9597689991) (lf 864788446778294416) (lf 6241820701) (lf 10200834072)) (node (lf 6493974569610265067656) (lf 1126003273486450842) (lf 136904835915977) (lf 15435874350)) (node (lf 1286173) (lf 5973352521) (lf 138005152948451) (lf 16107044942)) (node (lf 100616656707719) (lf 679955) (lf 4722929499901061201980) (lf 100616656707719))) (node (node (lf 110512261243017) (lf 133602810945683) (lf 123710025212113) (lf 136349643374616)) (node (lf 12013756563) (lf 864795044787683500) (lf 130307900334283) (lf 131953610063926)) (node (lf 2147663886) (lf 112163810721930) (lf 68727597867093) (lf 16108003440)) (node (lf 1400875) (lf 14832803989) (lf 8658034801) (lf 1400875))) (node (node (lf 13624500363) (lf 1098981675319574676) (lf 106994141352965631956762658) (lf 136349911810076)) (node (lf 188423) (lf 106115489988768) (lf 132507057627309) (lf 12483264570)) (node (lf 106113677893785) (lf 44535523139655) (lf 7986896951) (lf 133057014022256)) (node (lf 12684992683) (lf 8120901717) (lf 3309875) (lf 12684992683)))) (node (node (node (lf 1597575) (lf 35737416622097) (lf 6241738779) (lf 105562780467216)) (node (lf 5301985295) (lf 549472143847866410) (lf 128108608643239) (lf 16643981347)) (node (lf 3959660571) (lf 1026937276964864194) (lf 132506789224625) (lf 16107044931)) (node (lf 1417385) (lf 123709085556881) (lf 8255332459) (lf 1417385))) (node (node (lf 11208351879) (lf 1080969475564830864) (lf 123709890928797) (lf 102264782405656)) (node (lf 7674638256168252850312) (lf 35738222026781) (lf 132506789159081) (lf 16643981358)) (node (lf 121508719730837) (lf 14564335817) (lf 134706483585203) (lf 15033213024)) (node (lf 819747502366670982) (lf 116562394103954) (lf 1056887) (lf 819747502366670982))) (node (node (lf 1138699) (lf 133603213598867) (lf 123710025113761) (lf 10469359644)) (node (lf 86321931657363) (lf 864795044384964764) (lf 1126029664987136170) (lf 105565599039546)) (node (lf 2214830097) (lf 6241787981) (lf 134706483601589) (lf 16644874360)) (node (lf 90068884478223274941366282) (lf 5973368855) (lf 8657969217) (lf 90068884478223274941366282))) (node (node (lf 95118293049483) (lf 531454995955236886) (lf 8929260084949279064226) (lf 12214255651)) (node (lf 83573018345606) (lf 680003) (lf 7584211051) (lf 12885729344)) (node (lf 123708011454621) (lf 495439944778072134) (lf 2039929) (lf 16241361010)) (node (lf 11879686285) (lf 8120901705) (lf 3293509) (lf 11879686285)))) (node (node (node (lf 1335443) (lf 62126769446929) (lf 67076383916058) (lf 15369109520)) (node (lf 1187857) (lf 103916399648939) (lf 127558852591782) (lf 12482723886)) (node (lf 221195) (lf 5302181895) (lf 132506722107568) (lf 16644595832)) (node (lf 1876141) (lf 132505178546321) (lf 8255266875) (lf 1876141))) (node (node (lf 13356032135) (lf 63225610002451) (lf 121510263619740) (lf 10201186328)) (node (lf 3422773267) (lf 68723839311901) (lf 9150666052578913616040) (lf 12214362166)) (node (lf 8117414157133615939724) (lf 15638012041) (lf 1126034063570518194) (lf 131956428636256)) (node (lf 7046897705) (lf 14564368595) (lf 974959) (lf 7046897705))) (node (node (lf 10403029131) (lf 3825639475) (lf 1013431976714764496) (lf 13087506460)) (node (lf 117110136316053) (lf 576496490458316848) (lf 1941613) (lf 123157785346106)) (node (lf 4362346521) (lf 13758980237) (lf 1103514964915290292) (lf 131956831289446)) (node (lf 129205167022219) (lf 5570617367) (lf 3293443) (lf 129205167022219))) (node (node (lf 112711552966797) (lf 12282282134) (lf 893029) (lf 12885426211)) (node (lf 1253401) (lf 1728707) (lf 7449960551) (lf 131954281152576)) (node (lf 123708011454609) (lf 1712209) (lf 136905641238745) (lf 123708011454609)) (node (lf 15906218125) (lf 66526963769369) (lf 3342691) (lf 15906218125)))) (node (node (node (lf 1543626759) (lf 106114751733905) (lf 6510321741) (lf 133050571571216)) (node (lf 114908697043081) (lf 102816351084699) (lf 108807751488355205353373736) (lf 639022)) (node (lf 85772310036618) (lf 109964519030918) (lf 4501537042520553046098) (lf 827470)) (node (lf 30239724216359) (lf 1728595) (lf 16846250171) (lf 30239724216359))) (node (node (lf 110510650499207) (lf 100617462112403) (lf 576514084792107040) (lf 126454038577176)) (node (lf 14161191059) (lf 103916399665309) (lf 4501501009324950700106) (lf 12214640694)) (node (lf 1812127759) (lf 7181295691) (lf 2007157) (lf 15435874405)) (node (lf 11879653513) (lf 14832836821) (lf 8658067577) (lf 11879653513))) (node (node (lf 11476787339) (lf 16443154611) (lf 1013430876934635680) (lf 126454307012636)) (node (lf 3691192343) (lf 106115557105825) (lf 110016382146554406048989228) (lf 128655343566906)) (node (lf 6510092321) (lf 15906611405) (lf 991351) (lf 131957099724906)) (node (lf 3288703019) (lf 64877092290582) (lf 3195173) (lf 3288703019))) (node (node (lf 1171471) (lf 66524816023607) (lf 1941733) (lf 1335374)) (node (lf 119307280490633) (lf 1679555) (lf 7449927727) (lf 639043)) (node (lf 417827) (lf 53331750412361) (lf 136905574121688) (lf 417827)) (node (lf 61026049777679) (lf 136904298930377) (lf 3187075) (lf 61026049777679))))) (node (node (node (node (lf 1138823) (lf 1450033) (lf 1117012018828214424) (lf 9664053264)) (node (lf 5301723147) (lf 66524816023577) (lf 4353927054535982596134) (lf 16107044899)) (node (lf 972865490711134344) (lf 1745101) (lf 132507057856721) (lf 15435874371)) (node (lf 1859747) (lf 62128917192777) (lf 8389615723) (lf 1859747))) (node (node (lf 10134560903) (lf 1080969475564863656) (lf 8389369933) (lf 10939990040)) (node (lf 7674566190327676371080) (lf 1126003273486385306) (lf 136904835915945) (lf 15704342574)) (node (lf 51129505521691) (lf 14027399367) (lf 138005152948403) (lf 16241279054)) (node (lf 127005875314855) (lf 7718199315) (lf 4722929499900524331068) (lf 127005875314855))) (node (node (lf 900812294115631238) (lf 102816619585683) (lf 123710025212065) (lf 10201563160)) (node (lf 14161240211) (lf 864795044787683484) (lf 130307900334251) (lf 133053121708086)) (node (lf 1745010702) (lf 128656485138570) (lf 68727597867061) (lf 16241279077)) (node (lf 58827026571307) (lf 16443416725) (lf 8658034785) (lf 58827026571307))) (node (node (lf 7453250302387237781643) (lf 1499191) (lf 106994141370980030466244642) (lf 10469998620)) (node (lf 450583) (lf 12953452704) (lf 1080994218402152620) (lf 13087801408)) (node (lf 123705863938201) (lf 44535523139599) (lf 974951) (lf 136355548954736)) (node (lf 11611234445) (lf 5973385241) (lf 3350935) (lf 11611234445)))) (node (node (node (lf 1204363) (lf 62126769446959) (lf 5570650139) (lf 13087408144)) (node (lf 9664848010) (lf 549472143847866394) (lf 128108608413863) (lf 16644333688)) (node (lf 237595) (lf 1630279) (lf 132506990739664) (lf 16107724912)) (node (lf 1482921) (lf 132505178579089) (lf 1007731) (lf 1482921))) (node (node (lf 13355835527) (lf 1466419) (lf 123709890863261) (lf 105563317338136)) (node (lf 7674638256168252833928) (lf 68723839311931) (lf 136904835670185) (lf 1015854)) (node (lf 6936696433977169445004) (lf 15638077641) (lf 138005018599603) (lf 15369764960)) (node (lf 1035927981128999074) (lf 133055068520594) (lf 1056879) (lf 1035927981128999074))) (node (node (lf 1812062219) (lf 6863008549520194945170) (lf 123709890961617) (lf 100066027552796)) (node (lf 99516339626131) (lf 1581121) (lf 1062978719843958954) (lf 12482797626)) (node (lf 4362346525) (lf 14027432139) (lf 136905641074869) (lf 1015909)) (node (lf 102815948431499) (lf 7986683975) (lf 8657838145) (lf 102815948431499))) (node (node (lf 112710479093899) (lf 100617327796375) (lf 8929278099347788546210) (lf 12215148598)) (node (lf 100065759912082) (lf 811075) (lf 7584211047) (lf 15369502784)) (node (lf 106113677861009) (lf 495439944778072078) (lf 4722911483303528562776) (lf 16644014200)) (node (lf 15906250925) (lf 8120901657) (lf 3342661) (lf 15906250925)))) (node (node (node (lf 1597587) (lf 106114751766673) (lf 67075712827418) (lf 126453501706256)) (node (lf 97316511015053) (lf 103916399648923) (lf 127008761233574) (lf 12885426222)) (node (lf 483355) (lf 6912794631) (lf 1990771) (lf 1015875)) (node (lf 1876149) (lf 132506252353681) (lf 1007675) (lf 1876149))) (node (node (lf 7305658333200028598407) (lf 63225878437907) (lf 1835231) (lf 123155503644696)) (node (lf 10134659219) (lf 106115557187765) (lf 1925227) (lf 13087719478)) (node (lf 8117414155484147122316) (lf 8560262142083443769480) (lf 1126034063570387122) (lf 133055940280416)) (node (lf 11879653543) (lf 14832804051) (lf 70376932425838) (lf 11879653543))) (node (node (lf 11476770955) (lf 4094107701) (lf 1013431976714764448) (lf 10469621788)) (node (lf 954862087250813074) (lf 576496490458316832) (lf 68727060930667) (lf 12483076154)) (node (lf 6509830169) (lf 14832771277) (lf 1117027413064843444) (lf 133056342933606)) (node (lf 837764100167843978) (lf 7986634775) (lf 3326211) (lf 837764100167843978))) (node (node (lf 774704907479523466) (lf 100617260679318) (lf 958565) (lf 12886237248)) (node (lf 31338296188951) (lf 1859779) (lf 7449960527) (lf 133053792796736)) (node (lf 1008894837687255184) (lf 53331750412365) (lf 136905574121688) (lf 1008894837687255184)) (node (lf 8707709976289488486540) (lf 136904298930389) (lf 3211625) (lf 8707709976289488486540)))) (node (node (node (lf 4764852231) (lf 132504104607913) (lf 8389402717) (lf 136349106503696)) (node (lf 114910844559501) (lf 138001260109979) (lf 136905372803303) (lf 15033172014)) (node (lf 102265051635858) (lf 1646665) (lf 4501537042520553046066) (lf 1876046)) (node (lf 30239724199943) (lf 696403) (lf 68726792364093) (lf 30239724199943))) (node (node (lf 92919001391241) (lf 133602945179827) (lf 576514084792041504) (lf 128653061865496)) (node (lf 10403111059) (lf 103916399599773) (lf 4501501009324950700074) (lf 15369420854)) (node (lf 17593931055118) (lf 5302214667) (lf 68727597867123) (lf 15436914790)) (node (lf 15637815465) (lf 16443449557) (lf 8658067569) (lf 15637815465))) (node (node (lf 13624270987) (lf 12685058197) (lf 1859683) (lf 128653330300956)) (node (lf 204823) (lf 106115489988768) (lf 132507057873101) (lf 131953878499386)) (node (lf 35736342732825) (lf 14832738445) (lf 8121147447) (lf 133056611369066)) (node (lf 4094009387) (lf 64877092192278) (lf 3227941) (lf 4094009387))) (node (node (lf 3154255887) (lf 31339772715033) (lf 2007269) (lf 15033720928)) (node (lf 720660063086346376) (lf 1745091) (lf 7449731119) (lf 1597518)) (node (lf 811043) (lf 62127843434569) (lf 16712007896) (lf 811043)) (node (lf 495422350444281894) (lf 123709622395033) (lf 3219847) (lf 495422350444281894))))) (node (node (node (node (lf 1204359) (lf 35737416622125) (lf 6241804363) (lf 100065222246416)) (node (lf 3154239495) (lf 1531963) (lf 4353927054535982366758) (lf 16107462768)) (node (lf 972865490711117960) (lf 1876173) (lf 132507057856689) (lf 15436636262)) (node (lf 10773348927599370633250) (lf 62128917192721) (lf 1024123) (lf 10773348927599370633250))) (node (node (lf 11208302727) (lf 1080961228892078224) (lf 8389369885) (lf 10200924184)) (node (lf 7674638247921714299016) (lf 1126002723126591642) (lf 136905372803273) (lf 16107044910)) (node (lf 103914386137229) (lf 14564270279) (lf 134706483716307) (lf 16643981390)) (node (lf 127004935774343) (lf 7718199315) (lf 4612235521360850026556) (lf 127004935774343))) (node (node (lf 900812294652502150) (lf 133603213631667) (lf 123710025179345) (lf 10469269532)) (node (lf 14161436819) (lf 864795044787617948) (lf 130307900137643) (lf 136351656640566)) (node (lf 1318945) (lf 1679437) (lf 136905641320661) (lf 16242221170)) (node (lf 58827831894059) (lf 9003002018649834406036) (lf 8658034753) (lf 58827831894059))) (node (node (lf 86321394720907) (lf 531455546046693398) (lf 133606435250403) (lf 376867)) (node (lf 100615582834835) (lf 581699) (lf 1067481769849749676) (lf 12885540928)) (node (lf 106113677893777) (lf 43435743043599) (lf 7986798647) (lf 16107143280)) (node (lf 15906218155) (lf 8120967257) (lf 3178821) (lf 15906218155)))) (node (node (node (lf 1335435) (lf 62125695688721) (lf 67076383981642) (lf 9664315408)) (node (lf 9664848006) (lf 549472143847800858) (lf 127558852821190) (lf 1335420)) (node (lf 3959660571) (lf 5302198343) (lf 132506990739632) (lf 16241942642)) (node (lf 1876137) (lf 132506252353737) (lf 8255332411) (lf 1876137))) (node (node (lf 11208417415) (lf 63225610018867) (lf 123160135106716) (lf 10201096216)) (node (lf 1812127763) (lf 68723570860061) (lf 8855486620552901755048) (lf 102266795671606)) (node (lf 8117288054694580748428) (lf 14027399305) (lf 133605898215603) (lf 126458870415456)) (node (lf 1035920284480454790) (lf 1744981) (lf 1007735) (lf 1035920284480454790))) (node (node (lf 2885804043) (lf 8929043885775664726162) (lf 123709890961569) (lf 102265050841116)) (node (lf 99516339658901) (lf 35738222010401) (lf 1126029664986939562) (lf 13087752250)) (node (lf 6509830173) (lf 14832738507) (lf 1117027414004498644) (lf 1876092)) (node (lf 129205167038635) (lf 5973270551) (lf 3162371) (lf 129205167038635))) (node (node (lf 95118293082253) (lf 12282380454) (lf 827491) (lf 12482723875)) (node (lf 100065759912070) (lf 1630403) (lf 7584211023) (lf 126456722931776)) (node (lf 123705863905425) (lf 495439944778039310) (lf 4722911483303528562744) (lf 123705863905425)) (node (lf 12684992653) (lf 66526963769429) (lf 3318163) (lf 12684992653)))) (node (node (node (lf 873787397950750854) (lf 132504104607917) (lf 1810525) (lf 128652524994576)) (node (lf 114908697059465) (lf 138001394393267) (lf 1908841) (lf 548910)) (node (lf 102814874558611) (lf 127007083520135) (lf 65428660052019) (lf 1597564)) (node (lf 1026919682631073954) (lf 1008921229187940496) (lf 16846315755) (lf 1026919682631073954))) (node (node (lf 84122371432583) (lf 92484965266054652776169490) (lf 1843297) (lf 10201374744)) (node (lf 10403094675) (lf 106115557187757) (lf 61030211084363) (lf 12214452278)) (node (lf 8117414157133615890572) (lf 1663051) (lf 1099011914909499570) (lf 136354475212896)) (node (lf 11342766217) (lf 16443416787) (lf 2056415) (lf 11342766217))) (node (node (lf 13624254603) (lf 12685058227) (lf 1013431976714698912) (lf 123155772080156)) (node (lf 954862087519248530) (lf 576496490458251296) (lf 68727060930637) (lf 15369453626)) (node (lf 4362346513) (lf 15906513101) (lf 8121147507) (lf 136354877866086)) (node (lf 1053936882281627786) (lf 7986536471) (lf 3350935) (lf 1053936882281627786))) (node (node (lf 918828891648401546) (lf 31339772813337) (lf 1876195) (lf 1597603)) (node (lf 119307817394327) (lf 11953940565911115726914) (lf 7449960495) (lf 136352327729216)) (node (lf 319523) (lf 62127843434573) (lf 16712106216) (lf 319523)) (node (lf 26941189349391) (lf 123709622493337) (lf 3244397) (lf 26941189349391)))) (node (node (node (lf 2617434119) (lf 132503030800529) (lf 6510321693) (lf 9664692240)) (node (lf 114910844559497) (lf 846779546229620890) (lf 132506789404873) (lf 827438)) (node (lf 102265051635850) (lf 5973286983) (lf 4501537042520552914994) (lf 15435874382)) (node (lf 56628540203047) (lf 7718215763) (lf 4722929499901061333084) (lf 56628540203047))) (node (node (lf 110511187435657) (lf 102816485367955) (lf 576514084523606048) (lf 131951596797976)) (node (lf 12013723795) (lf 106115557138589) (lf 4501501009324950503466) (lf 126456051843126)) (node (lf 2147696662) (lf 129206375243915) (lf 68727329415253) (lf 15705350250)) (node (lf 15637749897) (lf 14564368533) (lf 8658067553) (lf 15637749897))) (node (node (lf 11476885643) (lf 16443220149) (lf 63229100089443) (lf 131951865233436)) (node (lf 3691192343) (lf 12953551024) (lf 132507057873069) (lf 133053390143546)) (node (lf 35736342700049) (lf 15906480269) (lf 7986896999) (lf 136355146301546)) (node (lf 7315365933) (lf 64876689539094) (lf 3326245) (lf 7315365933))) (node (node (lf 5301739535) (lf 66524279136281) (lf 1892455) (lf 15435874339)) (node (lf 7969714099905612644488) (lf 1679561) (lf 1974385) (lf 15033172035)) (node (lf 1368227) (lf 62128917192783) (lf 136905574121688) (lf 1368227)) (node (lf 495422350444281870) (lf 136904298930329) (lf 83572547584016) (lf 495422350444281870))))) (node (node (node (node (lf 1335431) (lf 35737416622121) (lf 6241804315) (lf 102264245534736)) (node (lf 5301723143) (lf 33539064422427) (lf 4353927053985891008550) (lf 16241680498)) (node (lf 1269787) (lf 1876181) (lf 132507057660081) (lf 15705071722)) (node (lf 1482915) (lf 132506252353741) (lf 8389615675) (lf 1482915))) (node (node (lf 10134610055) (lf 1080969475564863632) (lf 68725987057693) (lf 100065759117336)) (node (lf 7674638256168252850316) (lf 1548349) (lf 136905372803241) (lf 16241279022)) (node (lf 121506572181645) (lf 15638012103) (lf 134706483716275) (lf 1015886)) (node (lf 127005875298439) (lf 133604958691475) (lf 1056891) (lf 127005875298439))) (node (node (lf 900812294652559497) (lf 133602945163411) (lf 123710025179297) (lf 10940022812)) (node (lf 7748434236364146507923) (lf 851282596235411612) (lf 1126029664987136202) (lf 12214829110)) (node (lf 2214830105) (lf 5436448843) (lf 136905641320629) (lf 16643981413)) (node (lf 58827026554891) (lf 7986683987) (lf 8657969249) (lf 58827026554891))) (node (node (lf 95117487743115) (lf 531455546046595094) (lf 8634112179769926238370) (lf 1335342)) (node (lf 100615582834823) (lf 614467) (lf 1080994217999302828) (lf 123158187999296)) (node (lf 123705863938193) (lf 61028197523471) (lf 974903) (lf 136355683172466)) (node (lf 12685025453) (lf 6510288921) (lf 3227973) (lf 12685025453)))) (node (node (node (lf 1597579) (lf 62126769446953) (lf 67076383981594) (lf 123154966773776)) (node (lf 9597698182) (lf 549471593488007194) (lf 127558852821158) (lf 12214255662)) (node (lf 221203) (lf 6912860231) (lf 132506990543024) (lf 16643981379)) (node (lf 1482925) (lf 123709085524113) (lf 1007723) (lf 1482925))) (node (node (lf 13355901063) (lf 63225878470707) (lf 123160135041180) (lf 13087473688)) (node (lf 5570224147) (lf 68723839311925) (lf 9150634525732254580904) (lf 105565330604086)) (node (lf 8117414157133615939732) (lf 15638143177) (lf 1126034063570518226) (lf 128657893703776)) (node (lf 3825541159) (lf 5973385299) (lf 1007727) (lf 3825541159))) (node (node (lf 2885902347) (lf 8929061900174174208146) (lf 123709622460577) (lf 105563585773596)) (node (lf 117108525703317) (lf 35737953509409) (lf 1126029114627145898) (lf 12482887738)) (node (lf 2214797329) (lf 15906480331) (lf 1117027414004498612) (lf 128658296356966)) (node (lf 129204227498123) (lf 7986683927) (lf 3187075) (lf 129204227498123))) (node (node (lf 112710479126669) (lf 12282380438) (lf 860261) (lf 12483584058)) (node (lf 100065692762246) (lf 1663171) (lf 7584210991) (lf 128655746220096)) (node (lf 123708011454617) (lf 495439394686681102) (lf 4722911483303528431672) (lf 123708011454617)) (node (lf 15906349229) (lf 66526963769417) (lf 3309923) (lf 15906349229)))) (node (node (node (lf 1105927) (lf 132503030833297) (lf 6510321749) (lf 131951059927056)) (node (lf 114910844559503) (lf 103916399583387) (lf 66528037642343) (lf 1597486)) (node (lf 102814874558603) (lf 126457260597442) (lf 63228563054643) (lf 15033172046)) (node (lf 1368103) (lf 1080978823225868432) (lf 16846315707) (lf 1368103))) (node (node (lf 92918464454791) (lf 102816619602099) (lf 576514084792107088) (lf 15369175064)) (node (lf 12013707411) (lf 106115557187741) (lf 59930564976683) (lf 123157516910646)) (node (lf 2214813719) (lf 5302231115) (lf 1126033512673722546) (lf 15033401440)) (node (lf 15637749927) (lf 14295916693) (lf 2048222) (lf 15637749927))) (node (node (lf 10403045515) (lf 12148170901) (lf 1013431976446263456) (lf 15369207836)) (node (lf 1237015) (lf 576496490189815840) (lf 68727060930605) (lf 126456320278586)) (node (lf 6509830161) (lf 14027432077) (lf 8121147495) (lf 15436054630)) (node (lf 1053944578863022218) (lf 64877092290630) (lf 3178789) (lf 1053944578863022218))) (node (node (lf 918828892453707914) (lf 35737953558553) (lf 1908965) (lf 639011)) (node (lf 119307817394325) (lf 1646787) (lf 7449927759) (lf 12885917760)) (node (lf 352291) (lf 44535523155985) (lf 16712106200) (lf 352291)) (node (lf 61026049810471) (lf 136903762026649) (lf 3252619) (lf 61026049810471)))) (node (node (node (lf 4764917767) (lf 132504104607889) (lf 8389369941) (lf 85772107743256)) (node (lf 114910844690577) (lf 1126003273486450858) (lf 132506789404841) (lf 1876014)) (node (lf 102264984453258) (lf 7047028807) (lf 4501537041969656250418) (lf 15704342606)) (node (lf 56628540137479) (lf 942163) (lf 4722929499901061333052) (lf 56628540137479))) (node (node (lf 110512261177481) (lf 133603213615283) (lf 123710025212121) (lf 133051108442136)) (node (lf 14161207443) (lf 106115557073053) (lf 4501501008774590709802) (lf 128655075131446)) (node (lf 2147696654) (lf 128656552321218) (lf 68727329415221) (lf 16107044965)) (node (lf 1044931881915957384) (lf 16443482325) (lf 8658067521) (lf 1044931881915957384))) (node (node (lf 13624369291) (lf 16443154581) (lf 106993846205060452603936802) (lf 133051376877596)) (node (lf 188435) (lf 12953551008) (lf 130307900154029) (lf 136351925076026)) (node (lf 88521223381137) (lf 8707854109071898132620) (lf 974963) (lf 15704490090)) (node (lf 11879686315) (lf 1777753) (lf 3244331) (lf 11879686315))) (node (node (lf 43433863553039) (lf 66524816023605) (lf 65427854647335) (lf 15436374118)) (node (lf 972865490711134356) (lf 1745097) (lf 62129722695761) (lf 15033983072)) (node (lf 1400995) (lf 53331750412305) (lf 2056315) (lf 1400995)) (node (lf 495422350444249102) (lf 136903761928345) (lf 85771570872336) (lf 495422350444249102))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1db6307820d0d35 0x1dbe10682110d25 0x1dbc301820b0c11 0x1dc627683688edf) (w 0x13ac3b9c4ed0e39 0x1dde19483088eeb 0x1d423bcc5570901 0x13e435247738ee6)) (q (w 0x7f23bdc77309d6 0x674243477d80f6 0x1e06089813c8eff 0x1b423c1c1070541) (w 0x119424647858226 0x125c2ab856a8f0f 0x1e2e0ac843c8f13 0x131a3c6c5930b65))) (q (q (w 0x12c23c7c2ef05e6 0x41c1514791836e 0x1e5606b826e8f27 0x1d523cbc4950ad5) (w 0x4fa3ccc5590ac6 0x1564354479b8226 0x15642b386c48f3b 0x1e860e281fc8f3f)) (q (w 0x1e8e0ac81550c1d 0x1e960c082490029 0x122e193848b095d 0x1e0a3d3c0250089) (w 0x3640a04783854e 0x5840b186e68f53 0x1d241fe857c8f57 0xb8a2bec47708f6)))) (q (q (q (w 0xe3422b47ad8436 0x45408b80148f5f 0x1ece2c286e08f63 0x523dac5bf0e6d) (w 0x523dbc68d0e2a 0x52339c6e30ce6 0x5233dc67b0dfe 0xb1a337c6cd0cde)) (q (w 0x1ee616f82e303ce 0x177417a85d50bd5 0x17760f582e08bab 0x46e08e800b0235) (w 0x1ad208ec5590ed5 0x1aba3ddc7250ab6 0x19ac00a47bd8ace 0x159c363466b8d66))) (q (q (w 0x1f0627781fe8f7f 0x16823e1c1b70329 0x179417a47c58b02 0x1d3434681948f8f) (w 0x1f262ac86de8d1b 0x1b923e5c3fd0f3d 0xa7a3e6c6f109da 0x1f3e15a82dd03be)) (q (w 0x15ec23d85470f85 0xa7a3e1c17d0aee 0x1bca3e8c2a100ba 0x1bca3e9c6f50aaa) (w 0x119426447d58abe 0x16fc2dc86f48faf 0x1d5c24d87648fb3 0x1f761cf840e8fb7))))) (q (q (q (q (w 0x1f7e2de85b90e69 0x1f86350849b0d49 0x15ec12e81bb0329 0xb823f1c1e70aee) (w 0x16ec31e47e5842a 0x60413647e78c86 0xff42be87e302fa 0x5bc16f82e30ad2)) (q (w 0xf0409480d48afb 0x954136425b84b6 0x163c2c986d88fc7 0x1fae059825a8fd3) (w 0x1d4a3f6c5590e91 0xaa433147ef873e 0x16042d947f18556 0x192415886aa8fe7))) (q (q (w 0x1a4c27d86e48feb 0xbb417984928fef 0x199c34b80148ff3 0x1bec33c80148ff7) (w 0x1ff612b80d48cf3 0x14ba3ffc10b0ca9 0x142a400c47508f6 0x5f40d6480389c2)) (q (w 0x20160db8510835b 0x201e12c8523049d 0x1b5c404c1090cb1 0xacc11b829e9017) (w 0x11dc23d8574901b 0x394121826e901f 0xca419785109023 0x1d6427a86a49027)))) (q (q (q (w 0x13bc27486a2902b 0xf943544815902a 0x206627a872e902f 0x109439b481b8d36) (w 0x7bc266481d8caa 0xd54273481f83c2 0x14ec2b7482188f2 0x208e06e82668adf)) (q (w 0xab4412c1c50519 0x20a6117828a904f 0x1672415c4d30975 0x11e4272482d89a6) (w 0x20c60e28200905f 0x175c2fcc5f90b99 0x71c419c1850002 0xab43e241c78386))) (q (q (w 0x173c2e68000906b 0x173e26985a28b9b 0x208a41bc53b0a39 0x80c16a482384ee) (w 0x20ee11582649073 0x20f613b82790c81 0xb720d5c17d0355 0x62c10d883f858e)) (q (w 0x71435448418312 0x67410048438dbe 0x60c23a8468908b 0x17402f84ce88d3) (w 0x212626885a2908f 0x16602c805b099d 0x142a425c19d03fd 0x14ec393484d89a2)))))) (q (q (q (q (q (w 0x1a941048616909f 0x2142429c20b10a3 0xab42e748518ede 0x215e13e86f490ab) (w 0x142c28781bb095d 0x21661fc8308895f 0x167242dc3250611 0x89a42ec50b09a2)) (q (w 0x7f2113c2290312 0x674241422980fe 0x2186117851c90bf 0x12e2431c1bb0af5) (w 0x7bc2ee486588b6 0x166426345dd9042 0x18bc311801490cf 0x42fc85e48c47))) (q (q (w 0x95416f45e585ea 0x21a61c683088bf3 0x114a435c24504e5 0xa92436c45706a6) (w 0xad4151486f848a 0x17562ea818490e3 0x21ce17181e705bd 0x168a43ac19d04d1)) (q (w 0x11d42334877884a 0x63401f830888cf 0x16f42e586f6807f 0x21ee192831890f3) (w 0x10b62168303085d 0x9ba217c3850879 0xefc297487d848a 0x1a3c03d860490ff)))) (q (q (q (w 0x220e083813c9103 0x14da442c0db0279 0x9ba443c597048a 0xaac14542398472) (w 0x5c41c484549113 0x22362aa85b29117 0x1792447c5930fb9 0x1242448c3370676)) (q (w 0x2212449c32b0646 0x171416948958212 0x114c0b38396912f 0x226618182ff08a2) (w 0x16ca272c35909c9 0x86c286489b8b92 0x13a426984b8913b 0x126c288489f8b06))) (q (q (w 0x228e0b082de9143 0x1792452c1130821 0xc22453c3a10736 0x2162454c3fb07ea) (w 0xe1c434485987e6 0xce4085841090d3 0x7ac27248ab8b1e 0xc22272c5110a16)) (q (w 0x22b6409850d09c2 0x22be12c825d053d 0x4f2458c07d027d 0x165c2db48b38212) (w 0x17f40a4861e916b 0x29c0108044916f 0x155c2d948b98156 0x9642bd85529177))))) (q (q (q (q (w 0xc9c1d4852f0a6e 0x165418c887b05fe 0x137425848bd88ca 0x15242a28195117f) (w 0x6542bb88be9183 0x14bc29883b10476 0x6dc2ca83091182 0x230e34b83a8917f)) (q (w 0x14bc29b82590aa5 0xbfc25088c3118b 0x124c0db81a9117e 0x1a5c34f8667091a) (w 0xcf445e84650b2a 0x1a5c34f84cf0992 0x22f600584650b2a 0x14dc0e885490495))) (q (q (w 0x199c23288bd0a5e 0xf6a45fc00b0b2a 0x231e31288c381ba 0x1a4a464c0d707b5) (w 0xfac1ed48cb85c6 0x18a467c625119b 0x65404a8099039e 0x3fc1e080d108b2)) (q (w 0x3461fa803b02da 0x2346301807d06dd 0x1a8406c830f1199 0x1a3c312855b117e) (w 0x1f41bf836a919b 0x235603e814091a7 0x5040a281551195 0x180c021807d0372)))) (q (q (q (w 0x1a6434f866701a2 0x5b446a860281a3 0xfd40688103028a 0x2c21980ef01c6) (w 0x34634c88cd0d1e 0x232e347856507b5 0x232c1fb80dd0c49 0x15142bb83df061e)) (q (w 0x1aaa465c6a10d1e 0x38c1ed48cd8b72 0x232c06886a891af 0x1aaa068c8bf0d32) (w 0x54c21c88cb8836 0x16f435548d98c4a 0x18940a9888491b7 0x23762a2857707ee))) (q (q (w 0x15dc1ef83f7118d 0x1a3c35085650a8a 0x237e071813c918f 0x1aaa470c4350865) (w 0xd2420888e38b0a 0xe84453889106d2 0xf6c1ee808707d2 0x231c35480e30286)) (q (w 0x1a743328695061e 0x1a3c2b28049075a 0x1a6427b80d1020e 0x21ba068c8bf0d42) (w 0x123a45fc59503a2 0x23960d188c7893e 0x73c2a4819509ce 0x199c23288bd0a5e))))))) (q (q (q (q (q (q (w 0x239e18185950d3e 0x10e2474c78d0d21 0x86417148eb8836 0x1a442b1878c91db) (w 0x6b2477c69909ee 0x22fc47748f18366 0x22fe06888e70d42 0xb8c137816f01d1)) (q (w 0xb2427381950436 0x14cc14f8549103e 0xc0c2ca87b1048a 0x199c470869b11d2) (w 0x158c00586970d3e 0x1a8434c84f700ba 0x34606888bf11ce 0x21643d8c8db0d35))) (q (q (w 0x233435485450aee 0x1a5c34f80d1117f 0x16142d940d18606 0x2334473c55711b7) (w 0x23be27b86a90d56 0x22f429786a10a8a 0x34403084c10d32 0x44c46e40d18b2a)) (q (w 0x1a5c18188590d36 0x1a4434f85450aee 0x16542a285330f4a 0x236a260c69701a2) (w 0x1a84355869909ee 0x130626086a90ab6 0x133c3d281e503a5 0x22fa46ec5950a6e)))) (q (q (q (w 0x22fe18186970d3e 0x31c06b80e5119d 0x199c34b8015048e 0x2ec13740c78aae) (w 0x1a6418780c7119f 0x14cc2a283c30d52 0x22fc260868f048e 0x165446e84650d42)) (q (w 0x199c34b80d1002a 0x1a8427b85b2818f 0x3441a080c68983 0x1a6a063c3030d2e) (w 0xf7c42c83f711b2 0x1a5c34f85450aee 0x68413840d18606 0x237615b88a291b3))) (q (q (w 0xa7c2a4881f0329 0x21ac26185330342 0x23ce2ca8887048a 0x16ca2f5c5eb05e9) (w 0x232447948f58b0e 0x155c474869f0cce 0x39c47988e89193 0x199c46483eb0c4a)) (q (w 0x1da464c5570d3e 0x28c22c81f10852 0x1f4301816d006a 0xda41b7837100f2) (w 0xfac1d086251122 0xf6c1ee83df07d2 0x1a6c464868f01c6 0x1a6427b830f11c2))))) (q (q (q (q (w 0x1a5406886a90aae 0xeb4181869d0cca 0x1a8406380170006 0xc0c34b834080f3) (w 0x1e6063800300f2 0x65427381a5118d 0x696018848e81a3 0x3440c488c1091a)) (q (w 0x1654232852f0a92 0x22fc03c45498606 0x1a7c33380c70a92 0x31e3c486a480f3) (w 0x16da2a4c52704d9 0x125c3bc47898b2a 0x1e603c8788892f 0x1e923bcc3710875))) (q (q (w 0x109432448bf83a2 0x231e22d84809183 0x2326125800b03a5 0x1a82474c5630b65) (w 0xc3c1b440c7818e 0xab4086828a91e7 0xdb247cc64911ef 0x222247dc60300fa)) (q (w 0x5bc16f48898226 0x230646088a491fb 0x6b247fc77b0b65 0x2406136826f005a) (w 0xff431280db07b5 0x158c46d490387be 0x1a8435586a50b76 0xc2426d89058ef6)))) (q (q (q (w 0x241e34f869700f2 0x2322484c37d086d 0x123c01881a3117e 0x6542a984a3091a) (w 0x14bc29b84cf04b2 0xd3c26f890708ca 0x1a7c33380790612 0x103a03cc5950d2e)) (q (w 0xc3c1eb48bf8226 0x241e19a840c9193 0x1a4a485c5630d41 0x236c355490d85c2) (w 0x24462dd86aa921f 0xb8a489c21f05c5 0x158c48749158a0e 0x13dc34c490f8d42))) (q (q (w 0x1aa2487c6a1121e 0xed448788cd0aee 0x136c48bc3090762 0x1e434b869f120a) (w 0x246e05f826e9233 0x65248ec4a30af5 0xed42a3830909be 0x24860e984ce923f)) (q (w 0x248e25181a3091d 0x24962a3823b0a61 0x247a2f3c5e705e9 0xc64298848d0946) (w 0x11942ca8005018a 0xd0400188bc923f 0xc0c27381e5099e 0x11942ca891f0752)))))) (q (q (q (q (q (w 0x1a7c34b80791232 0xc418c491f8cce 0x1254493c48d091e 0x12343c884929253) (w 0xea418180d08f23 0x12c4002818b0312 0x1a5c33389270632 0x119448f879100f2)) (q (w 0x15ca068c69f1232 0xd04490491f8936 0xc640d484929243 0x8ec11f89210006) (w 0x1654493849f032a 0xc241da853108ca 0x199c06884dd09b6 0x1e42ca86970d3e))) (q (q (w 0xa3a03cc91908ca 0x4f2068c6910226 0x6dc256428f81b2 0x180a490c57b1233) (w 0xe0422a892b82ce 0x8ec299492d86e2 0x24ac22c492f8a8e 0xbd2495c3710702)) (q (w 0x54c21c42f58bd2 0x10e41ef85768bd3 0x24ce03e836a9263 0x1a6c49ac5bd11b5) (w 0x1a642b184f70d56 0x111c16f49378d42 0x14cc2bb82551273 0x24ee10a81950a8e)))) (q (q (q (w 0x24ec34985bf0b65 0x143c2b184f7094e 0x24dc1c386990a16 0x165433386ab0b0a) (w 0x1a5c18486a100f2 0x24de3c489050d3e 0x170c49dc41b0875 0x180c0ab86ab0d52)) (q (w 0xdc4434838b0d36 0xc2403c8937095e 0x2416482869f0d2e 0x55c349821f0c05) (w 0x164c452493782b2 0xfdc2f48624914b 0x151420d857707be 0xc3c24045e9920a))) (q (q (w 0x1a6424a84f7127b 0x17a434d88590ae6 0x116c18186970d3e 0x165448285450a5e) (w 0x10422f4c6a10ac6 0x17a4355493f821a 0x250642c85768bd3 0x1a5c34f85bd0d36)) (q (w 0x17a435585450606 0x1841a045e9920a 0x250e26484c7120b 0x17a434c88ef0d41) (w 0xe4c1b888fa8bd3 0x11541dc845691df 0x251615b82a091f7 0x241634b83031209))))) (q (q (q (q (w 0x128c0ca81cd01a1 0x1aac4628585124e 0x70434b869f120a 0x131c29782590456) (w 0x17a43eb84650a6e 0x34633380790b2a 0x16ca2f4c49b0a15 0x42c20746678b76)) (q (w 0x16144a3c649120b 0x42c45849498d56 0x9bc016826c9297 0x253e03e8602929b) (w 0x1e9a234c2f308d1 0x2dc3fe47a7836a 0x119e0c184668ffb 0x6a2127c181049d))) (q (q (w 0x11ec2a641a982fa 0xea617883a88a9b 0x11aa2a8c47b0aa1 0xbb418b446b8306) (w 0xc661768318862f 0x74a126c1810499 0x5fc0ea41d382fe 0xd06177834083ab)) (q (w 0x122a1d5c2f10755 0x11ec2a7448b88ee 0x92e0c0824a8a9f 0x75a2a9c47b0aa5) (w 0xbbc19f41d782fe 0xd0e1778342867f 0x12c2256c4770959 0x11e427344b188ee)))) (q (q (q (w 0x138e23c84e289cf 0x2142403c181100d 0xbb443d48518596 0x1f5e2ca87d690f7) (w 0x1e2a0e4c1770391 0x11bc24c478b8b96 0x8d60bc823488df 0x118224cc47109b1)) (q (w 0x5ec22f446182f6 0x118e0bd846288bf 0x10ba26cc0e711b1 0x161c413442f8b8e) (w 0x22662148898904f 0x22420e3c177038d 0x172c21c489185ce 0x229e17488a691b3))) (q (q (w 0x235a4a8c5c7086d 0x16fc3f948d78ace 0x25562b385b292a7 0x22e8c5d10001) (w 0x175c0c240018ba6 0x175e2ec81848ba7 0x175a0c2c5db0309 0x17dc0c245d78bf6)) (q (w 0x17662fb85e6830b 0xbd22e8c5ed0ba1 0x178c00042f58bda 0x5f60be80148003) (w 0x520c3c1870029 0x5fc00a41838306 0x6060c0801482ff 0x522edc67f0029)))))))) (q (q (q (q (q (q (q (w 0x1a1400a45e38d0e 0x17b632380148bcf 0x522fbc68b0029 0x180400a45fb8d02) (w 0x1e0038194802b 0x652006c00d0329 0x19d40ca40118022 0x11861758460832b)) (q (w 0x118a22fc2eb08bd 0x11b4230446385d6 0x117e236845e88c3 0x119a231c46d08c5) (w 0x11d4235460185e6 0x122e0db848a88d7 0x6520c1c2f30305 0x1c142ed41958e02))) (q (q (w 0x178e38685e28bb7 0x17b22f3c70b0bcd 0x1c442fb45ed8ca2 0x17ee38385fa8bef) (w 0x225200ac60b0029 0x16f44754647828e 0x1a5c48b80d08ceb 0x38c1ee467f8d3e)) (q (w 0x9cc342c68f0d03 0x143c28581bb035a 0x243c48886a5070e 0x1405f80c5061e) (w 0x1e41d486990ac6 0xc0c35080d10732 0x3141d4467f8cfe 0x1a2e13781a88d0f)))) (q (q (q (w 0x31418c8493036e 0xc0c1d48005017e 0x131c03089270682 0x34433f84650fae) (w 0x19fe34b859500f2 0x23ce278833911e5 0x1a8c2c784f10b65 0x243e35085630cfe)) (q (w 0x1aa448bc3f30aed 0xc24355890f0b72 0x16ca4abc6970d3e 0x1aac35485570b72) (w 0x1a8427889570a8a 0x163c34b869f0612 0x6b24abc67f0d46 0x1c0c04959804a))) (q (q (w 0x44c442495b801a 0x58c4afc62512bb 0x163c2d94961828a 0x103c086864892c7) (w 0x143a4b2c4150856 0x954163496786b2 0x10ac287821505be 0x25a61c3844d06b2)) (q (w 0x25a422a816911f1 0x1aa434983870aee 0x16ec2dc85bf0d4a 0x165c11586ab0d22) (w 0x1a8c2c7852f0a6a 0x25a619c869891f3 0x5a43248425114a 0x1a4c1c3896508aa))))) (q (q (q (q (w 0x1a442dd85bf0d4a 0x31429885970d56 0x243c47c83990752 0x255c181869708ce) (w 0x23e633f86a30b1e 0x7524b5c05d03a9 0x25b615282a103c2 0x1aa24b7c2ab05a9)) (q (w 0x10544554971919a 0x16924b9c42b0c92 0x163c1468411096e 0x10ac324810d055a) (w 0x1aac29c86a3082a 0x5bc4af45a58d22 0x1a442d28455028a 0x1a943498387116a))) (q (q (w 0x19fc35585bb0b7e 0x169647c890f12ae 0x23e61c389110d49 0x237a13ec27d1075) (w 0xecc43f483b8216 0x14c41da853690ff 0x257e4558648876b 0x9924b9c9730d31)) (q (w 0x25cc351497581c6 0x25e64ab867f12ef 0xc0c34f85691189 0x23460b888d092f7) (w 0x1a4c468890308b1 0x25ec35486ab0b7e 0x16d4278869708ce 0x19fc35183390ac6)))) (q (q (q (w 0x1a842d28699061e 0x25e4487895711f2 0x31448d868488cf 0xc0c23383990752) (w 0x1a642b1830f12ae 0xce444f44678d42 0x1a1627989628b4b 0x16ca468c4f30b65)) (q (w 0x7ac41749038f3a 0x1a92487c50b0a22 0x4b24abc6a3113e 0x24fc324496380a6) (w 0xce434884150852 0x21de1568876927f 0x116c1b4830b0f21 0x1a8c279869f12ae))) (q (q (w 0x24b444c885912f3 0x1a9426988770c92 0x1a6449f83390d22 0x16dc2bf85970d56) (w 0x119c34b869f0612 0x2292496c67f0d46 0x5a4324893f884a 0x25f62a2891e92f7)) (q (w 0xc342f2497f9206 0x216448149818622 0x1a64279892d12fe 0xc24233867f0d46) (w 0x16dc2bf86970d3e 0x260e2bf85b2925b 0x257e20a842912bd 0x25e44c2c5450aed)))))) (q (q (q (q (q (w 0x261e21288aa92f3 0x25e449589898c92 0xc2423386a512be 0x1a6419c86970d3e) (w 0xdaa4afc67f0d46 0x253e1b88393129e 0xc24233897f12bd 0x1a6427986970d3e)) (q (w 0x1aac33f86a30b1e 0x1aac2cd841092bf 0x91434881130516 0x8ac4aa868f0972) (w 0xeec297853308b6 0xce42c7895f0762 0x24b42da869909e6 0x1a8c34f86970612))) (q (q (w 0x116c3c8459b8cfe 0xdc41b484b90616 0x24a622d8928925b 0x180c1c4816708b1) (w 0x1924495836b00fa 0x13cc2cd8973130e 0x19fc35186990672 0x257e05f83a89257)) (q (w 0x180c4b9c0db11a9 0x25e60b181670c4a 0x11640a289870c92 0x24ac352838712ee) (w 0x19fc351859b0d32 0x25de0d382709257 0x11524bfc0010be1 0x262e215838902ce)))) (q (q (q (w 0x20544c6c58f1205 0xea4297498f8d46 0x249c49185710022 0x159c347889f08b6) (w 0xb7c0f382bd0b66 0x163c34f869705c6 0x192419c8447102a 0x263c35186a5130e)) (q (w 0x119c2cd83030d32 0x26462db892b0cfe 0x22142f7810f0ba1 0x5042308083010e) (w 0xce4332869512ae 0x1a4c0a880db0d46 0x263c1fe86251322 0x119c23e85130d32))) (q (q (w 0x1fea043c92b0cfe 0x1fee0068011000e 0x142c49384d110c9 0x2634351492b8936) (w 0x1a6427983391256 0x119c34b8087070e 0x19fc351858f0b36 0x1a6419c8932810f)) (q (w 0xe241c38603102a 0x166c33f86a306e2 0x2636085888492af 0x5bc0b486250c92) (w 0x544442498f828a 0x21e04386aa9323 0x163c48184b50b45 0x10ac32482ad082a))))) (q (q (q (q (w 0x43420a858f0822 0x1a8c2cd842b0c92 0x165c34886ab0cfe 0xce449644b5810e) (w 0x1a9440a869909a6 0x166c233869f070e 0x1aac33f86a30b1e 0x24b64b486a29207)) (q (w 0x58c46049698cfe 0x1aac351858f0806 0x240c228845512d2 0x166c181867f096a) (w 0x21c2cb86910b6a 0x2306244826c896b 0x2152481c49b09c9 0x134c43b48558b1e))) (q (q (w 0x10ac32489030d4a 0x1a8c2c7869f08aa 0x20e428848778d56 0x215435248398936) (w 0x215615584251072 0x1a4c42a89610c91 0x21dc0a2892d12f6 0x1aac34884b512ae)) (q (w 0x1a8c04385b50b2e 0x21e2cd84670cfe 0x9b225ac0e30281 0xfcc4be459b8366) (w 0x16e435286a910ab 0x1a7c18486ab0b76 0x21de23380870d2e 0x21a466c8cd010d)))) (q (q (q (w 0x24ac352492d9222 0xce446686a9125a 0x19fc35186970d32 0x23e42d585a708ce) (w 0x16da043c08710ee 0xe94448467f8882 0x21de2c5840f0822 0x2412466c58b0fb9)) (q (w 0x10a43248415073e 0x1a7c18486a70b16 0x1a8a47cc0870d2e 0x116c28c4905905a) (w 0x24b62c5840e9257 0xb8a4abc45d1279 0x43420749618406 0x25ee278893c92d3))) (q (q (w 0x14724c9c58b0b65 0x13b44c949958456 0x1a9c35285550d32 0x36c1ec4997810e) (w 0x18944cdc3eb1333 0xadc16f499d82c6 0x265e4cb86a8933f 0xd9444883e907ad)) (q (w 0x4f409f80df01c2 0xac42d043e98826 0x14ec349858b084a 0x268e06b813c9343) (w 0x133c4d2c1e509cd 0x26a627685b2934f 0x1a824d5c7910d41 0x15544cc49ad924e))))))) (q (q (q (q (q (q (w 0x26c61158794935f 0x22322b7c5550add 0xc3444849b38b16 0x249a4dbc311136b) (w 0x24ac4dcc9430a06 0x13dc27986a10d46 0x26f629c85189377 0x26ec4d949bf88b6)) (q (w 0x1a641cf86ab0a76 0x155447c869708b2 0x21c353858b0d52 0xf7c4d74997932e) (w 0x26ee04386a7073e 0x155428c89290ad5 0xfd44dd86249253 0x1a5c34f8309132e))) (q (q (w 0x252c32449978d52 0x5b40b186031297 0x5141f586251377 0x26ee0a289ba9383) (w 0x26ec4e1c9990c49 0x1a642aa839f1382 0x5140b4894a9377 0x25fe4bf845e9297)) (q (w 0x26ee04389bb0d4d 0x265a4e0c39f1191 0x16ca4cbc6a91376 0xc3c4d549bb8b12) (w 0x26a24d5c69f0616 0x271e35489c58aaa 0xb8a4e4c14f1109 0xce41b449cb8376)))) (q (q (q (w 0x268435549cd89e6 0xe7c4ce8649131e 0x265c2da84530aaa 0x21c35388f90d52) (w 0x20d62128834932f 0x1aaa4d0c45b1355 0xe7c4d749ab8a76 0xfd431283df0d52)) (q (w 0x1a5c34f8309132e 0x17524cbc0870d4e 0x89226ac4d709aa 0x135e17182df03ce) (w 0x14642eac5390aed 0x1a5c2ee894308b6 0x43c0a149af8b16 0xc4418683cd1122))) (q (q (w 0x199434e894f11de 0x23be1c9860300fa 0x273e10a82b505c1 0x26e24e8c50905c5) (w 0x1a5c4dcc91f137e 0x13041cf858b0abe 0x157c34c8459135e 0x21c353839f0b16)) (q (w 0xc244cb83f311f2 0x1a924d7c6970d3e 0x157c34c89bf9352 0x37c4da49d38b16) (w 0x5041eb801f803e 0x199434e894f11de 0x23be1c9860300fa 0x23bc27b89b90d41))))) (q (q (q (q (w 0x274c1c9860302aa 0x11641d689af0d26 0xe7c2c5855f0d32 0xfcc47c80870d4e) (w 0x1a5c34f8309132e 0x23bc34286a291df 0x21c35386990abe 0x23e61cf851891df)) (q (w 0x25242c5851511ed 0x20e427b86a08a2b 0x1fd635587f512a6 0x1fd24a7c0db0281) (w 0x274c4c7869312f2 0x265c2db84490abe 0x21c35388ef028a 0x22644c447f58d32))) (q (q (w 0x1a7c18483f30d32 0x16ca477c9970d2e 0x41c46f49898aba 0x1a4428a899291bf) (w 0x192435184250b32 0x1a9444c88ef09da 0x16d434c80870d4e 0x1a5c34f830907e6)) (q (w 0x1fd228ac9970fea 0x137428647f59306 0x260e24d857a91df 0x1a842ae84f70fe9) (w 0x1a6404386a71306 0x1a7c18483f30a2a 0x145635589970d2e 0x251a3fac8d10d45)))) (q (q (q (w 0x162c28a84150856 0x251e04386a7073e 0x265e0858425081d 0x26ac28c89a106d9) (w 0x180c352807d09da 0x11641b88389070e 0x1a6428a839f128e 0x1a9c35485550b16)) (q (w 0x110c2db4947810e 0x192421289489343 0xfa4210840e9293 0xe7c4ce86490216) (w 0x162c34c86650d3a 0x21c35386a90aaa 0x34a1f4c947028a 0x108609a8131016a))) (q (q (w 0x1a943cbc7970a15 0xd641a989b309da 0x251e29d83df0aaa 0x11541c389c50d49) (w 0x145434c89470b16 0x31a4a3c0870d4e 0x1e5a063c6971252 0x1fd429d855509b6)) (q (w 0x251c222839f018e 0x15542c586990a2a 0x21c353853b07be 0x31e1f486ab0d52) (w 0x131a3cbc69f0ff5 0xd8421b47fb920e 0x23421b0c3d7081a 0xe7c1b049078b16)))))) (q (q (q (q (q (w 0x11941cc87fa9253 0x68c13847fb81a2 0x56449b890c928f 0x1aac29d87c5054e) (w 0x77424c490d8d52 0x1aac29d859d0f8a 0x10ec1b985d90bea 0x1a9434a869d121a)) (q (w 0x77635483ed07de 0x4f409f801910ed 0x180c0af86490216 0x1a740a2843b06fe) (w 0x23440ee44998cca 0xfb41f886250932 0x1aa44e3855507de 0x167424a884c83bb))) (q (q (w 0x1554355853b0ad6 0x1aa40ee843706e2 0xa820eec9c70d4a 0x232c0ee43ed84b2) (w 0x143c195850c83bb 0x165423288c487df 0x1044025836e8933 0x121c00e88910b9a)) (q (w 0x1f1c2f7846307b6 0xe8421b837305ea 0x13dc18783610736 0x12642fac6a10bb3) (w 0x12cc03c82ff0636 0x199434a869d0d3e 0xd841cc81dd0d4e 0x641b7484d902e)))) (q (q (q (w 0x229c43bc31107b6 0x10dc027837906e6 0x13cc19c8411097a 0x1a74268884d0d46) (w 0x213640b83610cca 0x250c2ec84650d41 0x165406882fd0636 0x1a5434e86970966)) (q (w 0xd841cc86a70cca 0x12fc18784608bb3 0x1734025804f06de 0xbd43e385ef10ee) (w 0x104421b837906e6 0x176435184f30672 0xd841d0839b109a 0x77433286950d3a))) (q (q (w 0x131a025c79d102e 0x232c02541dd88ca 0x126417f80d08097 0x15fc2db43738d3e) (w 0x6fe01d81be86f3 0x1e40f282fd09cd 0xe6e23281dd099e 0x12fe2498327091d)) (q (w 0x25422ecc1890351 0xdf421e481786fa 0x232e12e8552909b 0x11940ee834d1285) (w 0x74408b82a291a3 0x12e471804a921b 0x270a471c86908a9 0xf7249bc3df07f6))))) (q (q (q (q (w 0x8cc448830f01c2 0x146428e841308be 0x108c20f82f50bde 0x31c18d8113125a) (w 0x12cc33286950d3a 0x14ec41a8649133a 0x1a6c3ce839f0d56 0x1fd435386a90096)) (q (w 0x1a2a119c6910f3a 0x6cc01880bf018a 0x12fc3c383a90a22 0xbfc2328373093a) (w 0x21a43ce84c105eb 0x21c17f869f0d2e 0x1fd4025869b0466 0x8ce3ce89bf0f3a))) (q (q (w 0x16da1b9c49d10b9 0x1fd4119868b8b32 0x111c1f442338f3a 0x26744a440c7818e) (w 0x1e74025869b0d52 0xdcc35043e9873e 0x116420a899309ee 0x31c1c6893707d2)) (q (w 0x1a9c29d8233073e 0x1a6c3ce86ab0d52 0x1e7426040c78096 0x127417a890e8467) (w 0x21c17e838d0466 0x12e025869b018e 0xb42063c7870d41 0x150426a8281041e)))) (q (q (q (w 0x83e2d185a10a86 0x26fa119c1cd09cd 0x1a8a025c79d0096 0xdb419c830f018e) (w 0xc8c301807d06d6 0x31e1b8838f0656 0x12e35585850095 0x8ce267823310cd)) (q (w 0xb7c08187eb0209 0xad40e682a285a3 0xe341c3851485eb 0x1274487437388a2) (w 0x5a421843e985fa 0x135622f85188983 0x9b22a0c0d70281 0x31c0434543848a))) (q (q (w 0x41405980d4818f 0xce41b540d58206 0x133c1ac89a48f3b 0x1de441c47eb898e) (w 0x6142ef81c89073 0x7261be843a830b 0x123c24680310351 0x217625283088bbf)) (q (w 0x249a3c5c3df0f15 0xc22496c48d064a 0x1dda49bc3ff07ee 0x15ea3bbc3b906a6) (w 0x136c2854949894a 0xa8c060824c92a3 0x260c352499d853e 0x24d427b84ed0d42))))))))) (q (q (q (q (q (q (q (q (w 0x1a9c2af86ab0096 0x152c2bb49358d36 0xae411b82a0934b 0x26be12e85509357) (w 0x59c26481df0441 0x116432485b5131e 0x143c20a842506e6 0x1a444b283728443)) (q (w 0xcd426388670b6a 0x129c2348221081a 0x136c1c3857b0936 0x24d42c589490a2a) (w 0x1a9c1cf86ab0096 0x1a9c2af858b137e 0x13dc27687e08443 0x12b40c5855086e7))) (q (q (w 0x1a8c48386a68d23 0x886353855f0442 0xf7c353858b1251 0x1a9c2af841b0442) (w 0x16ca3f0c69b0d56 0xbc43d486786e6 0x24a62ae89c0920f 0x266249ac86912a1)) (q (w 0x157c1fe862507be 0x88402587e1073e 0x16543fd42218d4e 0x16b420d890b00f2) (w 0x119449647e1865e 0x1f8448589518d2e 0x1e43fd47e18442 0x106c2ca85ad0942)))) (q (q (q (w 0x151c2bb40798d56 0x12c03c890a8ff7 0x1f84025857b0442 0x242a03cc69b0d56) (w 0x12c40b86a50936 0x20e23f0c41b07be 0x14842ba48178556 0xfa241cc04b0442)) (q (w 0x10cc2db490b8652 0x1f84496883912cb 0x1a6c35585630d42 0xf2c3b847e18d2e) (w 0x126c352837d1212 0x158c350841b0672 0xf2c2bd804a8797 0x1f84351804b0d56))) (q (q (w 0x25da03cc0790d36 0x91415043cb81ce 0x1614433804a8d47 0xc6c2fa477180f2) (w 0x1a7425980d112a2 0x88428986650d2a 0xf7c34d83610732 0x106c3b887f500f2)) (q (w 0x1e603c869b0b0a 0x3462a3823f0a65 0x15ea03cc0790d55 0x1aac03c804b0ee2) (w 0x14bc343853080f3 0x1a8427688e886c3 0x88403c80870942 0xad416e45f58096))))) (q (q (q (q (w 0x1a1e12289008ccb 0x17d635585850be9 0x14e435585951209 0x21c1fc85f50ae6) (w 0x1a7602580790442 0x250c1a084c51179 0x1e1c232839b062a 0xbf434b85630d42)) (q (w 0x88403c808709fa 0x14e4355869d120a 0x21c1fc85f50ae6 0x16cc02580790442) (w 0xc56355858509da 0xfe418a89490d49 0x12c03c8221010e 0xe6e0a28978862b))) (q (q (w 0x13b41cd80c708b1 0x192420a804b07f2 0x88403c8087084a 0x2522063c3150d56) (w 0xe6e043831587f2 0x8841cd80c70d49 0xc22025c04b00f2 0xe7c1eb407989b6)) (q (w 0x12e0258698818f 0x6b2110c1e503a5 0x143a1cdc4a70936 0xa822fac4dd042e) (w 0x974150469d817a 0x44c0a1477184b2 0x1f1629d87c48fc3 0x1e023fac57106c1)))) (q (q (q (w 0x94021483981c6 0x219e12e82de804b 0x7bc17048bd8aa6 0x2272482c2150a1e) (w 0x9241524909893e 0x25462c089889287 0x12421e2c54f0789 0x14e428e454f8366)) (q (w 0x2626251857492f3 0x36c4ccc39f07b1 0x9b24dcc55f1367 0xf7c49449bf8456) (w 0x126c23386a70d42 0x1a942dc86a9094a 0x115a350c04b0b76 0x1ec434c86a1131e))) (q (q (w 0x1a8602585bf0d26 0x1a9c23589c11359 0x21641f98547126a 0x15ec2ba83df07f2) (w 0x144410a821b0f2e 0x16a434f86970d42 0x16ec35287b10d32 0x16fc34985b90d52)) (q (w 0x1a4a350c6ab0096 0x1e5e02585bf1296 0xb8a447c10d111d 0x1a4c34c85090f2e) (w 0x1a841c986030b7e 0x1aac2dd86a50f62 0x1e5c229494b8096 0x1aa41f98573077e)))))) (q (q (q (q (q (w 0x180c4a5804b0b72 0x1a9435088690726 0x1a7c34b86ab0b76 0x180e02587b10d32) (w 0x1a5e18483590a15 0x123234fc22f04d1 0x26cc35346a18936 0xfe41fe80870c4a)) (q (w 0x12c3d883df0b52 0x12a312c04b12e2 0x274422c46a99222 0x1aa43528625131e) (w 0x16f434d85bf0d26 0xefc4d747978096 0x24462bb82df0f63 0x12943cb84670886))) (q (q (w 0x1a6c349857b0936 0x12c35585bd0b7e 0x1aa435286250c06 0x1542025c04b12e2) (w 0x180e2ba84678776 0x10ea312c25d0ae9 0x11943c8469b870a 0x1e5e20d88d88d53)) (q (w 0x133a46cc2830d89 0x160c2e7494b88ca 0x25c610582d48b9f 0xabe13f82af05a5) (w 0x81610282070ba5 0x81e21584290611 0x1aec008800d0cd5 0x263e27d868e8ba7)))) (q (q (q (w 0x26b636084ef0d1d 0x174a4c7c98f0d69 0xec429745d3800e 0x270623289b38776) (w 0x21624e1c3b10751 0x257a4e2c3f3126a 0xd3c1a0495f8762 0x174a4e3c4cf0992)) (q (w 0xaf416f45d38d76 0x275608a812e93a7 0x275e15f82bd0ba5 0x4d2065c0cb13a9) (w 0x22e24eac131016a 0x276605581bd0662 0x269e0ee8465134d 0x276e11f85470a61))) (q (q (w 0x277615180c1053d 0x1b0a4ccc55f1331 0x209a4efc6bf0f12 0xce420849e1821a) (w 0x2796085813e93c7 0x7fa4f3c1c50975 0x1a442bb49e9832e 0x95416446918af6)) (q (w 0x2f40c049eb83ce 0x14bc12c824a93db 0x76c41949ef8a6e 0x846108896e83b7) (w 0x123424981b70351 0x133c11084c69067 0x27c640787488443 0x7fa4f9c2150cc9))))) (q (q (q (q (w 0x71414449f580fe 0x27e60f784e693ef 0x26fa4fdc19703f5 0xa260fd8289032e) (w 0x1e24dfc49b091d 0x117428d40799026 0x27f6252850a8a37 0xd3e264834f099d)) (q (w 0xd824ffc5bb11e9 0x1ec3064a019366 0x171c4264a038112 0x28160448140909b) (w 0x281e071856707b1 0x282637381570c11 0x194a505c0dd04d1 0x1972506c6cf0212))) (q (q (w 0x1322507c6db0212 0x28042bb4a1189ba 0x28263d18a089403 0xa8a509c5c90ec9) (w 0x27e61a784c913f2 0x178a50ac0890dc9 0x285e3a2800d000e 0x1b5400680070cdd)) (q (w 0x165c1264a198022 0x1472126c2a3053a 0x443394a1b873e 0x28763758007001a) (w 0x14342888355105d 0x287e1878486905f 0x288615281e10541 0x124a511c4bf0631)))) (q (q (q (w 0xc3c3764a2588ca 0x28a6232848e944f 0x1c82515c3b30751 0x198a516c37f070a) (w 0x187a517c41b083a 0x14421f8c66107e2 0x10743264a3190d2 0x213c3914a338da2)) (q (w 0x28d65178438909f 0x28de229886d0861 0x1ad251cc59903a9 0xacc16f4a3b861e) (w 0x28fe1c2893a947b 0x290617e82ff0861 0x12ea40eca2f1039 0xff42294a4388b6))) (q (q (w 0xe241c78308948b 0x132c2ca8468948f 0xcbc48c4a49899a 0x2482525c5750aee) (w 0x292c2a883bb05fe 0x22bc02e82a09243 0x29362da825904ba 0xfa2527c52708d1)) (q (w 0x294617f82f710d2 0x25a2529c49b0a19 0x21a422849698b26 0x295e1cf851e94ab) (w 0x28da52cc3910611 0x296e2da8453077e 0xc9619783250f0d 0x297618c80050751))))))) (q (q (q (q (q (q (w 0x15ea52fc2710495 0x17c08f4a618942 0xb0c0c782c494c7 0x1cdc2e1876a8587) (w 0x1ed437342c58fbe 0xcac25845c390f2 0xf941f586328963 0x19041f387348f6b)) (q (w 0xc0c1cb47b58f6a 0x96413647df85fe 0x1cbc1f3863a90f3 0x18fc1f3873294cb) (w 0x9b405e824e94cf 0x22a43d74a6984e2 0xe4c5014a6b85fa 0x15d41dd807894db))) (q (q (w 0x280203cc57b105e 0xa541364a6f8b2a 0x129c4174a7194d2 0xa3e0a3828e94e7) (w 0x29d610d82150ba5 0x1ad253bc881027d 0x4fa53cc6c106fa 0x8642e94a7b8212)) (q (w 0x8c0214a7d8426 0x2a06066810494ff 0x50a541c0890d69 0x2040004a8581ae) (w 0x13d43d04a878bd6 0x11ae179846a8f43 0x77248cc4771231 0x13ec1b941dd8b2a)))) (q (q (q (w 0xbd62cc82f486e7 0x274a4e0c5951381 0x5ac4764a8982c2 0x24362cc890c9517) (w 0x250a4b7c5bf12dd 0xae406549438b2e 0x256e008895a8197 0x1f124edc59713b5)) (q (w 0x16ec2e747c58b72 0x23de2c288f68b9f 0x2632063c55f018d 0x16e4157498d828e) (w 0x7262e381c8855f 0x23124f3c59113cd 0x16e42b748c59002 0x8462e482108adf))) (q (q (w 0x269a119c5990465 0x203c52549a78b2a 0x2a360c48a729497 0x22b2547c5b91119) (w 0x16ec2ce48ad8322 0x2a4e2e389a89523 0x1e72468c59511a1 0x13a43334a9589e6)) (q (w 0x22c001808c952f 0x3ac00280ec8117 0x13240308340811b 0x6544ad40eb898e) (w 0x256e2c2899681db 0x2a3a4cbc4f513cd 0x15644cd49e78b02 0x2a3e2c18a969337))))) (q (q (q (q (w 0x26ea2e5c5cb102d 0x53433148178abe 0x1b5450c49bb8e6e 0xed42a985309433) (w 0x125e2758496952f 0x1e1c23281a50631 0x1c9c1bf861c834b 0x13ae1a5834086ff)) (q (w 0x3aa54cc25504dd 0x11d454dc30508f2 0x93c00281ac953b 0x2a8612a8a71153f) (w 0x2a8e23b84790a19 0x2a96393830f0ead 0x14da553c02704e1 0x6540be4aa98186))) (q (q (w 0x21fc1b04aab801a 0x131c03081d2955b 0x77c0e94aaf8992 0x2ac63eb81dd00c2) (w 0x29a2559c3c301a5 0x126c2ba4ab58366 0x2ae61cf8412956f 0x2aee2ba825904dd)) (q (w 0x139a55ec23b04d9 0x17da55fc4c9069e 0x1d24003800d0022 0x288e51184929583) (w 0x243a561c9990e65 0x16da562c50b06ba 0xcc40224ac78892 0x2b2e0db882e9593)))) (q (q (q (w 0x15ec2ba83bb135d 0x2b3610d84a705ba 0x2ec14e8a390541 0x25ac150429d8016) (w 0x28e6159818f101a 0x462567c21b05b9 0x11244024ad1919e 0x2b562cb829e95a7)) (q (w 0x2b5e54b81a30c01 0x233256cc2450a86 0x150a466c10b084a 0x1d3256dc6870366) (w 0x1d263a487450a76 0x17dc3db853b142d 0x1d24003800d0022 0x1d2600281188bef))) (q (q (w 0x1c00680110305 0x8dc0764add88ea 0x2b86008817c95bf 0x1c8a571c195001a) (w 0x1d82572c6190702 0x1d62573c7650a76 0x196a574c65d130e 0x14ec362451b8a36)) (q (w 0xbe41194aeb8d86 0x173a576c2f305de 0xaec56f45cf884a 0x2b7a577c2a50546) (w 0x2b52578c2130432 0xbc1384ad5848a 0x150c016826e95e7 0x2b7c1374af5848a)))))) (q (q (q (q (q (w 0xa7a0d0c02d0342 0xfac4cc4af7854e 0x2a9e0148aa695f3 0xca619583290af5) (w 0x154257dc3fd01d1 0x15ba57ec245046e 0x68c56f456f87d6 0x15ea57fc26f04e2)) (q (w 0xf9421c4b018c06 0x2c162518b009607 0x114c583c1b905a1 0xb8a584c16f05c6) (w 0x443114b0b82de 0x18dc0038637001a 0xf561ea81408c47 0x4400680070bf5))) (q (q (w 0x1f43cd4b0d8e7a 0x44003817e961f 0x3400386789623 0x1ad2589c71b0022) (w 0x217a58ac71d033a 0x2c5e27a845d0aca 0x2c6627c84f50e9d 0x25ee2ae845d12f5)) (q (w 0x7fa58dc49b0bbd 0x13d425e4b1d80f6 0x1c5a25ec591038a 0x16344144b1f8672) (w 0x2c8644286389053 0x1212591c3391149 0x992242c19d0aca 0x1afa2b2c22f0ac2)))) (q (q (q (w 0x19ea592c6ad038a 0x2c9e0068011000e 0x4d4097805100e9 0x2cae085864c9653) (w 0x189a596c0db0c51 0x1ad2597c0e301b6 0x183a598c6bf0f3a 0x52599c14f02a6)) (q (w 0x1cac5934b35801a 0x4400385da8e57 0x285a593c73b001a 0x1ec4254a178022) (w 0x2ce630386d7166f 0x1e6a59dc3eb1371 0x1df259ec07b02ae 0x2d0627a8b3f838a))) (q (q (w 0x2d0e0078013023d 0xc3c5a2c08906dd 0x38c1334b4789f2 0x2d2e0e68ad49693) (w 0x63c526829d02f9 0x9b4137802d04ba 0x2240ff4b4d84b2 0x1f825a8c4fb169f)) (q (w 0x1ffc09e4b538112 0x2d5e0a5865496ab 0x1cca5acc4fb0e2d 0x5023f9c7370fe6) (w 0xe7c4304b5b80f6 0x11ec23b857290c3 0xc3c19c874e96bb 0x1bc25afc36d06d6))))) (q (q (q (q (w 0x1c7a3b7c8530ede 0x265a429c4fb09ea 0x54431c499789a6 0xbc417d88c496c3) (w 0x9142994b6385e6 0x2d9e10982e096cb 0x2da618784f706d9 0x2dae0f881eb014d)) (q (w 0x4fa5b6c4150261 0x2dc60898b6f80f6 0x29a25b9c0e704e1 0x13a42d94b758a26) (w 0x8f611e82a096ef 0x27fa452c3351149 0x6cc2ef4b7989d2 0x2df6101896e96f7))) (q (q (w 0x20aa5bfc3fd0aed 0x10a4523482b8b62 0x262c454845708a6 0x14dc1da83a89703) (w 0x2e0e083828a876b 0x12de2d184b70821 0xb1a5c2c85510d1 0x5a416f4b8784ba)) (q (w 0x28fe2dd8a3e9713 0x115a2e7c2ad0b9d 0xcb42884b8b948e 0x58c5224b8d8662) (w 0x9860668260948b 0x28c25c7c39308b1 0x291c22c4b91894a 0x238c1f984529727)))) (q (q (q (w 0x2e5e1de8134972b 0x114c22a83f5148d 0x2e6e27c85b29733 0x22b25cec20b12dd) (w 0xce425e48ad8776 0xc7c23744bd89a6 0xc2218fc483090e 0x143c409846f86b2)) (q (w 0x252e2ca894a973f 0xb8a5d0c2a705bd 0x25840ff4ba382e2 0x115c215885892c3) (w 0x2042e84ba588aa 0xee45cf4ba7810a 0x2ea61538828973f 0x2eae0ef81eb0999))) (q (q (w 0x143c28884e110b9 0x29661c58a5890bb 0x9644904bad90ba 0xe442884a4b9496) (w 0xffc2bd4391893a 0x2243cd43ff8942 0x12a62548308975f 0x9c25d8c85908a5)) (q (w 0x2ece0a0819701ae 0x2e925ccc16d1731 0x4125dac42910d2 0x1e42864bb7824e) (w 0x2ee624d890080f3 0x2eee2ac855f0ecd 0x10e25dec11715dd 0xf9433a4bbf903a)))))))) (q (q (q (q (q (q (q (w 0xa940f082c89783 0x2f0e2da82c98542 0x2f16363883b0cc5 0xa8a5e3c54104dd) (w 0x205a5e4c1ef03ca 0x268c1374bcb89ea 0x14425e7c245179b 0x82416a4bd1894e)) (q (w 0x2f5627a804a97a7 0x2f5e1cf83df140d 0x16d415180530265 0x2f6e26f84cc97b3) (w 0x2f762b3855f0d85 0x1dfa5efc2b10ca5 0x129c03c477f861e 0x25d25f1c21d17c3))) (q (q (w 0x294a4bac22b0ace 0x12d25f2c1ef03ce 0x25e42bb4be78112 0x3d42bb497987be) (w 0x2fae2c5876897d3 0x5025edc1cd17b5 0x17fa5f6c04b142a 0x12d435a4bef8216)) (q (w 0x2f8610d8be097e3 0x28b4306837d0c2d 0x19940ef8870945b 0x16145f548718b6a) (w 0x13ec27c871c97d7 0x249c27b873a97e7 0xc0423b87010e36 0x16d43e8470188ea)))) (q (q (q (w 0x2fd61df8afc8fa3 0x1cc25fbcbcb0e5d 0x158c35e4bf98b76 0xcbc2004bfb8ace) (w 0x15dc2ba83b917fb 0x129c251877a97ff 0x20f446c86269803 0x20f442b862a91b3)) (q (w 0x215e0e68a10907b 0x2c42601c0db1409 0x103a588c195001a 0x3408c4c058792) (w 0x163c3ad4c078022 0x162c28e4c098b16 0x13e44254c0b873e 0xd1c0428a869097))) (q (q (w 0x10444f283a5075e 0x10ec21c8321081e 0xc862c5810b083a 0xd1e10b821d01d9) (w 0xe9621c8c050279 0x10e409e840707b1 0x285e3a28a16875f 0x16d456e8b110991)) (q (w 0x13ec2778720950f 0x30360be826c980b 0xdba607c007001a 0x82c50a4c118672) (w 0x305620d87649827 0x1ff260bc41b0c39 0x16d45e447fd8786 0x3066085865c9793))))) (q (q (q (q (w 0xfb62da82b907d9 0x306e0768b110549 0x16d45888c070549 0x30764f2864a854b) (w 0x9c260fc9e904e1 0x1b82402c21d100a 0x164c1d24c218f36 0x1e043034c238226)) (q (w 0x309e41c86ae984b 0x308a614c0d7183d 0x1e544594c2b982e 0x197a616c8f70456) (w 0x68c5344c2f8abe 0x30ce3f485b29863 0x25bc14681f50f35 0x7d62c981130556))) (q (q (w 0x1b2461aca150f35 0x30e62c2861c986f 0x150a61dc8db0c39 0xbb42464c3d8346) (w 0x11c42ce4c3f85e6 0x31061ef898288e3 0xed2621c0cf01fd 0x16d41228af50306)) (q (w 0x311e4f2865c988b 0x312632f810b0749 0x3112625c1cb0545 0x2402626c117022a) (w 0x16d44d54c4f95be 0x31465f585b29357 0xc3a44c539776 0x2f240e684c88e93)))) (q (q (q (w 0x3b41524c558b6a 0xa8c0f1812a854b 0x312a62bc5b50576 0x1e92625c5b50576) (w 0x24362da82a1121a 0x2cd600380111669 0x2c0262cc25901d9 0x1408f4c5b8376)) (q (w 0x44c3564c5d8006 0x318608986e098bf 0xc22631c06f0259 0x129c2bd4c659292) (w 0x31a6021810498cf 0x3032607c0ed181d 0x6d41384c6b8302 0x31be20d8c2298db))) (q (q (w 0x1c9a421c8430eb9 0x127c2884c718b0a 0x31d62aa872298e7 0xbcc00482ed1065) (w 0x1ece2c987b298ef 0x5fa63cc3df1331 0x16d414f87d1129a 0xa260e282888fa3)) (q (w 0x7ca4d8c9b10515 0x31ee03681cd09ba 0x271a63ecafd0aed 0x16d44ce49c78b6a) (w 0x32062698a9098ff 0x320e2c2858f0ebd 0x1d923bfc5670efd 0x134c3904c858b0a)))))) (q (q (q (q (q (w 0x9e43924c878e3e 0xf9433042798d6a 0x322e06781049913 0x3400380110bd9) (w 0x158c2af8752991b 0xfde1fb8c42991f 0x179a5f1c80f17c5 0x179e00680070022)) (q (w 0x2562621c22f14ad 0x106c3af41b5836a 0xb040f6812c92b3 0x13240f08aae9923) (w 0x151c55b4c938b6a 0x31b66368102992b 0x15d264bc4d10bd1 0xbf43544c998a8e))) (q (q (w 0x327607189989937 0x179264fc0e30fc1 0x13e445d439d873a 0x32860a6864e8bcb) (w 0x143252bc45d14ad 0x4dc2074ca383de 0x1b22652c39f1332 0x77c5884ca78b1a)) (q (w 0x1af2655c1bb1953 0x1932656c5610aba 0x280c0ff4caf829a 0x16042c4875e9963) (w 0x3b400883b48b13 0x32d65b8860c9967 0x123a65bc21515b9 0x32e617181bb0366)))) (q (q (q (w 0x32ee0a681570bfd 0xed265ec9e50bfd 0x9742984cbf81da 0x1982298c5b504aa) (w 0x1b7c3ae876b13c2 0x330e07186b49983 0x33162e385bd0ec9 0x331e30387a10c29)) (q (w 0x2c34144c2891431 0x6540088c0e9993 0x62c0c78224981f 0x33360b589129997) (w 0x9c2667c0890d9d 0x334617184d70366 0x334e390820d0c19 0x28ca66ac9e50c99))) (q (q (w 0x22c266bc43b0f36 0x1a3266cc617141e 0x1da266dca190b0e 0x1b7266ec58d0b0e) (w 0x1b7666e86e10b02 0x335e5168a0319ad 0x2b742da8a9b0549 0x271c54d8b1099bb)) (q (w 0xb7a54dcadd0b6a 0x52432a4cdf856a 0x338e2ac872499c3 0x9b44a680e502f9) (w 0x4242ff4ce584de 0x283e507820d0c0e 0x339e15982b519b9 0x1af2674c83b0cb5))))) (q (q (q (q (w 0x2d9a675c6591076 0x2cac1d24ced856a 0x2dc42ff43a59846 0x28ce1d28a33083a) (w 0x1ec5b8c14913c9 0x33c63d983a499df 0x18aa679c15716b5 0x1ab267ac15902a6)) (q (w 0x36c1d74cf78b26 0x2b7465f43af87ce 0x26541374cbf8022 0x54c0a6861e932b) (w 0x179e3a085e699f3 0x16ca67dca0d0279 0x163c4f14cfd9776 0x33fe3088b3493c7))) (q (q (w 0x34064a581e503b9 0x340e0a0807b0c0d 0x2212682c0db16b5 0x1982683c631141a) (w 0x17d43b24427884e 0x2cb46814d098ebe 0xe9651783a49a17 0x10e460b842f1829)) (q (w 0x84c10f85e6885f 0x109e213876a945f 0x4fc442807b0bf9 0x2f4610d8bd0982b) (w 0x864686c16505c5 0x150650185409a1f 0x6cc0dd85431601 0x292c1384d118316)))) (q (q (q (w 0x22408586529a27 0x17f268ac141027a 0x1d5a68bc15702a6 0x15643304d198ac6) (w 0x34762ac8cc09a37 0x29a268fc5590ec5 0xf040694d218fc6 0x26221e0c12b0262)) (q (w 0x69c07445498a92 0x2626480826d04de 0x3b2691c58f13ed 0x5945b34d2593e2) (w 0x349e682861496cf 0x15aa694c1651225 0x1c9a27fc59d09fe 0x36c0a9856b940a))) (q (q (w 0x34b63c086ce9a57 0x34b241fcd0f107d 0x281467d4d2f940a 0x34c63c086d899f7) (w 0x34aa699c02710d5 0xf9e1f381530cea 0x1ec695c20d0f41 0xb7410c81729a6b)) (q (w 0x6240c582c705be 0x34e620d81c89a6f 0xafc16e81e90265 0x2d9e15f8b669a77) (w 0x34f62ba84890a69 0x34fe10a8ca305b9 0x343610c8d0d1a6d 0x59416f82bd1555))))))) (q (q (q (q (q (q (w 0x148c2db4aab96ce 0x1ec08986069a6f 0x9b26a0c141027a 0xb7256bc18b15ae) (w 0x135c1128173057a 0x155c3a94d43831e 0x15743b345578aaa 0x351e24d8b009a8b)) (q (w 0x1542550c2551542 0x2dc69d8bff077e 0x5cc692824f0182 0x9bc2b484d71a86) (w 0x2aee55d8b0082e7 0xb74101821f1961 0x2c64002824f04aa 0x2ffe0cb849b0736))) (q (q (w 0x1b6a65accb50d9d 0x305c1c2807b0f36 0x1d8260bc439087a 0x1d8a69dc76513ce) (w 0x1b7c30d875d1a6a 0x1b840e2875e9a87 0x2e6e2c08b9a9a93 0x313a618c18b1861)) (q (w 0x1d52627c80f13e6 0x28e22abc5571a8a 0x34ec3b14a39846e 0x203c68989009a77) (w 0x35162ab85b29a27 0x1c8a63acc750e49 0x2b826a5c71d0aba 0x2b860068195000e)))) (q (q (q (w 0xb726a6c5930d9d 0x353e13689010366 0x20ba127c259049d 0x35460c4821b093e) (w 0x313a21bc4ff086d 0xafc2f344ff959a 0xafc5864d539512 0x446064d559512)) (q (w 0x2a2415f8c0e981b 0x34f407289c29aaf 0x8ec2a387e304de 0x34dc2ba4d3d8ff6) (w 0x34de0d184a304da 0x55c65d8d570bf9 0x33e26acc14505be 0xb1a6adc623057a))) (q (q (w 0x79c6ad8d571a7a 0x203c0a282df05c6 0x23ac3214d3d9a6e 0x228c51a4d5d87ce) (w 0xafc475868c946b 0x10d45df8a8911d7 0x35766ae8d5f946a 0x17f26b0c9f71431)) (q (w 0x35c21a8d0d16b6 0x10ba6b1c1a304e2 0x584171821b0432 0x6246b18a35058e) (w 0x10be1f38d5d0316 0x10d42fe8d0d1ab5 0x51416f82e303ce 0x18445448b34946b))))) (q (q (q (q (w 0xa2259ac1571976 0xa9c5448d5519b6 0xb7c17181e70406 0x7144fd4289828a) (w 0xb1c32d864d0fc6 0x181c1158d2293f7 0x68c10c826d0c2a 0x79c51a89fb0512)) (q (w 0xb7c17182a70406 0x10bc0a2814d02ae 0xa26470878907ce 0x1b6459e8ccd0c29) (w 0xa2427a88150c76 0xa261f388e10f12 0x18a24fdc2c705b5 0x3d466dc5fd167a))) (q (q (w 0x97416e82df043e 0x2adc2bd8b011576 0x28d421c4d5b8936 0x18a4321841b167a) (w 0x31226b1c3e71abb 0x5845df4c498abe 0x2efa6b2c43509ae 0x35940b582df1aae)) (q (w 0x356c6b1880f086a 0x2efe1448c3107ce 0x95413780d71331 0x355c0f3865f191a) (w 0x5140a682df05c6 0x30c44078d63177e 0x23ac4514bbf8512 0xafc16f48eb9512)))) (q (q (q (w 0x51465d8b351ab7 0xf9c6ae8ccd085e 0x10da217c2891862 0x18fc2aa853b0836) (w 0x357632186410c7a 0x357e1f386dd1abe 0x285c20d8555086d 0x354c2fb8ac10d1a)) (q (w 0x1f1432f44379512 0x10dc4dd881d0cc2 0xb7c17182a703ce 0x35746af8145029a) (w 0xf9c21a8bbf085e 0xa261448c310dba 0x10be24d892d0af5 0xb7a21bc88d0c81))) (q (q (w 0x2c0455d825d01ea 0x17de24d8ab70af6 0x594446c9d30c45 0x17f44ddc61f16ce) (w 0x18f431d8d3513c2 0x228a55dc6290c86 0x8e25dfc80f1aae 0x10d43da423981ca)) (q (w 0x2864637868c9aa7 0x2a2445182bf166a 0x28ce21a8a329abb 0x354c6668d5d1976) (w 0x16dc2bf87891aa2 0xa241ef898311c2 0x34a419083f09aa7 0x18fc59e8a350bfa)))))) (q (q (q (q (q (w 0x18d4310862d0c52 0xafc1f28ac08643 0x28ca1f8ca891146 0xfc465d85b70afe) (w 0x23841ef89831862 0x33bc330462d999a 0x18b41904a338c36 0xa241ef898307ce)) (q (w 0x23843c443219aa6 0x35c03d813a8c5b 0x10d40b985fd1ab2 0x219c311413b8c6e) (w 0x44c09d8b6702ca 0x10dc61886290aee 0xa241ef862d0c7e 0x13bc31486430b0e))) (q (q (w 0x4ee1f383210c7a 0x4ec67c8c2d0c3d 0x4ee1f386290c86 0x1e246188bbf07e1) (w 0x97416e417391c2 0x356466b44379996 0x203c3168c3107ce 0xc8409d8173086a)) (q (w 0x79c5c348678512 0x5ac51ac2e305be 0xf7c2bb8867167b 0x219e144813b02e6) (w 0x2e1e0b983e51465 0x1d8c213869b0c35 0xa245c3813a884f 0xf94392469b90ce)))) (q (q (q (w 0x5346444b87940a 0x95413780d7170e 0xb7c17181e7058e 0x219c34d816b02e6) (w 0xe9209dc2890276 0x247455d8bbf0fd2 0x4ec190828907be 0x5ce47083e71a7a)) (q (w 0xf0c02185410201 0x10dc5348551034e 0x12842bb880f1ab2 0xf7c48e8abb0af6) (w 0xf9c09d83210512 0x2aec5df8b3d02e6 0xf7c1f3891d0aee 0x40609d83210512))) (q (q (w 0x2aea0b9c3e51a85 0x4040b984351a1a 0xf9c14483210276 0x80c10c8cc8874b) (w 0x2a2445182e3054e 0x2d9c0b588150fd2 0x15041f28cc08a83 0xc841448173074a)) (q (w 0xdb2080c1010276 0x13e42d981ff08fe 0xf9c66d413b841a 0x349412c893082e7) (w 0x207455082dd042a 0x2b345df89011ab2 0x15a421a85b70f12 0x272c5df4289901e))))) (q (q (q (q (w 0xc865448b0102c2 0xe96407892114d1 0x10dc6898be909ad 0xa2431683a50316) (w 0x4041f388e102e6 0x8ac47b89ba8513 0x18a43218d0d1202 0x95448043a5886a)) (q (w 0x8641098d57058e 0xe940b582e305be 0x4041f3880f0512 0x18e42c385e48513) (w 0xf9c31486430c82 0x2cd41f888ea886f 0x228c17182bf0436 0x207467843f182c2))) (q (q (w 0x10dc21a83f11976 0xb8a1f8c1010512 0x58454484d7156a 0x11fc65d8c1688ff) (w 0x4041f88289086e 0xf9421345418c5a 0x18b42a0847f1976 0x404144843707e2)) (q (w 0xa24080843687e3 0x3b445d873a8513 0x62410c89fa884f 0x2a7c53444378316) (w 0x2a24476847f9202 0x17e423f454182d6 0x15042f2c4371202 0x404144816b0c5a)))) (q (q (q (w 0xe940b9428987e2 0x35820b9c10107ce 0x228c1538d55057e 0x34d430943a58456) (w 0xfc63a886d70e9e 0x1fa4480823b0749 0x181c4fb86148a83 0x9b406b822b19e6)) (q (w 0xb8c15381b304e2 0x15040b087e91146 0x8641d289008a83 0xe960b08a8905c6) (w 0x240411d84271a49 0x1502213cb190fd2 0xa243f48101074a 0x23dc32c43a582e6))) (q (q (w 0x23a22a0c6d70eae 0x15041448b190fd2 0x4041d289010456 0x86c47483f08a83) (w 0xb1c58c87e905ba 0x15041f8c18b0312 0x15061d281010512 0xb7c17181e7084d)) (q (w 0x15040b5843702d6 0x40414483a502e6 0x1fa41908d44874b 0x5cc08082891632) (w 0x2ffc1384321874a 0xb7416f80f5044a 0x63c12a85770aea 0xfc4480847f04b2)))))))))) (q (q (q (q (q (w 0xe940b982890202 0x2c643f48d450642 0x8961d281010512 0xc84112816b0bc9) (w 0x4060808173074a 0x31220b9c2191919 0x1f3c3114225883a 0x165c1228d371472)) (q (w 0x157c5bb42898d16 0x10bc31e863f0b06 0x18ec144862f08d6 0x190c47081010d16) (w 0x254431f428987ce 0xa2431c84f9116a 0xf9c47086430c82 0x35c5ad42898202))) (q (q (w 0x17dc6668aff0c36 0xc8645a89f113e6 0x1a2c6048225185d 0x16cc470810111ba) (w 0x4043458c09102a 0xa2445a832111c2 0x2b5a112c8e10202 0xb8c07a857b0d16)) (q (w 0x1a1c56d826f036e 0x23842cb82450a86 0xa260808289044a 0x13fc3bd8c8f18a1) (w 0x2e6c3aa43218202 0xc843b585570ece 0x33e2112c2250512 0x3232144c145133e)))) (q (q (q (w 0xb8c15982b51a22 0xc8646e880f05be 0xa2419088dd0cc1 0x4041128145029a) (w 0x22d44f3863e844b 0x1a2c31d84f5044a 0xf9c32188e10202 0x207458182248513)) (q (w 0x40414488dd086a 0x68c0dd848e844b 0xe9632b8c8c8643 0xa2411288dd1975) (w 0xad40b943e78202 0x195c16f82e30566 0x5141f3814d11ba 0x4060808289044a))) (q (q (w 0x20c20b9c5630e9d 0x1b5c309871d00fe 0xeec20042258ac6 0xc8629583208513) (w 0x10a1f3c5630cb1 0xb821f8c10318da 0x112200c2151946 0x11605080a7065a)) (q (w 0x2b2220ec2bf0fc9 0x165c5b24427837a 0x10de08b8c4a885f 0x29422a0c219145d) (w 0x165c06845e58602 0x17de2cc8bda81a3 0xa72182c3051269 0xbdc535429d817a))))) (q (q (q (w 0x18b62b38b488bf3 0x2ee234dc18b1609 0x85c63d47cf894e 0x1dfe27b877e8fcb) (w 0x2e42430c58b10c1 0x57c5c0486785fe 0x23860aa8bd29177 0x2f8a475c58b1885)) (q (w 0x16644fc49318312 0x21760c8885c926b 0x20c24a8c1911759 0x203c490483189ea) (w 0x26ee0c58ad89243 0x292a4e5c4f30ccd 0x2a8c03c49f7901e 0x12de2c184b680f3))) (q (q (w 0x83a333c5810ccd 0x1654297420f8b92 0xbe418249f988ca 0x17e618085f8860b) (w 0x21823f2c2bb0fc9 0xbdc43348618ace 0x219e2b388ea85ef 0x2542475caa3173d)) (q (w 0x165c4dd4951842e 0x160e2c189ca9377 0x32924e5c18d17c1 0x79458849fb8b16) (w 0x292e2ac861a945f 0x752528c5591581 0x1fc5b44a6b83be 0x153f))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(15,30226244899195719585644567),(18,900812295659192457),(31,7822338328240803946633),(34,435805674616520401644369838214),(37,46),(44,1126029114626662539),(60,9187564043773922377900),(67,133605763907630),(69,1179791),(70,12215058583),(99,7718240326),(101,8117409665079062012051),(104,1121529911972421813),(106,65289816489413132611166344),(117,1126029664987136204),(118,1026919683100868776),(128,869295341987176495),(141,12483526811),(142,16644014199),(157,2596450520792954240776185957195790),(185,128658296463466),(190,873790146729820294),(191,873792345753075846),(192,873796743799586950),(193,124804368777350),(194,2150183021712667094620374800023562),(195,873797843311214726),(202,107214464712872),(208,8412557571358731853959),(210,1094503917638443208),(212,100066833784966),(213,126456052383911),(214,126455112851590),(218,15436406921),(223,8560081976655523029137),(227,2170465435547780508135207559380998),(228,508960090381475872),(233,102266125508746),(234,128654404575370),(235,128655344099466),(237,16616688737389691836617105506075492358),(238,1094504467595583690),(250,562985691509022752),(258,117269494144196338226946082),(259,8412728729037172129949),(263,170161456641856318416019719584051330777122),(264,4612194960923368357905),(272,9224430507025579327626),(274,569508638435085288774549495846),(275,131954281685136),(276,4058639506978097152017),(281,8855495625551522644155),(282,11289668611578937106450),(284,100617461899411),(286,9224218816401206624403),(293,837769598330101906),(294,56826413423925238221193362),(295,1103514962096447634),(301,121508719665298),(304,9002857884217955819673),(316,1116992768381034553),(318,6604479378817808539670),(324,1103505068572344472),(327,30238516133913),(334,846779545826812051),(338,68916999808162835327156380),(343,563016478237302816),(353,105565801365660),(354,16644833409),(356,75564948117910726198395034),(360,8154433764212744593544),(378,1058452027854921882),(379,9187564041576979701936),(386,8892389116998885998797),(394,136905372737737),(395,15436677319),(396,13423403142),(399,7301964598591474088643648282755110),(400,75869061338869934805360809),(402,1094503917571219657),(404,16711819465),(415,15705145547),(416,13691871370),(417,15705137290),(419,8892357563211104788625),(423,1126029114627170474),(432,1126034063570518228),(441,136904834932815),(444,1818747),(447,79173159493713),(456,1085494517279621265),(461,1121528814004134022),(462,19109680885889549608608827686720192518),(466,810742502202245148),(468,14228807826),(469,16242073746),(471,576525629999284249),(474,1126033512673460370),(480,465519862336850895076083253388),(482,614091407615175588478832771220),(485,127005875183751),(490,65425706844174),(499,126454307151900),(500,1085496168560591049),(502,9039909001651069100186),(503,132506990485680),(504,534850550014494001255939178630),(507,9187437903399454187670),(511,136904701452441),(512,1085495066498539680),(526,1085473624679514269),(528,544757697290793403921059741836),(531,128103306305670),(534,15034196124),(535,1099011913835569335),(539,1004405532851937419),(559,194620672491619),(560,194621209362531),(561,194621209395299),(563,134706416525492),(564,16242229475),(565,16242262243),(567,8744783633163631526082),(568,4722929499901061275740),(575,8929260061856581976232),(578,4058752127206894788655),(581,136355079839911),(587,544997684231815238),(588,74962366992199753001500882),(596,72846377841457033391915177),(598,1080992019110232232),(599,74962293209726508034818248),(600,1117024664621293736),(602,3691249678),(603,38690238395622302668906522),(606,4612194984014454939695),(607,127008761258150),(608,8302030245248871440545),(618,876498424405501562999670620242),(619,1080970024716599440),(620,100616656593031),(625,131957302050988),(626,8892384613399460028624),(627,131957301805228),(629,14027415690),(639,75264561580636308535468215),(650,1013422079767216174),(653,4746470121423339370177796216602652),(664,1094498969231794357),(672,869293696008462448),(673,133603213631654),(676,75264598429086809742188710),(678,136355885498580),(679,1044962120431968425),(680,134706416484532),(681,136355885252788),(683,136355684073591),(690,517946396499173398),(693,68172875300886),(695,563016481592770585),(702,1121520015226888345),(705,563014832191529039),(708,15704481907),(717,100617260769449),(722,563012083009732687),(737,15033958529),(741,5050916748228279694518374927654944),(742,14351864145614343323654),(743,563012083009413149),(744,14942159955973048975366),(745,819754099772031030),(746,16711876725),(747,14499591230488700059682),(748,100067169329286),(749,1035908187906162790),(750,1080994216724144288),(751,1044962122311057576),(753,1089951383434608754),(754,1085496168560730313),(755,1080962878159519856),(756,1121528814205984976),(757,15052993570294320398402),(758,702641815480746012),(762,1085496716772614289),(763,1058458625931436205),(764,8892344075503443116185),(765,1053922586415644778),(768,15705358563),(769,1121529363693248692),(785,810742502202212376),(786,136904768463029),(790,3758546982),(803,3959660569),(818,106115422879917),(819,563014832325795950),(821,819735405792378934),(823,837749804301860922),(825,864771402066083904),(826,68725987016736),(828,80273610948686),(829,1008886590141939808),(831,137454054777041),(832,64876689539127),(834,70376663900239),(835,1094501165839081640),(837,15772401851),(838,98967590600828),(840,75264561576132710451806408),(843,596757225045801650684908077250),(845,136905439895721),(846,9224218816399394660499),(847,4353949547791886106646),(848,1121528813870399686),(849,9224466514930870706330),(852,614091710584585833374241325254),(878,16241868923),(896,1876079),(917,1008905284121591904),(932,10470252679),(950,1008885488952279089),(951,1080969473349263407),(952,1126034609567867034),(953,131956831281254),(954,15435964527),(955,1026942225639678146),(956,941322697374924832),(957,16108011631),(958,495422350444281873),(959,463924642990972975),(960,3959685142),(961,1126002723125698587),(962,123157785346075),(963,1094503917638443206),(964,16309379294),(965,119303521828929),(966,70376663924795),(967,137454793089219),(968,74962256293719262832951494),(969,1126003273486385179),(970,12282380311),(971,563003285641371680),(972,16644882551),(973,3959685134),(974,495454788252196878),(975,16644489335),(976,481917598943272974),(977,123154966519841),(978,8965991420966902775942),(979,109962371203209),(980,30238717452302),(981,725165861937872960),(982,132504104542368),(983,8892344075504450085024),(984,134706416558269),(985,1523835),(986,136354475475033),(987,80273610948732),(988,869296994744795292),(989,136351656632398),(990,105565331054656),(991,12214829175),(992,508933149326360590),(993,1121529912374952103),(994,563016481593065532),(995,14315123807345938333762),(996,136351925067834),(997,1013429225385042039),(998,131954281144384),(999,1121528814004265138),(1000,67404772626995722361127058),(1001,1117025761380720704),(1002,133053792837696),(1003,1094504467595583658),(1004,136352327803005),(1005,1121524408642306150),(1006,67077927567386),(1007,131955691233424),(1008,3959603214),(1009,103916131229862),(1010,8892389092256384262289),(1011,131951596937240),(1012,15704998011),(1013,9224453029973129404618),(1014,16644874359),(1015,133056342835283),(1016,85766269542459),(1017,8929233008368617898080),(1018,75567051298965848499888340),(1019,12885811264),(1020,15503745190),(1021,136905506881717),(1022,134702188167317),(1023,123155772080155),(1024,137455262802130),(1025,1085495067505434797),(1026,8892267492867153510545),(1027,1130538209128112274),(1028,1035913683047768091),(1029,1035930179346415643),(1030,9224241334399477915818),(1031,2040037),(1032,102816619372691),(1033,132505715417264),(1034,16108044399),(1035,70376462598251),(1036,1053965465556877359),(1037,128657893744736),(1038,15033663581),(1039,1126029113016426669),(1040,131957301846188),(1041,531460493848920089),(1042,4501487472134567878682),(1043,4612167936026263920666),(1044,517946946456313882),(1045,37783433404501632085671978),(1046,38690238463189494776291420),(1047,1085496168627437740),(1048,481917598876090382),(1049,1040455772025569414),(1050,4722929496602458939421),(1051,37783433413511580656222258),(1052,3959873568),(1053,3691249693),(1054,1116998270905163831),(1055,58337533795945979126816913),(1056,1085473625552003228),(1057,1117021362931564587),(1058,4058747597217444741134),(1059,1126029114626760843),(1060,8744333220418295660604),(1061,463901001410535438),(1062,508960090113040416),(1063,133049028091982),(1064,131951059542065),(1065,15704383535),(1066,9187573055923462873301),(1067,9224457533572756496557),(1068,9187505493132019597506),(1069,8412692695292619317442),(1070,75264524556531677361733805),(1071,35667370430758769427669039),(1072,63779392413751),(1073,136903694622889),(1074,8375371309099063795786),(1075,63228495749175),(1076,8892357587952331268290),(1077,1094477526070509718),(1078,1013431976446238880),(1079,9224466514380846350490),(1080,1004408832326475930),(1081,12953428128),(1082,4353895502396998934550),(1083,4353927045738278764551),(1084,134702456807590),(1085,14564253830),(1086,133603213631638),(1087,1126033512673812693),(1088,100065222246415),(1089,10402136086),(1090,2147696665),(1091,1094498968359362743),(1092,563017027993165874),(1093,8302034753246612430993),(1094,58337017233059922631131160),(1095,63228093095965),(1096,247613398214211335395356065798),(1097,127007620407462),(1098,32437740740633),(1099,544971293066723360),(1100,8855450587357031080093),(1101,549504033309442113),(1102,1085497268139204777),(1103,563012083009732682),(1104,1121528813870252208),(1105,106115489833113),(1106,13623853115),(1107,30226207992195121533763590),(1108,8412728726838417309849),(1109,58830046748701),(1110,74055598826993988536762541),(1111,1126034609567867050),(1112,43432856993809),(1113,32437740740630),(1114,16309272763),(1115,702645114417455128),(1116,515043509127709532471063355532),(1117,68917073752772812697968785),(1118,1117027411990945952),(1119,67076383981627),(1120,1049465722005545138),(1121,531473139239411737),(1122,9224489063168194805970),(1123,8375353294700285845574),(1124,531481386784800847),(1125,136355885252797),(1126,8389550109),(1127,100617260589203),(1128,8966180598543021744322),(1129,495449290626908177),(1130,43432856961041),(1131,5906153527),(1132,1116992773347090489),(1133,70377133752430),(1134,106115422724249),(1135,10402324512),(1136,576496490458243089),(1137,596756016009306079611418329248),(1138,1085494518957400233),(1139,576529479901233255),(1140,70376932360295),(1141,8892326058356624605360),(1142,106114214789265),(1143,1085496718383251629),(1144,126455716831366),(1145,58830784954447),(1146,576529479699906619),(1147,68723436568605),(1148,549504033510809698),(1149,1013431976244936864),(1150,123708011675801),(1151,1080990362997047414),(1152,126456119574696),(1153,75264524655623515829674192),(1154,1085481872359006368),(1155,14564253847),(1156,1085497268072095913),(1157,1085496168560664777),(1158,4929207432910592668744105266987142),(1159,1085496168627699916),(1160,9187568541327712329888),(1161,132504104468625),(1162,1085497816351514784),(1163,136905574064341),(1164,1080992019110232231),(1165,116010759110803),(1166,136904701575337),(1167,1121530463808970968),(1168,9187568551774012211367),(1169,1121523315976364201),(1170,9224493566767821938869),(1171,1044962122311205058),(1172,63228831531087),(1173,8375371313497647243346),(1174,1044962122311344322),(1175,9224493566766748197045),(1176,1121528811386904721),(1177,495439944778072081),(1178,8855495625550381531290),(1179,9187505488733100589209),(1180,1013432526269063356),(1181,576529478290374688),(1182,4353927054535982596175),(1183,68724443275293),(1184,9187577552375861838018),(1185,1094477525197996179),(1186,9224241334399142174874),(1187,127005875314838),(1188,136905372664009),(1189,1094503917571096746),(1190,12282380423),(1191,2147688462),(1192,9187564032778806075537),(1193,563014832325771329),(1194,70376932360247),(1195,35667554925223303713710159),(1196,128649974784093),(1197,8389279773),(1198,3959685145),(1199,14564352151),(1200,7121163848868560158734),(1201,66497229585940075653529739),(1202,2048224),(1203,1085489020191482032),(1204,50583038287901),(1205,128654404575387),(1206,9224425981983864340618),(1207,562985691509030944),(1208,4722875425365692899360),(1209,43432856985617),(1210,12012945463),(1211,127005875159175),(1212,75260133808052635177730098),(1213,517972787999858767),(1214,9187573055923462799573),(1215,262474119589653374185372729350),(1216,2028448958170856148560897942634506),(1217,136905372786904),(1218,136905506881749),(1219,68726658031645),(1220,824256599619207314),(1221,1013431975707648145),(1222,237593),(1223,12214722614),(1224,4362289177),(1225,70376663965806),(1226,55313890820095431119102034),(1227,4612194984015730008111),(1228,7718240278),(1229,8120844313),(1230,75566792796825545340256426),(1231,106115422748829),(1232,137454054776993),(1233,10133700634),(1234,136903694917813),(1235,8966198612941531087050),(1236,576527830432489551),(1237,8228090130622240235674),(1238,131953610055734),(1239,134706416484541),(1240,6752057803121543561239),(1241,1126033512673779925),(1242,247613398214211334845600251910),(1243,30226244899195719585644562),(1244,7718240281),(1245,9150679563924799938729),(1246,9039454100151123853394),(1247,1121528813870399654),(1248,1094503917571219669),(1249,14564352146),(1250,616566986015765833424005963970),(1251,1058470172212674698),(1252,1745035281),(1253,9187564022883134308521),(1254,58829241442374),(1255,1085473625619144864),(1256,1085495617328259232),(1257,106115020095645),(1258,8117414157133615882380),(1259,7121294492848293650486),(1260,70427603630808318149271692),(1261,1121529913046163637),(1262,1126003273486385299),(1263,999899180485656630),(1264,563008781253206045),(1265,58830046748698),(1266,2147721230),(1267,68727597850734),(1268,752161614132011022),(1269,864795044317896860),(1270,873796744135131270),(1271,75566829861463123251609746),(1272,1876088),(1273,132504104689837),(1274,4058639506978097119249),(1275,9187568551774012203175),(1276,1099011915513651410),(1277,63228093333537),(1278,1121528814205796553),(1279,563014832191553595),(1280,1126036812416835810),(1281,9664061455),(1282,43433863675926),(1283,5906251831),(1284,123158188392481),(1285,531454995955236889),(1286,102265051004955),(1287,72542412068313880431288347),(1288,9224457533572756381866),(1289,131950053392449),(1290,105557411618831),(1291,1089970077414260850),(1292,837768498281513018),(1293,549504033510809650),(1294,864790096045736000),(1295,4353927053985891082278),(1296,1126002723126616218),(1297,127008760971398),(1298,1094503917571063974),(1299,1035933472713662528),(1300,1094503917638443174),(1301,14832787602),(1302,131951059804241),(1303,1067478468093370536),(1304,72846340947976033335263408),(1305,1116978479159509039),(1306,1103488024061411484),(1307,8302034751048058667164),(1308,9224425985283003441333),(1309,100062470922294),(1310,106115422920864),(1311,563012082338103313),(1312,14832705692),(1313,8375371309099063795754),(1314,9187491980684070985881),(1315,8412728724089973784721),(1316,1062978720112394410),(1317,136349106495504),(1318,1103504516803109003),(1319,134705611301043),(1320,1116991675178483831),(1321,1121528814205984944),(1322,596756016009306079611686912194),(1323,4501537041970260402226),(1324,8892357580805304238225),(1325,9261369030620455633052),(1326,116562394153159),(1327,6862999541770311876754),(1328,136904701575369),(1329,111612913737874),(1330,1053965468308422745),(1331,1089994265327452249),(1332,1089973376687440038),(1333,128654740119690),(1334,1085491219280551951),(1335,1121530463943221474),(1336,9261355500028149792934),(1337,9187564044872226013353),(1338,8892199938323725557814),(1339,819734300642770970),(1340,1080963972637270070),(1341,32437740740622),(1342,7121262966551994310710),(1343,900812294585450633),(1344,7969808679346547925128),(1345,100059182391311),(1346,10133651470),(1347,71335294353921087464898728),(1348,106115020071065),(1349,106114214731921),(1350,1121528814071316649),(1351,68727396507755),(1352,4612235521361185701980),(1353,549504033309335631),(1354,58829241442318),(1355,9224489063168194543794),(1356,103916131229846),(1357,8670974116327983480970),(1358,16779141349),(1359,463914747386257425),(1362,15436054599),(1363,12282093703),(1364,9224466535820987424915),(1365,564558994783788007437322297478),(1366,1126034063570518237),(1367,9224435015574619635884),(1368,8966180598543021457585),(1369,1103480874954039442),(1371,136905574195431),(1372,67077927419930),(1374,133602945179814),(1375,9224453029973129003178),(1376,1116991675178483832),(1377,1089994261569142806),(1378,1085496168627699853),(1379,137454054678689),(1381,8892384582609375928487),(1382,1121529364297031849),(1383,132504104698025),(1384,824256598813925514),(1385,72846082671014062343905441),(1386,1094478076094898346),(1389,1094501165839081649),(1390,124806650757288),(1391,8412557571359201657000),(1392,1026919682631073959),(1393,8412526040113757872262),(1394,1089950282312196177),(1395,1090003059340124272),(1396,8855491083463685963855),(1397,9150675031733708955702),(1398,131957167513787),(1399,619038935314314707081465405594),(1400,68915893003520062491336849),(1401,109413689245831),(1402,133603213631623),(1403,1126002723126591549),(1404,66528171204630),(1405,9187491977930661314694),(1406,1103498469489172659),(1407,8523422685585472848022),(1408,136905439903924),(1411,66801121396440150633087129),(1412,8302034751046783672473),(1413,123708011577497),(1414,1053941280395296874),(1415,43434668982289),(1416,1026919682631098536),(1417,98967590600782),(1418,1035927975088218151),(1419,4243233079294842822703),(1420,128658296397871),(1421,9187564043226314096808),(1422,495422350444249105),(1423,123152483745867),(1424,1035911484024291354),(1425,58830046748731),(1426,8633913996085943459883),(1427,1035926881885814886),(1428,544755279439118145865691332752),(1429,102265050841115),(1430,102264782405655),(1431,12215058455),(1432,8633895942106760265742),(1433,123154966257689),(1434,58337017233056073467568161),(1435,4058747597217511890961),(1436,569508638435044727787111186479),(1437,8121114649),(1439,4058765613815044628497),(1440,481917598943272977),(1441,13087752347),(1442,495439394686681135),(1443,56630151036975),(1445,8966176069101918019757),(1446,9039909005499762663605),(1447,495439392941662246),(1448,43433930907686),(1449,43434669105174),(1450,1008892084880670742),(1451,1008892084880941089),(1452,123152752181295),(1453,25840670916625),(1454,16711983320),(1455,8634112114888874254350),(1456,1035911484024561697),(1457,137455598461123),(1459,106114483200145),(1460,56630218186766),(1461,8744693534779314937998),(1462,6936696433977169379421),(1463,25840670949393),(1464,1946296334),(1465,100616455266439),(1466,837770148085809267),(1468,563014832191529019),(1469,8560329705972183736487),(1470,797205857883873312),(1471,136905574064281),(1473,698125016478736434),(1474,616567590700032066023480500418),(1476,123708011675805),(1477,564568668182813991052883787921),(1478,132504641470601),(1479,8892344074404938121361),(1481,564568668109027014758045581457),(1482,616566985757479887895810031776),(1483,66498926925102680015872140),(1484,68917073752787108832157841),(1486,4612194960923368480800),(1488,12953321533),(1489,123708011577489),(1490,616563056637872157411526312093),(1491,14942159963120948363279),(1492,851243555451494426),(1493,1126029113016328365),(1495,43434669105184),(1496,616563056637872164009267445920),(1497,100607931449358),(1498,5050916747325275241643025536123037),(1499,66801121247810366739685512),(1501,16644980855),(1502,619038935314314707081465405579),(1504,68727597703200),(1505,67404698835511979269128346),(1506,100066028126240),(1507,100617259581454),(1508,1067475719784079514),(1509,70376462573615),(1510,100617259581466),(1511,1094477526069411866),(1512,1121528812326625449),(1514,909419),(1515,14563565623),(1516,552187755378176438376726691979),(1518,16241836151),(1519,702630266581557309),(1522,1121528813870096557),(1523,43434400669728),(1525,1982587),(1526,105557411495958),(1527,85771570864144),(1528,100060792881166),(1529,15435948079),(1530,1103503417291497651),(1531,8634085103189063630895),(1532,1080987064529297504),(1533,15436529783),(1534,1049461873043996824),(1536,136904835407983),(1537,43433863675929),(1538,16107036719),(1539,8412526040113757782171),(1540,16242262139),(1541,64878971609138),(1542,4624869765682821461177757282156678),(1543,1026921332435419304),(1544,495454788185014286),(1545,864753254150823951),(1546,684626311351894042),(1548,131951865233435),(1549,75566276283484032883556506),(1550,819740897712537614),(1551,6752183931398162604046),(1552,102262903144462),(1553,576514084791869472),(1554,837748697675776016),(1555,864791188308713504),(1556,6752003753328140017678),(1557,5313238807310927921168),(1559,133051376918556),(1560,1089998115900416169),(1561,1053944575976980590),(1562,864726316787032096),(1563,864793387331870752),(1564,9664684048),(1565,648588723005276176),(1566,1094501715594895529),(1567,15571148995),(1568,136905372786777),(1570,8966122025356365021322),(1571,1080949679992340494),(1574,8966122025356365111451),(1575,75264524637588223847489704),(1576,133049497862254),(1577,136355683237998),(1578,8670987650767372263578),(1579,67404514305009850864844948),(1580,1103507265045233832),(1581,1121529360203260073),(1582,12483518599),(1583,102266795638811),(1584,12483264539),(1585,66498483964537087903039633),(1586,75264524628593670654361794),(1587,136905372663977),(1588,534850549461091679044518412422),(1589,873798942822842502),(1590,7969817691493806317718),(1591,576529478290202656),(1592,1007694),(1593,1085494517749383337),(1594,136355683164238),(1595,15503745206),(1596,14563565590),(1598,9187451442787652133043),(1599,73148240181321486027882666),(1600,4612235521361185693788),(1601,1917051),(1602,16107135088),(1603,1080992561818869838),(1605,7969952794534623781000),(1607,16242229367),(1608,4462605538907061055616509398958228),(1609,8707921672963121193146),(1610,1121529914053157045),(1611,1121528813870252141),(1612,136905507012789),(1613,614091710584585833374241366214),(1614,7718240311),(1615,3959873550),(1616,864776896872185889),(1619,864793391291850816),(1620,1026919682966642856),(1621,1049464069583937707),(1622,126456051982451),(1623,837755299107913761),(1624,648578822702489638),(1625,75566829870479118196637864),(1626,837748700762988576),(1627,8892353066758370107560),(1628,1040455771689918624),(1629,85771571437601),(1630,702640708854611982),(1631,9224466536920633409704),(1633,12214452247),(1634,16107184225),(1635,70729023284795964448178190),(1637,131953543487632),(1638,132504104411281),(1639,102258474082319),(1640,8855306450724719870096),(1641,1080943080641011759),(1642,837755296490455054),(1644,72542412068313884659408928),(1646,71032619992488436382892188),(1647,106115422855328),(1648,1008892084880678929),(1649,16643973198),(1650,873798944970449034),(1651,71032620019514982956073116),(1652,1053928081825652768),(1653,1035927980323160096),(1654,869297544030847121),(1655,3154354193),(1658,105563317608481),(1659,102266796204086),(1660,85772108308513),(1661,837755295752257558),(1662,1117025757085778030),(1663,810742502202146832),(1664,1094503917571096749),(1665,6862837345655286136854),(1666,25840670941201),(1667,837755302799065120),(1668,7674624737121623998570),(1669,6862873421732043415584),(1671,106114214764689),(1672,1121499123834822825),(1674,85765061345302),(1675,83572548182049),(1676,15436054647),(1677,136349911801884),(1678,9150639005137793638447),(1679,136355548946544),(1680,1089975026156232870),(1681,481918149437308975),(1682,810746350761476216),(1683,8633724803119682158617),(1684,132504104444049),(1685,4169446078257234583566),(1686,102259816136726),(1687,102257735761942),(1688,1053944574499880982),(1689,8965959893569615552647),(1692,563012082338488352),(1693,1117025764601888878),(1695,132506721984685),(1696,837748698682490902),(1699,1121529364297343156),(1700,1053944575707963435),(1701,133056342974542),(1702,12483256398),(1703,1035934029785260210),(1704,1085496168560468137),(1707,68915893012527261007716505),(1709,106114483224733)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576592,get4 s2576592 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576592 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a860808bf70e65 0x19540b089b90c65 0x2a8434586d1106a 0x40439b87330a76) (w 0x35c1e4899482c3 0x5ac307807b0282 0x16040a281610f6a 0x1cdc39987350a76)) (q (w 0x19520b0c1011776 0x36c08486330f56 0x17fc682861e932b 0x186c68286409543) (w 0x1864682863e9547 0x2aee4dc8642956b 0x349c31d4ac98a76 0x20d43214ad789ea))) (q (q (w 0x350406d8b2d0c3e 0x2b265648ad70d16 0x160430e8d050c85 0x2ad45dd8ac90b66) (w 0x5041e4895a956b 0x190c1f585fd00f6 0xf2655a83eb0c3e 0x5a40b8816f1546)) (q (w 0x183a0b0c14502c2 0x5045aa807b02ca 0x4040a2863301b6 0x91408486d09547) (w 0x50406b826f027e 0x1eac307865500f6 0x4041658aa302d6 0x30520b0c161028a)))) (q (q (q (w 0x5c40b78aa10216 0x5860a2816102d2 0x1ed431980db1585 0x2a840848d0a8f6b) (w 0x265409f4aa1982a 0x1fca4cac1450282 0x1fce0808b590202 0x2652551c7810da1)) (q (w 0x1b44165860f00f6 0x4043f98995916a 0x18cc44a8654956b 0x1b4455a816b02ca) (w 0x4043f98145116a 0x18cc32386548fe7 0x1b444ca816b02ca 0x1fcc2af8733116a))) (q (q (w 0x33bc32c416b8202 0x2b5a3f9c4f90c26 0x33bc32e49958afa 0x4c4c44ab58c2e) (w 0x260c58089c504b2 0x265455a8ab70936 0x314427787f30d36 0x5c40b4880f028a)) (q (w 0x1fce0b581610afa 0x5c40b481451541 0x5ac2be87f3116a 0xbc429747f382c2) (w 0x157c6778618932b 0x1fcc0b48c2f02e2 0x22d46854ab582d6 0x17fc32385fc9587))))) (q (q (q (q (w 0x196a564c7a100f6 0x2b0c564863b112a 0x22545078c14912b 0x2ecc1124895916a) (w 0x16c40a281731406 0x34fc008898882e7 0x2adc24d85470a46 0x225442081730b6e)) (q (w 0x1e2445a880f028a 0x2ad43f9817102d2 0x5860b0816b0afa 0x115c0b5c8fb0805) (w 0x896086866282e7 0x213c201c8350ca5 0x1fce39387250d9e 0x20520b5c81302d5))) (q (q (w 0x53c2ff48138d16 0x204e4098c529083 0x225630e8cef0cc5 0x283e30c8cef0cbd) (w 0x150255acb3b0c45 0xb7c171865d057a 0x1b6c618883509ae 0x1d8c3b2876115ce)) (q (w 0x204c62984ef0ef6 0x51c331454182c2 0x2b0e0a3865c9027 0x2b2615a82b31581) (w 0x2b5e15a82b3142d 0x210256cc8a908ad 0xf24420c8b7028e 0x114c1fa88e28793)))) (q (q (q (w 0x2c0e0b082de916f 0xe4c10f816b08ad 0x107415e8b1282d7 0x1d7434587f2960b) (w 0x5ac58283c90ece 0x1eb40808b030f6a 0x13d427d854102c2 0x1a2c586416b98a6)) (q (w 0xb8c0f387ad0566 0x100c36743c985be 0x13d41e488950a76 0x5ac666816109f6) (w 0x13ec391854118a6 0x2a2458943c998a6 0x100c1e48a328807 0x333416f82e303ce))) (q (q (w 0x1eb462984fb02d6 0x16ca0b5c1610a82 0x157c2c083c989de 0x40439987370e62) (w 0x1c0068c0c8807 0xacc68881951a4a 0x15060f3880f0ad2 0x2aaa3dac18b18b5)) (q (w 0xb1c53480070022 0xd6c04780a28fe7 0x2c4a08a471116 0x109c40789890026) (w 0x15dc1f9857d0aea 0x9743f18901034e 0x100c26b87f304aa 0xb7c2a081e7101e)))))) (q (q (q (q (q (w 0x5ac0b082e30f6a 0x9743e7857486b7 0x126c23f440384aa 0x1ed41ad84031602) (w 0x5ac16f82e30a82 0xe045b4416b82c2 0x5ac45a8c3286b7 0x9b419085b6884f)) (q (w 0x3472190c7990366 0x109c1908a51057a 0x5ac58188b503ce 0x109e03f835a8643) (w 0xb8c190878902d5 0x7bc55f416182c2 0x440be8a228643 0x2b740ca8007001a))) (q (q (w 0x1e2442981608fe7 0xf94368416182d6 0x1d7c278875682d7 0x1cb427b87169117) (w 0x262627b87269283 0x184a519cb8d0085 0x1c9a528c07d09ee 0x2afe30e864312e6)) (q (w 0x2c0e65d8ce10c1d 0x9b20b0c1610095 0x2b0c31e452b8a56 0x2c1615e8b889587) (w 0x3362596ca3f0c0d 0x1df259ec14502e2 0x51c32f4b49841a 0x2243d04b558c7e)))) (q (q (q (w 0xb841018b4096b3 0x2d9606b8a049683 0x147c28c853f0469 0x146610189e8846b) (w 0x1c7229fc2030f41 0x26243ab4b7789e6 0x166e2cd89009313 0x1b6a5c0c5930dad)) (q (w 0x5ac36f4b878b1a 0x1b442c8872e82d7 0x2e4608689e2971b 0x1e8259ec1691679) (w 0x304c1004b9b80fe 0x164c3374b9f83f6 0x4ae0af812a975b 0x32825d9c5930d91))) (q (q (w 0x5643724bb982b2 0x2f4e0ac86ec977f 0x2eca5edc1590ce5 0x210c1464be182b2) (w 0x21be2cb886e97c7 0x2fa63728a2707ad 0x1da25fbc3c30265 0x13dc36747978f2e)) (q (w 0x31448d4bff8dae 0x246e51386e4818b 0x1c7a513cb770e9d 0x13c651384f109ee) (w 0x2aa2061c0c30751 0xe8c1ce4a278182 0xe8e19c8b46873b 0xe5a554c1510c61))))) (q (q (q (q (w 0x11e42854b778652 0x5144b74c0d88ee 0x159606c85649827 0x2bde0e08af70b3d) (w 0x34aa60ac2151621 0x126c4964c1780fe 0x123c0d98a8c985b 0xc2258dcb1b0936)) (q (w 0x27ba617c7410e16 0x30c617982f10026 0x1aba175c2eb12fd 0x209c330483d907a) (w 0x1d92413c75d0ed6 0x1c9a4bfc5c10b72 0xcfa619c75f13c6 0x173c37b433f869a))) (q (q (w 0x173e378864f0dde 0x310e2dc85bb0ec5 0x17fa624c5b502c2 0x1872625c1550296) (w 0x2ccc3194c5380fa 0x2efc38b4b339a2e 0x316e0ac86ee977f 0x5443194c7b8e5e)) (q (w 0x18aa644ccf50dce 0x187a646c64f028e 0x5443714ca182a2 0x32962a3891e9947) (w 0x1bba5becb7d0a1d 0x259a660c6e509e6 0x13dc376496786a6 0x2eac4b34cc98dca)))) (q (q (q (w 0x16fc3784cd7869a 0x5a45d24cd98b76 0x338643182e299b7 0x1daa677c155161d) (w 0x52c650497f92fe 0x594587860e9943 0x1b940aa860c99e3 0x33d65d7804a99e7)) (q (w 0x11d40c684770bbd 0x2ee45ab86e69a17 0x22fe2c988be96af 0x2ee639285c10e41) (w 0x1bda686c9e30e0d 0x17163ec876b0b8a 0x1c9a3eccca11919 0x22ac3af4bdf97be))) (q (q (w 0x280c3b781fc991b 0x198c0a586f69943 0x344e64185b29a23 0x18c24bfcc4312fd) (w 0x198a68bc653028e 0xa3a646c727191a 0x1984362828f8216 0x1fc1b74d1d8c82)) (q (w 0x1b9437786090672 0x34ae4ad86529a4f 0x34d66438a910e41 0x34de309819d0c09) (w 0x25b269ecc0d1205 0x4540bf4d418f4a 0x350e56a86a300ba 0x351636481590da1))))))) (q (q (q (q (q (q (w 0x354e38b85bd0e4d 0x12ea6aac1150305 0x2054393871f190e 0x4540bf829e8977) (w 0x45c6aa4d598f4a 0x45c08a86789aab 0x356608b8d588cf3 0x4fa6aec4370019)) (q (w 0x284c37b4d5f820e 0xadc5c44a1399b2 0x184c42586049713 0x35860aa88b099b3) (w 0x2fe66628bf90e6d 0x27d2662c089027d 0x195a6b1c6090ede 0x56439a46578296))) (q (q (w 0x359e0ac86b69acb 0x142a60ac21b1829 0x17456a4d69894e 0x257c1374d6b8d46) (w 0x115c1c98c4a9adb 0x213c3924d6f828a 0x156c2b08766909f 0x1b0c2aa86c48ab7)) (q (w 0x13cc3ae455b8ab6 0x13cc3af4d718e4a 0x16f43b44d738e4e 0x1bcc2df87689aeb) (w 0x5bc4a7863e9aef 0x1c8c0b8861900fa 0x5143b485bf0de6 0xff4442863e9af3)))) (q (q (q (w 0x35f648884589af7 0x1da42df86f31af6 0x2d526bdcd790216 0x35ec6be812107fa) (w 0x1da42df86f31af2 0x10744e98a1696ab 0x197c0b48d798f5a 0x1da42df86f316aa)) (q (w 0x35e66bc8d7696ab 0x35de6bc81691aed 0x197c1c98b710c31 0x29ea6bbcb551aee) (w 0x1f46bb4d798292 0x1c8c5aa83930c32 0x129c3018c6696ab 0x30426bbc18b0c07))) (q (q (w 0x2652608c30f0b56 0x2adc300499585e6 0x12043764d7b89b6 0x12062d585a91236) (w 0x2a9436384850ead 0x12062d584810b7e 0x2afc2df894f0c55 0x280c53181330fb2)) (q (w 0x1204343824701a6 0x79c0f48bab010e 0xfe41fe8add068e 0x2afa6bec60108b6) (w 0x12a0aec61d02ba 0x116c6be823b0902 0xd7c0298a488903 0x2340198183067a))))) (q (q (q (q (w 0x8ec12081ab0116 0x87c10a804701da 0x125425383170902 0x143c2f4850b0c02) (w 0x14bc43488591af6 0xff41fc88010a66 0x16a41ec4033932a 0x1f3c045cb2f008f)) (q (w 0x18044e283fd07be 0x26542968ab708ea 0x1aba019c0330732 0x190a046c6c70b7e) (w 0x92a0d5c62b0b7e 0xb7412a8d25056a 0x1d5c2df86ec862f 0xce01983608903))) (q (q (w 0xb7422781ef0a1d 0x3492296c21505c6 0x35b429a47cf8476 0x129c29687cf1003) (w 0x22a296c5690aea 0x180429683fd07be 0x1152524c0330b2a 0xb1a4e8c5b513a2)) (q (w 0xb74287824103de 0x1ab218bc597062e 0xc5c10187811672 0x5c40b48b2f010e) (w 0x129c4e88145089e 0x29241cc85350aea 0x15a42d586010a5a 0x165c2ca83f907fa)))) (q (q (q (w 0x30b218bcab70066 0x21a2350c6a105da 0x1baa4e8c2f308ea 0x1b8a524c74d0b7e) (w 0x230a55fc7150b7e 0x349c0434b398b52 0x200411d80ed12a2 0x15d42538b390d5e)) (q (w 0xfe41ef85ab1236 0xff43158a49157e 0xf62693c6010b7e 0xce44324d6d8732) (w 0x17a426886e50d42 0x169c2df86ef1a4e 0x2afc43485950b56 0x1fc60848659492))) (q (q (w 0x8ec1a3861d010e 0x2a9459c86c71002 0x15d455b87db0c02 0x29241fc83df09fa) (w 0xff432185950ebe 0x8ec40043478e4e 0x234242804a9823 0x1a343008aa51822)) (q (w 0x217424a849b0fb6 0x13f42d58511151a 0x16544348347157e 0xc5c5248abf10ca) (w 0x67441140338066 0x9b437b8481011a 0x6cc10d8087091e 0x28c428584e10d1a)))))) (q (q (q (q (q (w 0x1c54321886910b2 0xc5e1fe83f90b52 0x21c3048b9b0dc9 0x1bbc3648a1d043a) (w 0x521a3c82f0406 0x440068087167e 0x86c0038b0d1432 0x20bc1018347043e)) (q (w 0x200c42c43478b56 0xd1c69f8abf10d2 0x148c29083170b7e 0x11ec1fc85950b2e) (w 0xc5e01985710a8e 0x21c24781c51485 0x1bbc3d086c8868f 0x24c410d80871406))) (q (q (w 0x80c2a3892d15ba 0xcc2b883f9105e 0x1a340d98346890b 0x12142df875f0dc2) (w 0x20bc2a385ab0b4e 0x21a428584d107f2 0xd1e019857108f6 0x150c18588c30119)) (q (w 0x190c34681b30922 0x20bc2d482cb0b7e 0xc2c59c86ae890b 0x86c24885430c56) (w 0xd1c2428cbf0366 0x151c23d83fd07be 0xcc2b8882f062e 0x30fc43488591006)))) (q (q (q (w 0xd1e019857108f6 0x182403f814f129d 0x874043862b0dca 0x2ce433540878436) (w 0x2c4c0be830f04da 0x188c008800d01da 0x21e0438007164e 0x190c346821d02b9)) (q (w 0x142c27080870b7e 0xf7c43488591462 0x16da043c3fd07f2 0xbe4487815d888a) (w 0x2cbc0a04087810e 0x121619c893e82fb 0x21a247cc030e4d 0x15c42a3847b068e))) (q (q (w 0x1442043c3170066 0x2afc2678c1502ba 0x21c4e282f305de 0x11ec2a38571062e) (w 0x151c54d40338066 0x3ac1b0800f09ba 0x11641c389d110d2 0x21e2ca8b5d08a6)) (q (w 0x14dc2a384dd01d9 0xbc417c899501d6 0x2a1a0aec59505e6 0x136c28782150ff6) (w 0x11440ae89490612 0x2d742ca8087158e 0x85442e408798ce 0xd842a38cb282bb))))) (q (q (q (q (w 0x18046528adc862f 0x29542da815d062e 0x7bc16e434790d2 0xb8a291c2150a1e) (w 0x16dc10a87db8892 0x26542a381950a46 0x22c400a480398ce 0x1b340a281710226)) (q (w 0x200c2da859708a6 0x2400780130df6 0x21c6338b5d068e 0x2afc43440878066) (w 0xd1e043803316ba 0x12c2cd885f0119 0x116c56e852710ba 0x12042a385ab0b52))) (q (q (w 0x3a40b18cfa9007 0xea44f7827101ae 0xc00582a311e2 0x12c1af834300be) (w 0x77c0f381e9069e 0x200c18b84e110ba 0x15ec24a84a70936 0x25241848459028a)) (q (w 0x2d740438abf068e 0xc3c1b748038066 0x1c9c2df86e49047 0x125422d893c90bf) (w 0x247c2b983610902 0x217c2d585a91006 0x11442da8033010e 0x231a019c033068e)))) (q (q (q (w 0x21e18785ab0b52 0x2d540198545122d 0x10c4043887e8067 0x22ac32740878b6a) (w 0x217c64685bf0dde 0x131c3fd8adc868f 0xd641a68cd71ad2 0x105404383470b6a)) (q (w 0x11ba043c85f0902 0xd1e2b9850b0a8a 0xd1c24a849b010d 0x110421f8949040e) (w 0x292455f803316aa 0x1b821a3c5b7010f 0x11be2df8c33044a 0x193c3648b910dc9))) (q (q (w 0x165c23785738dde 0x2d5410383470b2a 0x292455f8033082a 0x11be2df875e868f) (w 0x15ca1a3c949068d 0x81c2db85950b2e 0x2afc1fc8b55082a 0x21c1a380331492)) (q (w 0x123e247804a810f 0x21c2df866302b6 0xfe41fe82070356 0x292455f8033068e) (w 0x56e18783dc810f 0x28621a3c1690839 0x1a341d28b0d13c2 0x148c2bb804b0a8e)))))))) (q (q (q (q (q (q (q (w 0x21c633845702d2 0x2d542cb85950b6a 0x319c5ae819510d2 0x2d542bb85450ff6) (w 0x259c26082e28a47 0x15dc2a28523042a 0x13065aa8033010e 0x180426e867f0a1d)) (q (w 0x32fc10a885510fe 0x13045ae8c670ff6 0x148e0198b55010e 0x2684291841d0861) (w 0x130465f821512ce 0x21c3fd8c6716ba 0x3352218cb550066 0x10fc2db44c18f36))) (q (q (w 0x22a291c0330862 0x1ee412a85350732 0x652045c2df07be 0x8540458207057a) (w 0x15c429682e305be 0x1eb448184e50c02 0x148c2ca8597181a 0x11341fc8b55010e)) (q (w 0xcc218844b07fa 0x240412a847e8067 0x280c5b4408b989e 0x11361878b388863) (w 0x1b3a291c30f07b5 0x14b632986310c8e 0x14d61c3850301d5 0x34aa2b9c4470aed)))) (q (q (q (w 0x19fe3938647873e 0x5a409e87811655 0x256c3214803828a 0xe7c40180db0c3e) (w 0x200e019816f02d2 0xa72432c4251149 0x68407480110566 0x203c56f826f04da)) (q (w 0x4f2452c9f3159a 0x5140a0807b17de 0x2294597817102d2 0x144c401804b02de) (w 0x301c60d48038066 0x179c2dd868c9187 0x97c1e18550918f 0x1f40a781409207))) (q (q (w 0x27142358c2c921f 0x126c38687451306 0x8340254917991e 0x34844f486a6841b) (w 0x1b0c2d882dd15ae 0x25c402549318ace 0x2b941ea836c927b 0x22448b87610b62)) (q (w 0x300c31f43d58e46 0x1c8c0a283d502da 0x35c48180fe927f 0x18fc1fe8b7f140a) (w 0x240e49f87231806 0x39453484370bc5 0x26941fb8197142e 0xf2c22c8a4703fe))))) (q (q (q (q (w 0xff448e88bb040e 0x52c31f865f07fe 0x1c343a2890302a2 0x2242b386c30b62) (w 0x245c3b0820b0e46 0x5541ea470d927e 0x23521eac70d0c32 0x21e42bb470d81ae)) (q (w 0xf561ea804a9207 0x2441068ccb1261 0x2d42498c18b0ec2 0xb8c3f18203032e) (w 0x24c430c817105be 0x1b0c37986a70112 0x1c8c48b83d50ace 0xb8c0f38a169263))) (q (q (w 0x24fe0b888ed05be 0x7fc0cb870d04e1 0x8340a7870d8112 0x1a9c498893f0c32) (w 0x16c448b87610e46 0xf54379857d0c7e 0xf5664785670d86 0x2eea31fc46b0925)) (q (w 0x23ac22b491787aa 0x1ccc20d876891d7 0x55c2d4843b122e 0x1ccc4c18761070a) (w 0xe166478619122e 0x1c8c30cc0890095 0x228c4768d569263 0x5640a686f30cbe)))) (q (q (q (w 0x245c3998745028a 0x24c40a085670d86 0x299c1e783df070a 0xdb21c2cbbb122e) (w 0x40402547458112 0x159c36185a90de6 0x1e5a361c9170e66 0x1ccc3618159070a)) (q (w 0x2c0744385922e 0x6bc0ed46c38006 0x7f4056804f003a 0x94c0a0813f03fe) (w 0x6fa00ec2d705aa 0x22820d7c1a3093e 0x16ca0dfc5e903d6 0x4d20edc72309f6))) (q (q (w 0x2240a142538136 0x76e1c281da85af 0x1bce0b688a908b1 0x226a3cbc20b0039) (w 0x13bc5a4489b89de 0x245e0a7862a9143 0xe7c1ee49318c12 0x16d46ac890c927f)) (q (w 0x143c2348534921b 0x259e2da8a530a1a 0x21c24d839f17d1 0x170c1ef85a90b8a) (w 0x7b405549959426 0x16a41ee49a183ce 0x126c48d8087073e 0x246e2e18a130b8a)))))) (q (q (q (q (q (w 0x3fc1fb80cd0aa1 0x36c31585770f56 0x265421a891b01ae 0x171450980870a26) (w 0x256c32747ab8b86 0x1714043839f0f56 0x1eae2e18a130dee 0x171404384250fb9)) (q (w 0x170c2d386f71426 0x2b1409a47dd8c9e 0x2714233825d04be 0x15d4223843f088a) (w 0x171404385130af6 0x1bac3ee891b9426 0x1f763d585c30dc6 0x1eac37186eb1235))) (q (q (w 0x170c3ee810b0c9e 0x1f76222857a8f57 0x3fa48dc98d0c79 0x2dfc0b6826f0ffa) (w 0x190c363861d07fa 0x263441d88b101ae 0x1c9c331814b027a 0x17143d585bf0b86)) (q (w 0xfdc434845882db 0x35c06d864302c6 0x1d942e28949040e 0x2afc3d585bf0b92) (w 0x190a1fbc5c31492 0x2e3a4cac3fd1322 0x50c03e861d02ce 0x26544a483f7040e)))) (q (q (q (w 0x292455f872702da 0x170c2e285c90eca 0xf720b6c7ab0b7e 0x16a448f8995954a) (w 0x26524f0c39f0eca 0x315a4cac5bf0b52 0x247434681bf0892 0xfb42a883c3132a)) (q (w 0xe7c28983f713c2 0x17142e48765010e 0x1b840858663020e 0x16fc2e1816d0226) (w 0xff455d416d8f56 0x1714043816d07be 0x1eac2df85c90eca 0x26e4043416d8b86))) (q (q (w 0x17141fe81ab07be 0xd020d5c5c31426 0x16fc37043ed869a 0x25a432743f78d92) (w 0x17145098087073e 0x25a433147ab8b86 0x21c1cf87ab0b7e 0x1eae2e185c51426)) (q (w 0x10543d5868b07ed 0x170c0d5816d08a2 0x1a062d4868087ef 0x2afc1fb8949040d) (w 0x170c524816d08a2 0xfde2e28a130356 0x25ec237c46f0ddd 0x120442f84e5092a))))) (q (q (q (q (w 0x29240b684511306 0x284c0d585c3010e 0x249a1fbc3f70b8a 0x139648f85391256) (w 0x11fa0b6c16d0b6d 0x16644c185770a96 0x144c340808d18ce 0xfdc5248abf10d2)) (q (w 0x21c0b6839f0356 0x2362e185c51426 0xc3c240849b09c9 0x16a42d3839f011a) (w 0x217c0d585c5010e 0x2afc50983f7071a 0x255c240408d8b86 0x16ac2d484950936))) (q (q (w 0x284c42f85c5010e 0x5b6046846f0b86 0xfdc1b889cd10bd 0x12020d5c08d08de) (w 0x5b40d5830f124e 0xfdc1c6808d08d6 0x284c0438513157e 0x21e42f85c30b8a)) (q (w 0x30fa046c22f0db5 0x236441e416d8936 0xe7c1ef80468357 0x11be0a88c0287ef) (w 0x249a240c47b10d1 0x170e24d84e5987e 0x16ca2e2c8f30e09 0xd2c0754681810e)))) (q (q (q (w 0x2fcc34c47ab898e 0x217e2c685b2907b 0x16ca46cc5850ead 0x236c393492b99c6) (w 0x25ee5dc8ce312af 0xc8e49383230919 0x25ee4bd8c050d31 0xed213cc2790dc9)) (q (w 0x20ec35a4995822a 0x273641087aa9077 0x18c24f0c5bb0e4d 0x27842d94a139322) (w 0x294e4f087209493 0x157c0258c051491 0x29266a687210e46 0x295640a84650ef5))) (q (q (w 0x1832533c2191745 0x44c5898a671392 0xaf429649c98d9e 0x25ec2a3857305be) (w 0x5a46ad4a879492 0x2a1c4e4852d1577 0x79c589452d81e2 0x23f42a382e319c2)) (q (w 0x27265bf83fd02de 0x25ec4e4852d0c61 0x158c4ab452d9492 0x21c39087750e3a) (w 0x1f5c64349578a5a 0xa342cf81c109a2 0x353429c87270556 0x21c52486cf0226))))))) (q (q (q (q (q (q (w 0x255e4ab852d0dca 0x25ec4ab8b7f1425 0x14b437286cf0226 0x158c3ba85b28a5b) (w 0x31c44f087210e3a 0x36c31849578e42 0x27261ef83fd1332 0x16d416987831321)) (q (w 0x2bdc25d478382a2 0x3a405d8d408977 0x149c57a826f0d86 0x281a361c5b5034a) (w 0x16ec416889f080a 0x1b0c393871f0d6a 0x27243918c71034a 0xfe4496853908b6))) (q (q (w 0x15ec2ba83df07fa 0x25ec39086fb12ae 0x337c04344058a5a 0x119458988150b66) (w 0x14b406884470946 0x21a361c97b080a 0x16cc0dd882d85c6 0x1c843618775095a)) (q (w 0x25ec20283f9088e 0x18c406d83df1ada 0x150a361c97b07fa 0x159c38e86b50912) (w 0x321c25d489f8ac6 0x12ee39087270b76 0x65c2a18b150d31 0x11943ba871d0906)))) (q (q (q (w 0x15dc29c85270976 0x25ec39085b50d86 0x101444f845b092a 0xfcc3fa44838a5a) (w 0x299c50144bb8b6a 0x1ad458a8845173e 0x300425185430e3a 0x73418b87c30096)) (q (w 0x151438d85b50382 0x271a18bc4bb0aee 0x16d418b8935108e 0x31c4241852d0e42) (w 0x2a3a18bc97b080a 0x3141d446998ace 0x1c7c34c86b5110e 0x15dc2a28727062e))) (q (q (w 0x1c8463884830976 0xc5e202852d12f6 0x157c3908a8f0e4d 0x120e38f83170e46) (w 0x1ad225dc9c90aed 0x9645a682a111be 0x11642a889af028a 0x3ac3d583030d33)) (q (w 0xc5c24186fb0b6a 0x25ec20285710a5a 0xc0c1aa86988d87 0x14b418b86fb0b6a) (w 0x1b0c4bd84050ae2 0xd044238c54880b 0x1b0c202823309ce 0x101629684830b6a))))) (q (q (q (q (w 0x1fac2a88a4d07d9 0x120c2da8405077e 0x25ec25d852d062e 0x25ea202c3170e46) (w 0x26f418b87230976 0x1c8c1cf855f0b16 0xc5e202831708b6 0x2882202c14b0ca5)) (q (w 0x233c62244838b6a 0xf4c09e44bb848a 0x50c1e8836e87a7 0x162e51383b48a5b) (w 0x16d412e82550a65 0x10944558b0c8d33 0xe965c48cdd074a 0x161440787ed0b65))) (q (q (w 0x32fc5ee85b28d87 0x16d43618775981e 0x16142f385bb09da 0x16ec27687748d87) (w 0x16ca3bac5850bce 0x249c1b087f5991e 0xc0423d830708ee 0x13b42dd85850eea)) (q (w 0xc1e2f38add032a 0x5bc2ff89730c3d 0xf7244fc14502e2 0xd96209814306ca) (w 0x21ca455c4fb0095 0x15ea467c43302de 0x1a8a46fc271120e 0x1e7c2d949278b2e)))) (q (q (q (w 0x1bc4548a80925b 0x255e2158c62926b 0x17e62fc8207116d 0x234e19c84f311a5) (w 0x25ee037838b0155 0xc624dec5670d7d 0x2cbc50249c98056 0x5bc21949e187fa)) (q (w 0x2886115896c9427 0x8fc298858b0541 0x58c2fc423f8b2e 0x17e624d80788b17) (w 0xa7a524c4f50b65 0x168a4b5c2a112d6 0xf5a2d1c2ab0b0e 0x2243524a4d914e))) (q (q (w 0x2b0c4a746a58e42 0x1972543c3fd0c7a 0x33843ba491b9236 0x23f41fe88cf04ba) (w 0x1d042da891b16fe 0x1c844bf8765010e 0x1dd454384568eeb 0x1a964bf83710d4a)) (q (w 0x2d9c68789d30bcd 0x36c48745e7810e 0x1a942f386170e42 0x233c67086c28bcf) (w 0x179c31e8a8907fa 0x25fc3528ba50eca 0x1c8404387410e16 0x21cc04345e786e2)))))) (q (q (q (q (q (w 0x179e2f387308d4b 0xb72361c2a70519 0x25fc0b047759996 0x1bd40a5866090e7) (w 0x230c15988fc9237 0x2a1e08986da9187 0x20aa55fc5610b65 0x1504171482b8b5a)) (q (w 0xd9c1ed4ac385be 0x1d84019876686cf 0x1a723b0c5bb0b72 0xedc099469d8176) (w 0x2b1e502804a8ecf 0x10f204fc09f04a5 0x2dfc074425387ca 0xbfc1978c7c87cb))) (q (q (w 0x8dc1228b01095a 0xe7c4bc899895af 0x2bec21949798abe 0x8ac06b897895cb) (w 0x178e12182450bc6 0x178a4bcc5bd0e29 0x2c022f1c24517d6 0x31f411b8245065e)) (q (w 0x16d44e6432f85fe 0x2bf41818076939b 0x2a4052857302ce 0x271c0e08ca1139a) (w 0x128c2538c0108d2 0x91458081890376 0xf5203bc04b046e 0x351c60286810abe)))) (q (q (q (w 0x1c0e689c708d2 0x12c553802300ee 0x178c4078beb046e 0x11a41194077848a) (w 0xc0c07683410946 0x15cc08c8afd10e2 0x1dc4528ac302d2 0x2c0440780e70486)) (q (w 0x1de11b82450bc6 0x1d3c3ab85830ea1 0x16ec4b9864287ab 0x1d9209dc3810276) (w 0xf5465e813b15d2 0x5a40b8804b1406 0x22945618317028a 0x1c8a09dcc8f17d6))) (q (q (w 0x15cc29c8a051436 0xf566478beb028a 0x1c8c38f8a570e39 0x1fba4b9cc8f17d6) (w 0x14e41b8851d16d2 0x26641ef857708b2 0xe8c3ad4a1b97d6 0x1f641038a1b0ea6)) (q (w 0xf544b98a050112 0x124c647813b0096 0x914115807708d6 0x39c004826b01ae) (w 0xcbc40785e3005e 0x322457882e280ef 0x10ca09dc1451666 0x215c003407780ee))))) (q (q (q (q (w 0x157c1c2432f894e 0x25ca1d1c5b3070b 0x1a2c2358493140a 0x9ac06b822b07ab) (w 0x4ec1228077005e 0x12c2f180e7101e 0xb7414a85b68277 0xbd431f475380ee)) (q (w 0x4643da800715ae 0x1d4c2a082df02d2 0x8dc1218245114a 0x178c01780e704d6) (w 0x2ec208cc13b101e 0xbd6103898b02ce 0x7522a0c30f127d 0x1d2052c0a503c6))) (q (q (w 0xf045d282f506ae 0x62425581450fb2 0x29c40258ad707aa 0x2c042db84930536) (w 0x35c11b82430456 0xbc073800904d6 0x46409d880f00ee 0x1a2c122846b0bc6)) (q (w 0xe1c5d8463f80ee 0x5143ec8ba5040e 0x2c04252804b07aa 0x35c11b82450456) (w 0xbc073800904d6 0x18fc2f18119101e 0x284203bc13b00ee 0x24dc07441198b32)))) (q (q (q (w 0xf5657285b68277 0x178e03b80030486 0x116408283931465 0x18fe0a287d916ae) (w 0x12c25380d71a2a 0x280c0a1475389fe 0x27ac15181070eb7 0xf0c5de8753042e)) (q (w 0x178c2bb8bf515fa 0x3b40e5800301ae 0x13fc0258b01094e 0x203c12282371a8e) (w 0xac447045e380ee 0x1bb43ab86590c26 0x254c3044753810e 0x50403d8a0f112a))) (q (q (w 0x11445ab87530ac6 0x197a3a9c2170a12 0x196228dc10b0a36 0x146e09e851b0216) (w 0x1ff43a9863f191e 0x8ac2bb853917ea 0x2c64604800301ae 0x129c07681cb0232)) (q (w 0x13fc02584691602 0x203c12282371a8e 0x72e2f185b500ee 0x254431fca030281) (w 0x4ec1f2830316ae 0x35c12181cb08ce 0x129c076800f0006 0x351c27f804b1602))))))))) (q (q (q (q (q (q (q (q (w 0x8dc1228077101e 0x2544504863e8397 0x15dc1f2813b0606 0x203c007800301ae) (w 0x2fd45fb8afc8277 0x72c034813b0cbf 0x12c2f1829b14e2 0x351c25384ff01da)) (q (w 0x8dc12182451602 0x4ee1358077101e 0x146a0e5c5230c25 0x314214dcbeb1a96) (w 0x12c6028245070a 0x51416f80870276 0x281421c871689ff 0x2fd428dc57707be))) (q (q (w 0x13fc02580d7082a 0x34a2f1c13b17f2 0x4c42bb80f7077a 0x8dc121865f0266) (w 0x3dc032863e81ef 0x13fc02580d7022e 0xa6a31fc0770bc6 0x207428d8539140a)) (q (w 0x8ac251863f17f2 0x4ec27f804b01ae 0xa6e12282371602 0x331460c81c90ffd) (w 0x146c69a87268a37 0x241c2bb8539103a 0x146e2358c090926 0x146c08b806901ed)))) (q (q (q (w 0x178c14d80ed15ae 0x1dc1358237048a 0x13fc025880f0276 0x3de44182a280d3) (w 0x35c034859903a2 0xf92034c4ff00ee 0x35c68a429b88ce 0x119e27f804b07cb)) (q (w 0xf0c44c811717b1 0x15dc57e8bf508ce 0x8dc12182450536 0x1a409d80770006) (w 0x1ec41ea857680d3 0xa544b241178006 0x2241b543d580d2 0x25404c8063066a))) (q (q (w 0x2ddc18b80e9020a 0x51422c845306e2 0xa4c14a8117180a 0x4ec02580690522) (w 0x15dc57e83c30606 0x1dc00183d50536 0x18e1228243046e 0xf9444c8a05062d)) (q (w 0x18c001829b01ae 0xc14d857715fa 0x4ec02583d5046e 0x18e122824300ee) (w 0x11600180670089 0x27da033c06304e1 0x3b4301827115fe 0x18e0318237048a))))) (q (q (q (q (w 0xa740c3816d15d9 0x20341598a3903a2 0x27c42da8c0f035a 0x268c43540698ad2) (w 0x2562da8aac80ef 0x131a04cc23b04dd 0x1952076c5b510ca 0x2cb437041179166)) (q (w 0x203c607413b8db6 0xa46691872e830f 0x13bc307876d1639 0xa6e2348aae8527) (w 0x256a1eacb5d1715 0x2b421e9c10b07a6 0x249c56a824500ba 0x25bc15383e58c9a))) (q (q (w 0x119e32e820b12e2 0xf9615382ab07c9 0x2adc4c188ad00f1 0x5b41f282d50406) (w 0x1b9a1f2c4670936 0x21a430486e511a6 0x119e37186eb14b2 0x106c2178c230d91)) (q (w 0x15144be86e70762 0x1bc42f4846710aa 0x119e268808709a6 0xe9c1d98a630265) (w 0x16544fc8361076e 0x30dc02543a788ca 0x24941d9ccb3039a 0x16543eb84651246)))) (q (q (q (w 0xe1426884670dde 0x159c35785590dea 0xede2b186ed0dd6 0x249449186eb0765) (w 0x1abc2ac86f508ca 0x158c37685950ace 0x2d1402543b3870a 0x12843c386e50616)) (q (w 0x2d2c1d385450612 0x13241a781f103de 0x32cc68083350766 0x16542328923124a) (w 0x156437a83850b62 0x1b8c37585670d5e 0x1a4a0f8c5630dda 0x290c1da43a7986a))) (q (q (w 0x1a8c56a81150382 0x9142cb85ad0b62 0xae450e43b3870a 0xaec1d9446792d6) (w 0x165c1228c3d08ce 0x7c437783a70d92 0x193c35786ed076e 0xf4c2b183850ace)) (q (w 0x60c0d3807683e3 0x35ac0838115076a 0x9142cb82bb0d46 0xf940254077870a) (w 0x7c41e9808700ee 0x18044ca4077870a 0xf9c15d8b4b0d46 0xe9e1c282450b2e)))))) (q (q (q (q (q (w 0x1c4415d8af51a85 0x15641d380770cc2 0x1de1c2859707a6 0x28fc3608779037d) (w 0x151455b43a78836 0x72435a43b392a2 0xe9c30283b30d82 0x2fec2ac86c5070a)) (q (w 0x1adc20d80870d66 0x6fa0e4c56700ee 0x12a1d3c191170a 0x159c09f83b39506) (w 0x4e43cb804a876f 0x19a435885b1076e 0x1acc1d386c10d72 0xe142ac86c517f6))) (q (q (w 0xecc0a043b78ace 0x21c03b81c9076e 0x7203bc1f10ace 0x16c424d882f0406) (w 0x19a435885590d8a 0x2fec1c284650d72 0x1e5c36041c98ace 0x19a435885b10392)) (q (w 0x1e5a0e4c5670d72 0x1ae433486b10b62 0xc940d243b78ace 0xedc3608b1b123a) (w 0x7244ed8cbf0946 0x1b141c285970096 0x159c35d8bfb0ab2 0x7242b383b28393)))) (q (q (q (w 0x221c06283b48393 0xede12285970767 0x158c23280890e39 0x2adc33043e5870a) (w 0x82c15c825d0cba 0xa9c0d182d51622 0x12c2ac886f0a86 0xe142cb824512d6)) (q (w 0x24bc4af857888cf 0x32fc33088af1532 0x69c0d184891aaa 0x180423382970a86) (w 0x156402583e512d6 0x11d41c282450b2e 0xe141228bc6852f 0x1dc0e483b7052e))) (q (q (w 0x7c41e98385010e 0x122464c8adc80ef 0x152465f41c98346 0x14ac0e486d5157a) (w 0x169436741c98392 0xe1423286d908b6 0x1b4214bc5630dae 0xe9c4c183710f16)) (q (w 0x72414b86db037e 0x159c35681f1070a 0x1b7c36685630dae 0x28620e4c0770ab2) (w 0x30b419187fb037e 0xa5e472849b0d9a 0x721f2c3fd0af5 0x1b4c365866d199e))))) (q (q (q (q (w 0xa5c36d804b0416 0x1ab436b86df0392 0x159c2d8808700ee 0x7c42ac8563070a) (w 0x2fec2be8b2080ef 0x16a4637872d0226 0x1e020e4c7990ac6 0xa2c1158bfb0f2a)) (q (w 0x1bb415581130b5a 0x1c2a0e4c5630392 0x21642bd41f182da 0x158c0e48756852f) (w 0x1cc43b687c088cf 0xb8c0f38ae289a7 0x79c3e744ff91da 0x23b416f82e31a42))) (q (q (w 0x349228dc26d0ad2 0x6cc26b452b83ce 0x954295454985c6 0x15a416f82e311da) (w 0x194c5018a7a84ab 0x15e60a2852b82d2 0x12c08087170d9e 0xa2c083812c8bc7)) (q (w 0x81c2c38cdb06ae 0x21640698727058e 0x338412383f307f2 0x15241538d2103ce) (w 0x203c2f182df09ae 0x1c5c2be86cf0df6 0x8ac0b0804b0202 0x1b3c2bc82e28517)))) (q (q (q (w 0x15e4665828a8af3 0xa2e02581010e2e 0xa2c13681971961 0xa2e0258c0519a6) (w 0x200439183851325 0x97431285770912 0x9540f3859b1626 0xb7c171851b11da)) (q (w 0x301438b828b02e2 0x294c0b0804b0202 0xa2e6698cb084ab 0x1a322bcc7e305bd) (w 0x180e56085e38b72 0x15e417182151a49 0x197e3b087688c7f 0x14aa351c2c502c1))) (q (q (w 0x1c92295c14502e2 0x1d4e0b086d58b72 0xb8c20182151625 0x1d4c29587ad05be) (w 0x1b3c02582550e4e 0x1c5c6a9810084ab 0x4f212ac04b04aa 0x5bc683452b9362)) (q (w 0x1d4e58282e3028a 0x1d8612a87db0865 0xb8447e81451a0d 0xd1c3b0850f03de) (w 0x341a3b0c2550866 0x1eb4585814502d2 0x10cc3a987611626 0x35e4329475384aa))))))) (q (q (q (q (q (q (w 0x18345898a03160a 0x85410f821b0096 0x95421986cf0ea6 0x274c0b287748ea7) (w 0xc5c2194761857a 0x2b5a12ac2550ea6 0xb746a78adb0f6a 0x165c5e587328ea7)) (q (w 0x404345872f12ca 0x9542198bf90096 0x1da418b88728ed3 0x12c0cb828a8eeb) (w 0x1a2c40a8ac302e2 0x9543b483170eea 0x19e033826c8517 0xa2e12a87750516))) (q (q (w 0x1f0c45a84470865 0xa2c4f980671586 0x3d4144476984aa 0x260c55b890b15f6) (w 0xb74345859b053a 0x2b3457180690566 0x18c0d0826f0ed2 0x203c561806713e6)) (q (w 0x1a8c034c28b04aa 0xacc2f18ac881eb 0x68414e80e88513 0x64c11b826d04de) (w 0x5844f982890c06 0x86c5658a7081d3 0x1664074818b159e 0x3d40b780690b6e)))) (q (q (q (w 0x3a6145825513e6 0x3d64e7828905bd 0x9540b080e90f5a 0x1f42074c0690516) (w 0x2b7c159826f0d3a 0x1c6c37d85b51626 0xd1c323423784aa 0x10cc39387230516)) (q (w 0x266c318429d81d2 0xa7411b821b1616 0x10cc3918725073e 0x1a6034828b01d2) (w 0x86c3d68ad304d9 0x2b540f2850e81d3 0x273c10a82b50892 0xa2c21980e9046e))) (q (q (w 0x22d412a8069048a 0x12a034c25500d2 0xbc43540e991c2 0xa469942378062) (w 0x60c178888684ab 0x2b5434e828b82fe 0x12a4518429d8b2e 0x11e623c8a2e8953)) (q (w 0x312c32781490c11 0xc1618183048b37 0x21a2f1c5971ad5 0x73408c46479006) (w 0xbde18082f68233 0x1d12180c5c912e1 0x8740d7469d89f6 0x1c8e0b38956835f))))) (q (q (q (q (w 0xe9a3b4c4fb1689 0x178c14e43a782da 0x178e2aa8836853b 0x1123bac5971a85) (w 0x2b0c28d40458312 0x12be60684ae8a37 0x264a3bcc4f91089 0x30fc19147958abe)) (q (w 0x6160bb81848647 0x3282291c5630a45 0x54c1d74797980a 0x17262e4893c875f) (w 0x236a174c2e90739 0x2b34045439d89e6 0x57e0af89348117 0xb52386c4fb0e19))) (q (q (w 0x178a16ac2cb010e 0xa2404345e38b02 0x1ec60c489ca8513 0x2e7a2d1c5bf0b45) (w 0x13ec6b145bf89de 0xe762af839c8fa3 0x29ea351c4330d45 0x1e8435547d78112)) (q (w 0x5a444f47db8406 0x17f44c685fe8ffb 0x5144f287fc8fff 0x1a43ff807d0ffb) (w 0x1a8c0b8816902de 0x18742dc861a8fff 0x200e55a8a169003 0x23fa406c61900d1)))) (q (q (q (w 0x1ffc489481d8f32 0x1b7c2dc86e0906f 0x8942dc8660908b 0x273c3dc4225821a) (w 0x1ffc42bc18f083a 0xb8c28c857890cb 0x13ec40682c70a33 0x1a43ff88650096)) (q (w 0x200a441c7ff05be 0xb7a1dbcadd076e 0xedc56448038ffe 0x1eb444188030566) (w 0x1a321dbc8650ffe 0x15e21d2ca3d074a 0x80c1d282c713d2 0x5841db88fd05c6))) (q (q (w 0x13ec3d6880d0d46 0x1a43ff88650096 0xe9428c8602874b 0x12c27d87ad101a) (w 0xe9603487ff10ca 0x12c0e286c31681 0x2c142c9883719fe 0x1ffc3d686a3074a)) (q (w 0x2a7400643b790ca 0x584006c5b51536 0x1a8c1d28b050c06 0x5863ff87ad10ca) (w 0x5845868113076d 0x1a8c1d28b051432 0x267c43287ff0f5a 0xc1a0b0c7ff074a)))))) (q (q (q (q (q (w 0x584034868d1892 0xede3ff8cde874b 0xe7c08585e30cc1 0x35c44a8a0f0286) (w 0x9b4138804b0456 0xb7c2a482b70a86 0x28f41db83a511da 0xe960b0880d0ffe)) (q (w 0x104c206810716d9 0x53c3f08606876f 0x27fa2f1c0db1a5e 0x18f431488038ab2) (w 0x178e27d85e30c82 0xc64168889308b1 0x16ca41bc491120e 0x20dc62187b30f32))) (q (q (w 0x6ec0dc84d904e2 0x178c17184d70a92 0x584351880d0ffe 0x12c03484fb074a) (w 0x8402d808e89b3 0xdac1b889a1014e 0xb840f6881f066a 0x2d9c18340218426)) (q (w 0x16d40b08069160a 0x1ffc26c88ed0d46 0x20343ff8518860f 0x16ca26cc06909f6) (w 0x13ec3d981611886 0x146603483a50096 0x3b22f1c559104d 0x10942f184651092)))) (q (q (q (w 0x1f2468d8113055a 0x58462185190f32 0xc1c1d2804b0f66 0x1ecc02584fb19fa) (w 0xe940b080691886 0x5844bf85b281db 0x2eec5f5806909f6 0x146608e85b2860f)) (q (w 0x5843f484fb12fe 0x178e03480ed074a 0x2dc2413c0ed0239 0x17043c64837901a) (w 0x20dc330865d0c9a 0x1a427d83a502c2 0x35c66845c1904e 0x17fc085878d8286))) (q (q (w 0x58440687ff0b82 0x8426c8cbe8b83 0x1a454e84fb101a 0x17043ff88ed0b6a) (w 0x8602583070bc6 0x20343ff8c610f19 0xc1e07683a502c2 0xc1c4768b670d19)) (q (w 0x1a8c0768021160a 0x860b088730ffe 0x80c2bc89e90095 0x8456182e30f72) (w 0x253a076c1210b56 0x15f432180ed028a 0x16ec2e380210e6e 0x5860c3802081db))))) (q (q (q (q (w 0x311a076c80d01d9 0x5c430b807d028a 0x3b40908bf900d2 0x2242d581fe81db) (w 0x1ee42bc81970096 0x3b456182e30406 0x3b601080690242 0x61e33185bb0cb9)) (q (w 0x6cc0b08bf9160a 0xc1e07682e30d4a 0xc1c07681690cc5 0x2fe21d2cbf90b76) (w 0xc1c1d2865d02d2 0x109c3ab430781da 0x1d421d2c5bb0c3a 0xe9430b85e7153e))) (q (q (w 0x12c2938923074b 0x9b403481bb0aea 0x5a428d82e3086a 0x3b40c38b0514d2) (w 0x84183806717f2 0xc1c3528160860f 0x2fe40c38169160a 0x20340ff40ed81da)) (q (w 0x65c31283730096 0xb7c0f381610af2 0x1a401082e30406 0x13662918750860f) (w 0x18e44ff814f0391 0x15f429187570c26 0x1a427d802107be 0x248c26c804b11da)))) (q (q (q (w 0x9b40dd85750a4e 0x6cc13880d70f6a 0xc1c67083df05c6 0x1b5a0e4c0690042) (w 0x13640e48607084e 0x15d406b85271246 0x12c1ef826d04e2 0x33840d987b50376)) (q (w 0x2b0c171830711da 0x14aa0e4c02100d2 0x42630e8109055a 0xc1e0e48b3d00d1) (w 0x8340a2870d0095 0x83603481c9060e 0x8342ff81090c0d 0x5a40b881450f66))) (q (q (w 0x13ec4f441098392 0x424033804b1406 0x1a40e481710042 0xb741598160841b) (w 0x80c10643078cca 0x42403381a3060e 0x1d4c010420d8042 0x22d226cc20d0212)) (q (w 0x24840db857b088e 0x136416c82b3060e 0x7240848067041a 0x1db44fa41098042) (w 0x158c4ff41c98c1e 0x62449086870da2 0x1cc403484fb031e 0x12c080872d0e6e)))))))) (q (q (q (q (q (q (w 0x83601080ed0212 0x15a448087cf13ed 0x33c416342d98042 0xb8c45a81450da2) (w 0x6cc490843305ba 0x1a410682d90316 0x42402581010042 0x146c599420d81da)) (q (w 0x27b40738a05028a 0x834136827101ae 0x40437f802100d2 0x83608480ed0096) (w 0x305c30781650a35 0x10cc53487890e5e 0x1b4447b86550ec2 0x1a413680670456))) (q (q (w 0x40439b87310042 0xb1e08480ed0096 0x90c368838513fd 0x1cc403484fb048e) (w 0x3b402581010e6e 0xaf427f42438212 0x5140a382df0caa 0x504010856913e2)) (q (w 0x39431980890526 0x19ec121826f01ae 0x8341638197034e 0x1a402581010e62) (w 0x1b42106c10901da 0x1e22121c7370b0e 0x1b743f482938866 0x2c7c49942d98212)))) (q (q (q (w 0x13fe03e835a89b3 0x424398860f0e5a 0x3b43fa457980d2 0x2d7a16cc2d90ef6) (w 0x28b43bd82d90f12 0x30ac034807d0af2 0x15e409d80ed0af2 0x134a09dc1090866)) (q (w 0x3b402581011406 0x4ec03381970212 0x2d9443e413b8042 0x12c0d6818b1242) (w 0x19c106800300d2 0x59408b42d98042 0x84138851b01ae 0x62441f41178da2))) (q (q (w 0x45c0d688f10316 0x4ec16c804b0202 0x834001810901da 0x59600188f08277) (w 0x1cc430784270e59 0x59428d804b0202 0x1a409d814505c6 0x83408480ed0042)) (q (w 0x146c0a281168277 0x72208bc02100ce 0x1cc403484fb032e 0x3b4163804b0202) (w 0x2d4403441658212 0x726163804b032e 0x80c17181450fad 0x195436880690392))))) (q (q (q (q (w 0xc0d181651556 0x15a44f8820d0016 0xb1c02581010042 0x3b607681090276) (w 0xc1c084c203169d 0x68c02584fb01da 0x1a409d82c7032e 0x2d44101882e81db)) (q (w 0x1a2c0d080690736 0x27cc03381970866 0x842b489f101da 0x2f942fc413b8096) (w 0xb7407687890116 0x20c43af408b8042 0x1c5437080890116 0x596034813b0866))) (q (q (w 0x72636880891061 0x1cba080c5bd0201 0x59408080690392 0x22a0e4c13b032e) (w 0x59408081c90dfe 0x1a20b2c1970866 0x4ec3688145175e 0x65c08481648393)) (q (w 0x2da2084c06909f6 0x2adc1bf87570112 0x16dc0458807043e 0x9c405e80690866) (w 0x40438a810904da 0x22e01080ed0276 0x348416e80890fb5 0x4043af86e100d2)))) (q (q (q (w 0x85410d87ce817b 0x59607680210ad2 0x59416e82a71a45 0x22c3af80bd02cb) (w 0x8ac09d81010dc2 0x592045c10904da 0x4ec368826d0456 0xb7205ec08b0212)) (q (w 0x1b4405e8d210a7e 0x45c307807f0276 0x2f6034808b0212 0x1e246bb81c90c7d) (w 0x10cc04580bd0e5e 0x15a4084826d01da 0x244a045c04b0042 0x100c0b040bd82e2))) (q (q (w 0xb7c3d682e303ce 0x1a2080c0ed0042 0x404025814516ca 0x12c27d8a03183e) (w 0x22c05e80690406 0x2a84025406981da 0x5a40a280bd0afa 0x84076808b0202)) (q (w 0x27c44f980628213 0x42401080ed0ad2 0x15ec227851080c7 0x1a4045810101da) (w 0xb4076839b0042 0x84031826f04da 0x4b45c186cc8043 0xff4225885901a6)))))) (q (q (q (q (q (w 0x6440c7844f07e6 0x1a6691870680c7 0x151450888690d9a 0x18c2bb8807149e) (w 0xa9c0c883870f66 0x8ac0f681e117ca 0xb0c0f781e70a1e 0x18c403896480c7)) (q (w 0x63c23f804b048e 0x845f281891202 0x47c02b80448117 0x24dc1ca83bd025a) (w 0x1ddc0f681e70612 0x1b22022c38b0322 0x1143d186ef1a46 0x1161538021028a))) (q (q (w 0xa42076c43d0da1 0x1e2402280ed087a 0x8ac15380870866 0x7bc0f3850f06e2) (w 0x12c12380630586 0x624480818f08fe 0x15dc1ef802117ca 0x1a2022c4a50116)) (q (w 0xbcc17786cd0996 0x784153804b008a 0x2f940c489010456 0x2d7c4b9404583de) (w 0xe4c27885151406 0x16dc1978433070e 0x1a1c14a81ad08d2 0x143c1b8804500ce)))) (q (q (q (w 0x6440c78021010e 0x240411581ef03ce 0x14342528be50312 0x183a022c1ef03ce) (w 0x18e397871709b2 0x1a62b184670dad 0x142a045c4e701d5 0x136c3d5850f1956)) (q (w 0x4bc3ec40ed869e 0x211c1264101828a 0x30ca084c5b5138e 0x14409a411798c2) (w 0x4ba028c11f0236 0x2ebc370411b9922 0x44c367413b8e4e 0x5965d786da82c3))) (q (q (w 0x16d41ae8351098d 0x7be423811e8393 0x4060a280510201 0x154a106cd650de9) (w 0x2c3c36442918776 0x34ba14ac6e50c12 0x1c82161c27101ae 0x106c393416582ca)) (q (w 0xb660448720858f 0x1fc432682b10dc1 0x146028812e8563 0xc1e39284f70ea9) (w 0xcbe5998a891605 0xd462638479099d 0x1164263834d01d5 0xe2e606858a86ff))))) (q (q (q (q (w 0x1a5a1cdc0e30d79 0x28021dec3b90eee 0x112e1a884038a8e 0xf5c5038a3b0735) (w 0x148c37243d787b2 0xe3c17a444f8dda 0x10a425442f5974a 0xec1c9897b0de6)) (q (w 0x12a62da8a4488ff 0xef624d83bd1305 0xfb2263c4f70c61 0x44c326405b80b6) (w 0x52432d44cf8216 0xaa437244d38c2a 0xff44c142a98ca6 0x139e0a586e289b3))) (q (q (w 0x194228aca470de5 0x214c02544e789ce 0x4f40718a768a37 0x15e622d88668a7f) (w 0x11622bec30b0d39 0x272424845c186e2 0x16cc5b48b808b8f 0x178e043807d0702)) (q (w 0x1b6c3788cef0c2d 0x1abc0aa86048bf3 0x342798b0c8c7f 0x55400e464d9626) (w 0x1c24043876f0c2e 0x195637886830e7e 0x18aa28ac5150c79 0xc62332c6e51806)))) (q (q (w 0x38c60e4237846e 0x197233dc089140a 0x145430b46838296 0x149c08445158e16) (w 0x104a084c29f13ba 0x2242c783390a5a 0x14b655486e4853f 0x7b60f681e315a9)) (q (w 0x16a4189819f090d 0x22400e419f8b56 0x1d1c2d885a90096 0x1e7c01086f50e1e) (w 0x189c5590d12 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1058468520059568296),(8,1026919682631073939),(10,657604719695413264),(14,21269879245223013181600171728495181838),(15,30226244899195719585644567),(16,1581239),(18,900812295659192457),(25,1121528813466951794),(31,7822338328240803946633),(34,1121528811051475117),(35,70924406243350),(37,46),(40,66497856892333821558685842),(44,1126029114626662539),(45,14832722063),(49,8634085111984821108816),(51,136901748514982),(52,126456320417824),(59,864759855918301216),(60,9187564043773922377900),(67,1572993),(69,9224453029973129265324),(70,8855274888140710928435),(74,1099011914909606109),(76,133602945179798),(79,66498631664601462463430801),(82,579418809022202038576040984712),(94,132506252222609),(97,14228807835),(98,14161469587),(99,7718240326),(101,8117409665079062012051),(104,1121529911972421813),(106,65289816489413132611166344),(116,70373106745361),(117,1126029664987136204),(118,75566756115029123348930740),(122,74962293016048080530964609),(123,9224218816400467427350),(128,544751652661722347974299893793),(132,41543344660341407400189647196272361642),(139,128655343714396),(140,1085496717980688557),(141,544751652587908354480348020884),(142,16644014199),(149,56825306493165181198278796),(157,102262903267360),(173,531481386382123030),(174,75264524556531677361873069),(175,4624946521289839957597139598680200),(176,12482887707),(178,1080966172666880032),(181,1117015865373171770),(182,136905372786883),(185,74961702850853658038632600),(190,100065758937102),(191,873792345753075846),(192,873796743799586950),(193,124804368777350),(194,262473513392659557448776220682),(195,131951865372700),(202,107214464712872),(207,581020983356743687),(208,8412557571358731853959),(210,1094503917638443208),(212,100066833784966),(213,1116998272919207993),(214,126455112851590),(215,8892371075658583056529),(218,15436406921),(223,1121528813870252205),(227,2170465435547780508135207559380998),(228,1058470172212961421),(229,69518547821607545739591696),(233,102266125508746),(234,128654404575370),(235,128655344099466),(237,1089941486756053039),(238,1094504467595583690),(246,1094477526070567053),(247,9224430507024505331858),(248,136904701403248),(250,562985691509022752),(258,117269494144196338226946082),(259,8412728729037172129949),(262,1117015865776078881),(263,170161456641856318416019719584051330777122),(264,4612194960923368357905),(272,9224430507025579327626),(274,1116978478152376347),(275,131954281685136),(276,4058639506978097152017),(281,8855495625551522644155),(282,50845506442066525737877566898722750482),(283,1094484673970004151),(284,100617461899411),(286,9224218816401206624403),(287,1094498969231777973),(289,123157785567328),(293,837769598330101906),(294,56826413423925238221193362),(295,1103514962096447634),(297,576527279267119136),(298,1094477526070321287),(301,121508719665298),(304,9002857884217955819673),(316,1116998272918601785),(318,6604479378817808539670),(324,9150436343705391923329),(325,73449143448125039587704966),(327,3691225113),(328,136355885293748),(329,16309379296),(330,864793392700719136),(331,9187523509180333392066),(333,75566793013024718954381484),(334,8965964399369407094918),(335,495454788184825882),(338,68916999808162835327156380),(340,864776895597092923),(343,563016478237302816),(344,102265050898493),(353,837770147145310240),(354,16644833409),(355,6510321742),(356,75564948117910726198395034),(360,8154433764212744593544),(362,35738154827808),(363,43433863626774),(364,131948911910927),(372,284756435243629658348332335110),(373,32040297801453765893636102),(378,616563056637872149712663191697),(379,1121528813467541680),(384,508942496047685664),(386,1085496718383653069),(387,136354877866095),(393,1116958133831729184),(394,136905372737737),(395,131956496654414),(396,13423403142),(399,7301964598591474088643648282755110),(400,75566719230552023475134634),(401,127558852821201),(402,1094503917571219657),(404,16711819465),(407,1008912431550955553),(415,15705284811),(416,13691871370),(417,15705137290),(419,1085491218207842461),(423,1126029114627170474),(424,9224430507025579278504),(429,508963388043436046),(432,1126034063570518228),(434,4501537023826438864918),(435,4353931549337905709071),(441,136904834932815),(444,1818747),(447,619041354937035052439700111520),(450,1982583),(453,72846082666528056580219033),(456,1085494517279621265),(461,126456051843095),(462,576529479498555471),(465,133049497895022),(466,594280737995217065987466190895),(467,9187573055923462873261),(468,14228807826),(469,16242073746),(471,70376663818265),(473,9224466535821591634098),(474,1126033512673460370),(475,56825417187133273766772810),(478,75264524642111067210186946),(480,465519862336850895076083253388),(482,614091407615175588478832771220),(484,576527830432489519),(485,127005875183751),(489,68727462952989),(490,616562149832799962598647005329),(491,1035927977772908626),(498,136904768757913),(499,126454307151900),(500,1085496168560591049),(502,14832722058),(503,132506990485680),(504,534850550014494001255939178630),(507,119305669599254),(511,136904701452441),(512,1085495066498539680),(513,1126036812349587637),(514,85767141990433),(526,1085473624679514269),(528,544757697290793403921059741836),(531,508963388043681809),(534,15034196124),(535,1099011913835569335),(536,648574976559538223),(539,1004405532851937419),(549,75567051298966948011393192),(550,4759723890162497151001),(551,1035933473317584918),(559,194620672491619),(560,194621209362531),(561,194621209395299),(563,126451823632416),(564,16242229475),(565,16242262243),(567,43435071758361),(568,4722929499901061275740),(572,130304208887976),(575,40047618319541880326771391138073092241),(576,9039990087337163497666),(577,1004405533187612826),(578,563008782595481629),(581,136355079839911),(583,8321761305),(587,544997684231815238),(588,74962366992199753001500882),(596,9261387045019233525913),(598,1080992019110232232),(599,9150670557827942711496),(600,1117024664621293736),(602,3691249678),(603,38690238395622302668906522),(605,8966122025356365095050),(606,4612194984014454939695),(607,127008761258150),(608,102265050628110),(611,83570333638680),(615,12483526683),(617,1053928084376207393),(618,876498424405501562999670620242),(619,1080970024716599440),(620,1121528813870391449),(625,131957302050988),(626,127558852821192),(627,107215269888033),(629,14027415690),(632,15705358447),(639,62129319829521),(650,4868342873544509910743296294191120),(652,1116963084654559342),(653,1917039),(657,56630755057686),(661,6752057803121543610394),(662,105563317452833),(664,1094498969231794357),(666,75566756115031872128164049),(671,100065222066202),(672,531487984861175830),(673,133603213631654),(676,1080970024649490576),(678,136355885498580),(679,1044962120431968425),(680,134706416484532),(681,136355885252788),(683,136355684073591),(685,136355683680375),(690,517946396499173401),(693,68172875300886),(695,563016481592770585),(697,1121530462735163553),(700,124802287755319),(702,109406776320047),(705,563014832191529039),(708,15704481907),(709,72846193360510994301034649),(717,105563586428961),(721,563009333223759931),(722,563012083009732687),(735,864753254016565286),(736,1013430876934242385),(737,1121528813870399688),(738,1035935123860226127),(739,1044962120566096015),(740,62126769537056),(741,5050916748228279694518374927654944),(742,14351864145614343323654),(743,8855491103256975245371),(744,14942159955973048975366),(745,819754099772031030),(746,16711876725),(747,14499591230488700059682),(748,100067169329286),(749,1035908187906162790),(750,1080994216724144288),(751,1044962122311057576),(753,569510453373336710959755550737),(754,1085496168560730313),(755,8855157802246981025873),(756,1121528814205984976),(757,15052993570294320398402),(758,702641815480746012),(762,1085496716772614289),(763,1058458625931436205),(764,8855301948773285888079),(765,1053922586415644778),(768,15705358563),(769,1116991675178483841),(780,647183),(785,810742502202212376),(786,136904768463029),(790,3758546982),(799,864791193677381665),(803,1121528813467213953),(806,1004401684494221423),(810,72542633375181981325058062),(811,125904550895649),(815,133056007512178),(818,864774695634198560),(819,563014832325795950),(821,819735405792378934),(823,837749804301860922),(825,864771402066083904),(826,68725987016736),(828,842259452384034894),(829,819740899390382112),(831,10469924942),(832,105561304514670),(833,1080949679992610849),(834,70376663900239),(835,1094501165839081640),(837,15772401851),(838,98967590600828),(840,75264561576132710451806408),(844,1094497319091937461),(845,136905439895721),(847,4353949547791886106646),(848,1121528813870399705),(850,11611144321),(852,614091710584585833374241325254),(865,851247403742085146),(874,136348099911758),(878,16241868923),(889,564568668108990981562980049041),(896,1876079),(913,8301958157414907936913),(917,1008905284121591904),(930,495439944778039343),(932,10470252679),(941,79167991529494),(947,66498779342142890883367052),(948,43435675926575),(951,1080969473349263407),(952,1126034609567867034),(953,131956831281254),(954,73449401725068868234485894),(955,1026942225639678146),(956,463901001343385614),(957,16108011631),(958,495422350444281873),(959,463924642990972975),(960,3959685142),(961,67404514327510250640834585),(962,123157785346075),(963,1094503917638443206),(964,16309379294),(965,119303521828929),(967,137454793089219),(968,74962256293719262832951494),(969,1126003273486385179),(970,8590876782),(971,1080969473349247018),(972,16644882551),(973,3959685134),(974,495454788252196878),(975,16644489335),(976,481917598943272974),(978,8965991420966902775942),(979,109962371203209),(980,30238717452302),(981,1126029664987136209),(982,132504104542368),(983,8892344075504450085024),(984,1121528811387101353),(985,1523835),(987,80273610948732),(988,869296994744795292),(989,136351656632398),(990,105565331054656),(991,12214829175),(992,508933149326360590),(993,1121529912374952103),(994,563016481593065532),(995,14315123807345938333762),(996,136351925067834),(997,1013429225385042039),(998,131954281144384),(1000,72542633375163836296192038),(1001,1117025761380720704),(1002,133053792837696),(1004,105563586494497),(1006,1121523865665396945),(1007,131955691233424),(1008,3959603214),(1009,103916131229862),(1010,8892389092256384262289),(1011,131951596937240),(1012,15704998011),(1013,9224453029973129404618),(1014,16644874359),(1015,133056342835283),(1017,1040456870329155752),(1019,12885811264),(1020,15503745190),(1021,136905506881717),(1022,1013416029835616270),(1024,136349106577424),(1025,563016481458995259),(1026,8892267492867153510545),(1028,1035913683047768091),(1029,1035930179346415643),(1031,2040037),(1032,102816619372691),(1033,85770228736025),(1034,16108044399),(1035,70376462598251),(1036,1053965465556877359),(1037,128657893744736),(1038,1117024664419303546),(1039,1126029113016426669),(1040,131957301846188),(1041,495452589161791502),(1042,4501487472134567878682),(1044,517946946456313882),(1045,4612222008912633413674),(1046,11812470913),(1047,1085496168627437740),(1049,1040455772025569414),(1050,4722929496602458939421),(1052,3959873568),(1053,100060792881181),(1054,15435948110),(1056,85772108693537),(1057,1117021362931564587),(1058,136351925149754),(1059,1126029114626760843),(1061,463901001410535438),(1062,508960090113040416),(1063,136355683147854),(1064,131951059542065),(1065,15704383535),(1066,9187573055923462873301),(1067,132504104575136),(1068,9187505493132019597506),(1069,8412692695292619317442),(1070,75264524556531677361733805),(1071,576525631207882811),(1072,63779392413751),(1073,136903694622889),(1075,63228495749175),(1076,8892357587952331268290),(1077,1094477526070509718),(1078,1013431976446238880),(1079,1094477526070542490),(1080,1004408832326475930),(1082,4353895502396998934550),(1083,4353927045738278764551),(1084,134702456807590),(1085,14564253830),(1086,133603213631638),(1087,1126033512673812693),(1088,100065222246415),(1090,2147696665),(1092,563017027993165874),(1093,128658296504431),(1094,58337017233059922631131160),(1095,63228093095965),(1096,247613398214211335395356065798),(1097,127007620407462),(1098,85771571658799),(1099,544971293066723360),(1101,549504033309073455),(1102,1085497268139204777),(1104,62125561430033),(1105,106115489833113),(1107,30226207992195121533763590),(1108,8412728726838417309849),(1109,909391),(1112,43432856993809),(1114,16309272763),(1115,596756016009306079610210091161),(1116,515043509127709532471063355532),(1117,68917073752772812697968785),(1118,1117027411990945952),(1119,6174687291),(1120,1049465722005545138),(1121,5071166969580030378195209380135065),(1122,9224489063168194805970),(1123,1080962878159519873),(1124,531481386784800847),(1125,136355885252797),(1126,8389550109),(1127,122608499925145),(1128,8966180598543021744322),(1130,43432856961041),(1131,5906153527),(1132,15436046438),(1133,70377133752430),(1134,106115422724249),(1135,1121523863920238758),(1137,596756016009306079611418329248),(1139,576529479901233255),(1140,70376932360295),(1141,596755109204256393999374745760),(1142,106114214789265),(1143,1085496718383251629),(1145,58830784954447),(1146,576529479699906619),(1147,68723436568605),(1148,549504033510809698),(1149,1013431976244936864),(1150,123708011675801),(1151,1080990362997047414),(1152,126456119574696),(1153,1121515066753458342),(1154,1085481872359006368),(1156,1085497268072095913),(1157,1085496168560664777),(1158,601709891712718831633801912454),(1159,43432387198993),(1160,9187568541327712329888),(1161,132504104468625),(1162,1085497816351514784),(1163,864774695634083857),(1164,1080992019110232231),(1165,1116998271174115361),(1166,136904701575337),(1167,1121530463808970968),(1171,1094478076094898330),(1172,63228831531087),(1173,1116963084520243278),(1174,1116992771736944750),(1175,9224493566766748197045),(1176,864774701003046945),(1179,9187505488733100589209),(1180,1013432526269063356),(1181,576529478290374688),(1184,126458870489184),(1185,1094477525197996179),(1186,9224241334399142174874),(1187,127005875314838),(1188,136905372664009),(1189,1094503917571096746),(1190,12282380423),(1192,9187564032778806075537),(1194,70376932360247),(1196,128649974784093),(1197,8389279773),(1198,3959685145),(1200,7121163848868560158734),(1201,66497229585940075653529739),(1203,616567288468599684212614488240),(1204,50583038287901),(1206,9224425981983864340618),(1207,562985691509030944),(1209,1089999768119787570),(1210,12012945463),(1211,127005875159175),(1212,13087285345),(1214,9187573055923462799573),(1215,16644964481),(1216,2028448958170856148560897942634506),(1217,136905372786904),(1218,136905506881749),(1219,68726658031645),(1220,15436054639),(1222,237593),(1223,12214722614),(1224,4362289177),(1227,4612194984015730008111),(1228,7718240278),(1230,75566792796825545340256426),(1231,106115422748829),(1232,7674696810111240904840),(1234,136903694917813),(1235,8966198612941531087050),(1236,576527830432489551),(1237,8228090130622240235674),(1238,131953610055734),(1239,134706416484541),(1241,1126033512673779925),(1242,247613398214211334845600251910),(1243,30226244899195719585644562),(1244,7718240281),(1245,9150679563924799938729),(1246,128655075237994),(1247,1121528813870399654),(1248,1094503917571219669),(1249,14564352146),(1250,616566986015765833424005963970),(1251,1058470172212674698),(1254,8855495625552797769900),(1255,1085473625619144864),(1256,1085492319867273425),(1257,106115020095645),(1258,8117414157133615882380),(1259,7121294492848293650486),(1260,70427603630808318149271692),(1261,1121529913046163637),(1263,999899180485656630),(1264,75263934283225015423197216),(1265,58830046748698),(1266,2147721230),(1267,68727597850734),(1271,75566829861463123251609746),(1273,132504104689837),(1277,63228093333537),(1278,1121528814205796553),(1281,9664061455),(1282,43433863675926),(1283,5906251831),(1284,123158188392481),(1285,531454995955236889),(1286,102265051004955),(1288,9224457533572756381866),(1289,122608499826841),(1290,105557411618831),(1292,837768498281513018),(1294,864790096045736000),(1295,4353927053985891082278),(1296,9224425981982253596723),(1297,127008760971398),(1298,1094503917571063974),(1299,1126033512673271955),(1300,1094503917638443174),(1301,14832787602),(1304,72846340947976033335263408),(1306,1103488024061411484),(1307,8302034751048058667164),(1310,106115422920864),(1312,14832705692),(1313,8375371309099063795754),(1315,8412728724089973784721),(1316,576527830432440367),(1317,136349106495504),(1318,2393571947837926446999459531407366),(1320,1035907086582145039),(1321,16107184206),(1322,133606770761839),(1324,8892357580805304238225),(1325,9261369030620455633052),(1326,116562394153159),(1327,6862999541770311876754),(1328,136904701575369),(1330,1053965468308422745),(1331,123708011520145),(1333,128654740119690),(1334,1085491219280551951),(1335,1121530463943221474),(1337,9187564044872226013353),(1338,8892199938323725557814),(1340,1080963972637270070),(1341,32437740740622),(1342,7121262966551994310710),(1343,900812294585450633),(1344,7969808679346547925128),(1345,100059182391311),(1346,10133651470),(1347,131953878499355),(1348,106115020071065),(1349,106114214731921),(1350,1121528814071316649),(1351,68727396507755),(1352,4612235521361185701980),(1353,549504033309335631),(1354,58829241442318),(1355,9224489063168194543794),(1358,16779141349),(1361,1008908577555087382),(1362,15436054599),(1368,8966180598543021457585),(1369,1103480874954039442),(1371,136905574195431),(1372,67077927419930),(1373,123708011552925),(1375,576527830231138359),(1378,1085496168627699853),(1379,5301862422),(1388,564568668182777957857818312857),(1390,124806650757288),(1391,8412557571359201657000),(1392,1026919682631073959),(1395,1090003059340124272),(1397,9150675031733708955702),(1399,619038935314314707081465405594),(1401,109413689245831),(1402,133603213631623),(1404,66528171204630),(1405,9187491977930661314694),(1408,136905439903924),(1409,123155772473377),(1411,66801121396440150633087129),(1412,8302034751046783672473),(1413,123708011577497),(1414,1053941280395296874),(1415,43434668982289),(1417,98967590600782),(1419,4243233079294842822703),(1421,9187564044875917443254),(1422,495422350444249105),(1425,58830046748731),(1426,8633913996085943459883),(1427,1035926881885814886),(1428,544755279439118145865691332752),(1431,12215058455),(1432,8633895942106760265742),(1433,123155504037921),(1434,58337017233056073467568161),(1435,4058747597217511890961),(1437,8121114649),(1441,13087752347),(1443,56630151036975),(1445,8966176069101918019757),(1449,43434669105174),(1451,123158188490785),(1452,481928594797756463),(1453,25840670916625),(1454,16711983320),(1455,8634112114888874254350),(1456,1035911484024561697),(1457,137455598461123),(1459,106114483200145),(1460,56630218186766),(1461,8744693534779314937998),(1463,25840670949393),(1465,100616455266439),(1466,837770148085809267),(1468,563014832191529019),(1469,8560329705972183736487),(1470,72846488431801645016768544),(1471,136905574064281),(1475,1080966173405634672),(1478,1053965470590263392),(1481,564568668109027014758045581457),(1482,616566985757479887895810031776),(1483,66498926925102680015872140),(1484,68917073752787108832157841),(1486,4612194960923368480800),(1488,12953321533),(1489,123708011577489),(1490,616563056637872157411526312093),(1491,14942159963120948363279),(1492,851243555451494426),(1493,1126029113016328365),(1494,837749804301860987),(1495,43434669105184),(1497,105565599522880),(1498,5050916747325275241643025536123037),(1499,66801121247810366739685512),(1501,16644980855),(1503,123158187851809),(1504,68727597703200),(1505,67404698835511979269128346),(1506,100066028126240),(1508,1067475719784079514),(1509,70376462573615),(1510,100617259581466),(1511,1094477526069411866),(1512,1121528812326625449),(1513,1035933474257379361),(1514,909419),(1515,14563565623),(1517,7084207325725359611937),(1519,85767141990461),(1520,864793391291703329),(1521,614088988508734372705903009818),(1522,1121528813870096557),(1523,43434400669728),(1525,1982587),(1526,105557411495958),(1528,100060792881166),(1529,15435948079),(1532,16107962497),(1533,15436529783),(1534,1049461873043996824),(1535,126456320352314),(1537,43433863675929),(1538,16107036719),(1541,64878971609138),(1543,1026921332435419304),(1545,725148263845945392),(1548,131951865233435),(1551,6752183931398162604046),(1552,102262903144462),(1553,576514084791869472),(1554,837748697675776016),(1555,864791188308713504),(1556,6752003753328140017678),(1559,1080980472493310064),(1560,1126033510593151158),(1562,864726316787032096),(1563,864793387331870752),(1564,9664684048),(1565,648588723005276176),(1566,1094501715594895529),(1567,15571148995),(1568,136905372786777),(1573,85771571175457),(1574,8966122025356365111451),(1576,133049497862254),(1577,79173159346191),(1580,1103507265045233832),(1581,1053947873035296801),(1582,12483518599),(1583,102266795638811),(1584,12483264539),(1586,75264524628593670654361794),(1587,136905372663977),(1588,534850549461091679044518412422),(1589,873798942822842502),(1590,7969817691493806317718),(1591,576529478290202656),(1592,1007694),(1593,1085494517749383337),(1594,136355683164238),(1595,15503745206),(1596,14563565590),(1597,1053965470992777249),(1599,73148240181321486027882666),(1600,4612235521361185693788),(1601,1917051),(1602,16107135088),(1604,123158188458017),(1605,7969952794534623781000),(1607,16242229367),(1609,8707921672963121193146),(1610,1121529914053157045),(1611,1121528813870252141),(1612,136905507012789),(1613,614091710584585833374241366214),(1614,7718240311),(1615,3959873550),(1617,107215268880409),(1618,9187573055923462799541),(1619,864793391291850816),(1620,1026919682966642856),(1622,126456051982451),(1623,837755299107913761),(1626,837748700762988576),(1627,8892353066758370107560),(1628,1040455771689918624),(1629,85771571437601),(1631,9224466536920633409704),(1632,128655746261056),(1633,12214452247),(1634,43433863675930),(1635,70729023284795964448178190),(1636,126456723005504),(1638,132504104411281),(1639,102258474082319),(1644,69519949891228745597059086),(1647,106115422855328),(1648,1121515067424448672),(1650,873798944970449034),(1651,71032620019514982956073116),(1652,1053928081825652768),(1653,1035927980323160096),(1654,869297544030847121),(1655,43435071856657),(1657,105562780581921),(1658,5302083616),(1659,102266796204086),(1660,85772108308513),(1663,810742502202146832),(1664,1094503917571096749),(1665,6862837345655286136854),(1666,25840670941201),(1667,837755302799065120),(1668,7674624737121623998570),(1669,15504023734),(1670,1053949521363066906),(1671,106114214764689),(1672,105563586265121),(1673,128651451351150),(1675,85772108152865),(1676,15436054647),(1677,136349911801884),(1678,1116992773616238712),(1679,136355548946544),(1684,132504104444049),(1686,102259816136726),(1687,102257735761942),(1688,1053944574499880982),(1691,8486322008206566809616),(1692,563012082338488352),(1693,1117025764601888878),(1694,9187564044875917402320),(1698,1008911882129981473),(1700,1053944575707963435),(1702,12483256398),(1704,1085496168560468137),(1705,15033442382),(1706,1022419930287661190),(1710,68916999808162835058630795),(1711,10402136078),(1712,43435071586321),(1714,1117015860943790113),(1715,1008906376451637281),(1719,72846082666532452075839521),(1720,136355146301551),(1721,15704490095),(1722,133049564938337)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576592 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32da243c15516dd 0x117436b458f9aa2 0x23a437646978db2 0x13e4025469d810e) (w 0x1c2653d864e8d47 0x10c2386c37116d1 0x182437886ed0702 0x10c40aa8cd88863)) (q (w 0x40c18b80e71406 0xcac19884a1174a 0x11dc004876f0b36 0x55430b43319412) (w 0x16cc2b38b308863 0x7f40e084cd1906 0x10c621886f08e1f 0x1f04387819716e5))) (q (q (w 0x13ac1cb8c0506aa 0x12a422c83711406 0x240018145040e 0xff419883fd08ee) (w 0x28242cd8145010e 0x245a198c4310ede 0x1bac37186090b16 0x182c308858a8953)) (q (w 0x12a40a881550bfa 0x13ae1cf88be8953 0xc964e083250611 0x94e04382530de9) (w 0x1846104807b0039 0x1842052ca6b0149 0x184c381867d0e72 0x11b447c87428e07)))) (q (q (q (w 0x185a236cbeb08e6 0x26e4320473f80f6 0x1d1e0a886408e87 0xca42bb83c30611) (w 0x2a1c4c8863c8ea7 0x190c63088848ec3 0xece12283b28edb 0x1d7a3c6c5850c85)) (q (w 0x195c37547a38b7a 0x19cc0a585ec8caf 0x21c68d85b28dd7 0x13b41658d110b0a) (w 0x194c1df85770cba 0x19440a28b99146e 0x35bc62587d90cae 0x168a3dac2cb16ae))) (q (q (w 0x14064b7843b0a02 0x168e33085550ccd 0x1322324c4ef0c91 0x19242d143218642) (w 0x11e1cf80468993 0x168e5708add137d 0x42242c4850bfd 0x1352008c2bd057e)) (q (w 0x174444885ef0a7a 0xed226ac33b0672 0x16f449d453d8476 0x198606c8b5a8c93) (w 0x76e3538beb03b5 0x76c6ba865f0e65 0x197e475845483b7 0x43c09e80af0825))))) (q (q (q (q (w 0x199e2cc899c815f 0xd961d080df06c9 0x21341be83cd06d9 0xf360dd854e8743) (w 0x1a4a2a7c16f15b1 0x20ac5bc46938042 0x19042dc86428d4f 0x1f0610485fc8e67)) (q (w 0x1f3e313884b0c71 0x1f1a3ebca2503b5 0x18ca20bc4170832 0x131c31c441982b2) (w 0x1f1e41481da898f 0x22323c4c78903b5 0x1cd23edcd0f16ce 0x1b023f8c61b02ae))) (q (q (w 0x1ab23fac63d01ba 0x1ffe2b389bd038a 0x21c01985131221 0x1e8c397864707fa) (w 0x21a44d28b0c900f 0x114c22c88cf0f62 0x191c04383fd100e 0x1cf438387a30e5e)) (q (w 0x1d3c0ce8a0a8e7b 0x11ac39e8b1b0c76 0x16a40198513045e 0x1cbc04380210d7e) (w 0x352239ec7590f46 0x1b6439e88430b72 0x273c51e8b0c8e7b 0x16e43ae86470f5a)))) (q (q (q (w 0x21c3ac873d0ebe 0x1d7a39ec7a30e5e 0x352239ec73d0b76 0x1cf40e286d10b7a) (w 0x1c542dc87108f63 0x64c0c68602900f 0x209e06e8998901b 0x1e72414ca3d010d)) (q (w 0x16ec30e807f0702 0x16ac3ce482b8b56 0x20ac2f3861700fe 0x10d4463821914a6) (w 0x113458945e7810e 0x2b743118b1b164e 0xff42f387ad14ea 0x8441483df0e7a))) (q (q (w 0x113604382e30d4a 0x11344bf821b0c05 0x21c41482e30d4a 0x179e36a8726889b) (w 0x21a311c7ad010d 0x244404340f581ea 0x1b542e08b688dab 0xacc67f8b2700fe)) (q (w 0x21c4e782df017a 0x2c4a2e0c0330a26 0x11ac58d85c1147a 0x188c07a80330a26) (w 0x113404389cf0042 0x338415a88c681eb 0x84229882918fe 0x185a2e0c97f010e)))))) (q (q (q (q (q (w 0x71a311c61d0b76 0x6640cd8231045a 0x6662d4826704ca 0x8436385bb0d81) (w 0x24442e0422d810e 0x9964bf81c1010e 0x1fec67086a5118d 0x113407a897f04ca)) (q (w 0x67c0e340f5810e 0x9a413a827b0462 0x1b4c2d480dd04ce 0x67e0ce81c50d96) (w 0x1b3c22c807f0e19 0xff466686d50c0e 0x144c043819f0c52 0x71436b88450066))) (q (q (w 0x144c2358b1b0d2e 0x21142dd86db0066 0x8407a8b251a92 0x1fe39e81c5010e) (w 0x3d639585bd0d19 0x21c4e787ad147a 0x1fe03f87b117f2 0x67e38a85bb0e15)) (q (w 0x16ec31e873f0f51 0x8c62cb81da838f 0x8b40e386610c85 0x5c40b781450c46) (w 0x1fc0e3c08717f2 0x1ec40b88d0284cb 0x51439e81c5010e 0x16f43ab41c580fe)))) (q (q (q (w 0x16f437e42678e5a 0x1ca213ac6470e26 0x76a13dc74b0b7a 0x9442eb444d916a) (w 0x9a40d8831f0be6 0x1d5c0ce8b1708ba 0x76c23581991636 0x5dc01085ab0b52)) (q (w 0x15a427e873d0386 0x99403f864704f6 0x5bc3994199810e 0x2d6a0d8c087058a) (w 0x3420e1c07f028a 0x2c6c07a846b0a4a 0xb140108d51156e 0x183a128c08713e6))) (q (q (w 0x66410f827b8b7a 0x21c15989db05ba 0x66603f826504ea 0x66407a821b14e5) (w 0x21c4f982510c02 0x9940e281c3058a 0x71613d861c8333 0x6640b886471001)) (q (w 0x99403f80870386 0x1b142dc86c68333 0x21c01086470387 0x1adc2de86c684a3) (w 0x21c010825104eb 0x944071819884a3 0x1cba03fc07f04ca 0x8413a41998f46))))) (q (q (q (q (w 0x9960718251810e 0x70a13ac47b18b1 0x6c44008b5b01b2 0x21c01081450c8e) (w 0x6c62dd864281b3 0x21a13dc5ab0ef9 0x1344521431f85be 0x149616e808688bb)) (q (w 0x15a63ab85bb0ea1 0x70e04380210385 0x1b822e0c0891aa5 0x11aa2dec6d10b7a) (w 0x8424d8b1b1932 0x163c22e850c8baf 0x169c24d8b1b0bae 0x117604380210b56))) (q (q (w 0x99c0ce85c10401 0x664162825108ba 0x20b20ccc07f0b56 0x2d6a06cc19901b2) (w 0x16e43aa445d965e 0x2e8c043450d8eae 0x9ea06cc19901b2 0x34dc03f80d90406)) (q (w 0xcc289846b1636 0x36410f80210332 0x80c2d581fb010e 0x76a0ccc07f01b2) (w 0x16ac114427b8a6e 0x87c400807f0406 0x179c0cc808701b2 0x16ec3ac407f8332)))) (q (q (q (w 0x23b446340d98ebe 0x21c0b882b50566 0x145c13d419997f2 0x6c2114c39908b6) (w 0x21c01087f501ba 0x1ec31141b1845a 0x145e61f870480f7 0x20b40e3c07f038d)) (q (w 0x1e840448a528b1f 0x163c101807f01b2 0x21c0cc82de8b73 0x1ec0a484b48b83) (w 0x1b842ebc5c10c46 0x71c03f822d0b72 0x16e42eb86da8be7 0x1fc11685f30b76))) (q (q (w 0x53c3f345b9838e 0x1704597862316b6 0x71c043802111ba 0x170603f85b9030e) (w 0x135a2ebc14f0cc1 0x18f426bc3fd19c2 0x25fc04380910bae 0x71c03f8bf9045a)) (q (w 0xbd45ac83168be7 0x1d0436d85f30c46 0x3645fc819f12fe 0x61c2c78203038e) (w 0x3662e0807f0b72 0x343c10989d3118d 0x135c32145c1810e 0x16ec2e086230bae))))))) (q (q (q (q (q (q (w 0x163c2dc818701b2 0x2fe4116897f010e 0x1b8203fc1c700fe 0x282a06cc6db0b76) (w 0x88403f41878b52 0x71e177800f05e6 0x1eb44e78a3d0329 0x67e0e3819f010e)) (q (w 0x1c14117819d030d 0x165441986cd03b6 0x1acc317819f0b32 0x84179800905da) (w 0x103a0c3c07f010e 0x2e5410384151012 0x169c39d87ef062a 0x16a406e822f10ea))) (q (q (w 0x1fc2ca81db0b6a 0x2ed4447864a833f 0x67c35d8b95082a 0x1fc2ca81db0b6a) (w 0x15020cfc0870042 0x1ab436786d701ba 0x16640c385a9033e 0x8403f859503b6)) (q (w 0x27144c1419f810e 0x21c010849b1a16 0x67e0c3819f00fe 0xfdc043891108a5) (w 0x16540ed819f0362 0x21820cfc07f0b6a 0x8b402383df0baa 0x119425641c78362)))) (q (q (q (w 0x32643fd840307f2 0x28a41d243158316 0x6cc10c83a58376 0x1a941718315118e) (w 0x21c0e381db14a6 0x71e0cf843500fe 0x15a42d4815b14a5 0x56e0ed839f0362)) (q (w 0x1a6c18f82b719cd 0x1fc043815b0d16 0xb8c2a483a482b7 0x21c0cc82b5118e) (w 0xc5452982df00fe 0x21c0e380d902b6 0x3660cf843500fe 0x21c2db843f1221))) (q (q (w 0x259a0adc0330a26 0xa6a0ccc21509ba 0xacc312849b0a0a 0x66400682e305be) (w 0x144c04387ad00fe 0x56c5ca41998066 0x3640cc8a9d02b7 0x3660c3807f033e)) (q (w 0x2ed431489690c3d 0x56c5ca8599082a 0xce0198637073e 0x1fc01985b50331) (w 0x3643f380d9030e 0x8422e85fc8067 0xcc0438171028a 0x51403d87a881b3))))) (q (q (q (q (w 0xcc323808702e2 0xcc323822d01b2 0x3429882dc8067 0x177c07584dd0a0a) (w 0x1fc043802108ca 0x1ff4043407b8b6a 0x36601985e70112 0x56e04385ab12c1)) (q (w 0x12d40a789131001 0x2240e1897f010e 0xcc39980d90bce 0x36646881da8067) (w 0x5c610f83930cbd 0x76a0c3c16f116d 0x3451e8ab1008e 0xf7c22289050a1e))) (q (q (w 0x242403f803302de 0x70c071808712fe 0x273c51e800c808f 0x116c0ed8867108a) (w 0x11641c387ab00f6 0x70c0c385b5008e 0xcc043816f1212 0x11e03f880712fe)) (q (w 0x5bc4e7828911f9 0x2ac43e3419f810e 0x2a2417182a7044a 0x67c42281c311fa) (w 0x1fc4bf816f1212 0x24243018033010e 0x14920d8c97f010e 0x234411281db1752)))) (q (q (q (w 0x6c410a83ef040e 0x1fc0e18807008e 0x21c484819f108a 0x2032023c03312fe) (w 0x24542a741b18322 0x71e0d8808702de 0x23f454482251751 0x21c0cf8603108a)) (q (w 0x86c585419f8386 0x1ec0cf81da844b 0x136c26e81c7044a 0x1fc40381b1008e) (w 0x11e4bf80870066 0x179c0ce808902b5 0x5bc02381c30a1a 0x231a023c0870066))) (q (q (w 0x6645bf8ce104ba 0x1a9447e83fd0b6a 0x21c019816f008e 0x8c12d80fe80f7) (w 0x2741968043000a 0x2c24229845705a2 0x5bc47e82e300f6 0x21c019804707fa)) (q (w 0x10e4d28c648067 0x5b44c1885b0921 0x9440cb819d04ce 0x16ac58e40478066) (w 0x2764bc86fe80f7 0x27cc0ed88610b79 0x10c18480f50a8a 0x27412884a5094e)))))) (q (q (q (q (q (w 0x21c23d85390066 0x21c10a88ee8087 0x10e021857a82b7 0x87c0e2804700f5) (w 0x15c40ad80790406 0x27403f80430776 0x10e23d8033010e 0x11e2a38c7903b5)) (q (w 0x9444c18b3704cd 0xb74101821f038a 0x11c01980870b56 0x3d4019825d04ca) (w 0x207c16e40478066 0x5742a8834b0b2a 0xc0c043818f042a 0x11c253889c80f3))) (q (q (w 0x1fc02184db00f2 0x10e0198087013a 0x16a41cf88c91aa5 0xa4c0ed83df04ce) (w 0xcc03f8043156e 0x2fe2021c0430aee 0xcc16280430066 0x10e59789988067)) (q (w 0x24b4019c0330095 0x1e601985b2808f 0x76a03dcb0b0c81 0xcc342407f9286) (w 0x1fc403d86f4810f 0x1ee30d8155029e 0xdfa04ec5130fa9 0x291c184846509be)))) (q (q (q (w 0x15142e78a5b143a 0x13641ff87fb123a 0x1bb448d83fd16fe 0x1b8c0a285630ab2) (w 0x2d5c3ec859b0cae 0x12a04ec09d03b6 0xcc47a40f589de 0x27637b87f7013a)) (q (w 0x41c26782450591 0x16d4468865b13c6 0x52c32886530f6a 0xc2422c8359082a) (w 0x2dfc3fd8545148e 0xff42b3864b07fe 0x52c3288d1b07ce 0x1f642cd8657028a))) (q (q (w 0x32942d1415b96ae 0x156448d415d837e 0x1bb424480668333 0x1ef42b183e50766) (w 0x27436485970332 0x2765ab87d902b6 0x56e01984ed11b5 0x16ca0ccc4050dc9)) (q (w 0x52c3318585013a 0xcc46d419f8066 0x664455819e8363 0x70e3fb81b0833f) (w 0x2760cf8d11013a 0x1bdc1e981c30ded 0x4fa0cfc09d0c9e 0xcc68941c38c32))))) (q (q (q (q (w 0x194a0e3c51b038b 0x70a116c72707a6 0x2740e3822d0216 0x96e67a807684a3) (w 0x71c11682510cc6 0x2fcc025422d813a 0x2f3a132c1b104a3 0x62c3434267813a)) (q (w 0x6c2144c2451786 0x13dc675429397f6 0x2745e2809d0526 0xa4c41d86528527) (w 0xa242674293813a 0x99c14dc293020e 0x14ac37042678526 0x99413387b30562))) (q (q (w 0xa6c149819f013a 0x17c40f87c284cb 0x12ec05d829d15f6 0x9142da854304de) (w 0x1e6403482890e92 0x8b404e829304ca 0x1c9c0fa86ce80bf 0x12c133ccc504cb)) (q (w 0x2741d98289899e 0x17c23285b5033e 0x326c0454293845a 0xa6e23285b5153a) (w 0x16d408c849f197d 0xc5a14ec465047e 0x31ca158c04b0cf6 0x32fc51483230366)))) (q (q (q (w 0x8fc1588119053a 0x11942da8a9d0512 0x274116805f0526 0x1064315405f833e) (w 0x2ccc0a987da8233 0x67e21a814519f2 0xa26019847308e1 0xbcc22581891399)) (q (w 0x16d42bb8545148e 0x1ab2149c39316ba 0x1efc3ff86c10d4e 0x2dfa158c567137a) (w 0x29b402542c58a96 0xdc433f8b5f0593 0x184437242d189e2 0x1be433b8cf30c1a))) (q (q (w 0x11b40258a0316be 0x11ac2e18c8f09e2 0xb8c3ef82ff06e2 0x2dfa18ac0330892) (w 0x1bb218ac3150a8a 0xc7e0198b690e06 0xe9630981550dd9 0x3426e898512cd)) (q (w 0x1f7c63382c5062a 0x14242bd42c5888a 0xb1622287df058a 0x1eac28b88f30bf5) (w 0x2400780130df6 0x21a44e885090a0e 0x11145ae83710b6a 0x26bc12e8cbe862b)))))))) (q (q (q (q (q (q (q (w 0x2dfc11388fd119e 0xc542228b5d0b6a 0x89e3ee81bb058a 0x124a18ac5271181) (w 0xea418a853704d6 0xf2c18c83f101ca 0xcac22484450b6a 0x280c3d58b5e8777)) (q (w 0x2464136804b0a4e 0x16d42a883bb0ef6 0xc5c5bf82c506e2 0xf94195839706aa) (w 0x97c4a68c6887a7 0x1c1a1f3c18b04b2 0x140c37d878f0b8a 0xf4c1dd886907df))) (q (q (w 0x2dfc19583e70aa2 0x11241b885b507ca 0xcae162844516ba 0x16d4434849b07dd) (w 0xeee2228b5d06e2 0x12c1988a03063d 0x41408180c901de 0x1dec256805f037a)) (q (w 0x89c17183710d22 0xeec18b83290892 0xb1419584450af6 0x280c3b7870e863f) (w 0xb8c1b885b50096 0xd2c1aa8449044e 0xeec40a8329072e 0xb1419584450af6)))) (q (q (q (w 0xd2c1aa81dd0066 0xb142bd83bb072e 0x776222831f0652 0x97c07f8a7f0209) (w 0xc7c48e81dd0aa2 0x11242228b7f0652 0xdcc2d941dd858a 0xc5c1b983a2844f)) (q (w 0x11142bd8beb0726 0xdaa162c03303ba 0xa4c38383390c32 0x291c28a82ef09da) (w 0x11041b88b7f0a8a 0xe2404880f116ba 0xb140ee8393062e 0x1d8437841dd888a))) (q (q (w 0x4c40e7811e8527 0x17a0e7c9d503e6 0x2eac40f81cf05c2 0xd541a583570bee) (w 0x73e22484410b6a 0x7ce15d82b500bd 0x7340f98b4b0211 0x2c06941098b6a)) (q (w 0x10841ab8b2900ea 0xad615d842080eb 0x34346839d1619 0xcc4d442c58066) (w 0x2d7c2968140863f 0x15144b384f10592 0x7741b88b2f0776 0xb8c28189830aee))))) (q (q (q (q (w 0x1124222857b0a12 0xb242788b5e8657 0x33cc1dd854512ce 0x260c1c9857706e2) (w 0x15ec28482e30a06 0x4ba198c449088a 0x112422082c91abe 0x1d4c00980d28593)) (q (w 0x303c02282c90786 0xe1c2bb81dd16ba 0xcac222857b094e 0x97459440458662) (w 0x1104022818f04be 0xe4c22285770892 0x259c1684045870e 0x260c022805f03b6))) (q (q (w 0x15ec28482e30a06 0x142022c4450892 0x151412382c101a6 0x3384136854300be) (w 0x323c5fd818b0312 0x112422084ad1232 0x11142bb857b03ba 0x12a028c0450652)) (q (w 0x120c0e7845b0562 0x2e43a9826f0a6e 0x4c05980b7016a 0x32fc02281dd01a6) (w 0x128c2a38b5d0b6a 0x15dc2a2857b00a2 0x33bc30240b5888a 0x1acc0a88a4700ee)))) (q (q (q (w 0x1efc3de85670c4e 0x331c24387d0816f 0x7bc501876f032e 0x31745138a471446) (w 0x46c02581071686 0x2aec05b83150766 0xc5c0ee84490882 0x2d742da8cbf008a)) (q (w 0x15ec02884a30a8e 0x2d422285770a8a 0x17c66f87b8816b 0x16d42a38cbf016a) (w 0x128c2bb8b5d0892 0xe14222857b00a2 0x1114113857a80a3 0x2d60288045062e))) (q (q (w 0xa4a05bc03317d6 0x79c65f40d3863e 0x16d41718ce105be 0x2dc2a38b5d0892) (w 0x108208dc4450aee 0xe5a0e7c1e903ce 0x34a038c07100da 0x32fc03882b50f66)) (q (w 0x2d7422484410b6a 0x11418b832903ba 0x15dc2a2854700a2 0x2dc08d805f088a) (w 0x2d601980b480e3 0x321446c84ff1871 0x1142518317016a 0x2d6222857b00e2)))))) (q (q (q (q (q (w 0x1c543c78a8f0bf5 0x30bc004800f0026 0x2d742da8389148e 0x2dc2a280510652) (w 0x62441084450aee 0x11605a804500e2 0xc7c2ac807b0625 0x144218816480a3)) (q (w 0x12440dd804b0ede 0x13341f8860104d6 0x14cc18c805d0496 0x4c41d48c5d023e) (w 0xc241a5835713aa 0x1ecc22484450882 0xc5c23a805f16c6 0x1142a9836113a2))) (q (q (w 0x224c40e40518b6a 0xea4299824b04d6 0x10459481030192 0x1ecc222805105fa) (w 0x112402f82c100ea 0x27444108add0882 0x16d4022855306c2 0x1ecc4d440418066)) (q (w 0x35c46a8c2480a3 0x24b2038c23b04de 0xcc27680758f66 0xc5c2fc831700e2) (w 0x1bd42ac815a80e3 0x3fa03dc0450dee 0x2a04066832d14fe 0x5442fe40b58316)))) (q (q (q (w 0x1ec05a80b782aa 0x21a418b85f900e2 0x112422280410326 0x17c2da804516c6) (w 0x119454786d88083 0x22c43cd85e318c2 0x1f22038c4ed00fa 0x554038811d0422)) (q (w 0x1c618b80450bf2 0x1ee18b807b0de1 0x185c30e8a4b02b5 0xd8418b807b00e2) (w 0x63c0c8855310d2 0x1142da8b630082 0x17e401980508083 0x1460228bbb062e))) (q (q (w 0x182c3668cef0dc5 0xb1438d40718df6 0x1ee0c9818d0322 0x76c028807110d2) (w 0x1f464f40418082 0x1bec30586cd0d66 0x104010807b10d2 0x2d8c240836080a3)) (q (w 0x16d44e8805103b6 0x29542d94051808a 0x1e7c3d985b506c2 0x10445e80510042) (w 0x1c60198449008a 0x1ee1e6857d0095 0x104022802100e9 0x15e436040758066))))) (q (q (q (q (w 0x205427687ab0db6 0xc5c01085b500ea 0x112402080510bba 0x692020c07103b6) (w 0x944028c4650a6a 0x1043ef82ff0b6a 0x33c59440718a36 0x76c427886080eb)) (q (w 0x11445586b500e2 0x2d645586ce80e3 0x1b94064c1f50095 0x1c401088ab19e6) (w 0x22ac3934071816a 0x1bda038c07101a7 0x1c9c30e8c611ac2 0xdac07089b48237))) (q (q (w 0x15640a1836506da 0x44c33886e90dea 0x8403e8b0f02aa 0x3f4012827282cb) (w 0x292c0d8402598da 0xeb43d9837102ca 0x1c4010811b0082 0x1c43d9892b008a)) (q (w 0x50208dc033008a 0x5541b6836b003e 0x19b430386c900fa 0x8408d86cf0da6) (w 0x1c402083ad06e2 0x14fc25a8c5e803f 0x1c400f892c8083 0x7e01980450f66)))) (q (q (q (w 0x1143cf80331875 0xdaa038c60d1156 0x21a41d6836d136a 0x38433486b90d66) (w 0x46e1b880df01c6 0x224428e80b10285 0x1441d681db15d6 0x1af4453858510d2)) (q (w 0x19a435c86c70d66 0x46c1c6837116d2 0xcec188830d0f3e 0x5d413440b1866e) (w 0x1c44434416582f2 0x1d2a0bcc3ad07c2 0xf640bc88910512 0x50c205810f0812))) (q (q (w 0x23620bcc311061a 0x1461c68beb00a2 0x46c058816502f1 0x1e7c5b4805106d6) (w 0xdac20583dd06e2 0x1f4455811b0286 0xdc4022879f00e2 0xa6a028c5b5153a)) (q (w 0x2fac46c80b19a02 0x207c0e686668237 0x19720bcc5b5031e 0x1e5c450822b128a) (w 0x116c02581c10a3e 0x5e441089cd099a 0x1e7c00f85b503b6 0x22420bcc071008a))))))) (q (q (q (q (q (q (w 0x1ce43aa867d07c2 0x43c1ec81790162 0x5240a181070816 0x2da419a811b0282) (w 0xc44186830b00a2 0x1c403e88ab06da 0xdac1b880450f3e 0xdc4038807d1156)) (q (w 0x135405881da8237 0xc2c18683d1066a 0x1b1c2c2836d06d6 0xe6c33486b90d62) (w 0x46c06f80e301c2 0x1f44558b6900a2 0xdc4022879f00e2 0x1143cf88ab1a26))) (q (q (w 0x29b45f840518066 0x2c602883170096 0x18c432982b700e9 0x33cc0a78149139e) (w 0xc5c1c388690162 0x1c402886fb0e36 0x14600f84490882 0x33c59482a701d1)) (q (w 0x1b9430684490882 0x21a41c380510042 0xcc38d86fb062e 0x76c122878280e3) (w 0xcc06d828315f2 0x194c46681da80eb 0xf12058c72700be 0x4d408a81ed0756)))) (q (q (q (w 0x33c0c782bb025e 0x1d431880b100e2 0xc5c39286e510d2 0x111422086fb0e36) (w 0x8400f80450892 0x258c437407180a2 0x39c07281831aaa 0xe3443480cf004a)) (q (w 0x2d8c22484450882 0x914010805f008a 0x16d400f83b308ea 0xea4217402580a2) (w 0x21f449380e51196 0x17c01287df189a 0x144010801f008a 0x1c44558078804b))) (q (q (w 0x1140128bbb17d6 0x36c5028692804b 0x84304862b029e 0x28141048c288163) (w 0x2dc025807d09f6 0x9402880710162 0x186c03a85fc81cb 0x1c4058801f01ca)) (q (w 0x7e012804500a2 0x23cc3ab815b0ea1 0x7c1c9831706e2 0x271c21b87b2804b) (w 0x17740f2807900be 0x11242da87ab139a 0x1d62038c01f0726 0x940388c83063e))))) (q (q (q (q (w 0x9600f8393062e 0x1e4418587450095 0xdc4012832308ee 0xe4c18b838f008a) (w 0x2bcc18c4025803e 0x1fb419187910916 0xe4c02287990f3e 0xc5a038c01f071e)) (q (w 0x7c1c980b19156 0x1c40128c5081cb 0x125a012c03301ca 0x23642c2876b154a) (w 0x2fac6418c8508ca 0xcec209407188b6 0x43c1b240e58222 0x1e642328bba81d3))) (q (q (w 0x5e64db836a8237 0x94038811b0b65 0xcc022801f0726 0x7cc15c8adc8237) (w 0x12c424881a70eea 0x8411b805f187a 0x7c1c78393008a 0x94300846b05e6)) (q (w 0xe4c038892c831b 0xcc0128045003e 0x1d7440186d88323 0x116c0c8818d0b4a) (w 0x11400f8393062e 0x16ca08dc0250236 0x94038811b1a3e 0xcc022801f0726)))) (q (q (q (w 0xe4c01280710a32 0x46e0198045003e 0x1d8c0ed8ae711f1 0x46c2d884ed14aa) (w 0xc5c012845b00e2 0x7e022801f0726 0x2afa012c1550c25 0xcc42f40458066)) (q (w 0x1654232840280e3 0x63604486fa8237 0x76a0c8c24103b5 0x14bc0ed41938a8e) (w 0x7a629981da83bb 0x76a0f6c59503b5 0x144c2a641ef88ca 0x8de3d281da844f))) (q (q (w 0x76a11dc51308d5 0x14840ed42418a4e 0x9ae019843c84bf 0x15b2136c0330871) (w 0x14a40ed42738066 0xa4e019859c8513 0x10ea14dc0330b3d 0xcc2d042b18066)) (q (w 0x91612281da856b 0x76a164c54503b5 0x91c0ed42498492 0xb4601982d2848f) (w 0x11a2169c5130fa5 0x23140ed43138a26 0xcc643581da8657 0x76a19bc03312a9)))))) (q (q (q (q (q (w 0x12640ed433b925e 0xdce4be81da86cb 0x76a1c3c85503b5 0xcc41a438d8f0e) (w 0xe6e43f81da871f 0x76a1b0c36103b5 0x1aa40ed43a38ff6 0xeee4d981da8757)) (q (w 0x76a1e1ca6f03b5 0x2a5c0ed43c5934e 0xf4e019881687a3 0x76a0d2c1a503b5) (w 0x150c0ed43e795ea 0xfc64dd81da87df 0x1a6a1fbcb6303b5 0x3440ed44058a26))) (q (q (w 0x103e4f781da81a3 0x76a217c033096d 0x252c0ed43b5876a 0x10e60198bca886f) (w 0x2eea21dc0331845 0xcc1d7443d8a26 0x11062898c8e875f 0x34ea222cd0103b5)) (q (w 0x144c2ab44498a26 0x11962898c7488bb 0x76a234c5130db9 0x144c2ad446b944e) (w 0x11ce3ba81da88e3 0x213a23acc3103b5 0xcc00e44778a26 0x11ee0198794803b)))) (q (q (q (w 0x76a240c86f03b5 0x24340ed4487997e 0x8fe11f81da8913 0x1e0a245ca2903b5) (w 0xcc1ce44998066 0x129e64c81da873b 0x31ba258c69903b5 0x32540ed44b78066)) (q (w 0x25604a81da8977 0x2c02266c51317d5 0x144c4b944d78a26 0xe9e1d381da89bf) (w 0x76a145c28b03b5 0x144c1c2425584aa 0x100e20181da870b 0x76a281c0331491))) (q (q (w 0xcc308444b8896 0x141e29e81da8a0b 0xf22192c32503b5 0xcc47f43c98066) (w 0x140601985008a13 0x93a236c51308d9 0xecc0ed424f8a26 0xce01988e68767)) (q (w 0x76a0aec15d03b5 0x2740ed40998132 0x8b611681da813b 0x76a14ec29d03b5) (w 0xc540ed405f80be 0x7ce0f981da862b 0x76a084c10903b5 0x14422c411b8236))))) (q (q (q (q (w 0x158c03c405188a6 0x14362ae807883b7 0xa32289c6750c85 0x43421282ad085e) (w 0x13cc36c410d8b0e 0x133403c42ad8d9e 0x12c4298078884b 0x275408f8130885f)) (q (w 0x14560a6865a823f 0xa6a28bc81500f1 0x263c4f3429b89a2 0x1b141fe80428a33) (w 0x146636383df0a32 0x1ada28ec2df0d5d 0x28f4152452182ae 0x1f2c0d842a599da))) (q (q (w 0x18141c48459131e 0x5140a381490c4e 0x1b1a1c4c64b0d8e 0x53435b45258362) (w 0x14921c4c64b0712 0x2e62293c79f131e 0x1814294c6f3003e 0x5340a486270d6e)) (q (w 0x1acc35d8389028e 0x1e20a6c42d0c96 0x2a2c15243898f96 0xe8c10987f2854b) (w 0x6c43cf8bfb05c6 0x1b02109ca8b08f6 0x1ad410984ed199a 0x52430286bb0d8e)))) (q (q (q (w 0x192c0a281470c4e 0x84c4c783888427 0x192c0a386270b0a 0x1aba0a6c6c7029a) (w 0x536325814d0296 0x84e4548bb708b1 0x1abc216ca8914f9 0x1aba297c14d1ace)) (q (w 0x33453e85319ace 0x1bc109852e8a67 0x1acc35d80a30152 0x14c2297c14d028a) (w 0x5340a2812505b6 0x359c17186ae824b 0x291a04dc09b028a 0xd5c04d88a91916))) (q (q (w 0x5340a286b30d76 0xd5e15e8a7c8137 0x4143bb809f0a62 0x5340a286b30d76) (w 0x26c05088bb0a66 0x51435986bb0a5e 0x2a2c4eb409b829a 0x25c6b386af05b6)) (q (w 0x5140a688bb0136 0x22a204bc6bb0d66 0xd5c095409f8e46 0x2860a681450156) (w 0x24c16d8a8b0021 0x27c6b386af0142 0x1acc35d866b0176 0x9c0828097029a))))))))) (q (q (q (q (q (q (q (q (w 0x4604d814501f6 0x9c008800b01dd 0x4604d814501f6 0x29f435788bb1acd) (w 0x1b1401986c68127 0x1acc35d80928067 0x84c0924093829a 0x1acc35d80ab00de)) (q (w 0x4404b814d028a 0x5340668092812f 0x7a2008c011012e 0x49c5c940938182) (w 0x275c2984097819e 0x53435988ba8137 0x3e45c940a18d76 0x2ee01e8207019e))) (q (q (w 0x4401d809b0299 0x359c28e40118142 0x4600881450142 0x1b043e5831f0d69) (w 0x55c35b858b08a6 0x1acc35d88dd19ee 0x44302814d028a 0x18fa04dc0110c7e)) (q (w 0xcb408240a18022 0x440a283970183 0xd4c35d86b30eee 0x3041ca40cf8136) (w 0x5340a280cf0b16 0x1aec35987770022 0x153a060c09b06a6 0x28406085210856)))) (q (q (q (w 0x53435986bb0136 0x228a04dc0110c0a 0x26c0a280510252 0x5340ab86b70c7e) (w 0x277a04dc0110c0a 0x26c28c87cb0b06 0x1adc2c586c10d8e 0x534008860502ae)) (q (w 0x4635a86bb0d66 0x1bc109409b8866 0x30601d80a30143 0x2c07783890205) (w 0x874360808f09da 0x2aa067c03b0d6a 0x1b1c2c280cf0142 0x4400f80c10076))) (q (q (w 0x1acc0a2814d0136 0x25c07e40a18d76 0x1af204bc06f1152 0x40c24883fd0066) (w 0x13ec04b80ab0376 0x9c01580290d1e 0x1aec01d80c10142 0x1ad40a681450d66)) (q (w 0x9e008809b003e 0xe041ad807b0d79 0x220458582250d82 0x1ad401386050c7e) (w 0x275c47e40278136 0x9c04d814d0c7e 0x1af41cf87d68053 0xdbc5a383b70616))))) (q (q (q (q (w 0x1b42da8bab066a 0x65c0f38029029a 0x2a0c363858503fe 0x1ad427d81450022) (w 0x1e4c14f40338406 0x70401986bf164a 0x13ec10185b503fa 0x79c0088a830d6a)) (q (w 0x10b401384fd0446 0xce347814d0052 0x1f2c3cf855f0745 0x25e1fe83a28077) (w 0x1164103803d1501 0xa400f86b30d76 0x514008809b029a 0x30c28c84b08143))) (q (q (w 0xfd404f806f026a 0x28404fc43f1152 0x1b0410b85d3019a 0x51435986bb0066) (w 0x9c008809b029a 0x1aec04f40338052 0x26c00881450d66 0x27e0a680cd0052)) (q (w 0x81c01e815f0155 0x1acc35d809f08b2 0x26c00f814d028a 0x27e01980290022) (w 0x232c33580c30125 0x15c28c83f507fa 0x81c0968459026a 0x29c01e80350176)))) (q (q (q (w 0x27c2e9806d0156 0x7c01380290066 0x1aec00885b50136 0x460a681450d66) (w 0x189c0a88ba30d5d 0xbd429340278022 0x29f40a886ae8053 0x9e0088627004e)) (q (w 0x189c013814f0c09 0x54c35b40278022 0x9e0088627004e 0x4600881510c4d) (w 0x1abc0a289d30299 0x1492008c0270022 0x2fec0ad40278f3e 0xd65fd80788067))) (q (q (w 0x278422c8a61040d 0x59c00886b50d1e 0x9c35d86b3003e 0xbdc3608033131e) (w 0x1aec4f08459040e 0x7c0b380110d66 0x263c01386c70d6a 0x237435740278d1e)) (q (w 0x1e6c00e8b2f0d5a 0x1ac433486b90282 0x2a0c01382030022 0xa2013c98f0d1e) (w 0x1aec359802702ce 0x1f4008817c804f 0xa635a80270c0a 0x102019c98f08f5)))))) (q (q (q (q (q (w 0x10601388810022 0x1444c787cb0a49 0x21c35f4051804e 0x29341f085ea80af) (w 0x2b407081110002 0xc3c0a0853f06ee 0x2dec245407d96d2 0x1af424e81ef0a22)) (q (w 0x1b143cf805700fa 0x4435886690d72 0x1aec434831b0c0a 0x15e44086b50d66) (w 0xbdc4fe81eb0ba5 0x21a402b83a318ce 0xfec2148033004e 0x1aec3598051040e))) (q (q (w 0x26b403b80788067 0x104142801111ba 0xa401986c70b0a 0x2cbc46a86b48053) (w 0x4444081408067 0xa40b1803280a3 0x9e00880270c0a 0x1bfa014c7b300f1)) (q (w 0x24007801317b6 0x15e26680448067 0x1f613c82730e49 0x2822049cbd30e59) (w 0x13bc022409b865e 0x28605c827a813f 0x2522053c4ed0db5 0x12a056c5c30d42)))) (q (q (q (w 0x203c3f640bb8872 0x33e2c2874c8183 0x1e2077c3c90095 0x3060608701019e) (w 0x1f22067c2b705c1 0x94c37340f997c6 0x3f60a9862881f7 0x133435e809f0ea1)) (q (w 0x3b606080ec824b 0xc22094c95904d9 0x304434412b8182 0x5360608858825b) (w 0xd920a9c0c11151 0x304003415f8182 0x5f606088e2800f 0x27120f5c0c1126d))) (q (q (w 0x3041d542138182 0x9ce0608a3084a7 0x2bba13cc0c115bd 0x3040d042e18182) (w 0xbde0608b988343 0x22ea184c0c11749 0x3046ae432d8182 0x81e0608206865f)) (q (w 0x121a1a9c0c114b1 0x30429443578182 0xd96060858a86b7 0x32a21b7c0c11185) (w 0x30457043778182 0xe26060847e8703 0xbd214bc0c1052d 0x3041de42f58182))))) (q (q (q (q (w 0xc960608324872b 0x2e521cbc0c10b45 0x3040c343ab8182 0xa76060829c830f) (w 0x5721dbc0c10fe5 0x3045da415d8182 0x30606082a4877b 0xc0c17e820702f9)) (q (w 0x7b4076417d85f2 0xa9619b86b681db 0xa9c16689750541 0x5e60bc836c859b) (w 0x1a521b6c1a100cd 0x7c2db43f58ed2 0x10e61dd8360885b 0x307a23fc4f70361))) (q (q (w 0xfd437c44878416 0x260a172c2e705ca 0x42412542138426 0x882125c25904ea) (w 0x94c1a0829d853a 0x92c1b082ff0606 0x7bc0f685b7076a 0x1f5c0d3838d036e)) (q (w 0xed2129c003000a 0xd2c1a684510496 0x112c16485710256 0x7b412983c30942) (w 0x141c681b703de 0x92e3eb81a70012 0x94e12581ef1065 0x91c23580a10265)))) (q (q (q (w 0x13140bf81c91926 0x271c177834107da 0x2860f683b30442 0x7261d48a2b0ecd) (w 0x4c409981631565 0x81c25085528267 0x7240ee81330736 0x1540308a110642)) (q (w 0x211c28383510702 0x17c050800f0016 0xe340db81ef03da 0x1f5c12980210496) (w 0xa5c0af40558f12 0xea40f781ed069e 0x4ac19383410016 0x7b40f7834f086e))) (q (q (w 0xc62030c05505da 0xd3c21b83410006 0x7b403082ff00aa 0x784160406183de) (w 0x15c40d241b784ba 0x7b452e81dd02be 0x297a0e4c05503de 0x9ec0028031005e)) (q (w 0xd8452e83190212 0x100c48e845106ae 0x72402a81ef03da 0xbc52e815e805f) (w 0x3ac06c82fd005f 0xbb40f781ed0f56 0xc0c07540d980aa 0x3660f781ed01b2))))))) (q (q (q (q (q (q (w 0xc640d280030539 0xf1417f805508a2 0x18406c84c50606 0x7bc0f683bb0736) (w 0xba0afc1ed085a 0xbb4095835906aa 0xbe0af80d900aa 0xed41d9800b03a5)) (q (w 0xd840d982750bbe 0x12fc19383c504e6 0xbb40f781ed05fa 0x3640f284c500aa) (w 0xbe017815f00c2 0x75c0ea83b30bb1 0x6a443d891c80ab 0xffc1e040619066))) (q (q (w 0x17c0998443040e 0x18401083b3036e 0xea412c832b0b6e 0x2c02e8053076a) (w 0x2e1b08003001e 0x17a029c3b303ad 0x4ac438835f040e 0x78c00485df0942)) (q (w 0x75402a818903ca 0xa640178053003e 0xed41d4832b081e 0x2c02985b70686) (w 0xb7402f4053805e 0x7c095835f040e 0x14c002805480bb 0x4aa005c02f0016)))) (q (q (q (w 0x19ba029c01314c2 0x103c0d385fb1646 0x3fc25081aa80ab 0x18b4185848d05be) (w 0x1042b380e307ba 0x28d402f4041840e 0x45a030c0950886 0x105402082a7056a)) (q (w 0x1fc030826f1906 0x2e451181970016 0xa2405f80c3000a 0xe6c17883990752) (w 0x25429c843f0886 0x10ac0294041805e 0xcac13d824900c2 0x14e21f839b0082))) (q (q (w 0x78c3fc84bf00b9 0x9345e4800b06ee 0x1d22005c3b703e6 0x17625f8a23040e) (w 0x110c10382df00bd 0x1234018823680c3 0x18452084a1065e 0x9641db81f300ba)) (q (w 0x343421f891d012a 0x1054207800b020e 0x25413d8259067e 0x34f418b843f123a) (w 0x7c1cd80410656 0x1fe2005c053005e 0x17c103800f00aa 0x2c01083b314c2))))) (q (q (q (q (w 0xcac69e831700a6 0x7c21f802f0082 0x4fa005c39b082a 0x8f2018c0830222) (w 0x79c11140418572 0x35541da40539172 0xf9c1228231022a 0x7340d0817e80ab)) (q (w 0x9b4551405d83a2 0x1164255820680c3 0x1fe02f83fd0af6 0x10cc00f83fd19c2) (w 0x301415b80288107 0x442b3804b1082 0x1eb4171821905be 0x24c205cc1450042))) (q (q (w 0x171c37640b7816e 0x36c03785230146 0x7c0a286e3029a 0x14b40a883f907be) (w 0x6ec0dc81b3016e 0x12445b040a390c6 0x4446b884b0616 0x1bc21082c100ce)) (q (w 0x18bc315814d0112 0xf7c21f83f30146 0x80c0d988630376 0x14b40a281890316) (w 0x82c3e740a3816e 0x21ec31e80670922 0x1e9c01b85110582 0x1bc05589d90842)))) (q (q (q (w 0x10fc1f983f9029a 0x18bc00f81890316 0x19404740678c56 0xccc05480ab0056) (w 0x10ac103803f0956 0xae2bb84590592 0x7c317808900ce 0x7c015403f80be)) (q (w 0xdc43d84908057 0x1bb405589d90f4e 0xfe40a6852300de 0x544371802b07be) (w 0x17c00f814501b6 0x28c01f80b70a5a 0x17c025852d016e 0x2e464480b9028a))) (q (q (w 0xde651862e8057 0x5201fc52316c1 0x3c37180ab02aa 0x116403f81270012) (w 0x40c0598433003e 0x6f40dd810501aa 0x15dc670857b0592 0x5601581450316)) (q (w 0xac00a83fd0865 0x1a41d98bfa802b 0x1c2c38a815b0057 0x17c0b1807f05e6) (w 0x15ec18b81bb1616 0x7c1fe8c67123a 0x19600a85b50866 0x19e06b8271165d)))))) (q (q (q (q (q (w 0x16d4300802b038d 0x237c248402b802a 0x71a03fc4a30346 0x17c03f80270ace) (w 0x2cbc563408f8056 0xc5c04780210147 0x23e0328015151a 0x1cc054c8d7004d)) (q (w 0x15ec1ef81890432 0x2a402f40738376 0xc1a1835f00e6 0x124414b830b10f6) (w 0x138c0158c3f00fe 0xf7c0d9801f0312 0x23c0dd857b087e 0xfbc19b80508057))) (q (q (w 0x2b1402f84210582 0xfcc01587ad043a 0x19c2bd8447087e 0x146c04781b30376) (w 0x1940c4818b1906 0x123c3c6402b803e 0x14603280150b0a 0x19623380771a31)) (q (w 0xbc032805100f1 0xbc12880150056 0x109c64240158056 0xc5c03c88d91872) (w 0x299c5fd804b17a2 0xbc12880150042 0x10cc00ac01f0056 0x1e341d787368057)))) (q (q (q (w 0x16d421c40518b0a 0x1efc33a86b680cb 0x9f41e840678ace 0x16b402840738ed6) (w 0x42439b80f1086a 0x1cc01583c30d1a 0x13342d6857f047e 0x1ce06e8c830f66)) (q (w 0x116c393877f0d55 0x320c0f7875700e6 0x320a039c073099a 0xa3c329407f805e) (w 0x1a02047c6b50c62 0x13dc0ed40a98596 0x2ce27880788157 0x5d40bd8a1f0cf9))) (q (q (w 0xae415d83568173 0x21a05fc5b508e6 0x21e3a7871d0882 0x185a06ac2e51301) (w 0x9dc2b240d982ae 0x2054017877a81ff 0x49e4288c1e820b 0x50a099cc8500f1)) (q (w 0x414099415f85b2 0x5ee06487648267 0x20c4c2e50ba1 0xb942e6400185ca) (w 0x686172820e8317 0x720d2c2e5174d 0xb94282401d85ca 0x6ae17284d48353))))) (q (q (q (q (w 0x12020d9c2e5082d 0x8c41d9405580aa 0x6e62b38268836f 0x4220ddc18f039d) (w 0xef41d54109831e 0x71e2ae8540837b 0xf5a0e4c55907b1 0x7b422541cf97f6)) (q (w 0x1f63dd807c83b7 0xe820eec4f3053d 0x157c03c41e589da 0xb5414381fc841f) (w 0x2dbc30a4219827e 0x2824254859a8447 0x8f622e8078846f 0x1e2124c0e30d3d))) (q (q (w 0x36c291424b8fd2 0x94e2b18028849b 0xba12cc4fb00f1 0x1334286425d9332) (w 0xcec06289c284db 0x20c17a40c58746 0xaec15c868d07e2 0xf9c408847300ba)) (q (w 0x187402a871507de 0x2740aa86430e6e 0x1bdc0a2815102b2 0xa9c168405d8042) (w 0x9bc06b856a8107 0x17602e804b048a 0x172139c4ed0ec9 0x1e6a13ac7b3099a)))) (q (q (q (w 0x174370872718a6 0x8437b81550122 0x119c03c40918d8e 0x222c68c807884ef) (w 0x2014006427584ea 0x342416b80d70132 0x544688864306ca 0x1bdc38a80890f36)) (q (w 0x12cc27e86e10042 0x1c9c1c9805d18c2 0x3613180910c3a 0x12a02ec79900f1) (w 0x772006c275001a 0x1b2437780918226 0x59c4d083c084eb 0x1e64014427b80da))) (q (q (w 0xa1e602804a84fb 0x14ac3a385590051 0xaac1e581130f66 0x44c54289768513) (w 0xa3e0108693142a 0xa3c144811d0051 0x25dc073852c8513 0x12c27d87f704ce)) (q (w 0xa2614480210226 0xa243e48079016a 0x2fcc03c40b58f66 0x1ecc05a87990513) (w 0x58c08140b58096 0x9c412781b500be 0x2dfc07383fd129a 0x2d400280210796)))))))) (q (q (q (q (q (q (w 0x6d60fa876c8207 0x93e367846f0c51 0x8412787d90369 0xa2402541b58206) (w 0xa3e4bb87b30513 0x2d40038b750029 0x10fc12b812e800f 0x21e44818573129a)) (q (w 0x4be05a8c5d0fc6 0x1c13d80b70f01 0x12c0da824f025e 0xa3c06b8023005a) (w 0x317400f80050042 0x2dc69740078206 0x1406b802304f6 0x17c0818c5d003e))) (q (q (w 0x63c01080070abe 0x22409341b58096 0x14c1e041278096 0x59c13d806d0072) (w 0xc5c093818f000a 0x40c62e801f074e 0xac010805f0b62 0x6d405a80070abe)) (q (w 0x158c5b08068800b 0x1409783b68073 0x17c0158039034e 0x2d401080070abe) (w 0xb5c34940058206 0x1b94315811301b6 0x8408180050d92 0x15405280b6800b)))) (q (q (q (w 0x17c017802301ce 0x157c03b833104aa 0x14142801f0006 0x1e01086f7034e) (w 0x8e122802f12d9 0x26d406a84230819 0xe7c4cc83dd07c6 0xb5c08381110046)) (q (w 0x16d400b800301b6 0x3a43748671000a 0x1a4c37b8585000e 0x18aa003c0210dca) (w 0x1e01080070796 0x147c344839d05d5 0x302c29d80e901ca 0x117c11a4017873e))) (q (q (w 0x40c485f10bc2 0xe7407480e50c42 0x962011c39f08de 0x6fc1b64039899a) (w 0xc5c31880750e4a 0x1400f83cb0072 0x1e0258385000e 0x1c00281a707dd)) (q (w 0x14e0e3852c800f 0x28140838a2109bd 0x6dc0438053027a 0x21e2da80210c02) (w 0x281431880750e49 0x1bb203ac02117da 0xdb403a805316c2 0x8418989c7039a))))) (q (q (q (q (w 0xc06b80e7010e 0x1c002802d07de 0x80428782d88007 0x130c0fd82030b7e) (w 0x1540cb86010382 0x8419881b700be 0x1c5f98005003e 0x110403c40038006)) (q (w 0x2fcc0018005899a 0x2832001c04b000e 0x18f2003c80b09ee 0x5640a88731065a) (w 0x1bc438586830862 0x10743d68b34805b 0x14e21a8b33028a 0x32ec02980f501b1))) (q (q (w 0x1bda03ac4351412 0x60c419408782b2 0x98c052c17f05da 0x139c20a811e816b) (w 0xe7c0fa88bf028a 0x74c0f181e10f6e 0x1acc01086730096 0x2d6337817f016a)) (q (w 0x2d40eb844503a5 0x17ea05ac17f05de 0x2d414581cd0176 0x1bac0858bcc8177) (w 0x68c05a82790042 0x5fc0c182ed0926 0x1bea06cc5ed0176 0x89c1308037198a)))) (q (q (q (w 0x12c01082fb02da 0xae415081070466 0x68c13c819501b2 0x2ec0ea85990926) (w 0xbbc17681830516 0x29405a817f05f2 0x2d611081d6814b 0x9b205dc58100f1)) (q (w 0x2942ed804b09f2 0x7b411881d681b3 0x5fc0c6804a81cb 0x2d4145866b0ef2) (w 0x364072818305de 0x5fc05285db0096 0x2eb403c40a58382 0x36627b826c816b))) (q (q (w 0x208a072c5630bb5 0x23436040e789ee 0x29600980a4811b 0x2a2081c55500f1) (w 0x9cc393411f89f6 0x4be20d8988824f 0x16d40ef81e70545 0x60e27d826482ff)) (q (w 0x6ca0c4c2ab112d 0x874639418d8706 0x65608986c8831f 0x31cc287847905c1) (w 0x6ca0d1c9ab0b6a 0xdac00d831d0316 0xc4087840906d2 0x6440c981e88037)))))) (q (q (q (q (q (w 0x69e02b80108323 0x6ce36f89e70dc1 0x19720dacc0500f1 0x1f120e0c6630992) (w 0x52430d861d1742 0x27c0af4149828a 0x57e0cb8268813f 0x2c0c10a80530e55)) (q (w 0x2f8412140538436 0x21e0438736832f 0x2daa0e6c7470de9 0xdfc3f5808b00b6) (w 0x364049405b88b2 0xb4c03c408b977e 0xafc4768b0c81b3 0x74e62d8145057a))) (q (q (w 0x87c3ac8a930e3d 0x26f4641814505b6 0x74e62d81d30042 0x320c0e9807500f1) (w 0x145462d8021137a 0x33a2094c12903a7 0x8435f81d311ba 0x1afc07181d31a62)) (q (w 0x299409441d58042 0xd5a094c1d5086a 0x7562da8217043a 0x54c22c84150525) (w 0x134439386fb060a 0x58c18b801f0a16 0x179427241d78ca6 0x18c20efc23b09e2)))) (q (q (q (w 0x1c9c4ad81d71676 0x16bc23b8725073e 0xc1414b831703be 0x75e18b86fb03be) (w 0x4620efc0f508f5 0x4208cc633033e 0x41c442419f866e 0x79e155852a83c3)) (q (w 0x1c920fdc43d0849 0x22ac31842159156 0x7ee0fd821507d6 0x79e01081e70c55) (w 0x8563c08113165e 0xfac06d8ac70e49 0x79e08981e6842f 0x86e2da87710aed))) (q (q (w 0xc5c0eb849b1079 0x11ec0fd84331156 0x8765638d2c83f7 0x3554241422181b6) (w 0x9140db805f06ae 0x16d401080030746 0x1cc3634227802a 0x5fc28740738b0a)) (q (w 0xc5c10d83571792 0x16d409e8ac7020e 0x5fe00a80db003e 0x882114c22b0451) (w 0x10cc1ef821702fe 0x156403c421783f6 0x1e34118c6410443 0x18a211ac2170467))))) (q (q (q (q (w 0x85c3c68643042a 0x85411380a2842b 0xf7c10b8631046a 0xc1a051c1fb0866) (w 0x94210acd71005e 0xfac10a801502ba 0x85e082801f07be 0x13cc31c802f0c75)) (q (w 0x10cc10b863109ee 0x84023421783f6 0xfac3b581cd0b0a 0x22fa023c2170146) (w 0x2544378815b078e 0x1b2450e86f70852 0x17c01b852d016e 0x116420a80210746))) (q (q (w 0x541ef801f028a 0x54402381fb0866 0x28c0cf82170146 0x1e211ac7b3042e) (w 0x442b3824380e6 0x7ec0238235044e 0x85c05183df0866 0x1e3410b8230808f)) (q (w 0x22fc3144235808e 0x159c1e38011044e 0x51422c841503f6 0xf7c00f82170146) (w 0x28e11a8433008e 0x85c05181b10c85 0x169431e4047808e 0x11c4cc40a388b6)))) (q (q (w 0x91424c41fb81b6 0x2be43a142178506 0x1d52113c0db008e 0x1af211ac725049a) (w 0x1222126c6b50a46 0x17c00180290106 0xbc010844f0506 0xd9c0b04083808e)) (q (w 0x20c10b88850282 0x11c1268021089e 0x1e6411a80db005e 0x16d411383f7005e) (w 0x209c041c0470866 0x161808e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1841990940500246534),(1,123710024900743),(2,15435980910),(3,1035930179346489371),(5,75566387139613603042926706),(6,8892366595149639155826),(8,12214255649),(10,1121520017240039538),(11,5030347103592027058025265925341190),(13,18278913423191436850020331786206445595),(14,272377034186566954412335693838),(15,15101321425),(16,1581239),(17,1695026796544908372798683793834040585590530054),(18,1035907085978050593),(19,123707273224246),(20,12483215470),(21,136904164319346),(22,1080985969245421601),(23,129208120254578),(24,5301862411),(25,123158390112289),(26,126456052007022),(27,107215269855265),(28,64878904205359),(29,1013409983864447095),(31,69518842834399787529543702),(32,9224214309501433757843),(33,100065759617112),(34,67077927714871),(35,14966521945),(37,46),(40,123155503865974),(41,72846045642420125663625249),(42,842273747042017394),(43,7718420535),(44,1126029114626662539),(45,41543243228483628504090398776739758225),(46,136354877882478),(47,1013432524591038578),(48,8264979065136010756118),(49,8634085111984821108816),(50,1099002568859394162),(51,1008906380075794464),(52,126456320417824),(56,64878904459323),(57,122607761317913),(58,79172287078433),(59,864759855918301216),(60,8188248174),(61,1040428832043696207),(62,9150449851751736344654),(63,127008693510258),(65,74962071790207935732514841),(67,123158188228641),(69,1035951072483368993),(70,8855274924974552252467),(71,100066028355662),(72,58829174169647),(73,1035951072483262497),(74,1099002568859426930),(75,1121520014421336178),(76,100617461874802),(77,123157450194977),(78,105563586183201),(79,72540050700375932484665366),(80,581900131001009057678153007218),(81,72543924683303084637151256),(82,107213860454534),(83,1080966172600033338),(84,67078129041473),(85,8188125263),(86,136905372786914),(87,67075175612435),(88,131956496654447),(89,128658296488054),(90,6862846396840845164654),(91,105563317993505),(92,1035892792863875107),(93,68727396524142),(94,132506252222609),(95,552179897323437446788677681266),(96,67404735728989130095534225),(97,14228807835),(98,1126036808322687090),(99,7718240326),(100,68723839295520),(101,8117409665079062012051),(103,869297544232173725),(104,1121511768487010418),(105,1015919),(106,247613398214215838445227622410),(108,9150449818766320451648),(114,1035908187906162807),(115,56630151036942),(116,67078128787475),(117,1126029664987136204),(118,8892389113699008675954),(119,8188248177),(122,925807),(123,9224218816400467427350),(124,614088988508734372709862440986),(125,9150593972434954092576),(126,837753100084658209),(127,517949695235383321),(128,544751652661722347974299893793),(129,67078330409070),(130,131956495761519),(132,74055377434543204695646322),(134,68726657867805),(139,128655343714396),(140,123155503128600),(141,1121525515335147634),(142,16644014199),(143,549504031027372079),(146,8855473083358156472367),(147,16107143279),(148,128655813328993),(149,116561924391106),(150,1085491219483205826),(151,126451287072861),(153,1080987613546823792),(157,102262903267360),(164,74960521907901035152941085),(166,1121520016837673154),(169,1013429226861772953),(173,68727396507727),(174,75264524642104469267742834),(175,752166012648308758),(176,74962071790207939826155545),(178,64874877313046),(181,1117015865373171770),(182,136905372786883),(184,72846082666520359931740305),(185,74961702850853658038632600),(188,272377034887687361993560440846),(189,1080925487582634016),(190,8892344075503711551645),(191,616562149869693436996801003545),(192,873796743799586950),(193,837730557948715040),(194,262473513392659557448776220682),(195,72846082666534653650280601),(196,4612230989720387518496),(197,1751918947952836614),(198,14315182362938596630609),(199,1085494517749325969),(200,9224493548622859886706),(201,136905640812658),(202,105565599039515),(203,1008911882130513953),(204,105563585888289),(207,100063746310177),(208,20771662187726601369143032175720366114),(209,4888632710183491549182278063333530),(210,1823983689890152463),(211,100063276548129),(212,33249149680976860799041553),(213,11419342047737176324653676721018084346100363444230),(214,126455112851590),(215,8892371075658583056529),(216,8389574766),(217,1116994969887686714),(218,131949583581231),(219,124257364795506),(220,30239925518358),(221,66498742295524109997809816),(222,75264524615086169098813597),(223,1121528813870252205),(224,1117024659453141020),(225,5301862426),(226,15704440942),(227,63228831457302),(228,66526359732246),(229,69518547821607545739591696),(230,1116998270905679905),(231,126456051728466),(233,128649974784033),(234,8892335045212833456242),(235,8560302682720655237198),(237,9187537018878160076914),(238,58829174071322),(239,942193),(240,10402136089),(242,4169401053255070572558),(243,55313964620584720036790296),(244,1126034061355532402),(245,1121515617918664857),(246,16846250098),(247,129208120270962),(248,136904701403248),(249,8302039239802601447538),(250,562985691509022752),(253,122605747986457),(258,117269494144196338226946082),(259,1013431425616593053),(262,1117015865776078881),(263,8188223598),(264,4612194960923368357905),(265,75264524660127665414217922),(266,1117016410700005487),(268,33247858381870653994434574),(269,9187482970184066965658),(270,12482510870),(272,8188272750),(273,8633724803119682158618),(274,1085491218207809689),(276,137445597929523),(278,128655746629746),(280,1116976278659776536),(281,136349643292696),(282,1117019159478861849),(283,1085489568873054241),(284,100617461899411),(285,15705333875),(286,1117019159613300846),(287,1017936123883069554),(288,134705409581170),(289,1004402780381495321),(290,102816619585650),(291,100617327632498),(292,531487981908189222),(293,128655343665262),(295,837753097937174575),(296,1884271),(297,12483149927),(300,67078128787503),(301,864759855918473248),(302,1058472921125290006),(303,138005152817266),(307,837705267973193754),(309,53332220182560),(314,8633941019884408799279),(315,1035894991886966816),(318,136354878406766),(323,1966191),(324,15436038262),(328,136355885293748),(330,864793392700719136),(331,1121523865665241282),(333,1067421839351775292),(338,1008906380277301344),(340,864776895597092923),(342,128655343607866),(343,563016478237302816),(344,53332488618016),(353,837770147145310240),(354,8228058599376661930063),(355,6510321742),(356,136905641074802),(358,75564763501787971628490785),(361,1116998268691046464),(362,35738154827808),(363,43433863626774),(364,131948911910927),(368,75564763632450092364177562),(372,284756435243629658348332335110),(378,75263934305749616066535569),(379,8302034753245873905809),(384,508942496047685664),(387,136354877866095),(388,75263934305757314929655965),(394,9039954061839685836914),(395,131956496654414),(399,67078129066063),(401,127558852821201),(402,8671010165468115255410),(404,16711819465),(406,8302034738949739716753),(411,8188182583),(419,1085491218207842461),(425,1085484072456175761),(427,1125998874433224818),(429,8302025737250526142609),(434,8892344075502973329561),(439,619038028841328940492120096921),(441,9187564043225643262066),(443,98967926169768),(444,1818747),(447,619041354937035052439700111520),(448,98967590600871),(451,9187564043226247241842),(452,4888617846137127259714761394430097),(453,72846082666528056580219033),(455,563013732813725725),(456,1085494517279621265),(458,9187564043225978699970),(459,9187564043223227007144),(462,68727195131983),(465,136903694655602),(466,1035933477075992609),(467,9187564043226246914162),(471,7919640601),(475,127005674012840),(484,67078129066031),(486,127006882013353),(489,7718420587),(490,616562149832799962598647005329),(498,136904768757913),(500,1085496168560591049),(504,9150639005689361801330),(507,137455598067826),(511,136904701452441),(512,1085495066498539680),(514,136904701190259),(524,1008889883777048600),(528,544757697290793403921059741836),(535,15704473718),(541,53332488445984),(542,16643973235),(548,1117024656701653102),(550,14899699826),(551,1035933473317584918),(558,136354877857907),(560,194621209362531),(561,194621209395299),(562,136347428741198),(564,12483256435),(566,7919788133),(568,136351656632435),(570,1126007121710071922),(571,136347294523470),(573,942190),(575,68727396425807),(577,1004405533187612826),(578,47153420190272548759887888),(579,55313890779558633003147278),(581,1058473471284396146),(587,544997684231815238),(595,136904768397426),(598,1080992019110232232),(599,9150670557827942711496),(600,1004418178309595250),(602,3691249678),(603,68725986779168),(605,1121528813870030962),(606,4612194984014454939695),(608,102265050628110),(611,126454038650904),(614,1007731),(615,12483526683),(617,1053928084376207393),(619,136904768389235),(620,1121528813870391449),(629,7718273083),(632,15705358447),(639,62129319829521),(640,37783101264017565820608544),(641,67078129016879),(644,131956831371382),(649,684600475580104728),(651,131957099806838),(653,1917039),(657,56630755057686),(662,105563317452833),(681,136355885252788),(695,563016481592770585),(708,15704481907),(717,105563586428961),(722,563012083009732687),(737,1121528813870399688),(740,62126769537056),(741,5050916748228279694518374927654944),(746,16711876725),(754,1085496168560730313),(756,1121528814205984976),(762,1085496716772614289),(768,15705358563),(786,136904768463029),(790,3758546982),(804,68725986951200),(806,1004401684494221423),(810,72542633375181981325058062),(818,864774695634198560),(826,68725987016736),(828,842259452384034894),(829,819740899390382112),(831,10469924942),(837,15772401851),(841,12281446446),(846,1035933475599663168),(849,909415),(865,851247403742085146),(900,7084252321034669391886),(931,1116976278525190177),(941,79167991529494),(953,131956831281254),(957,16108011631),(959,463924642990972975),(960,3959685142),(962,123157785346075),(964,15772401778),(965,119303521828929),(966,10201554968),(972,16644882551),(973,3959685134),(975,16644489335),(983,8892344075504450085024),(985,1523835),(988,869296994744795292),(991,12214829175),(992,5608458752491461664792),(996,136351925067834),(998,131954281144384),(1004,105563586494497),(1007,131955691233424),(1008,3959603214),(1010,8892389092256384262289),(1012,15704998011),(1019,12885811264),(1033,85770228736025),(1034,16108044399),(1036,1053965465556877359),(1037,128657893744736),(1042,4501487472134567878682),(1043,63227824627737),(1047,1085496168627437740),(1052,3959873568),(1056,85772108693537),(1061,463901001410535438),(1062,508960090113040416),(1065,15704383535),(1067,132504104575136),(1070,75264524556531677361733805),(1078,1013431976446238880),(1083,4353927045738278764551),(1090,2147696665),(1092,563017027993165874),(1098,85771571658799),(1101,549504033309073455),(1107,30226207992195121533763590),(1109,909391),(1116,515043509127709532471063355532),(1126,8389550109),(1127,122608499925145),(1131,5906153527),(1132,15436046438),(1134,106115422724249),(1147,68723436568605),(1149,1013431976244936864),(1150,123708011675801),(1152,126456119574696),(1154,1085481872359006368),(1157,1085496168560664777),(1159,43432387198993),(1161,132504104468625),(1165,1116998271174115361),(1166,136904701575337),(1167,1121530463808970968),(1172,63228831531087),(1180,1013432526269063356),(1184,126458870489184),(1187,127005875314838),(1192,9187564032778806075537),(1197,8389279773),(1198,3959685145),(1207,562985691509030944),(1217,136905372786904),(1219,68726658031645),(1220,15436054639),(1222,237593),(1227,4612194984015730008111),(1228,7718240278),(1231,106115422748829),(1237,8228090130622240235674),(1242,247613398214211334845600251910),(1246,128655075237994),(1249,14564352146),(1265,58830046748698),(1266,2147721230),(1277,63228093333537),(1281,9664061455),(1282,43433863675926),(1283,5906251831),(1284,123158188392481),(1289,122608499826841),(1290,105557411618831),(1292,837768498281513018),(1310,106115422920864),(1320,1035907086582145039),(1328,136904701575369),(1331,123708011520145),(1334,1085491219280551951),(1340,1080963972637270070),(1341,32437740740622),(1344,7969808679346547925128),(1345,100059182391311),(1347,131953878499355),(1348,106115020071065),(1349,106114214731921),(1352,4612235521361185701980),(1354,58829241442318),(1362,15436054599),(1371,136905574195431),(1372,67077927419930),(1379,5301862422),(1404,66528171204630),(1409,123155772473377),(1411,66801121396440150633087129),(1413,123708011577497),(1417,98967590600782),(1421,9187564044875917443254),(1431,12215058455),(1449,43434669105174),(1451,123158188490785),(1459,106114483200145),(1461,8744693534779314937998),(1470,72846488431801645016768544),(1471,136905574064281),(1475,1080966173405634672),(1478,1053965470590263392),(1483,66498926925102680015872140),(1486,4612194960923368480800),(1495,43434669105184),(1497,105565599522880),(1503,123158187851809),(1504,68727597703200),(1514,909419),(1515,14563565623),(1519,85767141990461),(1522,1121528813870096557),(1523,43434400669728),(1526,105557411495958),(1529,15435948079),(1533,15436529783),(1534,1049461873043996824),(1535,126456320352314),(1537,43433863675929),(1538,16107036719),(1545,725148263845945392),(1548,131951865233435),(1551,6752183931398162604046),(1552,102262903144462),(1555,864791188308713504),(1556,6752003753328140017678),(1562,864726316787032096),(1563,864793387331870752),(1568,136905372786777),(1583,102266795638811),(1589,873798942822842502),(1592,1007694),(1595,15503745206),(1597,1053965470992777249),(1600,4612235521361185693788),(1601,1917051),(1604,123158188458017),(1611,1121528813870252141),(1614,7718240311),(1619,864793391291850816),(1622,126456051982451),(1623,837755299107913761),(1626,837748700762988576),(1628,1040455771689918624),(1632,128655746261056),(1633,12214452247),(1634,43433863675930),(1636,126456723005504),(1639,102258474082319),(1647,106115422855328),(1650,873798944970449034),(1657,105562780581921),(1658,5302083616),(1666,25840670941201),(1667,837755302799065120),(1675,85772108152865),(1678,1116992773616238712),(1684,132504104444049),(1687,102257735761942),(1692,563012082338488352),(1694,9187564044875917402320),(1698,1008911882129981473),(1702,12483256398),(1706,1022419930287661190),(1714,1117015860943790113),(1721,15704490095)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576592 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x9442b382630485 0x10cc0418161005e 0x8441386c48107 0x1bda0b0c047039a) (w 0x3cc2b7421782a2 0x584010821715f2 0x3cc413801081e7 0xfc22740f3808e)) (q (w 0x8401fc0db0a5a 0x10cc04180f3005e 0x1cc1444161808e 0x3cc017879902c2) (w 0x2fa039c4330106 0xfdc67a86df07e2 0x1b1400186c50b6a 0x73419b822d0e4a))) (q (q (w 0x1cc64181fb042a 0xaf41db40838866 0x2d9c0b482df14ce 0x8468e890f0c36) (w 0x1c9411a80db0106 0x882041c0470866 0x1cc0418c830a36 0x20e023851280e7)) (q (w 0x18ac319841900e6 0x97431c40f380e6 0x8ac00b41618a46 0x1564023892904de) (w 0x5e03986430c82 0x18e427b80730461 0x2cbc0708017005e 0x1e34318816101ae)))) (q (q (q (w 0x5e039804701e6 0x11c59781610865 0x5e03980170042 0x10e01080470085) (w 0x5e03980170c61 0x18ec5ea80730465 0x31200bc073002e 0x12a039c0170b6a)) (q (w 0x3141db40f3973a 0x58601580c58b6a 0x7361d38ac7062d 0x5c219806902c2) (w 0x120a10ac0db08f6 0x16d4039835703c2 0x85412280170056 0x12dc03b41e188f6))) (q (q (w 0x1de2b386b70f7e 0x1dc10ac02700bd 0x1de23d856703c2 0x4f41ec840700c1) (w 0x184122848280c3 0x1cc1ab813d020e 0x5c01580470b6a 0x6dc17980be80e7)) (q (w 0x1cc02f8003043a 0x36c03b80170056 0x2ff42ba407388f6 0x2214083821b0762) (w 0x36c023806101a2 0x270a030c0170326 0x34421f84470196 0x18402f802902fe))))) (q (q (q (q (w 0x18603b847b002e 0x1dc03983af0549 0xa2039c07700a2 0x78c07b407780ee) (w 0x10fc22383f30842 0x17c03b817f03e6 0xac030835700e6 0x36c23d80170b6a)) (q (w 0x12c0c187f680c3 0x34203bc06100e7 0x193431281310186 0x126c223814d06ba) (w 0x34f41d3816d070e 0xac017815d0bd2 0x17c1288105003e 0x5c03b81fb0866))) (q (q (w 0x3cc398406180c2 0x95c21f810080ef 0x12c40c881e90aee 0x159c1ec839901a2) (w 0x3140c98011165e 0xac02385b5076e 0x22e2061cc89002e 0x11641fc83f30376)) (q (w 0x298410340c580da 0x7c06180c5087e 0x32243ec80b7006e 0x7ec0158061028a) (w 0xee45cb40cb802e 0x1b44a88be506e6 0x184023803e80db 0x84033403f8196)))) (q (q (q (w 0x186023803f075e 0x1adc2b380510549 0x14601f802100c2 0x9c35a89870c95) (w 0x1862b387bf137a 0x19e1d184b11271 0x116c114815f0925 0x7341db40cb8b6a)) (q (w 0x1841ec839900ce 0x845978047005e 0x1440fd8015007e 0xd1c3294061802e) (w 0xd5c5638317131a 0x16d40e7839900ce 0x2cbc00b81fb002a 0xfc0108061008e))) (q (q (w 0xbc28d405180a2 0x7ec06dc25100c3 0xd5a028c0510866 0x16d424d84a70802) (w 0x169432d40f38056 0xc5c0a388130266 0x18742d2861681ef 0x53c07b8b670c2a)) (q (w 0xe640658067076e 0xc5c1ed83d90616 0x514023802f01e6 0x14400880dd0ace) (w 0x7ec00a803f0042 0x72a033c0170866 0x12b415e808f017a 0xe8c25383f905be)))))) (q (q (q (q (q (w 0x3742b38145008e 0x5c0fd80150022 0xfc0108067029e 0x1962047c0510866) (w 0xc5c0e58b670a46 0x53c0478357120a 0x7c00a8067028e 0x159c06e81fb0866)) (q (w 0x8402881450022 0x5c02385b5007e 0xfc0418632807f 0x12a028c03f0232) (w 0x38c07081e70046 0x1e343218999165e 0x11c31889290abe 0x107c4da4023807e))) (q (q (w 0x4dc4fd8413018e 0x266401180df01c2 0x188431a8047073e 0xfc318878d0c86) (w 0x18c412d86428047 0x325c31e4067807e 0x17c423085a50972 0x2bc01888770002)) (q (w 0x188400b804700ce 0x11f43c68643003e 0xbc31d833909e6 0x144318862b0046) (w 0x28c0054067807e 0x2dc06180c5074e 0xbc31d8067028a 0x18c4321801f0b6a)))) (q (q (q (w 0x18ac011801500be 0x5600b8051007e 0x5431c856308fd 0x5601f86310c86) (w 0x3cc31e40238086 0x187c06581690b4a 0x18ec1858987140e 0x18e4011802f11ae)) (q (w 0x189c59785670a46 0x190c31880150042 0x11c00b803f00a2 0x5e08a8040802b) (w 0x307c10481f50c0d 0x652011ca0501ae 0x116201fca87090e 0x12d4013404187be))) (q (q (w 0x1b82021c67b0112 0x2ae2023c6c71072 0x3a432284cf0356 0x13342af839f12b6) (w 0x5dc0ba820080a3 0x20e069847a80cf 0xb844d583770345 0x127c4ad86530cf2)) (q (w 0x12c03984fb03ae 0xe7c23d801f0b6a 0xa1c21980030106 0x22ac23d408388f6) (w 0x126c23b807c811f 0x10cc04781d7092a 0x11ea03ec08308f6 0x1f603e84330162))))) (q (q (q (q (w 0x942041c0270c95 0xd7a03ec47b00fa 0x31ac26d833d00d6 0xedc103823906b6) (w 0x6642fa81af093a 0x301437d8cf303ae 0x7c00a804b09f6 0x10cc001807d08f6)) (q (w 0x11ec128847b0a36 0x724103804080d7 0x66426c849d0e4a 0x13ec60286fb03ae) (w 0x11ec219801f002a 0x1ac00880e3028a 0x9441cf804b00fa 0xe3c393404188f6))) (q (q (w 0x331432984770d9e 0x24141db8a89099e 0x284c025822509b2 0x54219801f0082) (w 0x33140718c5e80d7 0x840358317140a 0x1ae219804b0082 0x541128905076d)) (q (w 0x10c18b407d803e 0x1ac51e807d011f 0x284c219804b0042 0x1d6a035c0150082) (w 0x1f454484cf017a 0x542198a130096 0x84035801101c6 0x233c02040a38082)))) (q (q (q (w 0xba41ee40af802a 0xdd41bd804f0336 0x1ec0fe81ff0616 0xedc5858203079a) (w 0xc5c0448165015e 0x133c5448433150e 0x1ac00880e3013e 0x12c0518c0508da)) (q (w 0x842af8015099a 0x48c0a4404f8082 0x101454588dd0382 0x2240a18cdf076e) (w 0x13c51e807d062e 0x284c035801101c6 0x8400a804b0866 0x330c697404f8082))) (q (q (w 0x84025804300d7 0x19fa03dc4330082 0x2c4a03ec4cf05ae 0x7c1128905058a) (w 0x27e020801502de 0x27c18b81c70249 0x38c025807d1512 0x8400a807b0022)) (q (w 0x13e219804f0082 0x11641628b071615 0x38c4cc83df19be 0xc5c02580430022) (w 0x5bc0278a3d013e 0x8400a8433003e 0x270c1d140418082 0x1042da80d1002e))))))) (q (q (q (q (q (q (w 0x10e1e7826a802f 0x280c14a80231969 0x81c270835a8047 0xfc10183910a1e) (w 0x7c1338139183e 0x8c2da83f700be 0x251c04c83b70276 0xbc4298d2f01ae)) (q (w 0x5402584330082 0xfe13a86e48047 0x10cc017804b0046 0x38c69740238082) (w 0x10cc0258023042a 0x128414b40238082 0x10a421582f30256 0x8c1fe84590016))) (q (q (w 0x17c0b1801f0b6a 0x8e21980150082 0x6423180010be1 0x1e0401880e9092e) (w 0x1dac3ab87651842 0xc5c05c8041154a 0x621980690f66 0x1b8200cc0690051)) (q (w 0x10cc020800d0002 0x307c15782048003 0x1b2436f8ccf0316 0x30d2006c6d30cda) (w 0x124000800d1112 0x9bc11582470302 0x34bc06b80df01c2 0x8c3d9804b00e6)))) (q (q (q (w 0xc02085b507ee 0x2ca000c4b30866 0x8c00087b300d2 0x854071821c8003) (w 0x10cc0208001001b 0x12c0d682c28003 0xc020802b0046 0x10400680010866)) (q (w 0x9c3dc40018866 0x5bc01085670076 0x11a006c433002a 0x4010800d0362) (w 0x10cc02080da8003 0xfc2000c001001b 0x355424180bf02c2 0xc0db824505e6))) (q (q (w 0x8e0208433005e 0x159c07180a917d9 0x403f8023042a 0x9e020843300be) (w 0xbcc30081d119c9 0x540db824500aa 0x17c01a80318082 0x10421980270002)) (q (w 0xd45f38c70806b 0x10cc02f8031042a 0x12c01380010082 0x8944828356804f) (w 0x5bc00f80410b6a 0x23c01ac433002a 0x840b78a3d0096 0x42198015004e))))) (q (q (q (q (w 0x8e01180308003 0x10421980610001 0x852000c00104a2 0x10cc3d98041066e) (w 0x44c15580f8804f 0x1ecc2ac87c9023a 0xb5c0ad8a868063 0xfc01880288077)) (q (w 0x12c0208433005e 0x116418a800a8063 0xc41fe8b7f07ca 0x10400a85b5004e) (w 0x40a28433003e 0x1d5c24b87648017 0x9f2013caa50ed6 0x136c25740318016))) (q (q (w 0x16d41fb8153003e 0x5421983fb0082 0x10a42a98094807f 0x192023c4330082) (w 0x11e02384590522 0x18b2024cb530dad 0x1240ce884b059e 0x38c04482d7032a)) (q (w 0x39c01240498002 0x16419a8b6b0d3a 0x90405081db06fe 0x7c02589010112) (w 0xff402f8001028a 0x25c2da802b06ae 0x10cc5bf80030082 0x2443834025802a)))) (q (q (q (w 0x1f8436b404f8d9a 0xec08b40558ac6 0x13c10384a500aa 0x6b4044827101ae) (w 0x1ecc02f80250096 0x1054020802b0016 0x51400f83fd08b2 0x10cc1f280030002)) (q (w 0x81a001c031002a 0xc37d8317094a 0x1164020805f07ca 0x7c00a803107fa) (w 0xe00081450866 0x10410a80490095 0x2e219800b0006 0x2c18b895119e5))) (q (q (w 0xd5c214800308ea 0xff4015809708b2 0x7c00a85b50062 0x10cc02f8001028a) (w 0x1e2001c00d0082 0x8c10a856700fe 0x10cc020805f0006 0x9608888a68017)) (q (w 0xf740a1840b01cd 0x38c2b383a5061e 0x17c0018023042a 0x22400084330082) (w 0x7541c483568063 0x10cc02080150b6a 0xf45408001028a 0xfc3f28459040e)))))) (q (q (q (q (q (w 0x40a2801f002a 0x1042da843307ee 0x1d4416681a08077 0x1dfc3aa87390dda) (w 0x16d40a18107004e 0x2242b381650016 0x85400080e30096 0x10402f80030046)) (q (w 0x1dfc46c40278866 0x16c18d845b004e 0x116420a842b040e 0x8c10a8145003e) (w 0xec2da83f70002 0xc005804b0062 0x9e020843300be 0xc4439c8025039d))) (q (q (w 0x50c46b8523061a 0xf7c0a9834501c6 0x16d41fb8015004e 0x38c044856702ca) (w 0x17c0018023042a 0x2c02584330082 0x10411f8046804b 0x40a28433003e)) (q (w 0xc5c01d8cf2804f 0x2c0138601004a 0x104219805f0002 0x4245bf400b8006) (w 0x5c01585b506ae 0x2c020805f0006 0x159c0e28433002a 0xc02f8023042a)))) (q (q (q (w 0xea005c0410866 0x104082851b005e 0x10a442e40238866 0x5c22c864d03aa) (w 0x33cc01183fd0056 0x2c08288ab0df6 0x51400f80150006 0x104219805f0002)) (q (w 0x159c00680288007 0x400180210022 0x32e422d85a48017 0x30641b784d3112a) (w 0x50c4cf8cdf0182 0x38c02085b5005e 0x12c04480210022 0x5451e8035062e))) (q (q (w 0x10cc0018001028a 0x196427f85fe801b 0xc5c0a18c190216 0x8400880e30866) (w 0x22406080010006 0x28f401a83170096 0xc0008145002a 0x2c4cf800d0866)) (q (w 0x60018001028a 0xe15883630821 0x1e22005c1130f91 0x2c09f400d8002) (w 0xa4005c04b0112 0x65c110820c802b 0x1b7a00ac015002f 0x33d40d9401f8206))))) (q (q (q (q (w 0x10541ef89fa8047 0xe4c22a8457004b 0x540118145046e 0x2c03c40238002) (w 0x54011802f0fd2 0x81c1108710804f 0xe4c22a84571216 0x9c0a28237013a)) (q (w 0x54011802f0fd2 0x1c9a00ac8ab0002 0x5436786e50192 0xaac14d8b7c8047) (w 0xd940cc40278a76 0x429686fb177e 0x5600a80230057 0x7a011c4650791))) (q (q (w 0x133400a86db01ea 0x7c0ef817a803f 0x54016401f802a 0x7e0ef8001003e) (w 0xc6303832d0c51 0x1bc4266831f0dc9 0x7e00a801f05a6 0x1c8401aca870385)) (q (w 0x1e0201ec0150077 0x1c9439a837d0086 0xac201fc7c90ab2 0x13b40e1884d0036) (w 0x1b4c33686d106fa 0x3534077401b99ea 0x6e01e803f0036 0x172401fc2ab0e4d)))) (q (q (q (w 0xf400580418d9e 0x2c017824a8017 0x7c00d8015020a 0x6e00f800c8017) (w 0x1b9c07d818d0875 0x265c37b403d8dd2 0x118401e802f0dde 0x37c0d2818b0bde)) (q (w 0x1e6c3c080850102 0x19c400f847d0d26 0x5400586f10d92 0x2e00586c9184e) (w 0x27436680311a89 0x2c0a88155003e 0x401640318002 0x22461482d6805b))) (q (q (w 0xfc412403d8e3e 0x12c105803d03ba 0x44c0068815005a 0x7c00a80310b26) (w 0xc7c39840318016 0x540178bbf032e 0x7e005879f003e 0x5440a879f0495)) (q (w 0x2c0ac8031003e 0x1bbc27482208017 0x2ecc37a86f10036 0x8f4005c0150016) (w 0x2c1834015899a 0x5400589888037 0x5400d8bc1003f 0x5400589408063)))))))) (q (q (q (q (q (q (q (w 0xd9431c40318062 0xf638280010cb2 0x2ffa00dc01b0029 0x131a01fc0150016) (w 0x9a021c1890506 0x1c640c240278b02 0xa34528804d03b2 0xe4c5f98007027e)) (q (w 0x12cc2c0896f004e 0x7c00a803f0556 0xa0413f800b0062 0x13dc37d40078036) (w 0x3c40908365007a 0x1c0c440278002 0x6c01f8043004e 0x7c018800b002a))) (q (q (w 0x1c2788014800f 0x1dec00a40078016 0x1e2003c00b000e 0x2c22e8007194e) (w 0x540058cc8802b 0xde2003c00d000e 0x2c13e40158002 0x2c00384f08037)) (q (w 0x332403c40078036 0x1b94001879a803f 0x52c01e87728007 0x1a018c6a302a2) (w 0x2c04986a3002e 0x2c02e4017800e 0x2c00b87b30062 0x1a8c00d4007800e)))) (q (q (q (w 0x1e00580070dda 0xe0200bc7b3041d 0xc94075891d09ba 0x7bc0f6848b01da) (w 0x6e0b6849b0236 0x4018c25f0b6d 0x6c1f48ab70b86 0xc4191403f800e)) (q (w 0x5c01f849b123e 0x18c3c58001000e 0x5c00d803f06e2 0x129c1cb401b800e) (w 0x5c24d81bf031e 0x15d2018c01b000e 0x6c01883530592 0x1c24d816d002e))) (q (q (w 0x76033801c8037 0x1c82018c37d0069 0xc601880358082 0xfe36880770e6d) (w 0xd467a86490dc1 0x6400d803f0062 0xc60f281408037 0xd638f810d0ca5)) (q (w 0x70a01fc7b3066d 0x8401f86b518be 0x10e0948b8c8083 0x1aa023c0a70d9d) (w 0x104025802109f6 0x126010819f0083 0x122026c56700e1 0x7e40dc40498f66))))) (q (q (q (q (w 0x2a1c027c0e30286 0x4402484ef011a 0x12602580210082 0x136010804d0021) (w 0x206a02acbd70021 0xb6a02ccbd503a6 0x51412481f70d86 0x84008858d0ace)) (q (w 0x134025821f0226 0x13a02dc0410092 0x4411780750f0a 0x12c020804d0042) (w 0x260c0b5404f80b6 0x3274008405b87be 0x124027805b0042 0x81c33f404f8082))) (q (q (w 0x1bec02a87af08a6 0x840a2804d1156 0x402780490082 0x1b841888050809b) (w 0x1ebc22986cf040e 0x26641ee83df063a 0x38c2b3814508fa 0x1b4c36680210022)) (q (w 0x134024804f073e 0x1cba024c0010082 0x1644021404d83a6 0x159c281804c8087) (w 0x10400880430096 0x1243c440438042 0x2862021c0010086 0x32bc5b38a891516)))) (q (q (q (w 0x1b440ab860701fa 0x145a021c0430082 0x44026c5670fd2 0x345a027c0210082) (w 0x13a028c4cf05ae 0x13e0218049005e 0x133c08b82d70069 0x38c0c38365082a)) (q (w 0x8463b80110096 0x40208043009e 0x5cc53687e0806b 0x40a281bd01c6) (w 0x31dc01a80510bca 0x10400880e30096 0x1e240218021009e 0x4aa01ac0010092))) (q (q (w 0xdc40be88fb0bca 0x333c16b8a95099e 0x436c86cf0d9a 0xd4027802f0096) (w 0x4407180490086 0xd60108041028a 0x8401a8bfb0511 0x1060008170806b)) (q (w 0x1b1a00ac0150069 0x422b40358c92 0x12600084528087 0x1132027c00108a9) (w 0x443640518002 0x16e000868a80ab 0xc2202ec00105ed 0x41b2405f8002)))))) (q (q (q (q (q (w 0x18e00083d480c3 0xbd2032c0010715 0x40de40678002 0x6000823680d7) (w 0x1c6004800f0149 0x1a03ac5670a11 0x5400f4077802a 0x59c033401f8ace)) (q (w 0x1d63d9807480f7 0x543648bff0035 0x1bdc20d800280fb 0xe00a86e7032a) (w 0xc02288891311 0x22c3d9807d045e 0x7a001c00d002a 0x184318401f8f66))) (q (q (w 0xf601e84f70ca6 0x131c01388f70ca2 0x2ffc117898901fe 0xc03a801f007e) (w 0x540058003801a 0x5400d86c88017 0x132a00fc0151a8a 0x9e17982ef00e2)) (q (w 0x15843d981b50095 0x18620d85ca808b 0x15843d982590e4d 0x310433a40718096) (w 0x13ec00f40758dce 0x47c367401f8d9e 0xb1c2e5407d8f66 0x1f403c84fb0e2e)))) (q (q (q (w 0xc00a807100ea 0x1142b0800b0f66 0x13ec5df40718096 0x54025807100ae) (w 0x543e6807880af 0x84c02b40718f66 0x2c022849b02da 0x30da001c00d0006)) (q (w 0xc026400b802a 0xc278803e808b 0x1b64030875e809b 0x13d440c80590dde) (w 0xfc00180150096 0x15e026804500ee 0x13a02cc23b0159 0x4b41018d3d1826))) (q (q (w 0x1641d38387105e 0x15c6b98cc1055a 0xfc03b81f10936 0xc02284fd009a) (w 0x106c2804003802a 0x1ab436086b70d8e 0xfe00180150d5e 0xa2022ca7b0c3d)) (q (w 0x13636b85630ef6 0x1343bd87b304ed 0xfe349803e809b 0xfc02bc0150035) (w 0x49c064804680c3 0x1b9201fc03f00c2 0x1b9c00a8a150062 0x6c01f80150de2))))) (q (q (q (q (w 0x6e01f8c05002a 0xfe3738d390ded 0x5436782a905a9 0x1861088484808f) (w 0x543648a150e11 0x12c44d807080eb 0x134017801a80e3 0x1c42348c8300f3)) (q (w 0x320c5c3807880e3 0x1c60258071036a 0x1c203cc07b0ca9 0x1ec03a407d8abe) (w 0x1fe66784c080eb 0x1d41058047175e 0x6c03b804b00f6 0x300c044804480eb))) (q (q (w 0x18c4682860c808b 0x300c31a801c8103 0x7650180810b62 0x1fc03084cf0445) (w 0x1d4005820b008e 0x13403e802f0276 0x122017c04b0036 0x11e1ff8163040e)) (q (w 0x11c501879b049d 0x6c03b800b005e 0xbe0258075009a 0x1d401783fd0039) (w 0x6c025800b0416 0x2e01d807700e2 0x12c18082ab0e29 0x2c37186cd0e16)))) (q (q (q (w 0xefc031400b802a 0x1f641fe8b7f00ba 0x154095401b80ce 0x17c1fe87df0652) (w 0x54504859b016e 0x760058077028a 0xb45df84ed002d 0xbe006800b002a)) (q (w 0x12c5df84bd1a89 0xb4043802f18f6 0x7400d800b002a 0x2c03b8145002a) (w 0x1c1c26880268037 0x1c5420a89e31522 0x2dfc3d980490a72 0xdc003811307fa))) (q (q (w 0x2c0a280150066 0x6c37d870b0d9a 0x332412986ec8017 0x4bc275401b802a) (w 0x13c45ff8941001a 0x262200dc01b00ae 0x13c401e800d119a 0x3c4005801b0032)) (q (w 0x2ffc4ae84c6801b 0x36034800d0052 0x1f0200cc0150cc9 0x114601821900f6) (w 0x1ec306401b8112 0x19dc38c8d070352 0x1dc00c824f0036 0x7c00a8c348033))))))) (q (q (q (q (q (w 0x1cc02b401b8096 0x6200dc0150036 0x5402583e500e6 0x2c00680770936) (w 0x2fcc00b400d8036 0x1bc09a40178096 0xe540f58625019a 0x2d5c1ff898309ae)) (q (w 0x340a280151912 0x1dc00580170936 0x126c056823b0426 0x5e005801700ee) (w 0x6600580150001 0xe5a00dc0ab0125 0x6c25d806d035e 0x2740358bbf1912))) (q (q (w 0x5140088019002e 0x5403b87b3001a 0x2d2001c00b0006 0x4c00484f701ca) (w 0xc38286fb001e 0x240b680068013 0xe00a800b0006 0xadc00140078566)) (q (w 0x2e02880028013 0xa006c05b0005 0x29e401a4003819e 0x1e00388fc801f) (w 0x1bdc377839d0dc9 0x133465682888027 0x16242b0842e802b 0x27940414017801a)))) (q (q (q (w 0x962007c00f0d6e 0x1ad411d8b1b08e2 0x3400786c70b02 0x5c00a804b1506) (w 0x2246148a04801f 0xc437340158416 0x5e37886e5142a 0x301400cc0150045)) (q (w 0x54010803e8037 0x1754640401d980a 0x162433a82c707be 0x7438f87170e4e) (w 0x76006804b001e 0x30140108019002d 0x12c007801d0b12 0x30141e94017801a))) (q (q (w 0x3402580170eb2 0x340108012802f 0x3c6028015001e 0x1ec5ef40158096) (w 0x1b940d485c90c1a 0x8400a87190cee 0x3c00b804b180a 0x301401080d8802b)) (q (w 0x5400685890096 0x12c007801b001e 0x5600a800d0b12 0x1d944c380790cb9) (w 0x1c840258c050042 0x12c60284490eb2 0x3c00b801505b2 0x162007c00d0096))))) (q (q (q (q (w 0x12007c00f001a 0x12c007800d10a6 0x10f401c804a800b 0x214c05d400f800a) (w 0x14232804b001a 0x11ea002c00f0e4e 0x2c0a007c04b180a 0x4a00ac1451226)) (q (w 0x26c0294013801a 0x51400a8d290006 0x89400383b68007 0x1e0a288571082) (w 0x104003800905bd 0x140a280130006 0xd242064003801e 0xc4406a89b502f2))) (q (q (w 0x1d1c032891a800f 0xeb41f083531aca 0xf7c2368983000e 0x2664087811107ba) (w 0x5942668143073e 0x401584fb0112 0x12c00780030596 0x1400880e30abe)) (q (w 0x2fcc0d380048007 0x31ea001c0030096 0xac043839d001a 0x9402140078042) (w 0x40038393009e 0x840028145001e 0x1c52000c00b0006 0x34383800b073a)))) (w 0x10df6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h15 h31 h43 h45 h79 h87 h92 h95 h103 h107 h109 h119 h123 h126 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2576592 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1155 u31 31) u151 151),(R Z2271 u107 107),Z3899⟩,⟨(R u15 Z314 15),Z1412,(R Z2615 u179 179),Z4008⟩,⟨(R Z615 u92 92),(R u98 Z1737 98),Z2875,Z4090⟩,⟨(R u82 (R u65 Z864 65) 82),Z2021,(R u63 Z3125 63),(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1229 u87 87),(R u45 Z2336 45),Z3920⟩,⟨Z400,(R Z1496 u95 95),Z2681,(R Z4028 u87 87)⟩,⟨Z671,(R u34 Z1810 34),Z2943,(R Z4110 u103 103)⟩,⟨Z951,(R u45 (R u43 Z2077 43) 45),(R Z3200 u190 190),Z951⟩⟩,⟨⟨Z187,Z1271,Z2463,Z3938⟩,⟨(R u65 Z449 65),(R Z1548 u126 126),Z2732,Z4046⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R (R Z1900 u103 103) u109 109),Z2977,Z4146⟩,⟨Z1023,(R u98 Z2161 98),(R u63 Z3269 63),Z1023⟩⟩,⟨⟨(R u65 Z239 65),(R Z1337 u92 92),Z2512,Z3959⟩,⟨(R u43 (R u15 Z530 15) 43),(R (R Z1656 u95 95) u128 128),Z2795,(R Z4064 u126 126)⟩,⟨Z815,Z1959,(R u63 Z3031 63),Z4162⟩,⟨(R u82 Z1107 82),(R u43 Z2226 43),Z3560,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1190,(R u45 Z2285 45),Z3903⟩,⟨(R u15 Z320 15),(R (R Z1469 u31 31) u157 157),Z2624,Z4013⟩,⟨(R u15 Z621 15),(R u98 (R Z1745 u66 66) 98),Z2904,Z4095⟩,⟨(R u82 Z906 82),Z2052,(R u63 Z3135 63),(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1233 u87 87),Z2368,Z3924⟩,⟨Z404,Z1503,Z2692,(R Z4032 u87 87)⟩,⟨Z716,(R u98 Z1836 98),Z2948,Z4133⟩,⟨(R Z964 u87 87),(R (R Z2112 u107 107) u109 109),(R u63 Z3233 63),(R Z964 u87 87)⟩⟩,⟨⟨Z194,Z1280,Z2470,(R Z3943 u87 87)⟩,⟨Z486,(R Z1552 u126 126),(R Z2748 u119 119),Z4050⟩,⟨(R u15 Z779 15),(R u34 Z1916 34),Z3001,Z4150⟩,⟨Z1046,(R u43 Z2174 43),(R u63 Z3273 63),Z1046⟩⟩,⟨⟨Z281,(R (R Z1367 u31 31) u155 155),Z2538,Z3983⟩,⟨(R (R Z560 u79 79) u107 107),(R u34 (R u1 Z1668 1) 34),(R u63 Z2808 63),Z4071⟩,⟨Z819,(R (R Z1979 u47 47) u167 167),Z3071,(R Z4166 u126 126)⟩,⟨(R u82 Z1114 82),(R u43 Z2231 43),Z3639,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1202,(R (R (R u45 Z2300 45) u47 47) u173 173),Z3911⟩,⟨Z353,Z1478,(R (R Z2645 u119 119) u123 123),(R Z4018 u87 87)⟩,⟨(R u45 (R u15 Z633 15) 45),(R u43 Z1764 43),(R (R Z2910 u119 119) u128 128),Z4100⟩,⟨(R u82 Z912 82),Z2056,(R u63 Z3139 63),(R u82 Z912 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1251,(R (R Z2380 u109 109) u126 126),(R Z3928 u103 103)⟩,⟨(R u1 Z423 1),Z1516,Z2699,Z4036⟩,⟨Z721,(R u98 Z1841 98),(R Z2960 u123 123),Z4137⟩,⟨(R u18 Z985 18),(R u98 Z2145 98),(R u63 Z3241 63),(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1290 18),(R Z2482 u128 128),Z3948⟩,⟨Z501,(R (R Z1628 u31 31) u160 160),Z2753,Z4056⟩,⟨(R u15 Z783 15),(R u98 Z1938 98),(R Z3016 u126 126),Z4154⟩,⟨Z1069,(R u43 Z2185 43),Z3325,Z1069⟩⟩,⟨⟨Z293,(R (R (R Z1392 u92 92) u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3987⟩,⟨Z565,(R u98 (R u65 Z1694 65) 98),(R u63 Z2817 63),Z4075⟩,⟨Z823,Z2011,Z3111,Z823⟩,⟨(R u82 Z1121 82),Z2242,Z3774,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1225,(R u45 Z2331 45),Z3915⟩,⟨Z392,Z1490,Z2673,(R (R Z4022 u87 87) u103 103)⟩,⟨(R (R Z666 u79 79) u109 109),(R (R Z1794 u103 103) u107 107),(R Z2933 u185 185),(R Z4106 u103 103)⟩,⟨Z922,Z2064,(R u127 Z3165 127),Z922⟩⟩,⟨⟨Z174,Z1264,(R (R Z2458 u47 47) u176 176),Z3934⟩,⟨(R u65 Z441 65),Z1532,(R Z2721 u181 181),Z4042⟩,⟨(R u15 Z735 15),(R u45 Z1866 45),Z2965,Z4141⟩,⟨(R u82 Z1008 82),(R u98 Z2154 98),(R u63 Z3265 63),(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1323 82),(R Z2487 u128 128),Z3955⟩,⟨(R u15 Z518 15),Z1646,Z2776,Z4060⟩,⟨(R u15 Z787 15),(R u98 Z1948 98),(R u63 (R u43 Z3024 43) 63),Z4158⟩,⟨(R u18 Z1077 18),(R (R (R u43 Z2193 43) u47 47) u171 171),Z3489,(R u18 Z1077 18)⟩⟩,⟨⟨Z300,Z1401,(R u98 (R u82 Z2586 82) 98),(R Z3994 u103 103)⟩,⟨Z606,(R u98 Z1731 98),(R u63 Z2824 63),(R Z4079 u103 103)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2016,(R (R Z3121 u92 92) u123 123),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1148,Z2266,Z3866,Z1148⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1182,(R Z2273 u107 107),(R Z3900 u87 87)⟩,⟨(R u15 Z315 15),Z1413,(R Z2616 u179 179),Z4009⟩,⟨(R Z616 u92 92),(R u98 Z1739 98),Z2897,Z4091⟩,⟨(R u82 (R u65 Z866 65) 82),Z2028,(R u63 Z3126 63),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1230 u87 87),(R u45 Z2337 45),Z3921⟩,⟨Z401,(R Z1497 u95 95),Z2682,(R Z4029 u87 87)⟩,⟨Z675,(R u98 Z1826 98),Z2945,(R Z4111 u103 103)⟩,⟨Z952,(R u43 Z2080 43),(R Z3201 u190 190),Z952⟩⟩,⟨⟨(R Z190 u66 66),Z1273,Z2465,(R Z3939 u126 126)⟩,⟨(R u65 Z450 65),(R Z1549 u126 126),Z2733,Z4047⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R (R Z1904 u103 103) u109 109),Z2978,Z4147⟩,⟨Z1027,(R u98 Z2163 98),(R u63 Z3270 63),Z1027⟩⟩,⟨⟨Z244,Z1341,Z2513,(R Z3960 u126 126)⟩,⟨(R u43 (R u15 Z531 15) 43),(R (R (R Z1657 u92 92) u95 95) u128 128),(R Z2801 u126 126),Z4066⟩,⟨Z816,Z1962,(R u63 (R u43 Z3035 43) 63),Z4163⟩,⟨(R u82 Z1108 82),(R u43 Z2227 43),Z3613,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1191,(R u45 Z2294 45),Z3905⟩,⟨(R (R (R Z350 u79 79) u87 87) u103 103),(R (R Z1470 u31 31) u157 157),Z2630,Z4014⟩,⟨(R u45 (R u15 Z622 15) 45),Z1746,(R (R Z2906 u119 119) u128 128),Z4096⟩,⟨(R u82 Z907 82),Z2053,(R u63 (R u45 Z3136 45) 63),(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1235,Z2370,Z3925⟩,⟨Z405,Z1504,Z2693,(R (R Z4033 u87 87) u126 126)⟩,⟨Z718,(R u98 Z1837 98),Z2956,Z4134⟩,⟨(R Z965 u87 87),(R (R Z2116 u107 107) u109 109),(R u63 Z3234 63),(R Z965 u87 87)⟩⟩,⟨⟨(R u1 Z205 1),Z1282,Z2472,Z3944⟩,⟨Z491,Z1606,(R Z2749 u119 119),Z4051⟩,⟨(R u15 Z780 15),(R u98 Z1932 98),Z3007,(R Z4151 u126 126)⟩,⟨Z1057,(R u43 Z2178 43),(R u63 Z3274 63),Z1057⟩⟩,⟨⟨Z282,Z1381,Z2539,Z3984⟩,⟨(R (R Z561 u79 79) u107 107),(R u34 (R u1 Z1669 1) 34),(R u63 Z2811 63),Z4072⟩,⟨Z820,(R (R Z1982 u47 47) u167 167),(R Z3092 u188 188),(R Z4167 u126 126)⟩,⟨(R u82 Z1115 82),(R u43 Z2233 43),Z3641,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1222,(R (R (R u45 Z2302 45) u47 47) u173 173),Z3912⟩,⟨Z382,Z1479,(R (R Z2646 u119 119) u123 123),(R Z4019 u87 87)⟩,⟨(R u45 (R u15 Z634 15) 45),(R u43 Z1766 43),Z2912,(R Z4101 u126 126)⟩,⟨(R u82 Z914 82),Z2057,(R u63 (R u45 Z3140 45) 63),(R u82 Z914 82)⟩⟩,⟨⟨Z139,Z1254,(R (R (R (R Z2430 u79 79) u103 103) u107 107) u109 109),Z3931⟩,⟨(R u65 Z434 65),Z1527,Z2700,Z4037⟩,⟨Z722,Z1850,(R Z2961 u123 123),Z4138⟩,⟨(R u82 Z997 82),(R u98 Z2148 98),(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1299 18),(R Z2484 u128 128),(R Z3949 u103 103)⟩,⟨(R Z509 u66 66),(R (R Z1629 u31 31) u160 160),Z2755,Z4057⟩,⟨(R u15 Z784 15),(R u98 Z1942 98),(R Z3017 u126 126),Z4155⟩,⟨(R Z1070 u87 87),(R u43 Z2186 43),Z3327,(R Z1070 u87 87)⟩⟩,⟨⟨(R Z294 u66 66),(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3988⟩,⟨Z571,(R u98 (R u65 Z1695 65) 98),(R u63 Z2820 63),Z4076⟩,⟨(R Z825 u79 79),Z2013,(R (R Z3118 u123 123) u128 128),(R Z825 u79 79)⟩,⟨Z1126,Z2261,Z3794,Z1126⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1226,(R u45 Z2332 45),Z3916⟩,⟨Z395,Z1492,Z2678,(R Z4025 u87 87)⟩,⟨(R (R Z667 u79 79) u109 109),Z1799,(R Z2934 u185 185),(R Z4107 u103 103)⟩,⟨Z934,(R u45 (R u43 Z2065 43) 45),Z3197,Z934⟩⟩,⟨⟨Z184,Z1265,(R (R Z2459 u47 47) u176 176),Z3935⟩,⟨(R u65 Z443 65),Z1534,(R Z2722 u181 181),Z4043⟩,⟨(R (R (R u15 Z746 15) u47 47) u143 143),(R u45 Z1867 45),Z2966,Z4142⟩,⟨(R u82 Z1009 82),(R u98 Z2157 98),(R u63 Z3266 63),(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1331 82),Z2488,Z3956⟩,⟨(R u43 (R u15 Z519 15) 43),(R (R Z1653 u92 92) u95 95),Z2782,Z4061⟩,⟨Z789,(R u98 Z1949 98),(R u63 Z3025 63),Z4159⟩,⟨(R u18 Z1081 18),(R (R (R u43 Z2195 43) u47 47) u171 171),Z3491,(R u18 Z1081 18)⟩⟩,⟨⟨(R u15 Z308 15),Z1402,(R u98 (R u82 Z2587 82) 98),Z4000⟩,⟨(R Z612 u92 92),(R u98 Z1732 98),(R u63 Z2826 63),(R Z4080 u103 103)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2017,(R (R (R Z3122 u92 92) u123 123) u128 128),(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1151 u31 31) u151 151),Z2267,Z3868,(R (R Z1151 u31 31) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1184,(R u45 Z2281 45),Z3901⟩,⟨(R u15 Z317 15),Z1447,(R Z2619 u179 179),Z4010⟩,⟨(R Z617 u92 92),(R u98 Z1740 98),Z2898,Z4092⟩,⟨(R u18 (R Z900 u2 2) 18),Z2031,(R u63 (R u45 Z3127 45) 63),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1231 u87 87),(R u45 Z2339 45),(R Z3922 u87 87)⟩,⟨Z402,(R Z1499 u95 95),Z2690,(R Z4030 u87 87)⟩,⟨Z714,(R u98 Z1827 98),Z2946,(R Z4112 u103 103)⟩,⟨Z953,(R u45 Z2083 45),(R Z3202 u190 190),Z953⟩⟩,⟨⟨(R Z191 u66 66),Z1274,Z2466,Z3941⟩,⟨(R u65 Z452 65),(R Z1550 u126 126),Z2736,Z4048⟩,⟨Z777,Z1905,Z2994,Z4148⟩,⟨Z1038,Z2166,(R u63 Z3271 63),Z1038⟩⟩,⟨⟨Z275,(R (R Z1364 u31 31) u155 155),Z2525,(R Z3981 u87 87)⟩,⟨Z541,(R u34 (R u1 Z1663 1) 34),(R Z2804 u126 126),(R Z4067 u103 103)⟩,⟨Z817,Z1971,(R u63 Z3036 63),(R Z4164 u126 126)⟩,⟨(R u82 Z1109 82),(R u43 Z2229 43),Z3632,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1192,(R (R (R u45 Z2297 45) u47 47) u173 173),(R Z3906 u103 103)⟩,⟨(R (R (R Z351 u79 79) u87 87) u103 103),(R (R Z1471 u31 31) u157 157),(R (R Z2641 u119 119) u123 123),(R Z4016 u126 126)⟩,⟨(R u45 Z628 45),(R u43 Z1751 43),(R (R Z2907 u119 119) u128 128),Z4098⟩,⟨(R u82 Z909 82),Z2054,(R u63 Z3137 63),(R u82 Z909 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1239,(R (R Z2378 u109 109) u126 126),Z3926⟩,⟨(R u1 Z417 1),Z1510,Z2696,Z4034⟩,⟨Z719,(R u98 Z1838 98),Z2958,Z4135⟩,⟨(R Z966 u87 87),Z2117,(R u63 Z3237 63),(R Z966 u87 87)⟩⟩,⟨⟨(R u1 Z206 1),Z1285,Z2474,Z3945⟩,⟨Z497,Z1618,(R Z2750 u119 119),Z4052⟩,⟨(R u15 Z781 15),(R u98 Z1936 98),(R Z3012 u126 126),(R Z4152 u126 126)⟩,⟨Z1058,(R u43 Z2179 43),Z3317,Z1058⟩⟩,⟨⟨Z287,(R (R (R Z1389 u92 92) u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3985⟩,⟨(R (R Z563 u79 79) u107 107),(R u98 (R u65 Z1689 65) 98),(R u63 Z2814 63),Z4073⟩,⟨Z821,(R (R Z1983 u47 47) u167 167),(R Z3093 u188 188),Z821⟩,⟨(R u82 Z1119 82),Z2235,Z3756,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1223,Z2329,Z3913⟩,⟨Z386,Z1480,Z2647,(R Z4020 u87 87)⟩,⟨Z650,Z1782,Z2928,(R Z4102 u126 126)⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2059 u103 103),(R u127 Z3161 127),(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z172,Z1256,Z2435,Z3932⟩,⟨(R u65 Z437 65),Z1528,Z2703,(R Z4038 u103 103)⟩,⟨Z723,Z1852,(R Z2962 u123 123),Z4139⟩,⟨(R u82 Z999 82),(R u98 Z2151 98),(R u127 Z3255 127),(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1319 82),(R Z2485 u128 128),Z3952⟩,⟨(R Z510 u66 66),(R (R Z1630 u31 31) u160 160),Z2767,Z4058⟩,⟨(R u15 Z785 15),(R u98 Z1943 98),(R u63 Z3019 63),Z4156⟩,⟨(R Z1072 u87 87),(R u43 Z2190 43),Z3328,(R Z1072 u87 87)⟩⟩,⟨⟨(R Z296 u66 66),Z1397,(R u98 (R u82 Z2577 82) 98),Z3992⟩,⟨Z598,(R u34 (R Z1729 u2 2) 34),(R u63 Z2821 63),Z4077⟩,⟨(R u18 (R u1 Z833 1) 18),Z2014,(R (R (R Z3119 u92 92) u123 123) u128 128),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1132,Z2262,Z3813,Z1132⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1227,(R u45 Z2333 45),(R Z3917 u126 126)⟩,⟨Z398,(R Z1494 u95 95),Z2679,(R Z4026 u87 87)⟩,⟨(R (R Z668 u79 79) u109 109),(R u34 Z1801 34),(R Z2935 u185 185),(R Z4108 u103 103)⟩,⟨Z935,(R u43 Z2067 43),(R Z3198 u190 190),Z935⟩⟩,⟨⟨Z185,Z1267,(R (R Z2460 u47 47) u176 176),Z3936⟩,⟨(R u65 Z446 65),Z1538,(R Z2724 u181 181),Z4044⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),Z1888,Z2971,Z4144⟩,⟨(R u82 Z1012 82),(R u98 Z2158 98),(R u63 Z3267 63),(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1332 82),Z2499,Z3957⟩,⟨(R u43 Z522 43),(R (R (R Z1654 u92 92) u95 95) u128 128),Z2783,Z4062⟩,⟨Z794,(R u98 Z1950 98),(R u63 Z3029 63),Z4160⟩,⟨(R u18 Z1094 18),(R (R (R u43 Z2196 43) u47 47) u171 171),Z3496,(R u18 Z1094 18)⟩⟩,⟨⟨(R u15 Z309 15),Z1404,Z2594,Z4005⟩,⟨Z613,(R u98 Z1735 98),Z2859,Z4085⟩,⟨(R u82 (R u65 Z859 65) 82),Z2019,(R (R Z3123 u92 92) u128 128),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1153 u31 31) u151 151),Z2268,Z3895,(R (R Z1153 u31 31) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1187,(R u45 Z2283 45),Z3902⟩,⟨(R u15 Z318 15),Z1455,(R Z2620 u179 179),Z4012⟩,⟨Z618,(R u98 Z1742 98),Z2901,Z4094⟩,⟨(R u82 Z903 82),Z2051,(R u63 Z3128 63),(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z125 65),(R Z1232 u87 87),Z2345,Z3923⟩,⟨Z403,Z1500,Z2691,(R Z4031 u87 87)⟩,⟨Z715,(R u98 Z1828 98),Z2947,(R (R Z4113 u103 103) u126 126)⟩,⟨Z963,Z2100,(R u63 Z3232 63),Z963⟩⟩,⟨⟨(R Z193 u66 66),Z1277,Z2468,Z3942⟩,⟨Z455,(R Z1551 u126 126),(R Z2747 u119 119),(R Z4049 u126 126)⟩,⟨(R u15 Z778 15),(R u34 Z1906 34),Z2995,Z4149⟩,⟨Z1039,(R u43 Z2173 43),(R u63 Z3272 63),Z1039⟩⟩,⟨⟨Z276,(R (R Z1366 u31 31) u155 155),Z2537,(R Z3982 u87 87)⟩,⟨Z546,(R u34 (R u1 Z1666 1) 34),(R Z2805 u126 126),Z4070⟩,⟨Z818,Z1977,(R u63 (R u43 Z3037 43) 63),Z4165⟩,⟨(R u82 Z1113 82),(R u43 Z2230 43),Z3635,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1200,(R (R (R u45 Z2299 45) u47 47) u173 173),Z3909⟩,⟨(R (R (R Z352 u79 79) u87 87) u103 103),(R (R Z1473 u31 31) u157 157),(R (R Z2642 u119 119) u123 123),(R Z4017 u87 87)⟩,⟨(R u45 (R u15 Z631 15) 45),(R u43 Z1763 43),(R (R Z2909 u119 119) u128 128),Z4099⟩,⟨(R u82 Z910 82),Z2055,(R u63 (R u45 Z3138 45) 63),(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1248,(R (R Z2379 u109 109) u126 126),Z3927⟩,⟨(R u1 Z421 1),Z1513,Z2697,Z4035⟩,⟨Z720,(R u98 Z1839 98),(R Z2959 u123 123),Z4136⟩,⟨(R u18 Z972 18),(R u34 Z2119 34),(R u63 Z3238 63),(R u18 Z972 18)⟩⟩,⟨⟨(R u1 Z211 1),Z1286,Z2479,Z3946⟩,⟨Z498,Z1623,(R Z2752 u119 119),(R Z4053 u103 103)⟩,⟨(R u15 Z782 15),(R u98 Z1937 98),(R Z3013 u126 126),Z4153⟩,⟨Z1059,(R u43 Z2180 43),Z3318,Z1059⟩⟩,⟨⟨Z288,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3986⟩,⟨(R (R Z564 u79 79) u107 107),(R u98 (R u65 Z1692 65) 98),(R u63 Z2815 63),Z4074⟩,⟨Z822,(R (R Z1984 u47 47) u167 167),(R Z3094 u188 188),Z822⟩,⟨(R u82 Z1120 82),Z2240,Z3773,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨Z88,Z1224,(R u45 Z2330 45),Z3914⟩,⟨Z389,Z1481,Z2652,(R Z4021 u87 87)⟩,⟨Z652,(R (R Z1793 u103 103) u107 107),Z2932,(R Z4105 u103 103)⟩,⟨Z917,(R Z2060 u103 103),(R u127 Z3163 127),Z917⟩⟩,⟨⟨Z173,Z1262,(R (R Z2456 u47 47) u176 176),Z3933⟩,⟨(R u65 Z440 65),Z1529,Z2710,Z4041⟩,⟨(R u15 Z725 15),(R u45 Z1854 45),(R Z2964 u123 123),(R Z4140 u126 126)⟩,⟨(R u82 Z1000 82),(R u98 Z2152 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1322 82),(R Z2486 u128 128),Z3954⟩,⟨Z512,(R (R Z1631 u31 31) u160 160),Z2768,Z4059⟩,⟨(R u15 Z786 15),(R u98 Z1944 98),(R u63 Z3023 63),(R Z4157 u126 126)⟩,⟨(R Z1075 u87 87),(R (R (R u43 Z2191 43) u47 47) u171 171),Z3488,(R Z1075 u87 87)⟩⟩,⟨⟨(R Z298 u66 66),Z1400,(R u98 (R u82 Z2583 82) 98),(R Z3993 u103 103)⟩,⟨Z604,(R u98 Z1730 98),(R u63 Z2823 63),(R Z4078 u126 126)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2015,(R (R (R Z3120 u92 92) u123 123) u128 128),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1142,Z2265,Z3854,Z1142⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1228,(R u45 Z2335 45),Z3918⟩,⟨Z399,(R Z1495 u95 95),Z2680,(R Z4027 u87 87)⟩,⟨(R (R Z670 u79 79) u109 109),(R u34 Z1802 34),(R Z2938 u185 185),(R Z4109 u103 103)⟩,⟨Z937,(R u45 (R u43 Z2076 43) 45),(R Z3199 u190 190),Z937⟩⟩,⟨⟨Z186,Z1268,Z2462,Z3937⟩,⟨(R u65 Z447 65),Z1540,(R Z2726 u181 181),Z4045⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R (R Z1899 u103 103) u109 109),Z2972,Z4145⟩,⟨(R Z1021 u92 92),(R u98 Z2160 98),(R u63 Z3268 63),(R Z1021 u92 92)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1334 82),Z2511,Z3958⟩,⟨(R u43 (R u15 Z525 15) 43),(R (R (R Z1655 u92 92) u95 95) u128 128),Z2789,Z4063⟩,⟨Z814,Z1955,(R u63 (R u43 Z3030 43) 63),(R Z4161 u126 126)⟩,⟨(R u82 Z1103 82),Z2223,Z3521,(R u82 Z1103 82)⟩⟩,⟨⟨Z310,Z1407,Z2614,Z4006⟩,⟨(R Z614 u92 92),(R u98 Z1736 98),Z2871,Z4086⟩,⟨(R u82 (R u65 Z862 65) 82),Z2020,Z3124,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1154 u31 31) u151 151),Z2269,Z3896,(R (R Z1154 u31 31) u151 151)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
