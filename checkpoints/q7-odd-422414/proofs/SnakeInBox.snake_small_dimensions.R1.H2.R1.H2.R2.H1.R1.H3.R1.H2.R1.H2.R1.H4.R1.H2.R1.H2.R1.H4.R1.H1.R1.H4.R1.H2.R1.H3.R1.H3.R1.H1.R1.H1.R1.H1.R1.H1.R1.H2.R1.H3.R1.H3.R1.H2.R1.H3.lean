import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s2561602 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 3288719377) (lf 6241820693) (lf 3277107)) (node (lf 10182981059645553156114) (lf 3825655833) (lf 6241869853) (lf 3309923)) (node (lf 8117414157133615939732) (lf 1745101) (lf 13282128667113555558440) (lf 119856968712216)) (node (lf 3288670217) (lf 14027432139) (lf 7852630109) (lf 12482797626))) (node (node (lf 1663117) (lf 63225878470707) (lf 12617996333166656897046) (lf 3408193)) (node (lf 84022336846697872777953286) (lf 33539064422427) (lf 6376087639) (lf 3424627)) (node (lf 2214846481) (lf 117661570236615) (lf 1062978719843958954) (lf 15369207836)) (node (lf 10994520702001000833058) (lf 12322848423038629232654) (lf 3326211) (lf 117661569302606))) (node (node (lf 17043571204103) (lf 7852171315) (lf 5973401625) (lf 3244363)) (node (lf 7969822190145161576596) (lf 4094124077) (lf 106993846205060452603936802) (lf 3359103)) (node (lf 1417385) (lf 14564335817) (lf 1908913) (lf 16241279006)) (node (lf 4094042157) (lf 114912858316945) (lf 3244315) (lf 128657491050586))) (node (node (lf 6493974569610265067656) (lf 31339772698647) (lf 12765570287955625000986) (lf 3490135)) (node (lf 120409073885339) (lf 3825606689) (lf 1892455) (lf 117657408552976)) (node (lf 88859811084653856798556166) (lf 129207314784459) (lf 958579) (lf 119858445107246)) (node (lf 26941189349391) (lf 102158438020455122562727954) (lf 3326245) (lf 26941189349391)))) (node (node (node (lf 2617368583) (lf 97318524526737) (lf 16443416787) (lf 3408183)) (node (lf 1237015) (lf 3825639449) (lf 6241755165) (lf 3457383)) (node (lf 18144022454295) (lf 47834058006599) (lf 1925227) (lf 128653061865496)) (node (lf 12416524455) (lf 14832771277) (lf 208914994790492) (lf 12483076154))) (node (node (lf 1400987) (lf 92487031301390908245950482) (lf 119311441748119) (lf 3547567)) (node (lf 14362542231) (lf 1414163272302936090) (lf 6376054815) (lf 3375481)) (node (lf 2214797329) (lf 5436416071) (lf 7315742797) (lf 286750)) (node (lf 11745468587) (lf 936862535504150670) (lf 3514795) (lf 126457662455886))) (node (node (lf 43433863553039) (lf 7852236853) (lf 5973286937) (lf 3408207)) (node (lf 17044376608787) (lf 4094124061) (lf 128658297356515) (lf 3473791)) (node (lf 1876141) (lf 8560262142083443769480) (lf 1990771) (lf 13825064995)) (node (lf 7315234829) (lf 14027432081) (lf 3490077) (lf 15704342629))) (node (node (lf 7674638256168252833928) (lf 1396146674501730326) (lf 121510733373595) (lf 3440987)) (node (lf 33537319477275) (lf 175925618933792) (lf 1612345848116297766) (lf 126453501706256)) (node (lf 127005875314855) (lf 14698537163) (lf 958549) (lf 128654538260526)) (node (lf 1360113478899417102) (lf 133605361377491) (lf 3309863) (lf 1360113478899417102)))) (node (node (node (lf 4765048839) (lf 11879702673) (lf 16443482325) (lf 3522871)) (node (lf 47830836387863) (lf 466969) (lf 121510666338508) (lf 3391851)) (node (lf 10551960966121102983190) (lf 56630151012359) (lf 1630362445917470794) (lf 95667980976156)) (node (lf 12416524425) (lf 1695823) (lf 3129438) (lf 133053390143546))) (node (node (lf 1207006484530069517) (lf 133603213615283) (lf 118761685926038) (lf 3260741)) (node (lf 84628054252200188107210772) (lf 846779546229620890) (lf 6241787937) (lf 3506553)) (node (lf 10805805200) (lf 7047094345) (lf 15906726093) (lf 548894)) (node (lf 15772000427) (lf 1712209) (lf 3162383) (lf 14362124374))) (node (node (lf 43433863667727) (lf 16443154611) (lf 119311441666201) (lf 3260753)) (node (lf 32437673615379) (lf 499741) (lf 827491) (lf 85771570872336)) (node (lf 30239724216359) (lf 58829979623499) (lf 1666395641519685682) (lf 15435874339)) (node (lf 15906218155) (lf 50033618231379) (lf 3473695) (lf 133056342933606))) (node (node (lf 1812127763) (lf 101167352135846) (lf 120960977551514) (lf 3375457)) (node (lf 121506840682651) (lf 811075) (lf 127008828350631) (lf 10200793112)) (node (lf 126456052383911) (lf 1679437) (lf 7852597337) (lf 113261912113206)) (node (lf 792729753094504590) (lf 133055538446547) (lf 3326251) (lf 792729753094504590)))) (node (node (node (lf 109962438246537) (lf 32439284441139) (lf 1761367) (lf 3506491)) (node (lf 30238650327047) (lf 101716906541208) (lf 778331) (lf 3285391)) (node (lf 1318945) (lf 118211393167559) (lf 130307900334283) (lf 113260167282716)) (node (lf 32438747504683) (lf 43435743043599) (lf 3227907) (lf 1876035))) (node (node (lf 95118293082253) (lf 133053390684339) (lf 1777753) (lf 3211591)) (node (lf 119307280507017) (lf 846779546229620890) (lf 1585318752055590944) (lf 3391869)) (node (lf 417827) (lf 14027399367) (lf 1941713) (lf 827422)) (node (lf 15772115115) (lf 5436448785) (lf 3211543) (lf 133055269191766))) (node (node (lf 113811198713999) (lf 16443220149) (lf 119311240331416) (lf 3342675)) (node (lf 10404224882845128286226) (lf 103915929829532) (lf 1876195) (lf 100065222246416)) (node (lf 56628540203047) (lf 12175328519691929477186) (lf 134156727894194) (lf 102266258800686)) (node (lf 15906349229) (lf 63227757748243) (lf 3195173) (lf 15906349229))) (node (node (lf 5570256915) (lf 100617260679318) (lf 6241869909) (lf 3514795)) (node (lf 121508719730837) (lf 827477) (lf 127008761233574) (lf 102264782405656)) (node (lf 3825541159) (lf 7315529805) (lf 206715971502168) (lf 15369420854)) (node (lf 96218677297294) (lf 7852433491) (lf 3522863) (lf 96218677297294))))) (node (node (node (node (lf 1006706695) (lf 3288702993) (lf 7852433429) (lf 3309875)) (node (lf 99516339658901) (lf 466999) (lf 761941) (lf 3342691)) (node (lf 8117414157133615939724) (lf 1876181) (lf 15638257865) (lf 10201374744)) (node (lf 7046832169) (lf 14832738507) (lf 7852630077) (lf 113262180548666))) (node (node (lf 1269903) (lf 63225610002451) (lf 12617996333166656798742) (lf 3440961)) (node (lf 84023517546404981246148614) (lf 32439015923739) (lf 6376087631) (lf 3506547)) (node (lf 2214846481) (lf 126457663258823) (lf 129758144315562) (lf 126454307012636)) (node (lf 10994736874783114616866) (lf 114912858300615) (lf 3350935) (lf 119860592590926))) (node (node (lf 43431850270727) (lf 4094107701) (lf 729173) (lf 3293515)) (node (lf 7969822190145161576584) (lf 4094124061) (lf 106994141352965631956762658) (lf 3383707)) (node (lf 1482921) (lf 15638077641) (lf 15638077617) (lf 11677319203)) (node (lf 3288702989) (lf 14027448521) (lf 3293467) (lf 133055537627226))) (node (node (lf 7674566190327676371080) (lf 30239992635415) (lf 12765570287955624935450) (lf 3539287)) (node (lf 14698373275) (lf 175925887434800) (lf 57731273482311) (lf 119856431841296)) (node (lf 88859811120682653817520134) (lf 14698520779) (lf 7852679253) (lf 11677769774)) (node (lf 26941189316623) (lf 120410953392339) (lf 3162407) (lf 26941189316623)))) (node (node (node (lf 4764852231) (lf 11879702701) (lf 14295916693) (lf 3424567)) (node (lf 17044108140563) (lf 466997) (lf 761885) (lf 3211625)) (node (lf 18144022454287) (lf 56630687899719) (lf 59930565173323) (lf 133051108442136)) (node (lf 11342766217) (lf 15906513101) (lf 208914994790460) (lf 15369453626))) (node (node (lf 1663131) (lf 92487031319405306755432466) (lf 119311441649815) (lf 3178821)) (node (lf 14362787991) (lf 1414162721943142426) (lf 6375989279) (lf 3408249)) (node (lf 270361) (lf 5973286983) (lf 7315742765) (lf 11677319198)) (node (lf 129204361732267) (lf 114363102478478) (lf 3547567) (lf 128656685744206))) (node (node (lf 25840603750407) (lf 12416622771) (lf 729113) (lf 3457359)) (node (lf 32437673631771) (lf 4094074909) (lf 133056343867619) (lf 3506559)) (node (lf 1876149) (lf 1663051) (lf 64329148555347) (lf 14362001443)) (node (lf 11879686315) (lf 14027399313) (lf 3359007) (lf 15705350250))) (node (node (lf 1543675923) (lf 1396146124410372118) (lf 120960977617098) (lf 3490139)) (node (lf 85837127663781805736280084) (lf 581699) (lf 1612345848116068390) (lf 128652524994576)) (node (lf 127005875364007) (lf 15772278987) (lf 958517) (lf 133052584837166)) (node (lf 1360113478899384334) (lf 119861130461395) (lf 3162411) (lf 1360113478899384334)))) (node (node (node (lf 92919001391241) (lf 11879686289) (lf 14832803989) (lf 3359035)) (node (lf 47832447000599) (lf 101717107974297) (lf 121510666338460) (lf 3457387)) (node (lf 10551960966121102983182) (lf 56630687883271) (lf 1630362445917470762) (lf 100066027552796)) (node (lf 15637881001) (lf 44535523139655) (lf 3162371) (lf 13825065027))) (node (node (lf 10537279629) (lf 133603213631667) (lf 972895731106496662) (lf 3293509)) (node (lf 84628054252200188107210760) (lf 103366643826858) (lf 5973352481) (lf 3187075)) (node (lf 10805772432) (lf 5436416009) (lf 15906726061) (lf 13825064990)) (node (lf 12550791339) (lf 5436465229) (lf 3244303) (lf 15369683030))) (node (node (lf 9961593105863934074886) (lf 12685090997) (lf 119311374647496) (lf 3162451)) (node (lf 50029859659795) (lf 103916399665309) (lf 860261) (lf 9663922192)) (node (lf 56628003282983) (lf 58829979639883) (lf 1666395090623021106) (lf 15704342563)) (node (lf 12685025453) (lf 63227757764691) (lf 3490079) (lf 133056611369066))) (node (node (lf 3422740499) (lf 101167352135830) (lf 990912328639266970) (lf 3408225)) (node (lf 121508719730843) (lf 630857) (lf 127558852821190) (lf 10200834072)) (node (lf 126456052433063) (lf 5436448843) (lf 7852597305) (lf 117659958689846)) (node (lf 96768768688294) (lf 1744981) (lf 3359023) (lf 96768768688294)))) (node (node (node (lf 1171597) (lf 63225610018867) (lf 48934106587159) (lf 3522875)) (node (lf 47830836371463) (lf 1531963) (lf 778327) (lf 3482023)) (node (lf 2214846493) (lf 127007486189767) (lf 130307900137643) (lf 117658213859356)) (node (lf 58827026571307) (lf 12322848423588720623686) (lf 3260675) (lf 15435874371))) (node (node (lf 112710479126669) (lf 1482805) (lf 5973401685) (lf 3342663)) (node (lf 119307280490633) (lf 102816283967642) (lf 1585318751787155488) (lf 3416479)) (node (lf 811043) (lf 14564270279) (lf 1941681) (lf 1875998)) (node (lf 3288703019) (lf 5436416017) (lf 3375385) (lf 14630559834))) (node (node (lf 13892968591) (lf 1499191) (lf 1794139) (lf 3359063)) (node (lf 10404369013426366930962) (lf 4094107697) (lf 1908965) (lf 102264245534736)) (node (lf 56628003266567) (lf 120410416455883) (lf 134156727763122) (lf 11677491246)) (node (lf 8707709976289488486540) (lf 63228026183699) (lf 3227941) (lf 8707709976289488486540))) (node (node (lf 5570453523) (lf 1515577) (lf 6241869901) (lf 3539297)) (node (lf 121508719730829) (lf 11953940565911115726914) (lf 1908841) (lf 10201096216)) (node (lf 2751782921) (lf 5436448781) (lf 206715971502136) (lf 126456051843126)) (node (lf 1450033) (lf 6241853525) (lf 3211569) (lf 1450033))))) (node (node (node (node (lf 2617319431) (lf 3288670225) (lf 14564368595) (lf 3326259)) (node (lf 117108525703317) (lf 3825655849) (lf 6241820701) (lf 3408231)) (node (lf 8117414155484147122316) (lf 125358554317000) (lf 15638257833) (lf 15369175064)) (node (lf 7046897705) (lf 15906480331) (lf 7852499005) (lf 117660227125306))) (node (node (lf 1400975) (lf 63225878437907) (lf 12617996332616565440534) (lf 3506497)) (node (lf 118209782161559) (lf 1414163272303001642) (lf 6376087583) (lf 3539315)) (node (lf 270367) (lf 126458200129735) (lf 129207784521898) (lf 128653330300956)) (node (lf 10994736881380184383522) (lf 113813078204559) (lf 3449251) (lf 13825253454))) (node (node (lf 25840603766799) (lf 7852204085) (lf 5973385241) (lf 3342667)) (node (lf 7969822190145161560200) (lf 499771) (lf 106994141370980030466244642) (lf 3408255)) (node (lf 1876137) (lf 15638143177) (lf 1712305) (lf 12214255651)) (node (lf 7315267629) (lf 114912858284177) (lf 3326235) (lf 15435874405))) (node (node (lf 7674638247921714299016) (lf 1396146674501828646) (lf 12765570287405265141786) (lf 3359067)) (node (lf 119859250954395) (lf 175925887434784) (lf 57731273482279) (lf 9664503824)) (node (lf 100617059377319) (lf 15772262603) (lf 7852679221) (lf 15369355310)) (node (lf 25841409253391) (lf 133605092925651) (lf 3211559) (lf 25841409253391)))) (node (node (node (lf 2617434119) (lf 97318524493969) (lf 14832836821) (lf 3473719)) (node (lf 17044108140551) (lf 3825541145) (lf 121510733455517) (lf 3309929)) (node (lf 18144022421519) (lf 56630687948871) (lf 59930565173291) (lf 10469228572)) (node (lf 15637749927) (lf 15906611405) (lf 208914994659388) (lf 126456320278586))) (node (node (lf 1663147) (lf 102816619602099) (lf 118211661586583) (lf 3195205)) (node (lf 1253401) (lf 103916399583387) (lf 6241853521) (lf 3424633)) (node (lf 270353) (lf 7047028807) (lf 7315497005) (lf 12214255646)) (node (lf 12550774955) (lf 114363102445710) (lf 3383707) (lf 133054732320846))) (node (node (lf 43432789794823) (lf 12685058227) (lf 5973286937) (lf 3490127)) (node (lf 50029859676187) (lf 499765) (lf 133056612303075) (lf 3539327)) (node (lf 125356406571176) (lf 50033081294923) (lf 1666395641519816786) (lf 14630469667)) (node (lf 12684992683) (lf 941365585509941392) (lf 3408159) (lf 16241279077))) (node (node (lf 1812111379) (lf 101717107957911) (lf 990912328639266970) (lf 3539291)) (node (lf 85837127663781805736280076) (lf 614467) (lf 1612345298024710182) (lf 133050571571216)) (node (lf 100067236446375) (lf 15772377291) (lf 134706483601589) (lf 102266795671606)) (node (lf 1360112928808026126) (lf 133055269994707) (lf 3244331) (lf 1360112928808026126)))) (node (node (node (lf 110511187435657) (lf 11879653521) (lf 16443416725) (lf 3391803)) (node (lf 30238650327059) (lf 101717107875993) (lf 121510666272924) (lf 3244397)) (node (lf 10551960966121102950414) (lf 98531217785703672605851654) (lf 1630362445917274154) (lf 102265050841116)) (node (lf 8560118009301034123400) (lf 44535523139599) (lf 3187075) (lf 14362001475))) (node (node (lf 13758603405) (lf 102266796671155) (lf 118761685827734) (lf 3342661)) (node (lf 84122774184073) (lf 103366643826842) (lf 1585318752055656528) (lf 3219847)) (node (lf 319523) (lf 7047159881) (lf 15906480301) (lf 14362001438)) (node (lf 129205167055019) (lf 5436465225) (lf 3178773) (lf 126458199326806))) (node (node (lf 11745239183) (lf 16443187381) (lf 119311374647448) (lf 3277139)) (node (lf 50031738740763) (lf 103916399599773) (lf 893029) (lf 9663963152)) (node (lf 56628540153895) (lf 12175256455500821782594) (lf 133605898215603) (lf 16241279011)) (node (lf 15906250925) (lf 63228026216531) (lf 3522847) (lf 15906250925))) (node (node (lf 5570224147) (lf 828762948696850582) (lf 120410617757850) (lf 3440993)) (node (lf 121508719763613) (lf 696393) (lf 127558852821158) (lf 95667712540696)) (node (lf 1384489) (lf 6241755211) (lf 7852466233) (lf 119858981978166)) (node (lf 96768768688270) (lf 5973385299) (lf 3408175) (lf 96768768688270)))) (node (node (node (lf 1269901) (lf 63225878454323) (lf 47834326425623) (lf 3350935)) (node (lf 47832447049751) (lf 33539064487979) (lf 778319) (lf 3359091)) (node (lf 2214846493) (lf 127008023060679) (lf 129758144512202) (lf 119857237147676)) (node (lf 58827831877675) (lf 12322848423588720623630) (lf 3285391) (lf 15704342595))) (node (node (lf 112711552966797) (lf 3825639475) (lf 5973401673) (lf 3424585)) (node (lf 6789122479188201341064) (lf 1548349) (lf 1859683) (lf 3506557)) (node (lf 434217) (lf 15638012103) (lf 15906513073) (lf 15435874334)) (node (lf 4094009387) (lf 12396576851988690042896) (lf 3490073) (lf 15369715802))) (node (node (lf 113261375783055) (lf 31339772796967) (lf 51133398278171) (lf 3408215)) (node (lf 12550643867) (lf 4094107681) (lf 1941733) (lf 9664225296)) (node (lf 56628540137479) (lf 129206509478091) (lf 133605831098546) (lf 113261375242286)) (node (lf 1433647) (lf 102157552558725185994768402) (lf 3260709) (lf 1433647))) (node (node (lf 46732801187861) (lf 3825655861) (lf 761947) (lf 3162467)) (node (lf 6936696433977169445004) (lf 1679561) (lf 7047274569) (lf 113259898847256)) (node (lf 7046766631) (lf 7315628109) (lf 206715971371064) (lf 128655075131446)) (node (lf 3288719405) (lf 7852466261) (lf 3244337) (lf 3288719405))))) (node (node (node (node (lf 1543626759) (lf 11215841098488869093392) (lf 14832804051) (lf 3359031)) (node (lf 116560313417877) (lf 3825655833) (lf 761933) (lf 3424615)) (node (lf 8117414157133615890572) (lf 1630279) (lf 1049465172316979368) (lf 126454038577176)) (node (lf 11879653543) (lf 13758980237) (lf 7315628093) (lf 119859250413626))) (node (node (lf 1663119) (lf 92484965266054652776169490) (lf 119311441748167) (lf 3522881)) (node (lf 12215058583) (lf 1414163272303001626) (lf 6376054863) (lf 3252619)) (node (lf 270365) (lf 1646665) (lf 1941613) (lf 133051376877596)) (node (lf 102816082665643) (lf 114363102478534) (lf 3482023) (lf 15369617486))) (node (node (lf 43432789811215) (lf 4094074901) (lf 729161) (lf 3359055)) (node (lf 1269787) (lf 4094124077) (lf 133606435250403) (lf 3441023)) (node (lf 1482925) (lf 14564270217) (lf 129757943038128) (lf 12482723875)) (node (lf 7315365933) (lf 14027448465) (lf 3375389) (lf 15436914790))) (node (node (lf 7674638256168252850316) (lf 1396146674501828630) (lf 121510733439179) (lf 3391835)) (node (lf 1286173) (lf 175925887369248) (lf 1612345848116297798) (lf 15369109520)) (node (lf 127005338443943) (lf 129207314800843) (lf 7852679221) (lf 126455514972206)) (node (lf 1360113478899417126) (lf 133605361361107) (lf 3260711) (lf 1360113478899417126)))) (node (node (node (lf 4764917767) (lf 11879702697) (lf 16443449557) (lf 3506487)) (node (lf 30238650343447) (lf 466985) (lf 121510733389981) (lf 3342697)) (node (lf 17044242358287) (lf 47834057990151) (lf 58830516477995) (lf 10469269532)) (node (lf 12416589993) (lf 8707854109071898132620) (lf 208914457788476) (lf 128655343566906))) (node (node (lf 909820593553129612) (lf 133602945179827) (lf 118761685926086) (lf 3227973)) (node (lf 31338296188951) (lf 102816351084699) (lf 6241853473) (lf 3449251)) (node (lf 88521223381137) (lf 5973352521) (lf 13429720636300764741676) (lf 12482723870)) (node (lf 129205167038635) (lf 113813011087502) (lf 3178765) (lf 119861129461846))) (node (node (lf 43433863536647) (lf 12148170901) (lf 119311441764505) (lf 3178833)) (node (lf 50031738724379) (lf 499757) (lf 1876069) (lf 83572547584016)) (node (lf 1368103) (lf 58829174317131) (lf 1666395641519816754) (lf 1876003)) (node (lf 11611234445) (lf 1728595) (lf 3440927) (lf 16242221170))) (node (node (lf 3422724115) (lf 100617327796375) (lf 120960977617050) (lf 3318163)) (node (lf 85837127663781805736230924) (lf 680003) (lf 128108608413863) (lf 85772107743256)) (node (lf 126455515512999) (lf 1053962173398221003) (lf 134705476960436) (lf 12214362166)) (node (lf 97318524477583) (lf 133055538430163) (lf 3309867) (lf 97318524477583)))) (node (node (node (lf 110512261243017) (lf 1466419) (lf 9003002018649834406036) (lf 3473723)) (node (lf 47830836371475) (lf 101717040857256) (lf 121510263619740) (lf 3309933)) (node (lf 10551960965571011592206) (lf 98531217821732469624815622) (lf 1630361895557480490) (lf 10469531676)) (node (lf 1400875) (lf 44535523106831) (lf 3195139) (lf 14630469699))) (node (node (lf 13758734477) (lf 133053122248883) (lf 118211594469526) (lf 3162439)) (node (lf 101715094462601) (lf 103366643761306) (lf 1585318752055656480) (lf 3375485)) (node (lf 352291) (lf 99135754527527676485877768) (lf 1067481769849749676) (lf 14630469662)) (node (lf 15772016811) (lf 5436465169) (lf 3277077) (lf 128657222615126))) (node (node (lf 13892722831) (lf 12685058197) (lf 119311374549144) (lf 3293523)) (node (lf 50031738707987) (lf 103916332548268) (lf 958565) (lf 95667175669776)) (node (lf 30239724199943) (lf 12175328513094859710530) (lf 134156727894226) (lf 100067235512366)) (node (lf 12684992653) (lf 50033618214931) (lf 3178789) (lf 12684992653))) (node (node (lf 3422773267) (lf 101167352037526) (lf 1810525) (lf 3490145)) (node (lf 121506572181645) (lf 696397) (lf 127558852591782) (lf 100065759117336)) (node (lf 3288670247) (lf 6241787981) (lf 7047159865) (lf 12214640694)) (node (lf 96768768655502) (lf 6241820755) (lf 3457327) (lf 96768768655502)))) (node (node (node (lf 1400973) (lf 32439284424723) (lf 12617996333166656897094) (lf 3375425)) (node (lf 47832446984199) (lf 33539064487963) (lf 778271) (lf 3391859)) (node (lf 2214846489) (lf 127008023109831) (lf 129758144512170) (lf 10469810204)) (node (lf 58827831894059) (lf 12322848423588720590862) (lf 3293443) (lf 16241279043))) (node (node (lf 1171471) (lf 4094074931) (lf 729175) (lf 3162443)) (node (lf 7969714099905612644488) (lf 4094124085) (lf 63229100089443) (lf 3539325)) (node (lf 10773348927599370633250) (lf 13490512009) (lf 1908945) (lf 15704342558)) (node (lf 7315234859) (lf 14027448525) (lf 3522841) (lf 126458467762266))) (node (node (lf 1187857) (lf 31339772796951) (lf 12765570287955625001034) (lf 3424599)) (node (lf 14698127515) (lf 4094042145) (lf 2007269) (lf 113259361976336)) (node (lf 88858040197222780681601030) (lf 13893214411) (lf 2007157) (lf 117659421818926)) (node (lf 26941189349415) (lf 102158438002440724053245970) (lf 3309861) (lf 26941189349415))) (node (node (lf 10182981059645284720658) (lf 3825655849) (lf 6241869853) (lf 3228003)) (node (lf 8117288054694580748428) (lf 1745097) (lf 7047274537) (lf 117657945423896)) (node (lf 3825606697) (lf 7315496973) (lf 206715166064696) (lf 133053121708086)) (node (lf 3288719401) (lf 7852499029) (lf 3162419) (lf 3288719401))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc123eac3e9085d 0xce41d547d78682 0x1b0c2e547d9875e 0x1c1a3edc61f0b97) (w 0x1b0c30f47dd8896 0x1f863ed82e68fbf 0x189a3f1c0d50221 0x1abc35646278b56)) (q (w 0x13ca3f3c6230fcb 0x114418247e9898e 0x17ce36185f28fd7 0x1ab635686af0ce9) (w 0x12ea3f6c57d0976 0x19c23f7c125093e 0x1b2c2c847f18b96 0x174c3fac5a90fe7))) (q (q (w 0x16423fcc1150fef 0x1aa43fdc5ad0d82 0x1ffe36186708ffb 0x200633886c30d81) (w 0x201625d88038b22 0x19c4309c6c30c25 0x18cc33785de900f 0x15f2404c2fb027e)) (q (w 0x1f9c174480b8ffa 0x169c344480d8afa 0x9ca407c4ed0d13 0xd9c23548118312) (w 0x205613d82729027 0x1f5a40bc3e908d5 0x206e1d688198702 0xf061e083c50609)))) (q (q (q (w 0xc9240ec35f0609 0x175240fc3af0fb2 0x6d40fc48218b56 0x20960ac81e69047) (w 0x1b32413c2330565 0x1742414c5910b56 0x1642415c5f70d36 0x354089482d8d8e)) (q (w 0x206e40d83ae905f 0x5a427b819304e1 0x126424f87368327 0x20ce0cf81e89063) (w 0xc7c37448358e5e 0x1acc2ff48378dc2 0x4fc11485d70bff 0x20ee14182649073))) (q (q (w 0x20f619e84ef0a0d 0x15ba41fc2c505c5 0xd0421a484184aa 0xefc18248438672) (w 0x148a422c3390646 0x82c29981f5004e 0x23c08a48478356 0x92c11a4849823e)) (q (w 0x2136309861e9097 0x49416282e5054a 0x20662028818909f 0x452428c16b09e9) (w 0x19ca429c2e70fb6 0x1ada42ac6b90d76 0x19e433b45ad8b5a 0x192a42cc62510af))))) (q (q (q (q (w 0x19e4326485b8d36 0x16962d2860a8c9b 0x1882305c7f10971 0xb9c42ec6b90d76) (w 0x2186250873690bf 0x19c4332c6c30cc9 0x21962d4861890c7 0x19aa433c6bb0c29)) (q (w 0x37c3c3486590ca 0x199435b486981ba 0x21b618f83a690d7 0x1faa414c8290c21) (w 0x169c2fb47eb889e 0x1ccc25487a08b4f 0x12ac253873490df 0x1b0c303486f90de))) (q (q (w 0x21ce3f3857c90e3 0xa9a438c8710c3d 0x1abc32f4875842e 0x196a43cc5cf10ef) (w 0x21f6354887b8d86 0x1b2243fc5a50b9d 0x17de2c885f70d36 0x16ac2fc488183d6)) (q (w 0x220e14187728bf3 0x1dca442c16b04f1 0x21ec3384887887e 0x222e35d86b89113) (w 0x18022d4c5a90ba5 0x16762ee822b0b3a 0xbea2e9c7b30299 0x168c2f045dd8c56)))) (q (q (q (w 0xda423845a3827e 0x1ece26f85588bc3 0xa4159488d89b2 0x2164173488f856a) (w 0x224e0da81f29123 0x191a44ac4c70a3d 0x225e33886478d86 0x174244cc6bb0ccd)) (q (w 0x16c1d6489b90b6 0x104c07c8086913b 0x9c1d3425784ae 0x218439a4413875a) (w 0x12a425287ae90c3 0xda4235486190c2 0x22860b581f8913f 0xeb41d58325005a))) (q (q (w 0x1f7c36048a380b6 0xb443efc59105ce 0x229e1688710914b 0x22a624d849f0e69) (w 0x1cfa455c49f0e79 0x22be3a088ad897e 0x93c04348b1893e 0x22ce24f873a810f)) (q (w 0x22d626c84df0aad 0x22de02d81b303e9 0x20ae0f5882b0229 0x1332365c6790d95) (w 0x1d7a45cc02b0a46 0x76429148bb887e 0x67c15448bd839a 0x80417448bf8592)))))) (q (q (q (q (q (w 0x1a8635786a09183 0x230e00f802500c1 0xb92462c6c30d39 0x1822463c58d10ba) (w 0x1a72464c69f0d76 0x137429b45ad8b5a 0x92c12982b48d3b 0x233630f82e49197)) (q (w 0x233e172884d054d 0x175c468c6b30b25 0x66c469c13f0002 0x235e27d857a91ab) (w 0x15f246cc5630af9 0x1aec34f48db8896 0x237e0cf81ec91bb 0x1a1634f86bb0d09))) (q (q (w 0x21a3c3470031 0x15422c9c5950b26 0x1aec2fa45958ac2 0x1a7e20384968beb) (w 0xc12470c2830ead 0x16ac30d48e38786 0x186e2b0858c8b57 0x239624582c90b19)) (q (w 0x236a473c3670a39 0x56427648db850e 0x132e26c84ca91d3 0xa9c475c6130d6d) (w 0xa4015852491db 0x23c6476858c91df 0x23ce01280270a49 0x23d624e849f0e65)))) (q (q (q (w 0x1cb247bc83106ce 0x127c39548f9893e 0x23f624f873e91f7 0x185c349c69b0d25) (w 0x7340e981f48c2f 0x24060c381f491ff 0x1452481c221054d 0x185c1544905833e)) (q (w 0x1a4230bc19f0a2a 0x16ac15249078d76 0x17d62fa86909213 0x18ac329c6b30ca5) (w 0x18fe359863e8d23 0xc8a485c36708e9 0x243621b84310676 0x11d2487c3190869))) (q (q (w 0x1abc343491187d2 0x2046408816e9227 0xeaa48ac31f075d 0x103418249178046) (w 0xe2442184311233 0x247618c83a69237 0x11ba48fc33b0861 0x206421a49218706)) (q (w 0x248e10b82789033 0x1972492c1410531 0x169c0f449278d76 0x24ae40882789253) (w 0xbec00088d10c55 0x86410f88d291a3 0x87e25e85588433 0xaea496c23304f1))))) (q (q (q (q (w 0x12843b0492f8466 0x136426449318ebe 0x24ce19d83208993 0x1252448c891096d) (w 0xeba249c4930602 0xfa421844958056 0x24de2088556926b 0xe9a49cc3e708de)) (q (w 0x247c21b493b86ce 0x24f602286d8923f 0x20222cec59d027d 0xa3c201837f0392) (w 0x3b42c6858f0516 0x171c35b82e501d6 0x248423a41c98c3e 0x171e119855c86ff))) (q (q (w 0x1732490c4f10995 0x1584405493f8d76 0x250e40184b69283 0x117c4a2c8990d89) (w 0x126423e89478b22 0x252e1a688d09293 0x46c16880cd0391 0xd0c19c84f68393)) (q (w 0x253626385568687 0x11bc4a7c02b08d5 0x99c43f811492a3 0x255616882e492a7) (w 0x14da439c87305c9 0x10ac20b4537871a 0x157c2bc4417885a 0x255e279855709f6)))) (q (q (q (w 0x256621188890975 0x2342333c93f0ccd 0x16421e8c3d707a2 0x334231493f8d92) (w 0x1fd4335495b86a6 0x12dc16e857c8feb 0x94412c82b292bb 0x44c3f884ba92bf)) (q (w 0x4424b0c047076e 0xc7c21b49638196 0x259e23e846292cb 0x245a480c90103f1) (w 0x1b142c849178056 0x15844ae858c92d3 0x118443184b692bb 0x168430e864492d7))) (q (q (w 0x15fa1abc00106ae 0x8cc2ac46458ffa 0x25b6092872a8ffb 0x25be2b685330299) (w 0x85c414c82904cd 0x25ce3fb811092e3 0x1caa4bac0470ff1 0xcc0174977823e)) (q (w 0x25ee0dc892e92f3 0x25f60b4850509e9 0x12da4bfc3b50975 0x11f44a149818896) (w 0x26160c3816e9307 0x1ae44c3c6bb12d1 0x1c424c5c58b1313 0x162c24082bd020a))))))) (q (q (q (q (q (q (w 0x1b0436186b70b12 0x1b2c330498d8b22 0x263e21186cb8b22 0x12da3fbc7f70fc5) (w 0x122c4a149918ce6 0x1cac3fb87589327 0x265e4c48588932b 0x250a4ccc55f08fa)) (q (w 0x1aec362499b824a 0x18d417d46c58d72 0x46406086f48c6b 0x12dc211827b015e) (w 0x1aac339865d0afa 0x11f42c486b90d76 0x2be2af840f082a 0x108a32ec47d096d))) (q (q (w 0x162404486b9124e 0x2be2af847d015e 0x8cc15d8539122d 0x47c4ca46ab8372) (w 0x1aac493c72b094a 0x10c404480a50dea 0x1fd423246ab881e 0xf7c4b5847b06ae)) (q (w 0x42d0861d0cb2 0x249c08f808d0116 0x1d6c218844f0dea 0x10641f985090e86) (w 0x1d6439580d50932 0x29449386f486af 0xd5e1c883570112 0x10c4493c0a50de9)))) (q (q (q (w 0x8cc1ab84390896 0xd5e2a486ab0ab6 0x1aae29384991331 0x99c25b87ff0c0d) (w 0x11f4395808f023e 0x1bd41438499042e 0x156c3ab8439089e 0xec425c42878d56)) (q (w 0xfc36183ab0ce2 0x49413389530c0e 0x11f4303c75711c2 0xa1c21880890e56) (w 0x1aac2ad82170932 0x250a143c76106ae 0xb143ac43578246 0x11f41ab872a8d57))) (q (q (w 0xe9c45d83c70dae 0x1d841438931064a 0x128c0958982850f 0x10bc21c844f0dea) (w 0x198633c866086af 0x1cac3ffc09d131d 0x25ae18684a30eae 0xb142c886c50b1d)) (q (w 0x11f44b582330eb2 0x128c18680af0ab6 0xd5c3af88bb0a4e 0x1d84143875d0646) (w 0x16ac36642878ece 0x163a155c5910556 0x1d6416482a711d6 0x1c44063821701c6))))) (q (q (q (q (w 0x11dc208855b01be 0x149c143847508d6 0x10bc1b58322850f 0x84015898c86af) (w 0x157c29387611262 0x14642ab8411082a 0x155c207835706da 0x2552143c2870a32)) (q (w 0x184228cc67b0c4e 0x25dc4a146118c52 0x250a362c6f508fa 0x200c25a48eb8256) (w 0x1af42c7496b8762 0x1d5a35ec6770cf2 0x13d40a7816904d6 0x1824299814d0a0a))) (q (q (w 0x11f42c486b90d76 0x10c404485270eca 0x85c207856d0abe 0xa1c26385570aba) (w 0x1aee0a0896e8d73 0x2ba4b7c61104d5 0x141427983071176 0x1d7c49886bb029a)) (q (w 0x1d9429387610d72 0xa1c26385570ada 0x2bc4a78938815f 0xa1c26385570822) (w 0xa1e191842e815f 0x12da192c325074d 0x14c418246b992da 0x2be3b280af0d77)))) (q (q (q (w 0x5ba498c16f04e1 0x12e249cc2710286 0x404388494f92da 0x46415e80c701d2) (w 0x19a432e858f08c2 0x1b0c35786710d6e 0xc3420f865b0cbe 0x22ec29c83250eba)) (q (w 0xf9420584070ebe 0x1d94298830508fa 0x1d9c05783cf0a4e 0xf3c4a440e98932) (w 0x3a41a580af0cb7 0x197604e811081d3 0x3a43b083e70d75 0x107a074c0af0eca))) (q (q (w 0x1acc31546698d96 0x1082315c2fb0cfa 0x1caa4bbc67510ee 0x263e45d898d9336) (w 0x1ae2317c62f05f5 0xc8427946b98ce2 0x18564c38614932b 0x96415a49878552)) (q (w 0x267601283aa9333 0x131c4cfc36b0a4a 0xc840b684f89343 0x2654282814d045e) (w 0x14e44d049a3898e 0x11f445d899a934b 0x26944d1499b8e56 0xc141f284090ab2)))))) (q (q (q (q (q (w 0x2bc3b285330a62 0xa92057c0e9098e 0xc1c21940e9858a 0x108c44484b48867) (w 0x18ce31982fa9113 0x15ba4d1c4a50b21 0x26962ab855d04a2 0x148a4d3c8e105c9)) (q (w 0x26ae1df89a9933a 0x1d9418280af06ba 0x26be21c898c935b 0x12644c649b1850e) (w 0x11f44d689b11176 0x225c25c49ad8932 0x26c6023839d112f 0x44a401c8030971))) (q (q (w 0x26ce325869b0ba2 0x2bc291802906fd 0x1d843b2830506c2 0x1a4417d49ad935a) (w 0x1d5a4dac3e10d23 0x19e433549b784ce 0x26e607184748cd7 0x26ee15782ab0eb1)) (q (w 0x148c23a8197018e 0x27413349bd842e 0x1f8c0dc8758937f 0x12e433d86290baa) (w 0x175636b847d0246 0x12d230ac615054d 0x65c1d882a5100e 0x12da403c523064a)))) (q (q (q (w 0xb428e45198a32 0x1caa4e1c51f1383 0x181e04480a50c0e 0x19dc33c861901d1) (w 0x181c37a844b096a 0x943ac83ab0762 0xd5c29181970372 0x85c05782870862)) (q (w 0x1fac36240e98ab6 0xc043b280e90872 0xd5e4cd847d135a 0xeac1d883c70ba9) (w 0xdac3958523004a 0xa4449345d58112 0x1754218460791c2 0x2bc1ab840f050e))) (q (q (w 0xb921abc99b135a 0xecc4da45d58fce 0x139c1cd807509fa 0x1a1c3258423083e) (w 0x1b24357869b0cbe 0x192e2c8830d0d8e 0x1d8c3ad89bd0696 0x197e3b083f30a92)) (q (w 0x229c15788070eb1 0x11dc246852308ea 0x197c3ae881306ce 0x156c25e82171176) (w 0x1d9c4d680af0aae 0xabe3af83570ec2 0x15243b1875b0c95 0x1d9c1a589ad07e6))))) (q (q (q (q (w 0x65c4dd464b86ae 0x12f42ae851f042e 0x31c3ae88bb0c96 0x1044235846f1026) (w 0x1d844d680af055e 0xa1a157c75f06ae 0x1aac172464b9026 0x1b0c388861f01c2)) (q (w 0x16444a186c10916 0x11bc37a82910256 0xa1c21c840d0fd6 0x3a232fc3010eca) (w 0x197c4098477081a 0x26b41ab8761055e 0x103c208864a81d3 0xd5c3b082af01d2))) (q (q (w 0x12e2074c8fb135a 0xabe23e89a31002 0xd5e2c8894508c1 0x2702325c30d0735) (w 0x3a432fc895098e 0x13ec2bc40e9815e 0x1a1e18f842e8cef 0x20f234dc0470225)) (q (w 0x137c42046c189b6 0x15be26f856e8d87 0x68a283c4db0a0d 0x134c28041a3826e) (w 0xc5e17583168a03 0xd521acc2ed06b1 0x4dc0d2435585da 0x8ae09c822a834b)))) (q (q (q (w 0x89a114c1390451 0x4d40af42278272 0x14be26a852e82bf 0xf721f0c2ef07c1) (w 0xbbc1ef43dd85de 0x68609b81a087bf 0x5820b1c13502c5 0xbac18a4161826a)) (q (w 0x130e09d84c2862b 0x1312260c13b0981 0x127c42444c58276 0x1b1e25287e28d8b) (w 0x20e2364c49912cd 0x4dc46a47e38272 0x200624d89588fcf 0x2582403c2ed1295))) (q (q (w 0x12644c148398956 0xf4617783d0907b 0xaba24dc49b1111 0x167c00042af893e) (w 0x16862d080008b3f 0x22cbc5970001 0x166c00045998b32 0x166e2eb813e8003)) (q (w 0x4fa2ebc5d9027d 0x177c09f45d98bb6 0x176e31682fa827f 0xcda17dc63105f5) (w 0x1b342c843378c7a 0xcde35783368b23 0x17222dec6790b79 0x18a42df45c98cf2)))))))) (q (q (q (q (q (q (q (w 0x177e359867c8b7f 0x16c2314c6b30c6d 0x1acc2f145b18d66 0x17ae35985ea8bc7) (w 0x175a2cbc6b50b2d 0x1ad42ed45d78d6a 0x18b6353867e8bb7 0x17622ccc6a70b31)) (q (w 0x1a9c31745d98d4e 0x179e34c85e68c5f 0x2318c6990ca1 0x1a6417d40018d32) (w 0x170e33785c285f7 0x195a31bc66f0c85 0x19bc2cf463d8cde 0x18ce33786328b3f))) (q (q (w 0x17c22e2c61d0b89 0x187430245f18c3a 0x168630e85a08c0b 0x1302261c2f10985) (w 0xbc426244c185e2 0x130e26884c2898b 0x1312260c4d10981 0x136426644c589a2)) (q (w 0x18760c686c0899b 0x22e2321c4a90cb9 0x48c41c46518052 0x197625487fe8caf) (w 0x192a337c307074d 0x9b4425464b86a6 0x19e616182e484db 0x19f627e84ff1011)))) (q (q (q (w 0x180a33fc7fb0c3d 0x101c49b46998b3e 0x1564204855c8d4f 0x1ace4d983a08d5f) (w 0x45404d80970b41 0x1b0616785a28d6b 0x33c2c7886b08c5 0x1a1a366c2c90902)) (q (w 0x12044ad47ff87ca 0x210633f82e89073 0x87a424c3cf0ab5 0x85c40a421f842e) (w 0xb140708758902b 0x212e4aa82e50e22 0x21ae06383cf08dd 0x1632444c88b0b19))) (q (q (w 0x25cc39548b99312 0x249e33f82e491ab 0x1204168885f0b19 0x444395485f8ac2) (w 0x251615e87de926f 0x1a5a4a5c0890869 0x71c4acc52f0c66 0x175c345850092b7)) (q (w 0x259e015846e92c3 0x2384139808911a9 0x1fec30f884b04f6 0x18ec18a484b818e) (w 0x31c238463b8b42 0x23861e7843091ab 0xad24cdc2c50fbd 0x251a4d1c0c7042e))))) (q (q (q (q (w 0x1a441ef494786a6 0xc5e0058316935b 0x15e44d9c1850a01 0x12f42a949b59016) (w 0x12e4085872a9377 0x193442b8463073a 0xd4c4b487f31132 0x14741a5845e937b)) (q (w 0x270607484c7079e 0xe741cd8639062d 0x271622384ad0bb6 0x16224e3c12b05c9) (w 0x15844cb49c99116 0x27361f7842e9397 0x16242c681c70a5d 0x274634a852e939f))) (q (q (w 0x16242c683b312b5 0x1d8c4b685610972 0x111c4b4888b0eb6 0x140c27949d38886) (w 0x1342d049d5863a 0x10bc39583070742 0xecc31a87430eb6 0x251c1e783db137a)) (q (w 0x111c22189d306a6 0x1d6c3b184391176 0x25743f988570c9a 0x25a442b87e51116) (w 0x257623e87f3105a 0x1cac069865507bd 0x22641d9846305f6 0xd4c4a38969137a)))) (q (q (q (w 0x27524dec75b0ec6 0x1e41ef49d3898e 0x2766167813e93af 0x117a4edc9d3015d) (w 0xe6a4ebc6c913ae 0x139a18bc39d062e 0x1a044eb84c50726 0xecc17d86330caa)) (q (w 0x215c2c484b90ae2 0x1fcc48988991116 0x276c3b3882d12d2 0x1dac3ad87630a4e) (w 0x10fc22189bd0ed2 0x7ec17449db888e 0x139c27d85770a8e 0x1d9c1d889dd8726))) (q (q (w 0x226442b89c10972 0x1fcc4a486271226 0xf3c2c8882d12d2 0x18cc34084c501d2) (w 0x3a41f2830506e2 0x1dac3ad87630eca 0x10fc22189bd0ed2 0x275a4e0c9db088e)) (q (w 0xecc17d865513ba 0x226442b84b90762 0x25a43f986271226 0x1d9c25e8591105a) (w 0x276c4e089d31386 0x1d6c3b189bd0ed2 0x110c21f84470ed6 0x26344ae88bb12da)))))) (q (q (q (q (q (w 0x26f626389a492bb 0x1f7a4e0c4c70a39 0x25b425d49d783f6 0x257623e895c93b7) (w 0x13da4eec0a50869 0x9840af49df863a 0x13ac2bf817b0006 0xed427e8337073e)) (q (w 0x1d6c3b185e705f6 0x27620afc7e51226 0x61427e82430c66 0x15844a085790b16) (w 0x121c0af865507c2 0x1d0c3ad87630a4e 0x19344b4888b0fca 0x108c03a83f70fe6))) (q (q (w 0xc344168877083e 0xddc1ba839a82f7 0xe7c00385a0866f 0xa2c4ec82e68bcf) (w 0xec4258854703f6 0x13f431986350bce 0x25042bc818509f6 0x57c32a83e10ac2)) (q (w 0xfdc03a817b066e 0x1f94326841f0846 0x20b43f9862710ee 0x1d6c3b1830d0b22) (w 0x22ec3af895d0e86 0x108c03a83e082bf 0x25c395417b883e 0x436086872a830b)))) (q (q (q (w 0x1d41f085e70cb1 0x1caa2f3c41f0846 0x1da42888399022e 0xf844ab8079098e) (w 0x164441083cf083a 0x25a4483882d0fca 0x179a32cc3070ed6 0x26d24abc3b50612)) (q (w 0x16824dac82d0fca 0x160432c8421030a 0x130c0bd830f136a 0x177434586810ca6) (w 0x1d8c2ed86330c6a 0x1fcc32689570ece 0x1d6c3a1882d10ee 0x1a2c4da4185890e))) (q (q (w 0x4341cf430f8bb6 0xed418484bb0846 0x6142438561061e 0x1d7c4ae875b0ec6) (w 0x20b443b815f1176 0x120c3f988570c9a 0x15e44d9857c821b 0x6162ed868b02bf)) (q (w 0x153c2a6807b07b9 0x14c41b0851c8613 0x1a2e06f84708cb3 0x158418783b513b5) (w 0x1fcc42b875b0ec6 0xfa44a8430f89c2 0x11dc187876b12af 0x121c4ae8761021a))))) (q (q (q (q (w 0x714173430f8906 0xa2c09f82cf0b16 0x26ce3a187630962 0x138c25f83590735) (w 0x190432989b30612 0x13f431786330bba 0x25042b0857909fe 0x1644313875b0ec6)) (q (w 0x222c41687e50d42 0x121c3f9864d12d2 0x11dc4ab462f8906 0xc3c31787668c83) (w 0x434320876b0832 0x1a2a187c95d0ec2 0x1d6c3b189c50696 0x18be23b84430832))) (q (q (w 0x1da4320c36d0d15 0x1d8423b862f097e 0x26ce162858a8c5f 0x122c38884870c5d) (w 0x1fcc350864d0612 0x15842ee8653105a 0x10643ad8763090e 0x24da317c443088e)) (q (w 0xc1c21a49378112 0xdf41ba8510936b 0x2574317810c938b 0x4344ab876b061e) (w 0x4364ae876108ee 0x37c24b430f931a 0x215425b462f9222 0x216425b498d8b1a)))) (q (q (q (w 0x88447849d985ca 0x38c38887590592 0x1d5c23a80c701be 0x10e421880a506da) (w 0x23c62b0844b0dea 0x13044e785ad0611 0x177434086970ca6 0x48c36b49db8c66)) (q (w 0xd2425c872b0796 0x5b4351801710ae 0x10d427b854d014a 0x275418e8503097a) (w 0x276c1b883b3060a 0x142447883cf07c6 0x10e43ad87630eca 0x1d84221843f088e))) (q (q (w 0x13842b0844b0dea 0x12340648710802f 0xdfc02683050b26 0x1cac06383a108de) (w 0x10c42178937060e 0x10e43a1875b0eca 0x212c15a86aa8693 0xd241e78551042e)) (q (w 0x1a842c888210ac2 0xaf43f9864d105a 0xc2428583170966 0x176c2ee86390ca6) (w 0x19342c4858d0a52 0x25a43f986a11116 0x1da426689d5105a 0x1d6c3b184e1002e))))))) (q (q (q (q (q (q (w 0x110c21f84470ec2 0x273a00bc76b0ac2 0x253a18bc6330d2e 0x1d8c28483170766) (w 0x158422184470eb6 0x14a43488308862f 0x162418b8769097e 0x1fcc350888b10ae)) (q (w 0x5c3b3882d12d2 0x1d6c3b1876b0ac2 0x5e221843f088e 0xdb417e82ff0c5d) (w 0xd2218bc3e901d2 0x22425c8115072a 0x49421c872b0862 0x1d8c2c485290bba))) (q (q (w 0x1cac22184470eb6 0x25a444585911042 0xc743f988570c9a 0x156a1a4c439085e) (w 0x13de2af857512e2 0xd2426486a71349 0x1d5c18b876909ee 0x255c2188089014a)) (q (w 0x4343b2801707d2 0x25743b088bb0872 0x5e187844b0dea 0x11c2086c0df1221) (w 0x4c0ca430f86da 0x13e419e84f4832b 0xd264bb84b6862f 0x13de2b786c31271)))) (q (q (q (w 0xaec15b824d046d 0x176e3058110846f 0xba2317c02d056d 0x37415b46398c3e) (w 0x107a34bc1b90d23 0xf3c20f46a3861a 0x1b5e2ba858c8d57 0x23820e4c4810391)) (q (w 0xfb44a847438112 0x212e11982708ec7 0xc12478c4870c69 0x68a49bc48f091a) (w 0x12e20d1c5d90bda 0x17b624582c90d7a 0x8e235ec16d09e9 0x253e13c82770496))) (q (q (w 0x10924abc27b05d1 0x14724aec3d9012e 0xe243eb49718a62 0xb1417247d7881a) (w 0x273e16282e692ef 0x276e41686a10a99 0x1a8a4f0c0130185 0x1b2e36586a387aa)) (q (w 0x23524f1c3890609 0x8cc15a48d588ee 0x279e31584c493cb 0x24c24f4c3eb0aad) (w 0x177c2cd49318466 0xd2c33749eb898a 0x21ec332841f08be 0x1184084872a8cdf))))) (q (q (q (q (w 0x426330866b0842 0x204a4f6c31f09e5 0x4244a149ef880a 0x2022084c3d50fe6) (w 0x175c2fd49f182ee 0x15c1d745d7840e 0xebc01285208bf7 0x10bc1e7845f0696)) (q (w 0x27cc1d1851c93e7 0x1d7425c86710cca 0x27221d1c3b1002e 0x12e41d186730a4e) (w 0x102440943a38762 0x9c1d644098822 0xc7c4e4c86d0ce7 0x27d61d8880293e7))) (q (q (w 0xc524fbc93708e1 0x27e6210841f001e 0x27ba1d1c5610745 0x27cc3ae49ef881a) (w 0x27ee4b689f5002e 0x267a4b8c35d12e1 0x132c4a184390746 0x1d743b0896d13f6)) (q (w 0x1a1a1d1c76b002e 0xf0c18283e313de 0xd9c3b2886d077e 0x27ee00b875d0746) (w 0x27f628e8539133d 0xe8c1b389fb0996 0x1ae21d1c0170eba 0x5c3ae83d50cde)))) (q (q (q (w 0xd9c48b84708d73 0x25b4453898c93f7 0xc6c4fd89370ac2 0x1ae43b08367074e) (w 0x5c3ae876b0eca 0x27f235cc96b0ebe 0x4243b088a786ce 0x1d7c45d86b90996)) (q (w 0x1dac00b875d0746 0x27b429f89f28213 0x14fe35684b68747 0x5c3ae83a3131d) (w 0x1d621d1c109099a 0xaf41628217111e 0x1adc2b0858d0a9e 0x12fc41686a10ff6))) (q (q (w 0x4243b483a30ece 0x55427441098ed6 0x27408a43a389fe 0x19be1ea866e8d73) (w 0x3a23b3c23d0fc5 0xe0c48c47698632 0x263e1b583aa92d7 0x1caa3b4c769085d)) (q (w 0xd7c1d5803f105e 0x27f61ae83a693f7 0x27ea471c3bf11c5 0x26ac18249fb877e) (w 0x1da41f28765015e 0x1da61e1891c815f 0x1d9418283e501d1 0xbf4180845281d3)))))) (q (q (q (q (q (w 0x2476293854688a7 0x1a1c4f983e511c5 0x104a4ffc7651357 0xd740744a018632) (w 0xf0c50040af815e 0x26da057c0af01d3 0x2240528607042e 0x269a1e1c4310aba)) (q (w 0xadc15d82bd0466 0xd7c3ac83ab004a 0xc143b089fb122e 0x1bd41e183e507d2) (w 0x12dc25c844b0762 0x20b42d284c90eca 0x19c42c888210c4e 0x1d744ff80af0ff6))) (q (q (w 0x1d74074896d002e 0x22ec4a140af802e 0x4244d7896d015e 0x4263008226815f) (w 0x6121e1c1970a2d 0x17820c2c5790662 0x1c4400b875d01be 0x11dc23e87610916)) (q (w 0x10141f74017815e 0x181e0c3816c815f 0x107a37ac3d50841 0x1584439471187aa) (w 0x1d7643282a88eb3 0x1d9611386050c69 0x7d2432c08f12a5 0xada45dc5230a76)))) (q (q (q (w 0x49439649538366 0x1466245851892db 0x2246168848b1121 0x20f24d3c1b50575) (w 0x131c29249af8896 0x27ee33f883e936f 0xaea4ffc2c90b1d 0x112c4a14a038372)) (q (w 0x15c1e383aa940b 0x282603b87e2940f 0x2762505c05b0755 0x16824ecc44b0522) (w 0xb341724a0d81a2 0x9142c64a0f8516 0x166a122c2cd05ca 0x167a508c1fd03fe))) (q (q (w 0xa241724a1381a6 0x7fc09f4a15857e 0x93415d4a1783fa 0x1de40a64a19856e) (w 0x28762b0854c9437 0x155a0f7c1ef0c0d 0xada207c40f080a 0x14f40fa4607836a)) (q (w 0x103e263840e943f 0x7e2510c05b075d 0x2482511c90102e2 0x59c27a49218a92) (w 0x115417f8456944b 0x5c60c6817088ab 0x7ca1a7c34f0a29 0x1294089445782ce))))) (q (q (q (q (w 0x8c23a4a27819a 0xe944548831085a 0x2fc14c4a2991ea 0x4c416c81410032) (w 0x92c0438239056e 0x56447c827704f2 0x23ec2038937084e 0x16c488847108ea)) (q (w 0x22cc01280570046 0xe9418c814f1062 0x22a447a831f1156 0x8c1d740199452) (w 0xe9647a88a9063e 0x23b2455c2bd05cd 0x23b62ad858f042e 0x151a47cc4751061))) (q (q (w 0x11ba514c1fb09f6 0x7aa515c305081a 0x8c2364a2d829e 0xda41d383af0fae) (w 0x22a4459842f145f 0x22fa518c83111ea 0x239447d86bf0b56 0x1d042a2856103ea)) (q (w 0xe2439783050d4e 0x245c07180290046 0x24dc38688f9018e 0x132447e88311166) (w 0x23d4518831909c2 0x20c447a889f1152 0x239647a883106d2 0x158427686850a99)))) (q (q (q (w 0x22c43a083cf0032 0x21141d5830707d2 0xc64182835f09c2 0x20c445488e507c6) (w 0xe9a00cc8f51166 0x23d4418868586d2 0x23d4459801911c6 0x22a441888e507c6)) (q (w 0x22c62fc8a2c8033 0xc14472c38b133d 0x147445488b30632 0xc1247cc8f711ea) (w 0x24ec1c588fb8ed2 0xf8c265851d11f2 0x23d445488b307d2 0x10ba47cc8f71062))) (q (q (w 0x23f6409893b0fae 0x132c29382c911d9 0x38c29285230e5e 0xe2418284090052) (w 0x23dc23a80c708ee 0x23f418c89370e1a 0x20c447a88131152 0x23e423a89171166)) (q (w 0x20c447a801911ee 0xda4418401989c2 0xe2447d440991ea 0xe94459886d08e2) (w 0x1cf445484091062 0x1a1a1d2c8f50032 0xc7c1d283e3145e 0x22a445980190e7a))))))))) (q (q (q (q (q (q (q (q (w 0x245a00cc83111ea 0x77c28943a58712 0x20c62fc81e88813 0x278a00cc49f0031) (w 0x22a623a8471080e 0x94411a48b38672 0xeb2476c55d0aae 0x14ac2c548199032)) (q (w 0x23de1f4855c91eb 0xfa42ab82510ab9 0x23ee0de88d291f3 0xfa447c82350ab9) (w 0x23f60d9823691f3 0x10c41bf833b1455 0xdfc51549e3886e 0x28b60b582769457))) (q (q (w 0x13cc27c818d02d9 0x17d62fa851482db 0xeaa518c31f09f1 0xc12459c3af1166) (w 0xc7c0b64a33863a 0x62411c8272946b 0x28de4a7816f0286 0x28e60ad815311a5)) (q (w 0x154251dc4bf0a99 0x23742a84a3d8442 0x29062fc81e6947f 0x1f1a521c22104c9) (w 0x291626c84db13da 0xc7c48a881912c9 0x1014213881a9033 0xbc426888d2884f)))) (q (q (q (w 0xd1419e8434948f 0x10c418e8a2a867b 0xc7421a4a2b886e 0x292e21c84349493) (w 0x273a500c8431401 0x101c2384a4d8402 0xfb2527c9b907da 0x53c4914a51880e)) (q (w 0x147c1c285249247 0x12402886d294a7 0x1ccc02286de94ab 0x17dc0f64a5594aa) (w 0x296602887f894af 0x1c6252dc09d0841 0x29763c187330196 0x147a52fc48b096d))) (q (q (w 0x25543864a618a66 0x2426484859094c7 0x1f3c0a64a65858a 0x29a601181f494cf) (w 0x1cec0a64a6b856e 0x156435786c294db 0x14fe29f857c8d87 0x13e2537c3170641)) (q (w 0x131c27a4a71898e 0x29d612982b294e7 0x29de0c7818903e5 0xada53cc40707d5) (w 0x29d253dc1a711fe 0x13f44f34a758496 0x29f622586ee93cf 0x141a53fc44b0e01))))) (q (q (q (q (w 0x11fc38a433d867a 0x2a06323839c8a0f 0x2a0e2d186830985 0x1c72542c3530735) (w 0x1eb2543c47d0916 0xc343b84a898ac2 0x2a3625f877a9517 0x2122547c0271221)) (q (w 0x29c21848498abe 0x6cc02a81f49523 0x83c1058a6c9527 0x2a5e0d58a60952b) (w 0x1fea1e6c3010799 0x940fb4a998032 0x2a6e0c7818914ee 0x2a76109821514d9))) (q (q (w 0x166a05fc015017d 0xdcc4f84a9f8c52 0x23ae00c88ea93e3 0xc12550c35308c5) (w 0x38423743cb8796 0x58c09e82289547 0x1dc2cf85e90c06 0x7a415282a90012)) (q (w 0x187c2f9861303ce 0x1cda09ec19f05c6 0xcec3f4422988fa 0x5a411a4345868a) (w 0x270426388e48be7 0xaf408248e586d6 0x33c1528aa58e1a 0x1cbc4b482ab10ce)))) (q (q (q (w 0x65c0dc8029003e 0x1cdc430836b0a4a 0x85c35383e70816 0x13d2067c4c70d5e) (w 0x6e453685050be6 0x131c4e0852503a2 0x2a9e28285468be7 0x2aa6308814f1075)) (q (w 0x155c2b6836b0be5 0x239418286af019e 0x131c39d831f0636 0x26941b683ea819f) (w 0x131c39d82ff063a 0x162c2408aa48637 0x10543fd86b70b12 0xc841f285570abe))) (q (q (w 0x1cdc25180210056 0xc6c18286a706da 0xb428f8a530a4e 0x33c39984c70e76) (w 0x155c2b685f28637 0x1aec26386af07ca 0x2704067873b0642 0x7ec03244158636)) (q (w 0x17dc0f681e714aa 0x23cc0db801f0e56 0xce418d8525032e 0xc74067886f067e) (w 0x131c20a8317029e 0x14c42818304819f 0x29b411786af0637 0x6dc0d889c102da)))))) (q (q (q (q (q (w 0x13e40c6873b005a 0x6c606787e9098e 0x41220ac5ff0b35 0x1b3438680210056) (w 0xf941f3873710c2 0x93412785570e5e 0x1a9c357856d0462 0x1cec530831b14da)) (q (w 0x33c3f484f9031a 0x147c29385250696 0xeaa067c4c70362 0xa0442041b186ce) (w 0x203c49f42818256 0x110437b431b897e 0x10fc22586fe8883 0x17ce01281f28903))) (q (q (w 0x1cd22fbc23904e1 0x17cc0fb46bb814a 0x1b3606787408be7 0x245c014854503e9) (w 0x11dc2378a868a8b 0x49409686d28e57 0x202c16e8888901f 0x218623e883d12d2)) (q (w 0x14da437c0510ee1 0x12a452d453789ba 0x1bd625086f49113 0x192a328c4d90ca1) (w 0x12ac34d464b8946 0x20e625188388d37 0x1a8a252c4a5105d 0x12a44ae46a38946)))) (q (q (q (w 0x1ae625486b8905f 0x291a472c49f0fe5 0x22d44d2495d8276 0x26b617789ac934b) (w 0x2242365c4a30d95 0x4d451c4891824e 0x19f6269867c9473 0x1c42254c4a90d69)) (q (w 0x128c4a346b58942 0x251e09589d88e23 0x14a250c4a10cdd 0x1562337c5990b66) (w 0x11ba2b7c6af0ade 0xc843f449d988ee 0x296e25f84e8948f 0x1c620b8c4ef02e1))) (q (q (w 0x9ca277c6d1076e 0xc8c21a4aa5849a 0x2ab60148a689557 0x13e2557c5550995) (w 0xdac40f4a6f94de 0x2ace2b087b89563 0x29aa55ac3530a2d 0x6ac0f94ab7836a)) (q (w 0x2ae61c2869c8357 0x18760fb861d0759 0x1bc255dc0a504e5 0x8cc36146bb8d76) (w 0x15bc0b484c8957b 0x153255fc2331096 0x119c2174ac187aa 0x5342b087ce88cf))))) (q (q (q (q (w 0x2b1626c814c9587 0x1dca563c22d0299 0xfa42ab44418882 0x32606485a08aaf) (w 0x2862cb85b90141 0xada564c36d1371 0x7d2565cac705aa 0x2b2c15d4acd8422)) (q (w 0xb4c11682b09597 0xc601880ee959f 0x2462478c5a311e1 0x246621884370676) (w 0x23fe15d802311fd 0xaca567c0dd159d 0x29437848ff91fe 0x2b4e11682d895a3))) (q (q (w 0x276256ac16b04e1 0x5a456349d9879e 0x186a56bc27304ee 0x262430d45ad8b5a) (w 0x1184424858c95b3 0x1fec33586b71093 0x215430d4adb8fe6 0xc343994855896e)) (q (w 0x179e18685e695bb 0x33e3a080cf0e7d 0x2b1256fc22104cd 0x1ff253bca7514ee) (w 0xb448849999332 0x1e9c0a64ae18052 0x2b96065871c95c7 0x17d60cf85f51065)))) (q (q (q (w 0x2b92573c3c90609 0x23c37f4ae581aa 0x67c3be46ff813a 0x281437c4ae98eda) (w 0x28143854aeb8032 0x33438a4a058032 0x1bdc048877295db 0x23c38346ff8dfe)) (q (w 0x1f1c0a64aef82b2 0x2906520859095e3 0x1f524f1c3e913c5 0x1aca579c3390682) (w 0x27413446b38956 0x149455782ba95eb 0x2abe4dc80e30372 0x20ec274855f043d))) (q (q (w 0x1f942d289130af6 0xadc0cb81e6843f 0x2be61e3854695ef 0x124257dc53b0a3d) (w 0x2bf608080fd0076 0x210251ec3d51479 0x8cc2ad48418506 0x51e0a3892495ff)) (q (w 0x2572492c4770205 0x7fc0fe856f0476 0x7b40398007042e 0x564134883b03ce) (w 0x2c0625e87731106 0x24e636189390add 0x85c1198a650f09 0x17e43088b011272))))))) (q (q (q (q (q (q (w 0x143c25e80190b22 0x12fc3dc84e103ba 0x142c28e87b68a1f 0x142e1a584bd0a4e) (w 0xe6a49cc6111075 0x151c3d083b1112e 0x265c293850b15f2 0x142e00c8735024a)) (q (w 0x12bc33e867f141d 0x15c42858443090e 0x13ec00c874b0f2a 0x15d449344e389c6) (w 0xde44e5450b8b06 0x4fc2ef8633098a 0x189c50784b90b36 0x110c3f988570b22))) (q (q (w 0x49439a4897888e 0x283c47888969397 0x1e5422184471396 0x1644313874b0f62) (w 0x272c4a14b018032 0x15842624b038032 0x166c33e85df0af2 0xa2c2b5880a960b)) (q (w 0x2c0c2438483160a 0x7f441687e51602 0x1d2c3d8879503fe 0x146c57c4b018032) (w 0x1640fa83ab0c3a 0x1ff43c2451b878e 0x15ec162855f1566 0x20b431387e505ca)))) (q (q (q (w 0x49430ec0190b22 0x15645594af98e6a 0x20ec2bd82170abe 0x164441686110fca) (w 0x2be43b94b038032 0x13fc0bb828f1606 0x15842b589ea95f3 0xb1455b878493d7)) (q (w 0x7144f54ab7857a 0x162a583c58d0b1e 0x4fc2ba8b09838a 0x12bc3198a0f05ca) (w 0x189c4458b07090e 0x111c221859112d2 0x1d2c3d8879515f2 0x2c043af8ab70032))) (q (q (w 0x2c2e25e87b703f6 0x271a586c4830c65 0x25044f349c78522 0xed431549e78afe) (w 0x146c2b087a1098a 0x80c0e286e10b16 0xa2c1708b05100a 0x2c1c243848313ce)) (q (w 0x25a4416888b0fca 0x1d2c3d8879515f2 0x2c043af8ab70032 0x2c2c25e87b703f6) (w 0x121c296858e8a37 0x27ac26286810c66 0x14b622384430ac2 0xb9c29684af0b19))))) (q (q (q (q (w 0x1e14096899a895f 0x2bec10881b50dc2 0x18ae4e582e68a5b 0x6455b85910c4e) (w 0x643db84bd0a5a 0x209c559452d8a36 0xb8c2bd8197057a 0x1f943b9878503ce)) (q (w 0x2c0c4fd85a70c4e 0x6449f8591105a 0x12f40a984ff051e 0x54e296875f0a36) (w 0xb7437084e30af5 0x18cc2438897025a 0xb3416789eb027e 0x189c44587e5095e))) (q (q (w 0x1e542c88969105a 0x146c00c874b0f62 0x138e223844302a6 0x225a360c2cd0d81) (w 0x18cc2bd848705ba 0x79c4f5813f09ca 0x12bc0cb82cd059e 0x110c22384e315f6)) (q (w 0x12f43a587b10f2a 0x169c0a9851b0f6e 0x222c2c88627127e 0x6441687e512d2) (w 0x2bda257c52d0ebe 0x15e43d784e501c2 0xb3c3c289eb10c2 0x1c6c31582bd058a)))) (q (q (q (w 0x189c3f284af1122 0x24fc2c8882d0b4e 0x1ec4296875f02a6 0x54e28d80190e96) (w 0x2aca257c5691359 0x1dca271c55f0ffa 0x272c174451b84ca 0x18ae162862a8a5b)) (q (w 0x266435780e307d5 0x1e1411985c70ade 0x14b4441862b0b8f 0x225e4e582e490c3) (w 0x27c458149e7858a 0x16143b985151006 0x187422184470a16 0x1ec43ca857f0af6))) (q (q (w 0x1f9449f86930e96 0xb940e08a0f105a 0x142e00c85910c4e 0x149c2c389f50a8d) (w 0x121c33e45878032 0x187640288030886 0x1e8434e82fd0649 0x18741d883b70a8e)) (q (w 0x81c2c385150696 0x13ec27f85d90bfa 0x29ac0cb81a70a16 0x283c17282bd0382) (w 0x1ec43ca81dd1396 0x1a4c28484e10e96 0x279c3c281fb127e 0x69e00c85910c4e)))))) (q (q (q (q (q (w 0x138c3b981591605 0x6441687e50af6 0x209c10b851a864b 0x143c28a81970566) (w 0x225c15e82df0b0e 0x1d7c19284fb09ca 0x1a4c4f38785034e 0x21840fd8611127e)) (q (w 0x1ee400c85910c4e 0x69e25e8153097e 0x7145328a090551 0xeec10343258a1a) (w 0x4fc2fe8633033e 0x85c53281bb0bb2 0x15d424385590976 0x162c2c7855f0ad2))) (q (q (w 0x16442d584bd064a 0x25a444587f310ae 0xa2c16d828f0506 0x69c44185c705c2) (w 0x642c8862710c2 0x12f43a587b10f2a 0x54e0a984bf0f72 0x8cc2b781b312bd)) (q (w 0x120c31a41a78ffa 0x11f43d74207890e 0x1396223897e864b 0x19fa285c4871619) (w 0x1e14315850f8032 0x171e0a8883a8a37 0xaf416886970e35 0x143c4e582e70bfb)))) (q (q (q (w 0x140230ec7b70a36 0x17ca33fc57b088e 0xb94441869d82d6 0x7ec3da875f1396) (w 0x54c30e850f058a 0x28444e58a0e90c3 0x177c3a587b110c2 0x143c30e81530982)) (q (w 0xb940b5888290c3 0x1d7c0da8ab703e6 0x1e144e58a0f1422 0x1d2c3d8850f10c2) (w 0x13042ef87b70f6a 0x187630e81fb02a6 0x1ed2430c5490bed 0x2a0a44bc1530d3a))) (q (q (w 0xb924bfc5610ad6 0x1d7c4e588971106 0x15ac26185df1422 0x54c3a587b10ac2) (w 0x2b54441489783f6 0x279e4e582e504f6 0x1fbc4f5c3310af1 0x285c2858735088e)) (q (w 0x1d2c3d88795043a 0x1a0c11d85a293e3 0x27c43dc84c30ade 0x85c4f3875f03fe) (w 0x1fec53286710d52 0x162c2c6850d038a 0x1ed425e874b0f62 0x225c00c861d02a6))))) (q (q (q (q (w 0x143c3c282c50c56 0x12ea315c0191312 0x1634285844713d6 0x1fec33886a90d6e) (w 0x220c34e875f142e 0x283c17281fb112e 0x1e5400c89cb05ce 0x54c3da874b0f62)) (q (w 0x150434e48978a1e 0x1ed425e898990a2 0x240b149e782a6 0xc924f8c1e703d2) (w 0x143415b899701c2 0x16442fc89f1032e 0x166c2f189e70ebe 0x220c141828f09c6))) (q (q (w 0x1d2c3d880190a5a 0xb3c168871b097a 0x18ac44b82bd059a 0xc960a9861d0a1e) (w 0x29aa271c5051449 0x1a3c33f461d8366 0x168c354880b0cff 0x1d7c0ff87fb12fe)) (q (w 0x7ec16d80190c3a 0xaf416682cf064a 0x1d2c3d8862b112e 0x340b0415382a6) (w 0xc96039822a82c3 0x26b230ec1b311fd 0xcc07e462b80f2 0x166c2f189f0912f)))) (q (q (q (w 0x279e20a822691ff 0x7d24fac057131d 0x23ce47989fb836e 0x9ec441816b1095) (w 0x289634985129413 0x6dc541c05b03e9 0x2bde1b68aae956f 0xa3c167807b13cd)) (q (w 0x14b41738a0f0a9e 0x25a4420861f11ba 0x1d2c3d889db0ff6 0x223a296c01902a6) (w 0x1dcc1738233057a 0x643fd88410c3e 0x14b24f3c51b1396 0x1ee428d89cb0536))) (q (q (w 0x247228dc9e71566 0x15cc402858b0762 0x53c27484fb0aee 0x220c34e87b50be6) (w 0x187c35b868905ca 0x640a987fb127e 0x1e14162851b03f6 0x1b5c4a1452d9396)) (q (w 0x2ac24f3c7fb0d6e 0x8043708af980ae 0x1b841e389a10f6e 0x146c296875f0402) (w 0x81c4f349a18f6e 0x283c17284e50b46 0x145a57dc7fb0ce2 0x121c4d0819f06aa)))))))) (q (q (q (q (q (q (q (w 0x279c3d0863f08fa 0x283c1728afb1422 0x143c49f86931396 0x54c3a587b10f2a) (w 0x7fc3c282c50032 0x146c296875f03fa 0x8743298a1086ab 0x11f4241854f0612)) (q (w 0x2acc4b48ad911ba 0x14b43af83550f72 0x1d2c3d88785058a 0xd5628d801902a6) (w 0x14b628d81fb156d 0x2abc1db82af0f5d 0x9c3708735098e 0x14b43d08a9311e6))) (q (q (w 0x146c0fd81b503ea 0x69a296c3551396 0xb9450488830992 0x6429687fb0c3e) (w 0x23320d3c3551396 0x2bea296c7fb13ce 0x178231fc7fb0c3e 0x1e843d7871b01c2)) (q (w 0x18fc23b847d0916 0x1d7c0ff81fd0a5a 0x1d2c3d88795034e 0xd544e5851b0032) (w 0x69c2fe8354834f 0x235c2c3452d8f6e 0x643fd86a90b06 0x85c0ef82648b0f)))) (q (q (q (w 0x209c159875f0ee6 0x161c289819714d6 0x164449f86110d26 0x69c15e82db0a5a) (w 0x146c0fd801902a6 0x1c6a0d3c3551396 0x122c1e787af1546 0x276c56c847708fa)) (q (w 0x2acc1aa801902a6 0x4fa0a9c1a70f72 0x265c285857b0306 0x1fec2c384470d52) (w 0xb3416782db1016 0x272c0d38ab302a6 0x1ec43ca851b03f6 0xeaa0a9c0190e96))) (q (q (w 0x27420d3c05706d2 0x49449343558bb2 0x7ec41f451b893e 0x176623b88c68a5b) (w 0x17862ae86af07d5 0x21222fec3b71005 0x4fa370c88b1132 0x53c0f8475f8a16)) (q (w 0x2642c941f1807e 0x1c19788d08ee7 0x16341bd840300d6 0x44c08884b70972) (w 0x215c35b80ed01d6 0x186430985c90b52 0xb24065848b054e 0x9ec28d406b893e))))) (q (q (q (q (w 0x65c0a781f281d7 0xdee110861481db 0x164a075c2c501d5 0x21262cd861381a2) (w 0x12d23b9c0950ee5 0x67c4844883888e 0x13042b2854e919b 0x167a46bc681027e)) (q (w 0x6640f349098096 0x268637f87348333 0x1b8623e80d50dc1 0x2b624e8c6c304e5) (w 0x142c50b49e788fa 0x35443a86e09413 0x28e40ff81e68dc3 0x75429141e78fc6))) (q (q (w 0xf241e548758396 0xa9403b87668797 0xe403347678552 0x2bee0978102955f) (w 0x9c6126825304e1 0x285a580c0510949 0x20c16b4b039212 0x21d60138874960b)) (q (w 0x1c4a583c5610e4d 0x1a641154b0b8506 0x1a460d986908d33 0x36a586c43f1079) (w 0x1092587c5990b82 0x5a588c2eb05de 0xfc0a781e303ee 0x1dc34c4b1383f6)))) (q (q (q (w 0x20c42c84b158272 0x2c5e10282e89063 0x163258cc05b1201 0x1144294b1b88fa) (w 0x2c7e1688718963b 0x2c3a590c27d0b35 0x91450b4b23809a 0x2c761008b1c964b)) (q (w 0x2c9e3fd861f1181 0x12ec23e83b70f45 0x11f445c4b29896e 0x21be437872c9173) (w 0x2cae14182910ded 0x1bc2587c74d161d 0x24e20c86ff0126 0x452596c1af14c1))) (q (q (w 0x106c2304b2f80a2 0x564440441b8cd6 0xdcc02588d09103 0x118c51383db07ea) (w 0x2264197882108c2 0x25a440185911286 0x23021edc0cd08fe 0x1d4c1ed43f584f6)) (q (w 0x1f4c39287c90f3a 0x1fcc20d89729663 0x22d43e7441b9286 0x2cce1418926916b) (w 0xaba59ac47d0dc5 0x121431a42af876e 0x1c443ce44858912 0x1cb2244c2ef0f2e)))))) (q (q (q (q (q (w 0x22c413b4b339666 0x289e4108a269163 0x2b6259bc28f0d81 0x35420d4b3985a2) (w 0x296452e89728837 0x164404488b09677 0x85c30a48b18ff2 0x2cfe194817a967b)) (q (w 0x261c2d481e10949 0x35416287f31336 0x135c26985789683 0x22c430f83f49687) (w 0x9ec13b43f58ff6 0xa840f448b1829e 0x7ac45882e88543 0x2d1610b8aba9163))) (q (q (w 0x2d1e3d7809d0ee9 0x256a5a4c19703d9 0x256e2c4858d06f2 0x118a557c213155d) (w 0x25a4401889906e6 0x6b45654b4b88f6 0x2d3e0d682b6969b 0x1d2c3d783db0e35)) (q (w 0x2d463dc87950f62 0x5325a9c6c1040d 0xaf40ed425184a2 0x2d5e06a876c96ab) (w 0x2c160818b0501fd 0xfd25acc02b071d 0x21407f43f5808a 0x20c05e4b5b891a)))) (q (q (q (w 0x278614a89e096bb 0x7b2051c5b90145 0x28422dcc137026a 0x8bc55d4b5f8ee6) (w 0x8041fa4b618526 0x2d8e019806287eb 0xe40d7853303b5 0x2d665ac810296cb)) (q (w 0x3662cc85c101b1 0x4b436845c180f2 0x12f42764b67824e 0x220e1da888296d3) (w 0x2dae141843f0afd 0x2db616a82d314d9 0x286a5b7c2830ee1 0xed44024a1b8506))) (q (q (w 0x49c38c4b71887a 0x1d343cb880896e7 0x62c0b74b758f76 0x2dde23e87c08317) (w 0x108c20f80750141 0x72e0e5814c8143 0x19b252dc15914b5 0x19b641c811d144e)) (q (w 0x1cba239c34b08e5 0x258a41cc78300a2 0x194c1ef4a27823a 0x49409586f087bf) (w 0x2dee22586fc96f3 0x1b3a5bec7bd0299 0x12e45bd83b70896 0x7444e04b7f896e))))) (q (q (q (q (w 0x112c37c4b81936e 0x2e1624587189707 0x1bc25c3c47d16fd 0x1b3a094c1230252) (w 0x4a609486d3023e 0x2a822fbc2710bed 0x2ca25c4c1130cce 0x2dfc5c38b3514fe)) (q (w 0x2e2e1c1802e96ff 0x29f25c6c4f1086d 0x1242513cb83144e 0x35436d4b8f8712) (w 0x45408880450dc6 0x11b606f846c9723 0x2e4e3d683b70dd9 0x162a2fdc36b0bf5))) (q (q (w 0xedc5404b958ac2 0xc7c21a4a818ce2 0x2e660dc8524972f 0x14441c80d50f45) (w 0x11625cdc1150222 0x2e7621884370676 0x24ca283c5070f0d 0x3343c349338856)) (q (w 0x102c0434b9f8e2a 0x29455d84310182 0x258c363871c810f 0x2e8e59887c09743) (w 0x250c402848b09dd 0x2e963388b7e89df 0x2a12049c25b0125 0x8b44cc4a858946)))) (q (q (q (w 0x139624e84e49333 0x2a925b2c21316c9 0x13544ac4aa584a6 0x25fe09d897e92b3) (w 0x2c3a1aac4d506a9 0x48458e4b0f8f2e 0x127e24f85da963b 0x862035c11d00d5)) (q (w 0x12ac52c42198272 0x176e0a18abe8957 0xf6a370c4990dc1 0x16c2a243db8932) (w 0x127624e88828a8b 0x2a82441c2d516c9 0x135c4bf44a38946 0x126624c88b892ff))) (q (q (w 0x179a28cc1270a31 0x4741ed44a7894e 0x179e1db839c87b7 0x1e521e6c2ff0799) (w 0x22e6175879f0d6a 0x1cf20e8c1d10299 0x2c443ca4a5995ba 0x224e0b288929543)) (q (w 0x4223c2c43f0f09 0x264c38a41098002 0x252e183894a957f 0x269256ec43911c1) (w 0x2c461f489510d4e 0x174a01bc037071d 0x26d42734b65887e 0x1c244b184bf0112))))))) (q (q (q (q (q (q (w 0x10e453e86f10e16 0x154c49184ec936b 0x10c421a83cf060e 0x17ca5d3c4bf1247) (w 0x29a45474ba982ca 0x27ea547cae103ea 0x26642b749fb80aa 0x2eae119897b0992)) (q (w 0x204611988111259 0x1f7a57dc03315f5 0x81c28586c1142e 0x2945d34bad9286) (w 0x1c3406e8baa974f 0x1e425d7c127024a 0x15845d8c2e5058a 0x37c4fb4bb38aea))) (q (q (w 0x2ede0198066976b 0x1c2a5dcc12f00aa 0x1bc4377870107b6 0x2eee38186f30df6) (w 0x1c8c3df83db0fa1 0x1d443cd87c50e7a 0x2d465a8873487b7 0x1efa5dec0dd0e19)) (q (w 0x2efe3c6873d0fee 0x11c41e784770691 0x10c40a9434988ea 0x2f0e21c843f1783) (w 0x62e4c2818b00c9 0x2240528a270de1 0x2e0c3638a7e930b 0x289e04480a50de2)))) (q (q (q (w 0x1aee04489730d75 0x2f1609381250e19 0x9341278119112e 0x49439942398472) (w 0x93e0fd85f2849b 0x2f244bc1250e79 0x14a05ec0c1068e 0x18d42d98b710776)) (q (w 0x1c04b85a10b32 0x166600a8062868f 0x19ac4a18add08c1 0x25cc04485b38fe6) (w 0x1854044881495bb 0x250a5e3c9730a36 0x2f2639a843f0452 0xfbc17f84051555))) (q (q (w 0x85c1e785949557 0x1bc4052892b0862 0x250c35084390896 0x248a5e5c741105a) (w 0x1a8421c844b15a2 0x22bc41689431226 0x14ec4794bcd8e82 0x6cc5e6853b8a3e)) (q (w 0x23ce265873d1796 0x1bc25e5cbc90452 0x204430f80a5138e 0xad40d982bd0ff6) (w 0x2f245e582330576 0xadc5308ad29023 0x154a569c1b90576 0x16845e4c1390276))))) (q (q (q (q (w 0x26c04b830b0c6a 0x2f2e1ea86f50d6a 0x20f45e6c43f02a5 0x10fc4c9871c979f) (w 0x1d925e8cbcf0f5e 0x153c2a684fd00f6 0x283c24185610af2 0x1aa43508907138a)) (q (w 0x20b44b489430c3e 0x96c3e087fb097e 0x1efc3dd87970536 0x262a3b2c7af087e) (w 0x1a5c29382bd0ac2 0x2f443b281b90a3e 0x2eac2658bcf0f86 0x2eec5d387268ecb))) (q (q (w 0x2b7421c844b019a 0x244c3508a871286 0x5c41683db1662 0x1c9c5d3872487b7) (w 0x112c06686ef0e46 0x2a1c4a18add0872 0x2b4c41689130d42 0x1c8e3b288110996)) (q (w 0xada3d7c02d1339 0xc6c28b81df128a 0xeb41d583070696 0x1ebc25f8969120e) (w 0x2dec4c5c3c7128b 0x1fe425586cf007e 0x12fc4918089014a 0x10e441686a11226)))) (q (q (q (w 0x15844ad499d87ea 0x1f243ce8b771006 0x112c3fd86b7133a 0x4123cec4470886) (w 0xfbc20582d5080e 0x24ac21889e1158e 0x267601980a5025e 0x27163e786ed0e16)) (q (w 0x1f1c3ee899d0dd1 0x112c1fa89c50f3a 0x204400b883d0872 0x2b324cec7230eca) (w 0x82c0a649c580aa 0x7e40fa81651663 0x2943fc8705007e 0x2c645984b778112))) (q (q (w 0xbfc1818323116e 0x2ddc218843507de 0x204441e84390896 0x26740d98acf0eca) (w 0x4c032499d8e46 0x2c662ba849880cb 0x1a5c15e883d0a36 0x2eac408899d0e46)) (q (w 0x248c057890c8e47 0x1f0c3d184ab0112 0x15c4c549238f7e 0x2b4c5d184bf1246) (w 0x1a8448987c30996 0x1efc1fa86e3105a 0xec402b89449317 0x1e7425f88051246)))))) (q (q (q (q (q (w 0x1a8448987c30f82 0x1efc1fa86e3105a 0x1e7640887650e46 0x1a5c29382bd1729) (w 0x262c3ce81b90a3e 0x20443b287fb0d6e 0x1e7639187c30996 0x204638e8a871671)) (q (w 0x2b6431e848307b9 0xac411382bd0c06 0x153c4ed821700f6 0x158441686a10536) (w 0x12fc29d87c09247 0x1fec30f8a0f1246 0x1e743b081b304b6 0x1d9420c84cb0f86))) (q (q (w 0x1c8e5d587230f7e 0x15e414784fd1759 0x1f942b08941141e 0x1d963fd861f105a) (w 0x1a8e3518bcb0e65 0x112c3ceca27146d 0xc4c19483d09247 0x1bd421184210eaa)) (q (w 0x28da189c6f50fa2 0x2d0c18983d18112 0x201433087e508f6 0x10fc3f9882d1286) (w 0x2aac486494582a6 0x16a4491883c9317 0x248e39189450fe6 0xc6c35183071139)))) (q (q (q (w 0x129244ec73f0e82 0x1e443aa8347868e 0x1fcc33085a91796 0x11ec23c882d0d42) (w 0x1ebc0fc49459286 0x2274351814f00b6 0x19840ee89450e82 0x11e441686a10fe6)) (q (w 0x1a8e1d8894308f6 0x1cf43a883470f19 0x22e45a183130d46 0x19843f2847908f6) (w 0x20b44a188050b52 0x54c21f81dd0fe6 0x200c23d867c8627 0x1ebc0a683b10476))) (q (q (w 0x7ec0e081f50352 0x22bc2bb851b05d2 0x13b4275813b05e2 0x1fec30f882d1226) (w 0x2c5a1a3c05b0886 0x168c0298577851e 0x18d416082bf0b62 0x2d2c5e380070bba)) (q (w 0x1cf45df80d5094a 0x1d443cd87c50f1a 0x53c0b28303068e 0x253c1f783070722) (w 0x289c21884351316 0x10e42258443088e 0x1fec2d4861f107a 0x1c8c18981dd0fe6))))) (q (q (q (q (w 0x10fc4c140539246 0x287c290431382a6 0x6dc1b5805b0756 0x1c2c16289e6868f) (w 0x29441e8b830896 0x14c18983471316 0x14e39184cb1246 0x4dc09c82ab0e8d)) (q (w 0xd1e1458a168627 0x285c3ef8b3705d1 0x25241a886350c66 0xd463fd861f141e) (w 0x1e243c087470f1e 0x2992290c4470886 0x16cc06a873f033e 0x1c4439f45b188fa))) (q (q (w 0x16cc06a86a38e66 0x85c2d885208f37 0x289c5e1892b079e 0x1fcc2d48bcf0896) (w 0x148641e8723002e 0x1c441a58a0b0f05 0xec421883cf1292 0x200c21c8785014a)) (q (w 0x1e3c23e883d15d6 0x1e6c1a58a0a8b63 0x289c5e183cf1292 0x1fcc40185a90762) (w 0x54c41e847d0896 0x1c8c29085b1161a 0x15d450b82e88a43 0x200c1b9895b0c66)))) (q (w 0x187c23e8a0f1292 0x111c22187fb0d6e 0x289c5e183cf0b63 0x16a441e844b0f0a) (w 0x1e243c087470fe6 0x3cdc0170a12 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134342),(11,11677712430),(12,95),(24,47193029763942231168648881861938020368),(27,8707854109071898132653),(41,599232500292356553766599352352),(50,62870636635067122243977356),(53,30225580726323327115976733),(67,65289927187904618030137497),(73,83568722632727),(80,465521898161861758626222792861621575417862),(81,118477903405421912725274630),(87,133055538471123),(94,55616786528941771532173456),(95,65289410570967669760229521),(100,123615100178952994481725446),(103,127001244287006),(108,163425615864568328805763137542),(116,14430101705),(117,12415623199),(118,96768767647783),(132,163425616602537183590800834566),(134,1094495120404332701),(148,10201727009),(158,155186539809360768382819225098628385595426),(159,14905419600110310195234),(163,12416557208),(169,1753174),(175,13873572903073956429896),(176,10847144907794660253719),(177,10847144912192706764806),(182,1040455772025569454),(184,128106460790951),(189,6937420966373282454330931436748870),(194,7626473243893440432978681079103554),(197,69520909257093994834411660),(201,1040440377856114857),(202,70124486732194071539032209),(204,11142099159290017587238),(208,1342104577880981547),(209,262473513392659557448776220706),(210,1342130966965354539),(211,120410483581073),(213,1058442681200779430),(216,1058466322915647630),(228,1020092818874275429120720756765),(229,1026919682966642856),(232,1067478468093370536),(243,3367567710853278892426797391595888968754085906),(247,100067437764751),(248,792729753093464079),(259,1837523629790265410),(268,247607957310063223078939590662),(271,127248408100490533333819430),(275,11289668611578937106450),(276,14630494238),(277,11289920815357093109778),(283,1089973926376063130),(284,8929061899622740533281),(290,1711543786435682336),(294,13825064993),(295,11745411121),(296,1103507265045233832),(299,14832607381),(310,102266997989527),(312,103916131229862),(320,51680737886233),(323,8486475169637500305608),(336,91276150149420264703877134),(341,423370803921633306),(343,409870998947749905),(381,14794739153262386675778),(388,916177787583101432530488442964),(391,129207382007962),(393,102260889903130),(394,12027736546106405347334),(395,127008761258150),(397,4243233078744483151910),(402,11289920815357093109783),(411,12322848430735546228806),(414,1049465171444301974),(417,127007620407462),(418,1094503917571219657),(419,14905419602859424866338),(420,542278793642907660631004151830),(423,13355929156954645700650),(424,145657470298880807031610390860884804386848),(426,32947139636544433371283490),(427,423388948615282714),(428,1486246157188956235),(445,4243174508307478405146),(447,120410617782426),(465,1612345298024587305),(466,121509928083611),(480,1026937277300465809),(481,1630397080533745738),(485,125358554357905),(486,117112015798416),(488,8929260061856581926935),(493,2698708711537370375007082708890319728423469087),(494,12470404365078758055954),(495,14352080346988189212690),(496,12470512453668838203410),(506,6751931695183339708433),(516,109411771653782901061181479),(519,1094503917571219669),(521,13960339654),(522,11326751249810657181730),(523,73752592532275843088703636),(525,28413151371728746969301023),(531,8412692696942356586638),(537,972895731106103367),(544,963870386016690230),(553,14564376781),(554,14564376728),(555,1040428282691272873),(563,8154447287659701821638),(566,990912328639266973),(569,990912328638873675),(576,14362542169),(578,15052993575241854238749),(580,1053962165746786371),(585,14832844956),(586,113812742299790),(588,7785373756),(589,3394597274163891191830),(590,193520221151305),(591,3394561215127013769238),(592,1022601344229814078840305811543),(593,12765628834750780792858),(594,10551947470165694996494),(595,3813882065134531181969828853543102339344777250),(596,1012721393541574235948188950542),(597,355810211233259542),(599,289712427268374171202571796498),(608,194620672491619),(609,194621209362531),(610,194621209395299),(612,15705358563),(613,16242229475),(614,16242262243),(625,127008761045161),(626,193519348686880),(631,7600761199081351217184),(635,9039940540592490430638),(640,1621353597059530792),(643,981886983817895994),(645,1824012830908153922),(647,321),(652,51682952544285),(653,4026990623),(656,579425459663790469368213364768),(662,175933739196472),(663,1639370194860736556),(667,130307833176236),(669,129207784300714),(671,4280068014049029718048),(674,13892968603),(683,1099011914909573335),(695,133605830852786),(699,175924612169745),(707,792693461895020576),(712,3539038),(713,1751936541212688390),(714,203417369329714),(715,1769950939722170374),(716,62871558931738411075223692),(717,14315123789751604543522),(718,2312442300355490579888528234397714),(719,1823994135250616326),(720,1842008533760098310),(721,15089887040847405711394),(722,3449143),(723,3481903),(724,3514655),(725,3547451),(726,203967125225532),(728,17614299417870734214955339345385766944),(729,64985297250897379620814874),(732,166029410197518),(734,3514649),(735,3547417),(736,205517995937372218446829543430),(737,3318043),(738,3350811),(739,1396146124410445865),(740,3514653),(741,3383583),(745,963869287847886934),(746,207261968826400),(747,247603725700719154157431570448),(748,995359293350281248),(749,8966171564952333508777),(750,14315123807345938333762),(751,3187043),(752,1094498968896454834),(753,3186983),(755,12322848423038628798478),(757,3186987),(758,3984920102270660771869),(760,3350827),(761,11812593830),(762,32644945066125572801159182),(763,8929075414271926919334),(764,3547439),(765,129206509420689),(766,423388947809566737),(767,3186995),(770,3350835),(771,1058449279075868826),(773,1292584776276508704),(776,3547447),(777,117570471193471488694116358),(778,423371354281492506),(779,32644945066126123295170586),(781,208914927550524),(782,102816284008621),(787,3547457),(788,3187015),(789,282280555275775397087943393307),(790,3252579),(791,111613048217754),(792,3285329),(793,14942313105852063088706),(794,15052993570294320398402),(795,3318091),(796,226503153811488),(797,252563344724350999822212415494),(798,3318099),(799,2028473716971272871733231607889952),(800,129207382007965),(801,10551929453568162258970),(802,57180913598520),(803,3383631),(805,100949254004974105169363023),(806,3514703),(808,133056746512539),(809,3187027),(811,396360199998488593),(812,129207784661197),(813,14160715850),(814,396364600662482975),(815,133606502392039),(816,3514711),(818,3383643),(819,2842911),(820,423386749323591750),(821,3514715),(822,3948013102772724670478),(823,193138595101796551330933891078),(825,114363102486726),(827,206723823337560),(828,1441184320109936669),(830,259998541189180248672323338274),(831,123324306074709243243986984),(834,120410483581126),(835,1040450275608510671),(836,3481959),(837,120960977551517),(840,103366643802269),(841,3481963),(843,129205234262173),(844,282270278373146871829142585350),(845,10551893412126692425745),(846,127005875372207),(847,121510196510876),(848,3449203),(849,8634004018602950934558),(851,133605831188693),(853,12618523257621661278278),(854,3088737),(855,133605831123122),(857,23879015370781403396653070),(858,12618090910408166268998),(860,10551929453568162258958),(861,55313927587465191147913240),(862,8560329705972183711912),(864,1842027227269890082),(865,133605830893746),(866,1288059732078305294),(867,10551947470165694996502),(868,190221619118106),(869,4243215057748501389391),(870,129208119345182),(875,1711418441908846649),(880,126042102344528122318643231),(890,12618090910408166268950),(895,963870386016215063),(904,481935743771099215),(913,69521278250531060877869088),(917,115459191160925),(929,118761684885527),(940,517962339686219808),(942,1562782060006162458),(943,247616118039010507887974088738),(945,1089992070801309908),(946,2332732150294648761695204127555616),(947,52174511276858908223245567086349860904),(948,118211393175753),(953,14351864157160289329175),(962,117660227149882),(973,4766906054937073879516712706457632),(974,389323241569920111590894331709373515300888),(983,13960339627),(985,133606032556210),(1002,1094495120471548102),(1003,125359158403281),(1004,113813011112078),(1005,2629919),(1006,126454038577241),(1007,51681073430560),(1008,157783945510944),(1009,282280554095039643588122443794),(1010,3449209),(1011,2170465435547780508135207559380998),(1012,1094503917638443206),(1013,1026940026482163865),(1014,4280068011849469591584),(1015,193519952723999),(1016,2892063),(1017,3506270),(1018,2842718),(1019,3468397745861227175958),(1020,423355959239426062),(1021,3383390),(1022,1099011914909311159),(1023,8966158070098450620623),(1024,3247018814125625311254),(1025,51683221176352),(1026,51682952740896),(1027,2028466290842674116885172300431366),(1028,2028448957264014187371642338213922),(1029,63777983365176),(1030,522465939045089312),(1031,1179681),(1032,981870488392024154),(1033,1058466873409683663),(1034,100615380738099),(1035,1094495670428688586),(1036,8523422700980246069390),(1037,8412692695292820635790),(1038,1026937277166215368),(1039,1035945575932575886),(1040,3547423),(1041,1058448728514674830),(1042,11142297321521979711530),(1043,1094478076094898346),(1044,423369154989801494),(1045,232747236229651964539936358414),(1046,3440734),(1047,12618090908207934595091),(1048,423364756406353934),(1049,11142315338119512449038),(1050,91280762051611474205589518),(1051,7637848342013284106256),(1052,927843781712404495),(1053,170427993702438),(1054,6107627552),(1055,175925820325936),(1056,51680737886240),(1057,118211527385238),(1058,1035953272849572039),(1059,15772016813),(1060,16616688732437931716369072554770653190),(1061,1094477526137757862),(1062,2629947),(1063,265743167696224287),(1064,1044962122311065775),(1065,28411970586423007132172302),(1066,4243174525901610647584),(1067,3514721),(1068,2892097),(1069,3481935),(1070,3121473),(1071,517963988148158493),(1072,6863017558368784269427),(1073,2892123),(1074,232749654376493142173167067150),(1075,3416379),(1076,86322065391674),(1077,120960976576539),(1078,1040449725382910154),(1079,927841582420713487),(1080,2629943),(1081,522465939313590304),(1082,129204495949967),(1083,3449175),(1084,2810143),(1085,3383639),(1086,3088727),(1087,2547999),(1088,3800452647788931833870),(1089,1058448728380383377),(1090,1040432131183337622),(1091,117659958714422),(1092,12617969311018801094687),(1093,3416445),(1094,16309330098),(1095,12617998514),(1096,51682952478749),(1097,8670811988390934077609),(1098,1094504467595583658),(1099,15435874337),(1100,3416411),(1101,2744607),(1103,120960977617103),(1104,1040432130981970062),(1105,7896143326083057901743),(1106,51680267993117),(1107,129207784661199),(1108,8412701700842472407194),(1109,175934544412704),(1110,1053905541636317214),(1111,1089999759597133854),(1112,792372905794208177751364730894),(1113,8412701699742960402574),(1114,15369650290),(1115,113812004274351),(1117,1058456974851915918),(1118,129206173802669),(1119,11585037195888474431514),(1120,1441182670238515217),(1121,792727553399988360),(1122,3383667),(1123,522468138336845856),(1124,3039543),(1125,102816753819802),(1126,3948026603128125538351),(1127,2213875032012842336282),(1128,247613398103517356855681761286),(1129,247607957051759260403119570950),(1130,120410079993883),(1131,67133518563449852033142546417290903586),(1132,1693416687716180024),(1133,206715971100697),(1134,3416435),(1135,11142315338119445266446),(1136,118761685434451),(1137,125358554357967),(1138,3506207),(1139,1062978719844098255),(1140,13208332681418425950255),(1141,6174736409),(1142,1094498968359354550),(1143,15772434587),(1144,2028471242602572963445848871862306),(1145,4908912641488438228301988950704158),(1146,1711431637256339501),(1147,1094498968963571890),(1148,8966135553749580988598),(1149,2028404386888390116774549011972102),(1150,1089973926376104090),(1151,411078048925814595148352666896638757109794),(1152,96218677321870),(1153,11585073225236054728730),(1154,13355929156954310008879),(1155,3416427),(1156,122406174417886809864421391),(1157,1058466323049865370),(1158,1035946125889749142),(1159,972895730905194646),(1160,1094495120404332698),(1161,3449191),(1162,1040449725315760270),(1163,13960339611),(1164,8412710711340798935190),(1165,8412710711340798976150),(1166,127557308907629),(1167,118211594494102),(1168,124807925784691),(1170,6936696433977169379421),(1171,51681073496096),(1172,1914056233065988110),(1173,1035928531555958934),(1174,1094477526070509718),(1175,1094477526070542490),(1176,73450729886136926427529384),(1177,119310837670039),(1178,1094495120471548054),(1179,1026942225773822109),(1180,238047958810662),(1181,1058466322915647686),(1182,6715263390866586460175),(1183,3473502),(1184,63228227551288),(1185,51683221241888),(1187,51683221012505),(1188,6107578442),(1189,118761684787223),(1190,1099011915513651410),(1191,1089973376687325334),(1192,14765744338),(1193,103366643802266),(1194,175925618802717),(1195,175934275977248),(1196,32947139672586426409041964),(1197,7707602883516972952303497768403010),(1198,3652689537967054798854),(1199,134702725243050),(1200,259998239548003133278107533346),(1201,86441664356061815668711446),(1202,1040449725517127830),(1203,120960977617099),(1204,3407966),(1205,1026942225639629000),(1206,12214255649),(1207,1950088878576943126),(1208,129207784562893),(1209,423355959239458838),(1210,3468343687822224572433),(1211,175925820325920),(1212,7453250304037310570638),(1213,1094503914618151066),(1214,127008761110697),(1215,526977238139502632),(1216,1585318752055197721),(1217,51683154133024),(1218,5801301517083073277822916117602328),(1219,423371354281426970),(1220,127008761110703),(1221,8929260079450915717270),(1222,4280068014049029750816),(1223,129206576603278),(1224,1873549128207368224),(1225,51682952347677),(1226,8560329705974331457736),(1227,63778922938460),(1228,8966135536155247419546),(1229,51681006321696),(1231,129207784571087),(1232,963870386016665623),(1233,103366642786331),(1234,133605831114962),(1235,1058448728716075162),(1236,1062978718636040394),(1237,8966158076695587512527),(1238,282280555275775397087943393298),(1239,6107168793),(1240,232760535631337505000222089233),(1241,208914994790459),(1242,267913531156681180228535723474563804947038963939672088),(1243,1094503917571096746),(1244,120410617757883),(1245,1666456664415027250),(1246,8966176092744169717970),(1247,11437373169657520209951),(1248,1094504467595583690),(1249,15839617250),(1250,11745443985),(1251,21475328025),(1252,1040449725382910150),(1253,14362001441),(1254,8929206035155875692742),(1255,175925820260384),(1256,1094498966547349654),(1257,1094503917571203273),(1258,127008761372873),(1259,97313087782944),(1260,120406858768467),(1261,522480785271013458),(1262,972895730301067417),(1263,1044962121573015718),(1264,65288746528717261354746001),(1265,8966144560948835467414),(1266,1094478076094898330),(1268,9003105606939157643476),(1269,1693417237471961161),(1270,1044962122311327951),(1271,1058466323519676623),(1272,747804643539490373091471999016),(1273,127008023118031),(1274,129206576603281),(1275,8412701696994047139994),(1276,6937391252185562137352696987500616),(1277,129204428857489),(1278,1058460275534569670),(1279,1711427238203187229),(1280,118211393167510),(1281,129205167079578),(1282,1089954680358535200),(1283,13893189777),(1284,247616118039010507888309690402),(1285,114363102478511),(1286,123615100291544634567647238),(1287,21475270688),(1288,14315123789751940145186),(1289,122407096840658888262115334),(1290,1441184319908610073),(1291,14905419600110645796898),(1292,102816485294234),(1293,819754099772031033),(1294,203417369460818),(1296,113813011087535),(1297,1035927981598785678),(1298,1914089222441812010),(1299,5801308953488131984372258889269272),(1300,129756331581489),(1301,69823878784448976383066262),(1302,1040432681274695830),(1303,8412701705241055846598),(1304,1040455773166624934),(1305,8523422700980582056135),(1306,8523413693780991590574),(1307,8929260061856581927062),(1308,255045873673483133110347685906),(1309,13651113095330943262802),(1310,111829918476942290041921591),(1311,1878064824006098994),(1312,423364756406353958),(1313,11437499272096421175334),(1314,125908511481958),(1315,73450914556265487358607560),(1316,1040450275608436886),(1317,118210788769881),(1318,1441184319505956881),(1319,8929210537655118815386),(1320,133055739773139),(1321,129207784546474),(1322,113259361722383),(1323,423364206314962958),(1324,1035941169831927838),(1325,108203104088588605979025455),(1326,927843788289327131),(1327,1585318751786762269),(1328,129207784284330),(1329,1441237646423883806),(1330,51681006338090),(1331,1089970077414260850),(1332,96768768688283),(1333,846779546095444138),(1334,98967590600734),(1335,1040455773099507878),(1336,1094503917571063974),(1337,1094503917638443174),(1338,102816753819818),(1339,8375664084311025746090),(1340,121510666354899),(1341,842269349196808334),(1342,85772108242972),(1343,119856968712281),(1344,13023824697839591759886),(1345,113811266068650),(1346,12322906976431257542726),(1347,14631010397),(1348,133054732345422),(1349,7600878270131204579382),(1350,8486321992267675230262),(1351,1094495120404119727),(1352,972895731106365592),(1353,102816149790865),(1354,98967926202398),(1355,129207784300717),(1356,413),(1357,12416573609),(1358,98967925956638),(1359,12064621012759039246370),(1360,1540348726613663766),(1361,990912328639144093),(1362,103916131229846),(1363,1062976519612530857),(1364,238055475044402),(1366,11812593819),(1367,7674624745370176069774),(1368,1058472370632253582),(1369,133055269216342),(1370,13355924648408021327914),(1371,129206509240495),(1372,130307833028780),(1373,968375087236792473),(1374,1094498966815842487),(1375,6862891408644775559200),(1376,13651113095330339184727),(1377,1089970077414260853),(1378,124806650757288),(1379,8412557571359201657000),(1380,129207314825403),(1381,68915671624569631903293594),(1382,96218677125262),(1383,842273747780321437),(1384,968374535332282392),(1386,1040432681274720431),(1387,69823878640316744065187990),(1388,63228227584060),(1389,73448811005867911578877978),(1390,64983231206553371181047834),(1391,11437499272096421175318),(1392,133605361377451),(1393,927840490828922958),(1394,981870484633411611),(1395,1026937277300408465),(1396,8633913996085943459883),(1397,837753099749113888),(1398,6862891406993494630427),(1399,69518842685763405895426071),(1400,1035926881885814886),(1401,1094495120404390089),(1402,11437373169657520111647),(1403,129208053096635),(1404,1058472370632253585),(1405,8117414155484147163281),(1406,539805937133561809179447034001),(1407,1099011913835569335),(1408,86441553765684210439553055),(1409,2028404384168196360188290884845583),(1410,544749838682580024830702329996),(1411,133051376902172),(1412,1711431634102132781),(1413,100066027577372),(1414,6107619360),(1415,65889777844154731103141894),(1416,133605831172311),(1417,51680335159311),(1418,34456821090472030252523526),(1420,50033752244281),(1421,208914994651196),(1422,3468258127675641741329),(1423,113260167282749),(1424,117269494108169190139822114),(1425,14955417426364607916704153666395979791),(1426,8195034411022887072626795648139296),(1427,423369154452783121),(1428,106393515834296710929317905),(1429,12215058489),(1430,129207784399021),(1431,86441664446142054620454934),(1432,1026919682966675624),(1433,819706813254729758),(1434,119856431865872),(1437,510087516991996268718086938646),(1438,806196014372839450),(1439,56831352556529929865878990329846833225),(1440,3468397745862233817119),(1441,25233760344),(1442,968375087236587571),(1443,8043744286519219970071),(1444,1360181098864492558),(1445,423388397919535130),(1446,68915671624571281170735258),(1447,103366643785882),(1448,599228873367202127113573752864),(1449,30226576909058900492615714),(1450,8707655931444491026493),(1451,6863008500583537827867),(1452,584374197137547170308611612812),(1453,66196547657538609962229900),(1454,55617266144289887205113992),(1455,2028404385075001414378051304939543),(1456,1094492919233421465),(1457,7674566196924947480712),(1458,963869287847886937),(1459,10470162465),(1460,1612413468081176614),(1461,206715166056503),(1462,851283145185796126),(1463,113261912113209),(1464,423386199030833184),(1465,113260167282721),(1466,539769061058762446553242501160),(1468,1245217),(1469,113259898937422),(1470,981883686357368922),(1471,106393515834328600525127712),(1472,1094503917571096749),(1473,102264782659642),(1474,113260167405646),(1475,106393072869272050215903264),(1476,2170450588126765901213887908495374),(1477,8154384211972057055372),(1478,8523418197380820164758),(1479,121510666338513),(1480,5801308944721869864786460504481814),(1481,1089984369185931345),(1483,1040450275608486038),(1484,129207784521915),(1485,5801308950768048489361797980348438),(1486,968390482211307670),(1487,8043618171433854951451),(1488,708167594684214036332414230550),(1490,124527403128548038145720352),(1492,100617126535337),(1493,1094501165839081626),(1494,16617256711713401682501861754007732256),(1495,1094501165839081505),(1496,11807006180546168946720),(1497,11807006180546370543648),(1498,1026941125121343645),(1499,7674638256169058181262),(1500,7674638264415395455121),(1502,102814739316764),(1504,118761349890134),(1505,14094090329),(1506,1277985),(1508,203417369329699),(1510,1753177)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2561602,get4 s2561602 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2561602 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x299244ec1ff0ecd 0x85c2aa8525032e 0xf3c4a4834b1256 0x1fcc2d48a271786) (w 0x20f421f81530896 0x1c8c02985210f36 0x282c29e85228f37 0x14f60db836b156e)) (q (w 0x1b6c3c1847d0bf9 0x14f629e81b7138a 0x14ea45cc20f1751 0x11f456e453b836e) (w 0x54c5b086f101aa 0x14f44c1843f0896 0x22e4423853b158a 0x1c8c02985210f36))) (q (q (w 0x162c0e2867c80a7 0xb144cd8a0f0af2 0x1aa430f84830ac2 0x250c1bb87fb0d6e) (w 0x1d343cb8521900a 0x10fc3e187870f7e 0x5940f9453d82a6 0x111c5044165841e)) (q (w 0x1d944cd8a0f15b2 0x1e6e3fd861f058a 0x111c243828f16e9 0xb942c581c50886) (w 0x266c2908a0f15b2 0x1d343cb8561058a 0x1efc3fd86b70c3e 0x1c8c02987870f86)))) (q (q (q (w 0x2eb431e8b3e8a43 0x120c50781ff142e 0x10fc40289431336 0x1fcc33087fb0c3e) (w 0x1d343dd8797108f 0x13aa491c5490f0e 0x19f45ba89458652 0x1b8a4c1c74d0f2e)) (q (w 0x53c4c182031772 0x1c040fd83b10be6 0x283c17289c7051e 0x244c54384870906) (w 0x250c402899b0c3e 0x267616287fb105a 0x54c21f8923002e 0x260a491c7870f7e))) (q (q (w 0x7f40ff876703be 0x266c507848305ca 0x1fec30f87bb058a 0x16442d5882d1226) (w 0x96c4a1880506ee 0x16324c1c7bf0a92 0xb9450b85750a16 0x187c162899b141e)) (q (w 0x279e22387fb0d6e 0x1eec3cb80171306 0x151a4c1c7870e9a 0xcf429383e5108a) (w 0x289c2c58bc3086a 0x10e422581fb0aea 0x266c28d86b70b52 0xb143fd87f3133a))))) (q (q (q (q (w 0x248c4c188b90e6e 0x1ef43df87870a42 0x293a029c72300a6 0x1d943dc433d805a) (w 0x108455087b50e96 0x1e7c3aa863e8a43 0x2eb2391c5611512 0x1544198879f0eaa)) (q (w 0x1a8440287230af2 0x7f43548b43105a 0xb9414587df03fe 0xaf410b87fb0c3e) (w 0xda401682b70576 0x11dc2378471079e 0x7d2391c0171286 0x13ec48e47b593ae))) (q (q (w 0xada422c5790b16 0x1c8c029433d867a 0x6cc01387b48e47 0xaf44a1847708e2) (w 0x1c8e029872312a6 0xaf42c68a090fbd 0x1e543d88ab3141e 0x111c21f833d0e96)) (q (w 0x1d2e3fd86b70c3e 0x1bb4502821500c9 0xec41fa859514ce 0xf3c23b880311e6) (w 0x85c116847508e2 0x6b4016801f004a 0x20b435082b7056a 0x7e02987230e96)))) (q (q (q (w 0x1e7c3aa863f0f59 0xb415d82170aa2 0x11bc23883cf06d2 0x16342c5847709aa) (w 0x1fec41686a10d6e 0xb940fe81ff0aea 0x187c00f82bd0fbe 0x1c8c02980170ff6)) (q (w 0x200c56c8b92803f 0x16c013847108ee 0xaf40d989c50f6a 0x7e029801f12a6) (w 0x1fcc33083d10a41 0x5c3fd86a91686 0x16144054065879e 0x187c4a18291138e))) (q (q (w 0x1bcc3cd43d18ff6 0x1be4383870b0df6 0x1aa45a180a507a2 0x5c0328a370ff6) (w 0x283c5044065803e 0xf463a8878d139e 0x250c23b806508dd 0x28ec3c7406580a6)) (q (w 0x1634162878d0f22 0xf3c23b83f59766 0x1adc30f847508e2 0x148641686a10ff6) (w 0x134425f879b0f1d 0x16542a6813905e2 0x1e7c3aa89e68c7f 0xf4237dc7910f9a)))))) (q (q (q (q (q (w 0x153431f82f109a2 0x111c5d983f50df6 0x1a843fd86b70c3e 0xb145c143f5905a) (w 0x2f0c23b80a515b2 0x1bec1fa83cf08de 0x11d22a6c43f02a6 0x2ecc2c4463f86da)) (q (w 0x149c23b86b70c3e 0xdb43fd851d08e2 0x5c26580650a9a 0x1f7a032c053003e) (w 0x81c36085a31612 0xf3c4ed813b05e2 0x15e45a1846f0662 0x1adc23b828b051e))) (q (q (w 0x250c40289410d52 0x142a2a6c5610ff6 0x7cc09f814f128a 0xd2c28a8197033a) (w 0x11c414785810ae6 0xec450782e5108a 0x1adc489890708ee 0x20140fd861f0d52)) (q (w 0x1fec41689691286 0x1d543e982c51336 0x1e443e887cd0f3e 0x11dc187454d8a9a) (w 0x7c032854d1286 0x11c2f3430f80a6 0x266c39787830db6 0xda456681f503f6)))) (q (q (q (w 0x15361a58027005a 0x1534265853b0a41 0x19418787f30c9a 0x276a00fc053003e) (w 0x1c244da84bf0ae2 0x16a45c187dd0e16 0x112c41689130fe6 0x54c18683d080cb)) (q (w 0x211c3c1430f85d6 0xc3c1b482eb0e92 0x19845a1841f0652 0x250c402861f0d52) (w 0x10fc22d87fb0fe6 0x15321e8c01702a6 0xf445d587f30c9a 0x11c41e783e91756))) (q (q (w 0x14c00f854908de 0x132424689a487a3 0xfa4218863f130a 0x10fc22585a902a6) (w 0x2eac4a187f30872 0xf4423b8053003e 0x14e47183a6803f 0x112c5a886bb0861)) (q (w 0x5c4a18439087e 0xf4606380dd150e 0xf6c290c8110f85 0xf4454383f111e6) (w 0x54a1e8c01f01ba 0x10fc2258bc3144e 0x1efc3b287c287b7 0x1aa441e8b430f2e))))) (q (q (q (q (w 0x1e740a9454d8ff6 0x16a42a6843f0896 0xf4400b83130fe6 0x13ba189c01f018e) (w 0x239447943d1903e 0x2a1c25b885707a2 0x8c01480dd138a 0xf46189801f0056)) (q (w 0x153621f88a50e35 0x1c04385885f14f9 0x7ec2a68431014a 0x7c01480dd14d2) (w 0xf4422584390626 0x2a1c56e852087a3 0xfc406e8a8711e6 0xf4600f80c707a2))) (q (q (w 0x14861e8883d0a79 0x2084088883d0e6d 0x2240528b7f0cf6 0x31c29085451316) (w 0x7c0148313138a 0x2942e58ba48a43 0x54c2a2898b144e 0x2714290843f0896)) (q (w 0xf44189801f0052 0x67c4c987248627 0xf4655f82c5130e 0x201427783b1122d) (w 0x37c1e88017138a 0x38c1e8c0c70052 0x7ec4ab808689df 0x5c4e28a690262)))) (q (q (q (w 0x2f0c1e7806507ea 0x31c3fd86bb0c3e 0x10fc0a9844b0872 0x38c27780df0052) (w 0x7a032c01f0626 0x19603284cb11de 0x207a043c1bb0fc5 0x15ba189c02b0046)) (q (w 0x8cc3fe802912be 0xfd62648065003e 0x54c21f883d1245 0x260a277c3f500ca) (w 0x1941fa8521907a 0x151623e85b28a7b 0x31c2c88821144e 0x1944c184ef003e))) (q (q (w 0x14f629e844b07ea 0xec459a89171651 0x1fec40289430ce2 0x15144cd87868a9b) (w 0x112c2c88821144e 0x27140fa81fb0a9a 0x7c06380230052 0xfd61fa853d09de)) (q (w 0x38c0a9843f07a1 0xfd458883f5003e 0x24c21e8c0650992 0x22f416c814314ea) (w 0xac01480dd111e 0x10fc29043f58466 0xf4400f83f502a6 0x155449544ef80ca))))))) (q (q (q (q (q (q (w 0x164441083db144e 0x260c41e844b11de 0x1941e884ef07ea 0xa445d43db803e) (w 0xf6c277c02b0046 0x1aaa1edc3d1003e 0x2d0c2358b71061e 0x21dc3138477170a)) (q (w 0x20b42c889430fca 0xc3e5588153087e 0x103414385390361 0xfa4235849705fe) (w 0x37c2918531061e 0x5c01580230052 0x1941e8801f07ea 0xec42a3406587b6))) (q (q (w 0xf442778064861f 0x128c399401f803e 0x1cdc11480658e7e 0x1d04365873287a3) (w 0xf6e09287370e7a 0x22bc1ea856113b5 0x49439b873d0e82 0x12621fac01f1396)) (q (w 0x1d043978561058a 0xf6a277c1250e6e 0xfd44e5843f15f2 0x2a721edc01f101e) (w 0x9d21fac80f024a 0xfd456782930472 0x1ebc02b80670316 0x4644c58033078e)))) (q (q (q (w 0x2de40528bc5101e 0x2f120c5c01f07b6 0x7c0c584ef01ba 0x1f8c14786448317) (w 0x14ac4c380770cfa 0x1aa45a1819f119a 0x66213ac2c50ff6 0x2844ac815b03fa)) (q (w 0x2be4399830d093a 0x15a41bc82750e7e 0xb1424c858f0ad6 0x1adc3388229096a) (w 0x17e441688770ff6 0x1cc439b843f0b22 0x54c092872f0e52 0x2b4407854904b6))) (q (q (w 0x24320ccc89716f2 0x11841a583cf140e 0x27d213ac47d0d92 0x14ac0f343db878e) (w 0x79e162819f119a 0x56c1888b690a39 0x127422f88070696 0xf6c4868733079e)) (q (w 0x15a429381e70e7e 0x12642c780d70ad6 0x152411482c504ea 0x244c3fd86b70ce2) (w 0x22642c885f9105a 0x1cc439c873712d2 0x294092872f0e52 0x203c5bc825b0332))))) (q (q (q (q (w 0x5c5d7801f112e 0x27da0c5c18b003e 0x66622887eb06c6 0x6644f08b4d0299) (w 0x666052892b045a 0x2a8c15e847715b1 0x6643a083ed067a 0xcc5ad81250e76)) (q (w 0x2f1408c8b79101e 0x79e1e386848333 0x1cca13ac0a51255 0x79e183830d03ce) (w 0x13b4170854b0af9 0x284003815b03d6 0x10fc0f38423083e 0x28609287290e62))) (q (q (w 0x17e4050827502a5 0x164435488771226 0x4943a087fb105a 0x203c12d81990472) (w 0x5c44b8b79015a 0x2692050c01f0316 0x66623a836d0992 0x10fc09281e70cd1)) (q (w 0x6641e783e902a6 0x2de408c803316b6 0x28444b8bc5101e 0x2f1406f801f0316) (w 0x2ad2050c01f0316 0x2ad4399418b897e 0x49439b873f115e 0x79e35384908333)))) (q (q (q (w 0x25a44838199160a 0x19c26483c9078e 0x27ec0cb81a90366 0x4644e2803300aa) (w 0x84444b8bc516f2 0x666050801f101e 0x66440782111559 0x1cea0ccc0a1003e)) (q (w 0x545734239824a 0x1544618b5b00ce 0x9d610889c50066 0x203c5bc80a10232) (w 0x7c0cc8239178a 0x7c0cc8bc501be 0x6661e381a6803f 0x69e43382c50dc1))) (q (q (w 0x18641728815054d 0xd9c459433d8c4a 0x13be168871487eb 0x293a290c1b30575) (w 0x38c238453d81c6 0xda429e454586c6 0x24e04989a08a7b 0x288a2a5ca330fa9)) (q (w 0x64599454d8366 0x160635187368aab 0x16ce00c80d508c1 0x2e3a30cc2c5128d) (w 0x17f437143cd879a 0x6430c86f08bfb 0x18fe16285548c33 0x1cfa334c1250e6d)))))) (q (q (q (q (q (w 0x644cd4685824a 0x1aae00c87f48d47 0x2b6a35dc0191285 0xb14365c019167a) (w 0xbf417f84908dc3 0x12454084b88df7 0x1b82024c019076e 0x354365472381aa)) (q (w 0x146c44586d68e97 0x1b5e00c89691286 0x1d9600c815914ad 0x1e6e24e85291359) (w 0x197c263838d03cd 0xedc305869a83cf 0x11dc2fe460b8032 0x29447089488bfb))) (q (q (w 0x1cfc30c863f06a6 0x1866162874b0e66 0x35c2b4879b0b1d 0x1b2c24c888b10ae) (w 0x15244b487f30b02 0x197e00c873f0e72 0x186412682c50832 0x11dc162874b08ee)) (q (w 0x3543ae85b28c33 0x139c2b9883e8b67 0x201c4ac8311038a 0x35c2b4858f093a) (w 0x189c44588571226 0x20b436584991292 0x1cf42c889690fe6 0x1ce439887290e66)))) (q (q (q (w 0xc4600c82c50b66 0x147429184bd032e 0x12441b8838d0706 0x79c14383cf080e) (w 0x1bec23b86190a12 0x19a416286d68b67 0x11dc2d986198e6e 0xa140aa82688b67)) (q (w 0x1c8e39187328d37 0x197a3a5c0191005 0x1adc58d465f858a 0x1ccc12686d68ebb) (w 0x35432f479b858a 0x1e6c20c865f8dc2 0x11dc30c81e708ee 0x1b8639187a28c33))) (q (q (w 0x197c391c6691285 0x6421c84190dc2 0x9340d389908cbf 0x69e00c84770e66) (w 0x15a424e89ad0621 0x126442b80d709ae 0x642a487f30d96 0x12f40cb8419058a)) (q (w 0x69c284851d0a46 0xe341b8843908ee 0x11dc32f87230706 0x16cc20684910872) (w 0x1c2206bc0190c32 0x1fcc38888571302 0x29fc4a141a78032 0x136c35e43118032))))) (q (q (q (q (w 0x7da2d9c4d9028a 0xa2c2cd46198422 0x1b2e47586fc8cbf 0x13da370c0190fbd) (w 0x249a27bc7fd0466 0x9c416c47098032 0x13c44e8461d8c3a 0x6e42914723886a)) (q (w 0x1e760fd869c8f37 0x1ed637481590db1 0x5c36d83530091 0x12600c87830f1e) (w 0x1e0c39782af0db5 0x1f7e1db89b08fbb 0x1f7608c86910fb9 0x1f74097869115d5))) (q (q (w 0x3d408c80d708ee 0x1a443c347dd8926 0x124c07a80d70fba 0x285c0468a128fbb) (w 0x20841748b9b0226 0xb3425b867b0c4e 0x1be436b8b830522 0x1e243c0872f1072)) (q (w 0x1b2a3fac0190e8e 0x7ec41846cb96f6 0x532403c019002e 0x201c0d68537154e) (w 0x65c11882330b66 0x295402482b7056a 0x46406b8477079a 0x5c24980f101ea)))) (q (q (q (w 0xf3c0d343cd8032 0xad41198a910d96 0x11dc1e6812f0fea 0x3c407a811901ae) (w 0x643ee80170926 0x4bc59386e2834f 0x27943ba83110506 0x1f7400b81a70f0e)) (q (w 0x3d408c80d708ee 0x3c600c849301e2 0x10e408c84771285 0x1702078c01901e2) (w 0xe7422f84a30086 0x12e433886470cca 0x10e00c8353076e 0x128a07ac0190fbd))) (q (q (w 0x19ac1d989ad01a6 0x200c3888443088e 0x69e00c883d11ca 0x152423b84190e5e) (w 0x1cba188c78f0f12 0x1e0c18883cd824a 0xee4404453781ae 0xb3c1028443088e)) (q (w 0x210441e8803059a 0x1ccc3b886df0dae 0x643d287930e92 0x1ca402186d28b83) (w 0x69a021c73f0e62 0x10c15786eb0dca 0x11dc021c4190b82 0x35c24980e70a92)))))))) (q (q (q (q (q (q (q (w 0x51c0d98a76834f 0x9e442580a5157a 0x14dc0d3823302d6 0x69e221862a828f) (w 0xabe39c858107a2 0xf4634882bd0dad 0xecc1da8899055e 0x152441e880312d2)) (q (w 0x17ca2e0c01908ee 0x1b5c5b6416782ce 0x1a4415e847702ce 0x14dc0a3862b8422) (w 0x8e40a641478926 0x1a4416982d502ce 0x14dc0a3880f0422 0x17f43d141478926))) (q (q (w 0x1e1c334862b0032 0x51e24980d7028e 0x24b2024c4770091 0x19c45c380a50e46) (w 0x8cc4a187fb0872 0x39c2a480430032 0x124c06b84770092 0x645c44043828e)) (q (w 0x35c18887828093 0x284406983de82cf 0x111c1668add06a2 0x250c28d88410886) (w 0x1eac3998b6f0ee2 0x10643d287930e92 0xc4600c80170a92 0x250c4b48899055d)))) (q (q (q (w 0x643a583b3076a 0xe841e78432855f 0xd4600c83530e22 0x16c41efc4431359) (w 0x34c1a887530f92 0x216c2d480890226 0x122421c832f0766 0x200c49f87f30956)) (q (w 0x1442a484191286 0xc4415783518032 0x51c00b85490832 0x2792157c01908ee) (w 0x182219c8270052 0x942ed82150322 0x3ec16a82bb029a 0x223421980f305a6))) (q (q (w 0x3c424982af0466 0x2dd2021c1670086 0xecc445861f048a 0x7fc0fe8443088e) (w 0x250c40189690ff6 0x3ee00c87751082 0x10cc15e86d70e6d 0x1e8c3b0878701f6)) (q (w 0x51c06b84770086 0xe8400480d88087 0x10bc044830704d2 0x6439487310862) (w 0x202c1b884ae81b3 0x1e406c84390fd6 0x216c1e784a3093a 0x1c4444c86710b4a))))) (q (q (q (q (w 0x25a43fd882d127e 0x1ce439683530506 0x2de420c81250e7e 0x152423b85b30032) (w 0x10c06b824d01ce 0x230a06cc493028e 0x176c0c7880f0322 0xb4c16a82bb029a)) (q (w 0x8cc446843301e6 0x10c07883cd01b2 0x10c33480d70926 0x1e0c388878e8087) (w 0x1cca078c47701b3 0x10642e040fb87a2 0x35c24980f101f6 0x132435389a5079e))) (q (q (w 0x1602078c4770086 0x11dc07880fb824a 0x132435389a5079e 0xd4418840f18086) (w 0x13244d283cf0b02 0x132427b8019002e 0xf3c07880d901f6 0x1a9c06b8477134a)) (q (w 0xf4206cc0430992 0x3c623b87370cd2 0x8ac27f81c70829 0x8ec2bd89970b1a) (w 0x1cc2ac856f0abe 0x169441d8269042e 0xa0c0ac888b0d52 0x1dd44b487fb105a)))) (q (q (q (w 0x11dc078876109ee 0x1d343dd86a70a92 0x36400c87bf0f0e 0x124c06b80430992) (w 0x36609180f48087 0xba4262817709d1 0x18d42ba85df0d82 0x110c33e895b0bba)) (q (w 0x250c50783b3059e 0x244c40184e50dae 0x49444588570c3e 0x25a43f987fb105a) (w 0x11dc0f3878d0e5e 0x1d1c02185090a92 0x35c3c087890f06 0xaf453540d78032))) (q (q (w 0xa1a078c2e503f6 0x87a07ac407081a 0xe0c3cd40fb8506 0x35c07a8491071a) (w 0x10e02181e70df6 0x35e0ac8aef0e79 0x21020a3c0191059 0x3c417441678032)) (q (w 0x646316869481e3 0x7c20f3c01906ad 0xba408a826903f6 0x6431388210c22) (w 0x87e00c853e83e3 0x9e413d8217119d 0x442157c16b145a 0x6408a41118032)))))) (q (q (q (q (q (w 0xc4600c841e822b 0x12da1a8c0190975 0x6408943578032 0x45e00c81168227) (w 0x11821e8c01908c5 0x6422f44158032 0x117e00c84b8883f 0x108a230c0190969)) (q (w 0x6421244238032 0x108600c8420884b 0xe72231c01908c9 0x641cf439d8032) (w 0xe6e00c839a873f 0x214a1d0c0190741 0x643fc44658032 0x124e00c882a8913))) (q (q (w 0x2502251c0191149 0x644b144af8032 0x12de00c8828896b 0x164225cc0191015) (w 0x644b444bb8032 0x13de00c87f289d3 0xaaa29bc019127d 0x640bd42ab8032)) (q (w 0x14fe00c897282f7 0x17b219bc019066d 0x644a345918032 0x5e00c80168b63) (w 0x20122d9c01913f1 0x6453245c18032 0x17f600c88908bdb 0x276a18dc0190635)))) (q (q (q (w 0x643f6462b8032 0xa0600c82808c5b 0x2b62323c019132d 0x6430a46658032) (w 0x1a5600c88cc8c2b 0x106a365c0191481 0x64440441b8032 0x146600c85188df7)) (q (w 0x2d2a391c0191625 0x644c347618032 0x1e6e00c8b1c8f03 0x2d023e4c01912e9) (w 0x6443247dd8032 0xdee00c837a8fbf 0x2e822f3c0190bcd 0x645c847ed8032))) (q (q (w 0x1fd600c8a5e8fe7 0x2cea322c0190c89 0x645cd47f98032 0x200e00c89928ff7) (w 0x282402c01910a9 0x6400f40a18032 0x201e00c8b26803f 0x1fda405c0191319)) (q (w 0x6459747f78032 0x6600c83489023 0x108a1a4c1f5002d 0x24c39648158cc2) (w 0xd4c2fa40938dfe 0x1bfe43c84248beb 0x20a608886c715d9 0x21b2415c0470229))))) (q (q (q (q (w 0x252c1cf482d86b6 0x21063f8845e9063 0x18d2422c03301fd 0xd42222c4450892) (w 0x1a7400b444990b2 0x214e02b83ac908f 0x117a01bc535006d 0x44a42ac3b308f6)) (q (w 0x38456548658196 0xfdc03c88d090f3 0x100403688d09103 0x340bc88fa8803) (w 0x44c0f581e900e2 0x90c41085f9022a 0x141414a81949123 0x1124460419582d2))) (q (q (w 0xba444882e68893 0x1b408848918c4e 0x22c2036c08b0162 0x19c2452c6270bf2) (w 0x22c623088af9532 0x22c245dc1250e81 0x1f5c06248b1887e 0x208425d48bd81fe)) (q (w 0xb8a466c1171183 0x222c27442e38a1e 0x3fc05d8068919f 0x1b82475c03b11c3) (w 0x67c15548f383f6 0x247615e86e091f7 0xcee1a0833b1275 0x7e21a0c89908c5)))) (q (q (q (w 0x9bc56381f310ea 0x5ac27c48758366 0x248e1ea81e689f3 0x118a493c20f002d) (w 0x6fc15446678cce 0x2a6431c41bf838e 0x24ae02281128c73 0x14fa49dc03f0911)) (q (w 0x20a43c3493f818e 0x20a646087ed8fda 0x3c24a0c2bd0e11 0xc2c2734943836a) (w 0x251e33084f6928b 0x10924a5c221096d 0x184425d4953928e 0x257e467858a92af))) (q (q (w 0xe824b1c09d0a7d 0x10763268117083a 0x10924b4ca3f09d1 0xe6623181170732) (w 0x12ba4b9c85b0a6d 0x5a33fc6c10cfe 0x11f41ab49759286 0x3661a980d89303)) (q (w 0xf2601d83c900d1 0x14da4c1c0510225 0x1cc2ce49858d26 0x262e11f859c930f) (w 0x1c224b0c18312c1 0x7bc1d6498d8506 0x264e03b80da9323 0x1d2a4cbc8c10225))))))) (q (q (q (q (q (q (w 0xb4c0a6499b88fa 0xd4c231499d85aa 0x163e467858e9343 0xaa4003819d11a5) (w 0x13dc2d4853f0226 0x18d2154c4e910ce 0x192a21dc43b087a 0x122c3a5464b92e6)) (q (w 0x205640a84f6919f 0xc0e0824711a5 0xba403680b10302 0x163a036c1150166) (w 0x15843234181858a 0x80c102865e848f 0x17722c7c2e705ca 0x19e2323c3b90776))) (q (q (w 0x1b4172411b8236 0x19e64a3831080db 0xd5228bc9850a2d 0x26162c588d386fa) (w 0x153a4b7c96f0975 0x88415549ad8ac2 0x115e10784568557 0x26c656f887112ed)) (q (w 0x44a4dac8c10949 0x9f413f82c11092 0x18e437088210132 0x166a4e5c4bb0912) (w 0x43c3b982a7057e 0x12dc3098b2093a3 0x16ac10c89d10a7e 0xb0413f804d0976)))) (q (q (q (w 0x187c17382e91396 0x4bc05f427f9532 0x7d40c38822817f 0x238c02e4187836a) (w 0xa4c5be405d8796 0x1441d04823852a 0x124e02284928743 0x9ca46ac34b11a9)) (q (w 0x11d24e5c293045a 0x7ca34fc4710d3e 0x59611681651662 0x2176173885d1635) (w 0x21dc35d89d90841 0x6cc0b249d1828e 0x204444d83a093af 0x203c06e88449137))) (q (q (w 0x1e8a4edc119178a 0x37454349e788fa 0xec43a549f981c6 0x24541b584cc93f7) (w 0x6d428f4a059462 0x36623e80d8836b 0x53220dc47d0835 0xc4a504c1891196)) (q (w 0x532189c0291142 0xe041d64a0b9752 0x31c07f4a1f875e 0x15bc07189989447) (w 0xb400c49998466 0x272c169808916e6 0x279449787a1087e 0xa542ed401981c6))))) (q (q (q (q (w 0x27940e68019158a 0x7c07184c7125e 0xb5421940199332 0xa5428c8ac50e32) (w 0x93435d499984f6 0x1e8c23e87a1087e 0xf3c18840198032 0x64c43d8aff060e)) (q (w 0x21cc571861f0abe 0xaf416a82d3138e 0x4ac119801f0866 0x1bf414885190e32) (w 0x663d0843f0032 0x11f43d183e91545 0x10cc15e85b108ee 0x112c14885190e32))) (q (q (w 0x26642788a4a8327 0x2aec052856f04f2 0x7c0c986fd16c2 0x7a00cc2330032) (w 0x2f34119888d1356 0x4a440041938872 0x9c4044814d052a 0x13c40a9892d1096)) (q (w 0xebc48a86af060e 0xb41d883c711c6 0x22343d781cd004a 0x126a138c4330466) (w 0xc1c278892d0112 0x24541d786af02a6 0xac01183b111c6 0x9c415d891713f2)))) (q (q (q (w 0x7c0c98233111a 0x2ab400b40198032 0x282456287b28327 0x624119892f039a) (w 0x9cc13c89e504a6 0xab453441898466 0x9c621f8356839b 0x742156c43f06a1)) (q (w 0x2e3426441d189ba 0x65224dc8f707d2 0x48c3054195842a 0x3d617f80f48adf) (w 0x25820d1c1370345 0x8c18945b189a6 0x182e17788808627 0x9d23d7c12f11d5))) (q (q (w 0x44a13ac0df025e 0x1ece02282010fc2 0x14823f0c43f043d 0xa0c396452181c6) (w 0x22060fe85b09003 0x20ea42cc85904e1 0x1c8c57a487190e2 0x23de04a822a91d7)) (q (w 0x2492163c2c711e9 0x23d6231841f018e 0x1dd21b7c38106dd 0x13ba492c701011e) (w 0x7408344ef858a 0xa4437c401d81ca 0x1e8c06a878281cb 0x3544d049618e66)))))) (q (q (q (q (q (w 0x48c1db874a9333 0x268611e8b148247 0x26ae08c81031789 0x25da4e3c2830ed9) (w 0xa0437e49e58506 0x8c0824a098ee2 0x740804a278036 0x28ce33e85b0803b)) (q (w 0xc42107c20f1661 0x16c0fc4a37861a 0x11c452884749477 0x5ac0db8a3a947f) (w 0x14740e885249477 0x14961b48bb483a3 0x29063bd809d0e79 0x205a086c36d0219))) (q (q (w 0x2a2c5204a4b86da 0x296421083111112 0xed410348898622 0x68a520c35706a2) (w 0x293e15281a38376 0x3ba528c2910de1 0x16dc2d1807f0386 0x1da203fc2fb0c6a)) (q (w 0x3be18c88e30ce6 0x2a4c104820d14d9 0x16de4bf85128387 0x1a420e1c1430385) (w 0x70e5e281c316da 0x2e7a339c9470de9 0xb0c38c46f595ca 0x10762d4841c8ed3)))) (q (q (q (w 0xe3a52bc19f0f01 0x2d5c3ba4a59804e 0x13dc20e834094bf 0xd06028835309d2) (w 0x73e0eb81cf104d 0x75e1b983790a21 0xdce1f2844f0861 0x1b2c30f825d107d)) (q (w 0xb140cf8a990d2a 0x1e3c25f878c84bb 0x1446546877c883b 0xc12413c43f0b81) (w 0x100219dc9ef0676 0xefc4fe4a658666 0x17be2f781a494d3 0x42c1cf832b08c1))) (q (q (w 0x13dc3a5885b10ae 0x28f2085c3b50a6e 0xd1418244618ac2 0x11f44584345881e) (w 0x28f61d8899a881f 0x29ae10080451121 0x1eec3e68ac10f61 0xc423d8c4d709a2)) (q (w 0x7ec3654a75887e 0x29ac25d4a81832e 0x25dc3ed86c694d7 0x29363138a4c8fb7) (w 0xba417281fb16a9 0x2a361498b5c9517 0xf40ed838d0205 0x76e1b589a8807b))))) (q (q (q (q (w 0x151a2a6c05b0a99 0x2a1a1c6c389071a 0x12ea4d4c47708e2 0x85c01181f91552) (w 0x13bc0d9888f056e 0x13ba548c713057a 0x5a549c2bd0866 0x1c543928a9d94ae)) (q (w 0x8c07189b71142 0x7c063802b0052 0x142c1a34aa19526 0x1c5419386a30e12) (w 0x22844978305002e 0xb4013836307ce 0x2a1c55084710e56 0x1c3c38f872108ee))) (q (q (w 0xc9e549801f0e2e 0x1c2429588671139 0x67c0c084e90d46 0x24bc39280170e2a) (w 0xb4013836d1142 0x152400f825b0e3e 0xd1e55083271526 0x1c6c395c43f0d75)) (q (w 0xc9c55083471222 0x1c2458c86ba868f 0x1c741938a930e37 0x18744474327868e) (w 0x1b4230ec16b13ae 0x12ac3cd8719140e 0x2a94044870d113b 0x275e00b82bd05b2)))) (q (q (q (w 0x149c35b89f90b11 0x6e429188c5056e 0x25f425e84cd0a9e 0x275c4478217158e) (w 0x18741938b070e4e 0x2f0230ec721003e 0x248c21c83cf0112 0x1c7435d89690a7e)) (q (w 0x31c07189f9177a 0x1c9c44782b7042e 0xc9c30e81ad160e 0x186c4fc89a88c3b) (w 0x2a6435b861d057a 0x260a30ec3270e4e 0x66419e87190b52 0x1ecc44e86d10112))) (q (q (w 0x8c38688a1002e 0x7c54389a9018e 0x199430e84ef0e2a 0x187427783270e4e) (w 0x54c5a282a4867b 0x10fc53e827b0b56 0x163440288c70d7e 0xcf40cb80291352)) (q (w 0x2c1c30e871509de 0x1c72193c3270e4e 0x199439383470e36 0xaf415b84ee867b) (w 0xa2c272875e868f 0x1c2433881ff03fa 0xda438c8a990dc2 0x5c1a3833d150e))))))))) (q (q (q (q (q (q (q (q (w 0xac01680271142 0x1c3c38f801f064e 0x2c2c38443278e2e 0x18bc34f433d864e) (w 0xaf4277854513f2 0xcf623b8a87067a 0x161c319834f0e31 0xec40fd8a170756)) (q (w 0x13a43a58167120e 0x1c9435d8443088e 0x9401681b9002e 0x1c3c38f81970366) (w 0xc9c58587130e2e 0xcf627782cd067a 0x59c25b8b5f002d 0x1c5c387871f1522))) (q (q (w 0xb341938b0b0e26 0xadc5de888f042e 0x1c2427782bd067a 0xc9e5e283271616) (w 0xe7a19ec54109e9 0x23ac35c434f92e6 0x189c410861105d2 0x1ddc3b782a8873f)) (q (w 0x8f409b807304be 0x1e0430a853f040a 0x150616286a30e12 0x27b451885431321) (w 0x287c1824545863e 0x18be4f980428c3b 0x18bc47187d70ffd 0x291430e462f8086)))) (q (q (q (w 0x218c20f461d863e 0x1a1c1f2861c8e1f 0x1c8611785e08e2f 0x45408880410c25) (w 0x1d7e50a88488e4b 0x28ca3fac43f0fe9 0x9240e083ff0662 0x1c2431c84b90c8a)) (q (w 0x22bc1ab835106ee 0xa44095879f0eaa 0x18e23ffc70b0896 0x1122424c1ff051a) (w 0x4ae09582910896 0x4bc07080330205 0x18c07b80c48893 0x1aec1e080150872))) (q (q (w 0x112423b848d126e 0x1d423140c5825e 0x13dc33580d30a7e 0x3dc0cc87c281ef) (w 0xf1c1d5834b0893 0x24143e948639176 0x1f0c06281b10f22 0x121423d837d0e4e)) (q (w 0x1f3c3e6879f0bba 0x14dc34987ff0ed6 0x1b8415e863904f6 0x164c2d084471176) (w 0x117c2e083fb10c6 0xeac1a584f710ae 0x1e7c448804b078e 0x1f343aa88bb0976))))) (q (q (q (q (w 0x7c3bf40c58ed6 0x9c43dc831f0506 0x13dc42b88bb095a 0x198423e817a87f7) (w 0x22ec27b885706ae 0x13140e385148fa7 0x13ac27381e51472 0x1f4c3dc831f0fa2)) (q (w 0xddc1de82f50662 0x193c32a83fb06ae 0x24242c980010d02 0x244c27b885700be) (w 0xe4429b8693028e 0xeb418383ab0696 0x18e43708243078e 0x12ec3cf88910096))) (q (q (w 0x1dac3e687551176 0xd2c45d8449018a 0x2eda062c3c70756 0xf440668727025e) (w 0x7ec0cc87c308fa 0x1ffc1d5834b018a 0x15c1e384f70cd6 0xcc09788e0818b)) (q (w 0x12ec3cf889103f6 0x44c06387cd0eaa 0x1ffc2d4876b00a2 0x3143d685c10762) (w 0x13dc42b835708ee 0x9ec4a041c79176 0xe3a080c0c10202 0x4c1828a670a6a)))) (q (q (q (w 0x19c0348027002a 0x40404280830066 0xd5c1d88477038e 0x22442b87cf0b82) (w 0x1e7c44881fb0956 0x31c3e687550976 0x3143d680510226 0x13dc2d488bb0ed6)) (q (w 0xda0e3c7ff025e 0xc14533803d01f2 0x9401380150026 0xf2c019806700d2) (w 0x4bc3e780850106 0x2bf41f98634806f 0x42c15e83b30d82 0x11dc49b87090e96))) (q (q (w 0x2fc060810104f6 0x4bc0e38439006e 0x12ac04487ff0f9e 0x1e7c44881ff03f6) (w 0x31c3e687550976 0x3143d680510226 0x13dc2d488bb0ed6 0x1f41658030806f)) (q (w 0x18d42428a170b5e 0xecc064859f0b26 0xe841ce8329001e 0xc603881fd00a2) (w 0xb442c683fd00fd 0x1d2c08583b3048a 0xd2c23884770d76 0x1c9c06687c30062)))))) (q (q (q (q (q (w 0x7fc0638071006e 0x14425588910226 0x222c30f80c50f5a 0x12ec2e485a90c9a) (w 0x1d5427b84e91532 0x2b43b587cd0f3e 0xc602f87ff1176 0x1f343cf875514d5)) (q (w 0x1dac01886ed1176 0x7ec23240318e82 0x21d40c38893007e 0x181c4d38237057a) (w 0xc40d980890f9e 0x1d0404488bb127e 0xf645d893e806f 0x133405585450a99))) (q (q (w 0xdc01881b31506 0x9bc45582b0806f 0x7e454c861f006e 0x22ec541805b03f6) (w 0x1d0401e80310366 0xfc56640378112 0x1eb43e484890dda 0x1d0404488bb006e)) (q (w 0x1dfa01bc0310366 0x1c240fd82830d3a 0x1e4416280310d46 0x99411f8698807b) (w 0x44c04c80950e46 0x20843cf87550a7e 0xe6203ec4bb0c22 0x221203fc3d7012e)))) (q (q (q (w 0xb41d740bf8496 0xc44a18bb0818b 0x1a7400f40c99176 0xc406482830efe) (w 0x1a42064ca990c3e 0x22ec3e7803d133a 0xf601884e30062 0x99207cc6c11319)) (q (w 0x1a6c0aa897711ee 0x1d5450780f90506 0x51c2d288bb0f9a 0x7c3bf8a990c3e) (w 0x180c3a0803d0fa2 0x1c9c223850b040e 0x1e7c06484cd119e 0x22ec3a585c10f9a))) (q (q (w 0x326516801e807b 0x18e43bf827b014a 0xf40fd803102ce 0x112c385843f0f72) (w 0x1dfa01ec8bb0b82 0x9ec01881670192 0x273c3c880370c72 0xde45d8a990c3e)) (q (w 0xcbc22182491011 0xb94322857b0382 0x2a6430f81470fca 0x40602a80308193) (w 0x142c31984430d75 0x80c1dd83b9027e 0x2a6430f8a0f0aee 0x61e0b5801e8217))))) (q (q (q (q (w 0xaf43a089a300f9 0x20ec4bb82e50f22 0x53c0c3877f0506 0x51c2d2810103ee) (w 0x2a6430f803103f6 0xf401b810b0dda 0x1d543cf87cd1176 0x7dc0b883ac8063)) (q (w 0xf64b98a84806f 0x14fc384829f096d 0x1a74117820e80fb 0x35408b410195aa) (w 0x71e0f9801682e3 0x2b52077c2ff01dd 0x20c4415422f842e 0x11744b44245808e))) (q (q (w 0x1584110866506f6 0x290c07682a48597 0x3b611086110b56 0x177217aca710061) (w 0x602197c47908f6 0x21ac4b443998a4e 0x1dc21ebc2210556 0x9421f9c6d9008e)) (q (w 0x1574018425189be 0x86610c82a487f7 0xd5a0b8c05102e1 0x1444cb42a59786) (w 0x1e8c3ee878287fb 0x20fc397444987fa 0x11e60e2835488bb 0x18aa1a7c051069d)))) (q (q (q (w 0x13161ea84858ac2 0x138e06a82c5054d 0x253203fc0d300fd 0x293a28ac9bd0ada) (w 0x14d60bf822104fa 0x20aa0d5c20b0355 0x25e22aec3b71082 0x24dc236456d80aa)) (q (w 0x7944b7446d86d2 0xc20f2c2ab0442 0xfa401842ab912a 0x8c6118803087d3) (w 0xc22acc5590061 0x131c018455b8ab6 0x13362a484cc898f 0xc21f7c54907dd))) (q (q (w 0xf9c01843e587ca 0xfb62a483ec87cf 0xc21f8c54907e1 0x152432842338466) (w 0x172648880308b5f 0xc2265c5490995 0x25ec0184607934a 0x194649680308c9f)) (q (w 0xc2348c5491399 0x1fa4018469993a6 0x1a9e35380308ddb 0xc2357c6af0061) (w 0x1f54018470b9382 0x1c9e2a487628e47 0xc23a0c9e90061 0x23e401847559262))))))) (q (q (q (q (q (q (w 0x1dae2a4894e8ec7 0xc23bfc54911f9 0x291c01846c38d86 0x155e2ab80308f23) (w 0xc23cfc5491585 0x212c01847ad8ffa 0x176e2ed80308f73 0xc23e1c8ed0061)) (q (w 0x24d401847c995c2 0x1f3e57980308f9b 0xc23e8c9e30061 0x178401847d3957a) (w 0x1f564db80308bc3 0xc23f4cb810061 0x15242fb47fd929a 0x1ffe54780308bef))) (q (q (w 0xc229ec5490a79 0x205c01840438086 0x10ce21980309013 0xc22a5c54b0061) (w 0x152454440fb81f6 0x20c64978030902f 0xc241fca730061 0x62401840198032)) (q (w 0x8de2a482368313 0xc2057c549015d 0x1524502449b8936 0x212e44680309083) (w 0xc2431c549147d 0x434018486b9496 0x73e0e78030821b 0xc2317c62f0061)))) (q (q (q (w 0x1c8401848759526 0xd161a280308e43 0xc22a4c5490f61 0xdcc01847178e2e) (w 0x406080803086e7 0x532018c5150061 0x18e2104c20d0412 0x12fc512420d9656)) (q (w 0x24e425d45158a6e 0x22160a786ca8f63 0x12ba446c22111f5 0x49c40148939656) (w 0x224a093c7130872 0x28a42bc48938872 0xaf42b081250dc2 0xe1c54c81030d52))) (q (q (w 0x123c4fb8381070a 0x10e43bc87eb08a2 0xe06449812701c2 0x11dc551840507d9) (w 0x49409384390d76 0x2ec03143818702 0x10e4092883c870f 0xe041f6c7750e5a)) (q (w 0x7142d143818e5a 0xb1435182070b16 0x1ddc145828f0ae6 0x1adc3b6876f0e8a) (w 0xcc421c86bb1532 0x22762b08578912b 0x187c3b68977112a 0x1fbc21c8a990d52))))) (q (q (q (q (w 0x10e454c8671024a 0xb5a1c0c3810e5a 0x94c14b42d783a6 0x1fbe10b855a852f) (w 0x25da44acb2b00d9 0x1c22455c96d1656 0x2ae42a348af858a 0x1641e383ab006e)) (q (w 0xc3e187839a806f 0x2a0a1cdc4c30a2d 0x17542bd41a98352 0x58413244c38506) (w 0xe4034416184ce 0x47438e40398426 0xfa43538606823b 0x84c071846e8427))) (q (q (w 0x2022109c3e90ec6 0x1fba2eac3e912ce 0xb2440582a70abe 0x123c389896d0eda) (w 0x1cb408880891232 0x16ac41083e9018e 0x25b43bc83570cf6 0xa9e2ea84770872)) (q (w 0xa9c1bf87eb1155 0x19ec31383e90eda 0x10e44b6877906ae 0x1bda153c5d508ee) (w 0x1f443f58089112a 0x1d143bb84690706 0x16fc41086270ede 0x25b43bc83570cf6)))) (q (q (q (w 0x1cb42ea84770872 0xa9e1f482a71372 0x245c1d8849f0e59 0x1a1c264890b018e) (w 0x11dc10983e912da 0xa9c3e680890baa 0x173444589fe8707 0x1c4c29184b50a4e)) (q (w 0x4343e4876d0e5a 0x11dc4b684691592 0xa9c3e680890baa 0xdb42e4446987d2) (w 0x12d4396446988d2 0x25b42c686bf1042 0xb243e6808908ee 0x132418e89370e26))) (q (q (w 0x1de415387230426 0x1ac39644b58baa 0x12d42af855b042e 0x1dbc3a287770eda) (w 0xc7449b871307d2 0xa9c39182130992 0x1ae23485d50ef2 0x9c44d81f90ead)) (q (w 0x1cb44dc87c90696 0x11a426484f100d6 0xc1c10983e912da 0xa9c3e680890e46) (w 0x2342035c3830ee2 0x120c109c0970136 0x9c4272835106ee 0x25b43b787450eee)))))) (q (q (q (q (q (w 0x1e42153c06b02a6 0x15e430384fb05fe 0xc441e787fd0abe 0x19c433a887b0fca) (w 0x54c2638887054e 0x84a153c39100d6 0x1ddc41384e50766 0x54c4b6876f0e8a)) (q (w 0x84e27b885700d6 0x84c13883f7146d 0x1ac0a9896d110e 0x1dec27b88570cc2) (w 0x2a5c0b64213854e 0xf9c35787fd04a2 0x63432c8503060a 0x1dec26382f50dda))) (q (q (w 0x1de41098307061a 0x224a0c6c06b02a6 0x57a109c7790fd6 0x1f940c242518d1a) (w 0x51c2e083770906 0x1ddc27085610d76 0xa9e21c896d0ede 0xbd61e983ff0c55)) (q (w 0x89a1c1c3311289 0x8f41ec867d058e 0x180c315854f0af2 0xe0c3198561095e) (w 0x1ddc3bd851105ea 0x1aec1bb876f0e8a 0x1f9421c896d0b82 0x222c0a386a11226)))) (q (q (q (w 0x61217ac77d09d2 0x1dbc3bb84830ac2 0x16ca0c2c3770872 0x1584128438387aa) (w 0x9463b787770a16 0x1dc4153833b05e9 0xe0409786d9076e 0x1de4109815308aa)) (q (w 0x25b42e083ed024e 0x12fc0c241278872 0xcc417d86550612 0x1ddc2e087e50af2) (w 0x51c350876f06e2 0x20f42b086bb0906 0x114c20c896d0872 0x19643be4185824e))) (q (q (w 0x195418484bd030a 0x1a842bc833105f6 0x17043ba84830fca 0x106441e86bb028e) (w 0x1ddc21c84530ac2 0x49c1b8896d0ede 0x616298838e824f 0x12ec30f852d01d9)) (q (w 0x1182076c2c51532 0x4b431c42138b5a 0xbd604488a4854f 0x14ba19dc28305c9) (w 0xcea0c8c4c10322 0x13fc2bd437190b2 0x7ac0a784f48703 0xf4e26d84d900a2))))) (q (q (q (q (w 0x239a1ecc9bf0e75 0x1cea1f6c4dd09b2 0x5643d843f780a2 0x136400b86bd15e2) (w 0x5240a5814509b6 0x255c1ec43ff8ef2 0x174c42582171436 0x5140a581490aae)) (q (w 0x136426f87ad0ef2 0x1aec16e866487b3 0x147a229c477095e 0x153c25f87cb0372) (w 0x137426c81470d42 0x5140a4814b0f3e 0x2f0c2294455842e 0x9bc4b483cf12a2))) (q (q (w 0x85c22a87c709ea 0xf643cf84db09b2 0x114e0a58149028a 0x22405284230ba5) (w 0x9ec14882730e0a 0x5240a58145095e 0xaea211c14710ee 0x1e9c07183f71692)) (q (w 0x169c2118b6513da 0x51426c814b0a6e 0x53c0b784db0292 0x112c38280a504f2) (w 0x5140a5842316ca 0x2820b7c0170292 0x13640b7830709e6 0x5be1ec845309b6)))) (q (q (q (w 0x1a842a782170a41 0x2bc43e584bf028e 0x1e7c0b78851036a 0xf6426e84db09b2) (w 0x5be0a58149028a 0x7ec2d885870a29 0x283c31c8197059e 0x15ec11c80f105ca)) (q (w 0x12bc3f2861f088e 0xf643a781471532 0x137426c81b50f96 0x52c50d83d90f3e) (w 0xfde0a4816f028a 0x2a041a5830f0f4d 0x1f2c28f81d107da 0x22421a83070636))) (q (q (w 0x216c21c8b6504d2 0x14dc25781590b4a 0x5c35e8af1028e 0x136c26c8a1b07ee) (w 0xf640b7877909ba 0x5be0a58149028a 0x7ec10882a70dcd 0xec411c899a854f)) (q (w 0x1ef426d82a70a8e 0x96c50d84dd02de 0xa9e0a4814b028a 0xa9c3bc8851003d) (w 0x29b2153c4db09b2 0x15ec3d385b107a6 0xb3c16687e5148a 0x51c2fc8b65088e)))))))) (q (q (q (q (q (q (w 0x1d3c25d84af0cca 0x11f40a4814b028a 0x1d2a187c0170f8e 0x15ec33e823906f2) (w 0x110c16782cd0fca 0x12bc3328247028e 0x1e643a7879f061e 0x5140b787bd08fa)) (q (w 0xc3e153814b0292 0xa921e9c4e10141 0xaf416e888f04de 0x13d454c86650ce2) (w 0x286c1f783d30f8e 0x51426d830309b2 0x1ef423e81490296 0xa960b782a7061e))) (q (q (w 0x1c443d389ed0a99 0xf3c1ff81b50f96 0x22d43d68741042e 0x1ef423e82a51096) (w 0xc0c26f84d902de 0x273a0b7c4dd09b6 0x65c0f981fb0472 0x1e2c54c85ed0c3e)) (q (w 0x85c11a818702de 0x6d60b7814b1096 0xf5c11cc01f0ef1 0x1ef4332847709c2) (w 0x8e2152c2c50932 0x1f2c25f854f0442 0x1a8415281970a3e 0x13640da879f028e)))) (q (q (q (w 0x5140b7878b09ba 0x6d6270814b0292 0x145c3de83cf08e5 0x12fc24c84770c56) (w 0x31c2ac879f0cca 0x1a540cf8a57042e 0x6d400b89c30f96 0xb1426e84df09b2)) (q (w 0x5240a2816f0f16 0x111c47841b58296 0x108c332821d0886 0x85c0ff81fd0ab2) (w 0x137c26c86950d96 0xb143cc874f099e 0x270c35e87cb033e 0x5bc3c584dd002e))) (q (q (w 0xc1c27a814f028a 0x136c0da87c709e6 0x8d4425423989b2 0x1de450d80ed0296) (w 0x6d43e3823910a2 0x5bc3c584db09b2 0x3b60a58149028a 0x2820a2c057101d)) (q (w 0x5e454f40a180b6 0x10f40088315037a 0x108421281e903d6 0x1b8443b85a70486) (w 0x8040a38537100e 0x1ca439c83cf025a 0x22439a84e10da6 0x2b420a4c017007e))))) (q (q (q (q (w 0x21b41d886d30256 0xe440a48017004e 0xfc2050c05b0142 0x4ae1c880190a7a) (w 0x10fc0a4c9470841 0x52e1e780890e6a 0x5be210887d0afd 0x1c3423f870f08bd)) (q (w 0x8401583b101fe 0x4cc1d783ad0696 0x2de421683cf0142 0x1cdc203840b014a) (w 0x214a050c14b07c6 0x10b40508179878e 0x207402940a18296 0x284077c0ed01de))) (q (q (w 0xea2050c14b085a 0x24ea0a5c0570782 0x284052808916f2 0x7a60228488836b) (w 0x199a0dac1b5075d 0x1b6c3f9823581aa 0xa2417442398dc6 0x12c30f87e703c2)) (q (w 0x2a6442480f70a2e 0x1bac00c84bf0912 0xda41b586e30472 0x1b9436e86cf0dd2) (w 0xf3c0f4834b0722 0x21041a1871683d3 0x804249424389c2 0xa9415d8238854b)))) (q (q (q (w 0xac121814f04de 0xf3c0f48369005a 0x6d41d681290696 0x2240508429014a) (w 0x8d611a86c683d3 0x1b8415e82b10db6 0x4cc47a42438dc6 0x1aac1e784630dea)) (q (w 0xa34020875e8267 0x208417481150222 0x1e1c16084bb0c4e 0x1e5c3a687bb0e02) (w 0x4a415e82b10266 0x10409486e08083 0x7e413782430042 0xb401581f503f6))) (q (q (w 0x4a40f4801706d2 0x2840da834b014a 0x6d40138089079e 0x13bc370404182f2) (w 0xea41e288a88253 0x2f1406f8145101e 0x3fa099c0ed06d2 0x5144078033092a)) (q (w 0x3fa0bccbc50232 0x5e20dac0210056 0x4cc53c83eb0816 0x9bc26485e08267) (w 0x1041f888a103f2 0x5e6013802d06d6 0x1f043c388bf0e39 0x1734433889908c6)))))) (q (q (q (q (q (w 0x8e20f4c7ed0dea 0x41409782bd0f36 0x5e400b81e9036a 0xd2c1b580210056) (w 0x2a409983cf0112 0xfac2058a790142 0x1fca015c0410256 0x41651080171182)) (q (w 0x4bc019893f01fd 0x24ec1d74105820a 0xac082882882f3 0x29e41f5840b0256) (w 0x10405481330112 0x3b40a5402b8142 0x4cc0448178820b 0xac1b480410142))) (q (q (w 0x1061e789528057 0x10b40448153060e 0x4bc422402b8056 0x4ae59a845e8143) (w 0x5e2099c02b0155 0x28f41d3414b86d6 0x203c0a5873706d6 0x17ec099842d0112)) (q (w 0x14a0a5c133085a 0x10b40a583e306ce 0x14a0a5c0ed0266 0x3b409983e3085a) (w 0x15cc134417986d2 0x16c00b815914b6 0x18ac4a4834b075e 0x1cdc39f83cf115a)))) (q (q (q (w 0x51c48984bb0c22 0x7d61f280ee83d3 0x10b4044873d03d2 0x1cb40bc814b0266) (w 0xf9447141e98056 0x4cc0f4842d1392 0x1514541423981da 0x133451a805b018a)) (q (w 0xac0f482390487 0x7a60a58133085a 0x8d63ba82350ed9 0x12ea03ec28300f9) (w 0x8d403e89c703e2 0x2884062834b101e 0x90c0b9854d00b6 0xf3c0448413078e))) (q (q (w 0x10b40a581e90056 0x2f1203ec1790266 0x7e20a5c119036a 0x1fb20b9c05b018a) (w 0xeba0f8c7f30142 0x6e07f81b50036 0x45c20a81e50a0d 0x25b400d86f5023a)) (q (w 0x125200dc1f10232 0x16a4335801b0046 0x29c0b9801709ee 0x102c0f483cf0112) (w 0x10a42168691080e 0xac099807d02f2 0x31c01682368037 0x122401f83af0a7e))))) (q (q (q (q (w 0x102c203801b13b6 0x10a401580890d22 0x7a40998179085a 0x6e099842d03ea) (w 0xd7c01085990609 0x3b41e08057020a 0x10ac227881a8043 0x2e2c081402b81da)) (q (w 0x3b41824035806a 0x29e07687ea80fb 0x532082c0ed1235 0x3b43eb411781da) (w 0x4ce0768936823b 0x20620a6c0ed145d 0x3b4459417381da 0x6d60768a2a82f3))) (q (q (w 0x238a0f2c0ed084d 0x3b44b541e981da 0x7d60768ac683e3 0x2b5a11ac0ed1231) (w 0x3b43e8423981da 0x9be07689f68487 0x9d2029c0ed00a5 0x3b42a5427581da)) (q (w 0xa9607683ca851b 0x21e2153c0ed1179 0x3b44ce42b181da 0x72e07681ca8607) (w 0x282a182c0ed0781 0x3b40b2430f81da 0x176076805c82cb 0x83a18ac0ed0a49)))) (q (q (w 0x3b41fa420f81da 0xd7e076862e8687 0xc21a2c0ed0689 0x3b4080403181da) (w 0xea6076846c8203 0x2ca076c0ed0411 0x8261bb80b114ca 0x18e21e0c6c105c9)) (q (w 0x6c5cb426184c2 0x14d44e743c58d0e 0x14a1e5c2c512ee 0x104443543d393de) (w 0x1a6432c855700fa 0x3d7898e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741134342),(11,1425454),(12,102816619053134),(13,14161666199),(14,66498963705999737239085204),(15,1884343),(16,7822351841238105399441),(21,8006855315719552426126),(24,1058472920119418994),(26,61964384996721368115658894),(27,70729798219254223424815249),(28,7674624745370176069768),(30,481935193277063238),(32,116004315774998),(33,995415378846400626),(36,264946977058585738679398121486),(41,116562125734086),(46,116562259722383),(50,104580717400684026562592794),(53,986406528108871734),(54,3568508561317665567577733999289327619426951190),(62,14228750536),(63,856757880895007686586643243027),(67,2312442299146564760276648040136722),(73,117659959230487),(80,8117274542246364086417),(81,118477903405421912725274630),(83,119311441690777),(87,119861331779699),(94,55616786528941771532173456),(95,8523229028602338467990),(98,113812742430862),(100,17281992386733529904818615246263697440),(103,127001244287006),(107,8486186851289478258711),(108,481935193209561105),(114,102264782405689),(116,14430101705),(117,12415623199),(118,98967926202513),(119,118211728761030),(120,11806758476523107713056),(122,1035949424760234190),(123,409868250168680467),(124,15089887042496404668448),(125,15532671977602480005158),(128,1040432681274695794),(130,995413729243439254),(132,163425616602537183590800834566),(133,30226134160170186038312977),(134,1058466323385000050),(136,1288047087694594070),(137,1288047087694594062),(138,1288047087694561294),(139,12081004712),(141,1441184320109928477),(142,14832836817),(145,50582836731921),(147,119309226369078),(148,102265050759200),(149,12987489691780497276944),(153,121510733349021),(158,155186539809360768382819225098628385595426),(159,14905419600110310195234),(162,13892706337),(163,420),(164,48384350765078),(165,120959903367201),(166,986407629500309702),(169,1753174),(175,13873572903073956429896),(176,767611684168065468537604784168),(177,10847144912192706764806),(178,6899906540717217235110),(179,3691380768),(182,1040455772025569454),(183,3837319131933054533654),(184,86441553765684210439544854),(185,1040449725315334286),(188,986402131404865678),(189,846853145309220565352855535686),(192,7248511035),(194,8670960620924479029388),(195,12282355879),(196,842273745968218226),(197,109412029908202684592807978),(198,581898013867880926772034002967),(200,4021867645710920941612),(201,11812429870),(202,1040432130579177617),(204,14698537105),(208,1342104577880981547),(209,32040223802816536785543208),(210,1342130966965354539),(211,282280555386464868729455443995),(212,113811266068653),(213,129204361732262),(216,1058466322915647630),(218,8523382168583801094294),(223,1414190210337841178),(225,842269347316768798),(227,96768433111086),(228,1020092818874275429120720756765),(229,98967926169768),(230,851283145722814619),(231,842273747243212914),(232,1058470170803470504),(235,1630361895557537869),(237,129758144364751),(242,977399330801049742),(243,50583642456090),(244,14228791503),(247,100067437764751),(248,121510599155912),(250,842273747646120104),(259,1837523629790265410),(260,25577393817150391245302906748612852972202871668742),(262,100065759068192),(263,12081045679),(265,34760011924705550203838519),(268,52174227238944534428444760434744295430),(271,522468140215894048),(275,11289668611578937106450),(276,14630494238),(277,11289920815357093109778),(279,1040432681274695731),(280,102816485367922),(281,102816619585650),(282,995413729243398294),(283,842273197286178931),(284,8523238036351483216022),(289,986406526230118514),(290,6775032974612055878588697816588305),(291,7718404188),(294,13825064993),(295,11745411121),(296,930985919910608987599976071222),(299,14832607381),(302,481917599413043247),(304,247724370401951767),(310,102266997989527),(311,986399382491603098),(312,193520221216800),(314,986384536198914193),(319,2028436574840827119644608366379039),(320,3691380761),(323,8486475169637500305608),(326,69823546729544850863652978),(331,103916265455784),(336,91276150149420264703877134),(338,14228791441),(339,4239479217460481894408915371786376),(340,1193225992035504769351963476334033625973735442),(341,1062978720179241074),(342,193519885615136),(343,571983612963129055019895357466),(344,8080516178031825715357),(355,1711431637256331309),(357,517963988953686071),(363,103916332548273),(369,4026990640),(378,130872971697813208642543630),(381,14794739153262386675778),(385,103916399558813),(386,116562259992721),(388,916177787583101432530488442964),(391,824257699667894444),(392,1540279456911474758),(393,963884131993116827),(394,120410416414877),(395,127008761258150),(397,517972787932479526),(402,11289920815357093109783),(403,1277980),(407,14315123812294747291714),(411,1504253408134668358),(413,175925887426592),(414,127008761061542),(416,32342123373969347006685210),(417,1058466322848104590),(418,1058472920589369458),(419,93468958605373),(420,96768432914478),(423,360331405596942367),(424,193519952724000),(426,32947139636544433371283490),(427,193520221224992),(428,1486246157188956235),(431,1040453024588947570),(439,1053962173599563979),(440,414378998500876320),(441,968391028141899890),(445,517946946456313882),(447,120410617782426),(448,1693417238478389289),(449,6937391256114866212516770131591240),(451,537328847096122236276697055372),(454,127558181560496),(460,15905554491),(461,13060808273374600577066),(462,1504246261309063182),(463,15975272211790069760031),(464,12322780866295170981919),(465,1612345298024587305),(466,121509928083611),(468,986403781008228509),(480,123624471422193758974001184),(481,1630397080533745738),(482,127008090284239),(484,7563957791726800871560),(485,6491148534273734228532374280716320),(486,12482723873),(488,1558296054712582170),(489,8670956122272788201670),(491,1058472920723677298),(493,15772278929),(494,12470404365078758055954),(495,282280555386464868729455443986),(496,12470512453668838203410),(498,118211795902578),(499,120410819158130),(500,120410953375858),(503,119860996235379),(505,7600878292668978028559),(509,124258908258418),(510,355810211233259546),(512,2028471240184721324206693776793606),(516,109411771653782901061181479),(519,6107619408),(521,13960339654),(523,73752592532275843088703636),(525,409875398806208543),(526,8634112156672665083962),(527,1558296054712647754),(528,1540279456911474710),(530,1540278906820018198),(537,103366643867762),(541,15052993573043837698114),(544,963870386016690230),(546,15052993573043099418649),(548,65894058065251029718655002),(555,127005338452137),(558,1441254139098431518),(559,193520221159456),(561,1558295504352788506),(562,2213825479221526577166),(563,8154447287659701821638),(572,32947139636544433706827810),(576,14362542169),(578,7718322258),(580,17594266599438),(588,7785373756),(589,70730241089731879131857010),(590,193520221151305),(591,3394561215127013769238),(592,1022601344229814078840305811543),(593,3221487645),(594,10551947470165694996494),(595,3813882065134531181969828853543102339344777250),(596,1012721393541574235948188950542),(597,355810211233259542),(599,7718240312),(603,30790016974870),(604,7785349176),(605,432),(608,194620672491619),(609,522474735406604320),(610,63228496011351),(611,129208120270962),(612,15705358563),(613,15436898419),(614,15705333875),(625,1414180314733232159),(626,193519348686880),(628,416),(631,12483526717),(635,428),(636,1040455772025577647),(640,1621353597059530792),(645,1824012830908153922),(647,321),(648,8634112154473641828406),(650,517973337956999210),(652,5906038813),(653,4026990623),(667,424),(669,15772434607),(670,986405980031377523),(671,17594266632214),(672,55010072661427373574668305),(676,1666451723256750181),(678,1035941726299537583),(682,100059584921630),(684,134155586650226),(685,134154512908402),(686,3394556711527386365969),(694,7453272829182474403985),(695,414374598507970577),(699,175924612169745),(704,8634058124470709272606),(711,117277610869219154427379729),(712,486432744180809757),(713,1751936541212688390),(714,203417369329714),(715,1769950939722170374),(717,14315123789751604543522),(718,2312442300355490579888528234397714),(719,1823994135250616326),(720,1842008533760098310),(721,15089887040847405711394),(722,3449143),(723,3481903),(724,3514655),(725,3547451),(727,129757607059571),(728,31738066224962816346259490),(729,846849518089030855946956030024),(731,896303953507817708089764036648),(732,166029410197518),(734,3514649),(735,3547417),(736,5906235424),(737,3318043),(738,3350811),(739,1396146124410445865),(740,986406529451376754),(741,3383583),(747,247603725700719154157431570448),(748,995359293350281248),(749,8633918500793740501106),(750,14315123807345938333762),(751,3187043),(752,1017933376915914866),(753,3186983),(755,1504245711217238030),(757,3186987),(758,3959832618),(759,1819512527466627115),(760,3350827),(761,11812593830),(762,267427390608980068933149515790),(763,6973707030560253460595),(764,3547439),(766,5905973277),(767,3186995),(770,3350835),(771,124259042738290),(773,247616118444883924500303011846),(776,3547447),(777,117570471193471488694116358),(778,32989308665882),(779,32644945066126123295170586),(780,96218408689806),(781,208914927550524),(782,69823399137573463825432678),(787,3547457),(788,3187015),(789,63779392733266),(790,522465940655767584),(792,3285329),(794,15052993570294320398402),(795,3318091),(796,3758489632),(797,252563344724350999822212415494),(798,3318099),(799,100059517812766),(800,129207382007965),(801,10551929453568162258970),(802,6980042808),(803,14315123807346273828881),(805,3948067152569081397327),(806,3514703),(807,1058448729051447410),(808,842273746773524594),(809,3187027),(811,396360199998488593),(813,14160715850),(814,396364600662482975),(815,14315123792500383612962),(816,3514711),(818,7718273084),(820,14630469665),(821,3514715),(822,3948013102772724670478),(823,193138595101796551330933891078),(825,517963990832963606),(827,206723823337560),(828,48384350765126),(830,259998541189180248672323338274),(831,7626473247822523187733070201815074),(834,15704342561),(836,3481959),(837,120960977551517),(841,3481963),(842,481918149437308975),(843,129205234262173),(845,1396172513025007638),(846,127005875372207),(847,986400482137440410),(848,3449203),(849,3959816224),(851,124259646742642),(854,3088737),(857,23879015370781403396653070),(858,12618090910408166268998),(860,10551929453568162258958),(861,6174736416),(864,1842027227269890082),(865,124257230536818),(866,1288059732078305294),(867,10551947470165694996502),(868,190221619118106),(869,26391433527334),(870,129208119345182),(875,50581561671711),(880,4026925088),(893,463901001410535438),(895,1292580927314640918),(900,4026990624),(901,1062978720179503218),(904,481935743771099215),(909,50583642275872),(912,8338910223695510675570),(914,7890565457472423925014783756255249),(915,990912328907784307),(917,6174728224),(929,118761684885527),(933,6174670880),(938,69520134538887693346340978),(940,517962339686219808),(942,226507180695612),(944,50032946708506),(945,8338914727845095194738),(946,463901001343385614),(947,52174511276858908223245567086349860904),(948,927827290380279867),(949,837770147146154099),(953,14351864157160289329175),(959,842273197621723251),(960,32989308600346),(962,117660227149882),(974,127005875363889),(982,1099002566443196530),(983,4462667441652123926058495919726737),(985,2213820975621899239441),(986,8486322008206566809616),(988,842274297670320242),(993,1017928976990388338),(996,120410953048178),(998,986407080079573106),(999,986406529921523826),(1001,1017916332539568242),(1002,1058472919582457970),(1004,113813011112078),(1005,3357573164581626568726),(1006,409860004838113311),(1007,16926990841650492131713038),(1008,522468140148785184),(1009,282280554095039643588122443794),(1010,3449209),(1011,2170465435547780508135207559380998),(1012,1058472919582482546),(1016,2892063),(1018,193519885221917),(1019,409860003831472150),(1020,62266542601536204991356950),(1021,708167596529302768272017711126),(1022,1099007517198532722),(1023,986406527706718322),(1024,12214280222),(1025,5905842205),(1026,517964540588556320),(1027,30789479956497),(1028,990912328974811250),(1029,522468140215926816),(1030,522465939045089312),(1031,1179681),(1032,10551893420373096783894),(1033,1058466873409683663),(1034,48384350666774),(1035,113257550340174),(1039,1035945575932575886),(1040,3547423),(1041,8043613682685285965914),(1042,11142297321521979711530),(1043,5839126560),(1045,10551893412126692392977),(1046,8523382168583667310797),(1047,12618090908207934595091),(1048,842273747041992818),(1049,11142315338119512449038),(1050,91280762051611474205589518),(1051,7637848342013284106256),(1052,927843781712404495),(1053,170427993702438),(1054,6107627552),(1055,1058473471284396146),(1057,118211527385238),(1059,127005875372078),(1060,25841274978329),(1062,2629947),(1063,265743167696224287),(1064,1044962122311065775),(1066,1585317101915709472),(1067,3514721),(1069,3481935),(1070,522467588580966432),(1071,517963988148158493),(1072,6863017558368784269427),(1073,986405979695562867),(1074,10551803340134145040398),(1075,3416379),(1076,86322065391674),(1078,1040449725382910154),(1079,927841582420713487),(1080,176475307655206),(1081,522465939313590304),(1082,100615783858237),(1083,3449175),(1085,3383639),(1087,2547999),(1088,31738066224962816346284066),(1089,1058448728380383377),(1090,91812442529834),(1091,117659958714422),(1092,103371644007166285533864018),(1093,3416445),(1094,4243233054552609906714),(1096,8782530966338077492384473463119886),(1099,15435874337),(1100,3416411),(1101,23879015370789649801011222),(1102,206715904393304),(1103,120960977617103),(1104,1040432130981970062),(1105,7896143326083057901743),(1107,129207784661199),(1110,1053905541636317214),(1111,3959881760),(1112,6174728272),(1115,113812004274351),(1116,12282355881),(1120,287),(1121,792727553399988360),(1122,3383667),(1123,522468138336845856),(1124,3039543),(1125,102816753819802),(1126,17044175241230),(1127,5368971293),(1129,32947139713105627036581922),(1130,120402764980251),(1131,67133518563449852033142546417290903586),(1132,1693416687716180024),(1133,206715971100697),(1134,3416435),(1135,11142315338119445266446),(1138,3506207),(1140,13208332681418425950255),(1143,15772434587),(1145,11878760480),(1146,856711332602670283501880361034),(1151,411078048925814595148352666896638757109794),(1152,96218677321870),(1153,11585073225236054728730),(1155,3416427),(1156,122406174417886809864421391),(1158,1035946125889749142),(1159,972895730905194646),(1161,3449191),(1162,1040449725315760270),(1163,13960339611),(1166,12683968544),(1167,118211594494102),(1168,124807925784691),(1170,8043600154838469697559),(1171,11879653422),(1172,1914056233065988110),(1173,10551749296938616569873),(1177,119310837670039),(1182,6715263390866586460175),(1187,343),(1188,6107578442),(1189,517946396499173398),(1192,14765744338),(1193,47834259308566),(1194,175925618802717),(1196,32947139672586426409041964),(1197,7707602883516972952303497768403010),(1198,3652689537967054798854),(1199,7785513020),(1200,981897980947316763),(1201,391843406298734618),(1202,1040449725517127830),(1204,63779392602162),(1206,12214255649),(1208,129207784562893),(1210,11806974655894640771104),(1211,175925820325920),(1214,127008761110697),(1215,526977238139502632),(1216,193520154116128),(1218,7707602883516714553753683089489954),(1219,2312442300355490579888528234397719),(1220,127008761110703),(1221,2312442301262406305528384630046738),(1223,129206576603278),(1225,10404369013427910443035),(1226,8560329705974331457736),(1228,104576031409769848825667615),(1229,6107562016),(1231,129207784571087),(1232,34456821090474779031592966),(1237,990895282450432033),(1238,203417369460786),(1239,6107168793),(1240,4243016880121228558358),(1241,208914994790459),(1242,409860003831472142),(1244,120410617757883),(1245,1666456664415027250),(1247,11437373169657520209951),(1249,15839617250),(1250,11745443985),(1251,102266795671609),(1253,842273747780182166),(1255,175925820260384),(1256,8080367507011749019670),(1258,127008761372873),(1260,120406858768467),(1261,120958829625377),(1262,972895730301067417),(1263,1044962121573015718),(1264,65288746528717261354746001),(1266,175925820317728),(1267,119860592615502),(1269,1693417237471961161),(1270,1044962122311327951),(1272,747804643539490373091471999016),(1273,127008023118031),(1274,129206576603281),(1277,14026506272),(1278,1058460275534569670),(1280,118211393167510),(1281,129205167079578),(1284,927841588997636144),(1286,123615100291544634567647238),(1287,21475270688),(1288,14315123789751940145186),(1289,122407096840658888262115334),(1291,14905419600110645796898),(1292,102816485294234),(1294,203417369460818),(1297,8117288054694178029595),(1299,990895282651824271),(1302,1040432681274695830),(1304,1040455773166624934),(1306,8523413693780991590574),(1307,12618036865563303231567),(1308,255045873673483133110347685906),(1309,1058472919918108847),(1310,14026498080),(1312,123323420558928413895180320),(1316,1040450275608436886),(1318,1950091077398822929),(1320,10201014302),(1321,129207784546474),(1322,113259361722383),(1323,481918149437284378),(1324,8707854109071897649292),(1325,108203104088588605979025455),(1326,927843788289327131),(1327,8043618185727237677083),(1328,129207784284330),(1329,1441237646423883806),(1332,129206509478086),(1333,30225580672271335360290833),(1335,1040455773099507878),(1338,188022327492678),(1339,8375664084311025746090),(1341,842269349196808334),(1343,119856968712281),(1346,12322906976431257542726),(1349,96722773211589328304013344),(1350,55315034689386229911437448),(1354,98967926202398),(1356,413),(1357,12416573609),(1358,783685163061567514),(1361,990912328639144093),(1366,11812593819),(1367,7674624745370176069774),(1368,1058472370632253582),(1373,968375087236792473),(1378,124806650757288),(1382,96218677125262),(1386,1040432681274720431),(1393,927840490828922958),(1396,8633913996085943459883),(1397,837753099749113888),(1400,1035926881885814886),(1402,11437373169657520111647),(1403,129208053096635),(1405,8117414155484147163281),(1408,86441553765684210439553055),(1409,2028404384168196360188290884845583),(1413,100066027577372),(1414,6107619360),(1415,65889777844154731103141894),(1418,34456821090472030252523526),(1423,113260167282749),(1425,14955417426364607916704153666395979791),(1426,8195034411022887072626795648139296),(1429,12215058489),(1430,129207784399021),(1441,25233760344),(1443,8043744286519219970071),(1447,103366643785882),(1449,30226576909058900492615714),(1452,584374197137547170308611612812),(1453,66196547657538609962229900),(1457,7674566196924947480712),(1459,10470162465),(1461,206715166056503),(1462,851283145185796126),(1463,113261912113209),(1466,539769061058762446553242501160),(1468,1245217),(1469,113259898937422),(1473,102264782659642),(1474,113260167405646),(1484,129207784521915),(1486,968390482211307670),(1499,7674638256169058181262),(1505,14094090329),(1506,1277985),(1508,203417369329699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2561602 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd9c1e2831f07a5 0xbbc178848487a7 0x181c353895085e3 0x10fc33c43d987d2) (w 0x414044849e87d7 0xbbc1758a74820b 0x11dc1d8810487db 0x2d9c06389170e62)) (q (w 0xda444f83150b92 0x3a61f480e90332 0x144082cacd0eb5 0x8c2b786dd0d66) (w 0x49417682eb018e 0x226c08243f18e62 0x224013855d0dba 0x4941f882430b92))) (q (q (w 0x1f2417682eb0e62 0x2542074c0e90f26 0x3a61f480e908ee 0x3a43ca894707d9) (w 0xbbc176894881d3 0x21b2074c0e90f2e 0x3a2082c3c5023a 0x7ec17140e985e2)) (q (w 0x15f42b285b0823b 0x7fc2d142eb8afe 0x3d423742ed83fa 0xd9c2e440f587c6) (w 0x1244203823485df 0x10c42068b9c846b 0xfb6305842085e3 0x190c13589a115e9)))) (q (q (q (w 0xfc607488210c22 0x29221fac8871079 0x10c21fbc07d068a 0xfde1a283f707ca) (w 0x294c01685310e15 0x2242016c4c707ee 0x7ac09a82610eee 0x169c25d84ab00a2)) (q (w 0x1dca09ac0e90a6e 0x2240b943f781d2 0xfc2205c15307ff 0x12ec31c804b03c6) (w 0x18ea1f8c09d0912 0x254c21e80d30016 0xf5433984890a7e 0xcac2bc440d81d2))) (q (q (w 0x2012195c4fd09ce 0xcba208c48b0592 0x170435d83b50ee6 0x21fc088441581d2) (w 0xc144fa442384ce 0xb940bf8766884f 0x10a631385ab05ce 0x10ae07487250c8d)) (q (w 0x1702229c68f0a01 0x1b2a1cbc815072e 0x14dc2d388df1606 0xe7c25d445581d2) (w 0x172c3388980873f 0x3a43f344618c86 0x72607481c888d3 0x167a000c0e90001))))) (q (q (q (q (w 0x3a42d0446d81d2 0x11fe07484a888e7 0x177217dc0e905f5 0x3a431a448581d2) (w 0x124e07485928923 0x284a24ac0e90b2d 0x3a450644a981d2 0x133e0748a38896b)) (q (w 0x4f226cc0e90cf9 0x3a44ac413d81d2 0x1376074850a89b7 0x81a253c0e9094d) (w 0x3a4484420781d2 0x139e074861289bf 0x2c52279c0e912b5 0x3a459144f581d2))) (q (q (w 0x142e07488908a0f 0x1002222c0e90889 0x3a4154440181d2 0x1b6074806c8553) (w 0x10ea13fc0e904fd 0x3a4337443b81d2 0x147e0748a408a2f 0x422290c0e914d5)) (q (w 0x3a4064410981d2 0x42e074810a8193 0x862292c0e916a5 0x3a4197421981d2) (w 0x3a60748208865f 0x20c2104c32504d1 0x2bc4b2432581ba 0x7a41d540af878a)))) (q (q (q (w 0x14b61f383690046 0xf3c2e483eb02a5 0x11d41f38053060e 0x80435143e786d2) (w 0xa8615082e687d7 0x16a431385f90226 0x5e2297c4f70976 0xda43ec453586d2)) (q (w 0x25422a2c3e70046 0xe961f3852d074a 0x13240d885390a45 0xa41d2807d0d4e) (w 0x25442a283690046 0x209a1d2c3e70a5a 0x24541d581530762 0x37c0118bc5074a))) (q (q (w 0x1cba1d2c36907ce 0x148439741218242 0x4843a38789002e 0x17cc2a183aa8243) (w 0xf9e0b5805b10a2 0xf9c0cc81210db5 0x4861b483a5099a 0x5c0cc880f07d5)) (q (w 0xe94266836907ce 0x1041d443eb8242 0x1b44008800d02a6 0x32c2368a31062e) (w 0x237c3698a17029e 0x1b9436a803f1066 0x4625d85f90332 0x170450b843d09b9)))))) (q (q (q (q (q (w 0xec440782e70e96 0x441d783ab106e 0x295c30f821d044a 0x1bac1628a990d2a) (w 0x6641f586d50dca 0x13341f3801709c2 0x460908369074a 0xf1407784050299)) (q (w 0x14f40084041863e 0x4600f83a50082 0x48636d85910da1 0x1ecc39785910e19) (w 0xec400b85270242 0xc4c2d784ef16ce 0x218c06380df122e 0x229c26580410a7a))) (q (q (w 0xe941b481990022 0x38c5e281288023 0x10655681fb01be 0x48604e86ff0c85) (w 0xda402d804102f1 0x1df44f2878e8083 0x5360a285348253 0x11c423b89fb074d)) (q (w 0x19920bcc14d06d2 0x8dc189c47709de 0x11c40bc8319062a 0x172429a80250022) (w 0x221c35d417986d2 0x54c0a6872a862b 0xda4238847702f2 0x6645b3874a829b)))) (q (q (q (w 0x132c1d8880908ee 0xda445381b11562 0x5e60a6802301be 0x1ba20d8c8cf0e19) (w 0x24ac37587b50636 0x1d8c27b85a90362 0xeac40f83070762 0xda40cc83af16ce)) (q (w 0x8c06f80c70022 0x5e4264814d01c6 0x2f120bcc041002e 0x88c135419981be) (w 0x6660cc814c8363 0x1cfc29185270b21 0x31c0208017111a 0x6641d583b10052))) (q (q (w 0x8c1b480110e5a 0x38c39780df0e1a 0xb0c52b43a5829a 0x1c3439783a5019e) (w 0x37c0638041002e 0xe960a6817901c6 0x1c4c3b682c90f01 0x1044b1801715d2)) (q (w 0x66407180df018e 0x5e448a8153074a 0x440a6802306d2 0x204c23b849e8083) (w 0x31c04e8121079e 0xeac1d883af060e 0x24540a983a50332 0x53401183690082))))) (q (q (q (q (w 0x16443b6412182f2 0x148c29381210e26 0xeac1d881990082 0xa406f802301c6) (w 0x461b48011029a 0xed412481c10b61 0x12e4322851b0c72 0x11ba020c125104e)) (q (w 0x124c242412187d2 0x53613388d90446 0x5e61df853103b5 0x1e020ccc50b0975) (w 0xe5c24441db832e 0x5ac02c86188493 0xb3c147859a8593 0x187c50786e10c72))) (q (q (w 0x97c29f43699532 0x27641ab425f8c2a 0x189443d88570842 0x11ec20043978c3e) (w 0xd5c1a883330006 0x16f442b80b30162 0x1f7c13384230c1e 0x3a2199c08f023e)) (q (w 0x1b141ab83510006 0x16a442b80b30222 0xe047811f0b7a 0x100c04084930b69) (w 0x2cc058800500de 0x13d2002c241023e 0x2423d8331029a 0x444362835706a2)))) (q (q (q (w 0x16ec2df85cb0cf6 0x15fc1348241000a 0xc358860f11b6 0x112c08f808f0666) (w 0x16249859a8007 0x2eda037c4c70f85 0x203c02a8bc50232 0x2c656281d08103)) (q (w 0x1ca440084af094d 0x13dc32e864d0cc2 0x2ce186843f081e 0x20640782a50101) (w 0xcea05fc0bf1459 0x15ea074c903109a 0xdd43a5411f8b62 0x13dc32683b3073a))) (q (q (w 0x7463148484829b 0xcce0fd8a17108d 0x134051c4950145 0x1212026c4a50d8e) (w 0xdd61fb84150886 0xafc16081770bad 0xe7619d81671076 0x2021d2c2bd06f5)) (q (w 0x92c2ad40818422 0xac1e2424b84aa 0xc7403e402b82e6 0x7e40c781ca82e7) (w 0x113c15241cb83ee 0x1a2c5e241f7901e 0x225c28189de84ab 0xfc0fd81ef0df6))))))) (q (q (q (q (q (q (w 0x2040318069002e 0x2f140198119054a 0x96c4078b79002a 0x210c01c81168103) (w 0x25b40528a8d13c2 0x29c24681190102 0x2de40998015091e 0xe65e28255101e)) (q (w 0x284081808305ad 0xce423380818066 0x1f400a806300c2 0x9c1b18b5b014e) (w 0x2f145bc81190066 0x2f1401c80df101e 0x7be21c83c48073 0x252a12ac2c50cc9))) (q (q (w 0x107a1b1c37b05ba 0x192444c89990452 0xfba1bdca8506a6 0x21405043018602) (w 0x2f14180807d046a 0x8d65bc80a5101e 0x5c332834f0451 0x8d401180291142)) (q (w 0xb141bd8685005a 0xe433483cd0762 0xce41918307049a 0x8d61e78b79014a) (w 0xe433483b10079 0x1daa180c307049a 0x1a1401689c309e2 0x10c4053838b0602)))) (q (q (q (w 0xc8c5bc80a5046a 0xb2c01642358672 0xec4499803d0d0a 0xce41918307049a) (w 0x138c114861a8603 0x1a9446285ab0d6e 0xf3c11085610aa2 0xd3e1628431005a)) (q (w 0x10b403782c50595 0xe433483cd069e 0xc0419c832312da 0x19a411a896d058a) (w 0x1a12037c3cd0072 0x19a41d8806f007a 0xf6183824d0072 0x10ba037c1f716f1))) (q (q (w 0x288c1b141f787ca 0x10d42178089080e 0xa9404281f70232 0xcc5bc89dd12da) (w 0x1bc1e6880f178a 0xf1c407403d807a 0x6c217403d807a 0x7ec0a28bb68037)) (q (w 0x2f14407811905c6 0x49400f8801058a 0x295a037c3cd007a 0x26ca11ac685058a) (w 0x132c4e142cb8ac2 0x2a6435b82cb0a4e 0xa7424c4301879a 0x1a1425f818b0a9e))))) (q (q (q (q (w 0x158427488dd120e 0x1bc12688970602 0xa761e680390cd2 0x612180c5a30921) (w 0x200408e418586ca 0xaf4063801f0f5e 0xd4c4cc88f508c6 0x46405381850d0a)) (q (w 0x203c01984f70cd6 0x18c0118080823b 0xc8c19f818580d2 0x24341e7811d086a) (w 0xf34021803d0232 0xcc12680390cd2 0xa745e2806f16f2 0x1bec00b411d901e))) (q (q (w 0x18c0fd80ed007e 0xcc04180b500d2 0xf3c23e81e681db 0x2e414343238cd2) (w 0x8c03180150646 0x25b407680ff018e 0x225c019811d014a 0x2f1401e8119101e)) (q (w 0x2de414e80390086 0x8c033406f80de 0xcc00e80a105ae 0x476019818481db) (w 0x149c274888b0595 0xa1e4e28016830b 0x11dc14ec2550799 0x1bc01c83c50086)))) (q (q (q (w 0x7412980ec8647 0x10c41f780850182 0xf401c8119014a 0x3b6191880f178a) (w 0x3fc00e80c70749 0x2d605a811c867f 0x46404283ef0862 0xc8c4078bc5007a)) (q (w 0x3b44b6833f0072 0xcc1e680390232 0x3b6191880f178a 0x5a08ec41703ed) (w 0x7de29386170422 0x30408e807d071e 0x45c1a9825904a6 0x4c00a81d30d0a))) (q (q (w 0xaf403180670faa 0x7406380230052 0xf408c80ff0296 0x93401c8669079a) (w 0x2f14019806f078a 0x760768323101e 0x203c01e81190169 0xa65e2801d0646)) (q (w 0x4c034818f0185 0x76452c8066816b 0x1f405a811705ae 0x4640148435063a) (w 0x203c019806f007a 0x7404280830646 0x7545ac4029978a 0x4c00a811700fa)))))) (q (q (q (q (q (w 0x26ac011806300ce 0x7404180850052 0x2f1440780330646 0xe1a00ec03d0232) (w 0x4644d581070046 0x10a014c80f178a 0x11dc0f8810504aa 0x1144037803d0052)) (q (w 0x2f140198039079a 0x186a014c01d101e 0x2043d740b588ee 0x464274888b016a) (w 0x17d2040c80f178a 0x1ebc342852703f6 0x20402187d5071e 0x154011824d002e))) (q (q (w 0xfc0a28027004a 0x19a41e6806f007a 0x113c228807d0072 0x744078bc50066) (w 0x7da011c029057a 0x1a14063838f06a6 0x10c01680a10296 0x203c5e280330cd2)) (q (w 0x52c1c74025849a 0x1564078bc50066 0x61402a80f30101 0x19c05c80bb004a) (w 0xaf4011861d00c6 0xf3403e80330052 0x113c2288bc5101e 0xf401c8119003a)))) (q (q (q (w 0x765bc806f09c2 0x543e7802716c5 0x38409085c90266 0x203c5e28b790232) (w 0x10c0814015803a 0x46406e84270066 0x3745014023803a 0x992012c01d178a)) (q (w 0x1bec25d861105c2 0x5c01f889702b2 0xcc2b6802f0faa 0x10ba014c80f178a) (w 0x1f403183390cb6 0xd2c1b28027014e 0x4c01282170052 0x8c16a82d3022e))) (q (q (w 0x543348b790232 0x25b40dc880f0066 0x745e280dd0c9e 0x276c1ed80428047) (w 0x545bc8023010a 0x8e4078bc5003a 0x4c152821500d1 0xb541698085022e)) (q (w 0x51402189ab13b6 0x545bc8119005e 0x2f14019801d01ba 0xb4c07e4025901e) (w 0x85446140298106 0x6b408b8013005f 0x37440780330052 0x46400e8b79178a))))) (q (q (q (q (w 0xc1404282a68073 0x18c030836f031e 0xc6403e403d8026 0xd402180850042) (w 0x45c16a810301fa 0xe40128027007a 0x37401980230052 0x2de400e8119002a)) (q (w 0x2d3a00ac80f178a 0x2f1400e82d501ba 0x29c10a83c88043 0x8408b80130232) (w 0x8e5e2880f16f2 0x2f1406e82370029 0x2944f04015803a 0x203c0108117002a))) (q (q (w 0xa4011811916f2 0x745bc8bc501ba 0x45c009802f0232 0x7408c80dd0052) (w 0x844078bc516f2 0x4e5e2880f0066 0x10da00ac4770cc9 0x79a00ec43503ca)) (q (w 0x14fa010c53f0e86 0x2c18d402381a6 0x12a450b40098012 0xa61058016804b) (w 0x5a017ca7b002d 0x5a019c8211022 0x1fc41ab403581e2 0x2c1bb83ec8073)))) (q (q (q (w 0x122435d86610652 0x170427b88150a7e 0x2e339874d0f76 0xca41c18629065d) (w 0x1aec2e086610d6a 0x194c242403d89ee 0xcdc24183b502f6 0x1aec2e0887710b6)) (q (w 0x17a2021c1470a6e 0xb042c7405588da 0x26c2368493027e 0x189c4108577022a) (w 0x195c1a880d10cf6 0x1ddc1f986d9076e 0x20f2030c7710e8a 0x2602031c7870f0a))) (q (q (w 0x26c2394069887e 0x10343b0843b012e 0x148436f406f807a 0x2a6430f83ca8103) (w 0x1ba042c4e910ce 0x13a446e8bc914be 0x274206406f87aa 0x23742a48bc900de)) (q (w 0x1be0a983d509d2 0x2f2050c1cb1459 0x221c03040b58262 0x1cba030c1530eda) (w 0x6343b840b98c7e 0x10fc12440bb813a 0x3060fe8428817b 0x30e351819f0976)))))))) (q (q (q (q (q (q (q (w 0x282076ca0f1421 0xf42050c16b017e 0x282078c74b072a 0x14fc0898089007e) (w 0x1daa079c4f70b52 0x18c23e8aeb014a 0x18e079816b01aa 0x18c3c3879d0d45)) (q (w 0x1db4272837480c7 0x13dc42b88550f12 0x3fe167811e81fb 0x1584507863909ca) (w 0x297c3a389c70676 0x189c27b885701aa 0x40e54c86a90976 0x16a4089847d01e1))) (q (q (w 0x138408180f189ee 0x40e03184e91132 0xedc082c4390489 0x252c1ce82eb168e) (w 0x1394110833b0382 0x1e1c3ba827f0506 0x18c081874d0f76 0x215c32685a909c2)) (q (w 0x12ec308862709ee 0x18e0ee8a990d52 0xb2c26281bf0321 0x3544cc8463069a) (w 0x54c33483cd07aa 0x219c27080630026 0x18e274888b1132 0x1c6c36084430921)))) (q (q (q (w 0x142c0ff847d107a 0x12943c4885509ca 0x16e427b88570b52 0x17e4031801700a2) (w 0x130426241038976 0x266404d84730d06 0xf341ea807f02e2 0x1384081801302a6)) (q (w 0x19842d484e91132 0x5c02885b909ee 0x1fe25d85f900c6 0x158c15f84c302c5) (w 0x124450885e50a02 0x11cc24984950d1e 0xe82081c1ff001a 0x18dc2368359001e))) (q (q (w 0x41e0f682a311ae 0x7fc0fe810311be 0xff43fd82a101a2 0x19a43c384e5029a) (w 0x1442dc807f0f76 0x189c2fc8063002e 0x23742d4864d10ae 0x138427484f70976)) (q (w 0x9b436140638722 0xc5c19084c7005a 0x131c0b5810109f2 0x18c263853a80ff) (w 0x12741ef8710823b 0x26043c4878f04e2 0x354069885508fa 0x18c08e80f1023f))))) (q (q (q (q (w 0x13dc42b84e91132 0x20f4016878481e3 0x12ac580811f0112 0x215c078801707fa) (w 0x3c603184f70b52 0x23343648395081d 0x226406a896d013a 0x476009815309d2)) (q (w 0x5ac0f982c503b5 0x3544078211023a 0x138c10b85e0823b 0x5c1a08685098e) (w 0x3542748867023a 0x3c40098153079a 0x1374199406380c6 0x1394507877501e3))) (q (q (w 0x215c313833b0dae 0x13dc25d86a3058a 0x1d343dd86690f0e 0x11342d8406380c6) (w 0x18e4257857b059e 0x1d1c37c80e50e12 0x3962b08a990d52 0xaba08ec7770345)) (q (w 0x9ec117411f8112 0x173443387db09c6 0xb1407441318d8e 0x516108869c81d3) (w 0x354162811f0261 0x29fc1488758823f 0xfc0fc41318e02 0x7ec04481b708ca)))) (q (q (q (w 0x5ac411869d145a 0x5ac0d582c50262 0xfc1ff414b8f0e 0x3cc224801682e3) (w 0x54a0c2c06312c2 0x1a423e86bb03de 0x1a60c284f710ae 0x6163c189e50ee1)) (q (w 0x26d20c6c9c7095d 0x10e40c687f702e2 0x189c0c2806f078a 0x18c27080690976) (w 0x1f7408f801680df 0x47c5b78708823f 0x47e0318783058a 0xdac39087e90161))) (q (q (w 0x25c41a283c5098e 0x2282058c4c712fa 0xba2062c05b018a 0x5c60b58627049e) (w 0x151a0c7c7851301 0x13ec0f48053070a 0x15fc22780a703f6 0x189c3f286f905d2)) (q (w 0x146433d86750006 0x1d1c3c484391302 0x1f6a001c76d138e 0xf9459589650112) (w 0x27cc1df81e9014e 0xf1418f8003078a 0xe034811f00de 0x26fc5b581830b39)))))) (q (q (q (q (q (w 0x18443f282cf05d2 0xdc4069856b0c4e 0x11843f0867b0cea 0x54c3c2818f08fa) (w 0x1db44e387470f12 0x54a029c06900de 0xe00180530836 0x14e0a584cd1311)) (q (w 0x29c227805d13f9 0xf1418f81310056 0x20c513898e80d3 0x267a037c5f710c2) (w 0x4c4209806f1242 0x201423b84110e3a 0x54c21f875904f6 0x1be3c382c500d2))) (q (q (w 0xab43718a4d0cf5 0x5c03783b1078e 0x1e1c162806902a6 0x139c006811480d3) (w 0x285c508845509be 0x295c112821d1042 0x67c34a84bb0d46 0x14c00b80690f82)) (q (w 0x1e1c16287bb0e9a 0x1a618f80c480a7 0x194c04b83e10b65 0x120c242842b0c52) (w 0xab413883b90776 0x54c3dd874d087e 0x19ec30f85cb00d2 0x9ec0b882e50cc6)))) (q (q (q (w 0x138416481010dc6 0x1e8c0298787058a 0x12ec06086a280df 0x1bc06180168107) (w 0xb1402980b10f82 0x18c3d187bb04b6 0x22ba029c0030f0e 0x1e1c02987750506)) (q (w 0x295c34240038006 0xb2400b82c507b6 0x203c33483cd01aa 0x14e0018063049a) (w 0xda037c235002d 0x1bc02c8211155e 0x2f141e3811907b6 0x9341e680d500a6))) (q (q (w 0xc334880f00c6 0xde0db88a08007 0x14e1fe80f3002d 0x10e421f83c502a5) (w 0x18e050801680b3 0x179a037c46d0c05 0x14c023812311aa 0x13dc32687830db6)) (q (w 0x2860b5876a808f 0x224244803f006d 0x40c08340378142 0x122427b864d01a2) (w 0x7fc25d85f90b72 0x13940a683fd03fa 0x14bc10086df0dca 0x11c01b801714aa))))) (q (q (q (q (w 0x2a64274867111ba 0xc284845b09c2 0xecc243845e806f 0x2c6222851e8143) (w 0x30605082890b46 0x1c54277848b0cc9 0xd5426e82468187 0x7fc0fe8a0f142e)) (q (w 0x5c41c850b029a 0x1d1c3c184e5028a 0x12ec31385090f12 0x1e02062ca990ce2) (w 0x3b435140d583c2 0x12c3d2874909ce 0x261433240ed80a2 0x7f41628561141e))) (q (q (w 0x3b42dc82a103fe 0x1adc25d85f90c4e 0x35435141079532 0x5c0838113058a) (w 0x12ec41080c5028a 0xc2201bc509006e 0x283c46940c58982 0x222c30f858b0b1a)) (q (w 0x149206ac5cd0b96 0x146c0918447040a 0x1d1c3c4818d02ce 0x15ea08fc9c70eda) (w 0x14942d8845f0d5a 0x4c63168447059a 0xdc36d811f0f05 0x20843268104823f)))) (q (q (q (w 0x41625d84f70b82 0x17a446b88c902c1 0xc7409986408297 0xa2c3ac4161886a) (w 0x1c4c0b08061110e 0x35441588650112 0x49c36c8203040a 0xdc28480030e8a)) (q (w 0x1862b0811f058a 0x4dc0dd84dd0295 0x231c2698183066a 0xa0c261884f0eb2) (w 0xb142b080610442 0x142408f86a309c2 0x3a408789b080c3 0x47c03083f30506))) (q (q (w 0x2143b84061806e 0xdc28480610f4a 0x41c1fe4061823e 0x1e943a48080810b) (w 0x142408f8061010a 0x111c16680fe80c3 0x2a640c687090d52 0x59c2b089c70e8e)) (q (w 0xdc27080818eda 0x1a0432a80c481ff 0x94426e82fb087e 0x186c05084e50906) (w 0x231444587e510ae 0x187c31086230c4a 0x257a062c5610eee 0x25dc0bf85d7038a))))))) (q (q (q (q (q (q (w 0x15840628a0f139e 0x13843bb8745058a 0x81a062c50908b6 0x26422384d308e6) (w 0x130c46380d1026e 0x3a442789b10eb2 0x88414182c50ac2 0x3fc2848085018a)) (q (w 0xc01b806100be 0x111c243860a80bf 0x1d6446380990b2a 0xb1407489b1118a) (w 0x2dbc40b861f0442 0x1e943a481850ee2 0xde01b80ff00be 0xed4285828b01e1))) (q (q (w 0x209c25d80410d76 0x5c41c805f89c2 0x1863a3878900fe 0x1e1403089c70081) (w 0xc27083d702a6 0x197a030c747006e 0x2d0c2dc804109ce 0x7fc0fe86a90bf2)) (q (w 0x14bc54c84bb0136 0x10fc028824907fa 0x138403f8017018b 0xc1eb815300c2) (w 0x2ec05e4061806e 0xc1eb815300c2 0xca40bd4061806e 0x284450b865309ba)))) (q (q (q (w 0x1b5c14586610906 0x209c28d88e50d46 0x1e943a4843f058a 0x16ca05ec45b0177) (w 0xf3c198837703a2 0x1ff42bf82ad04e2 0x15a443d87e510ae 0x187c31186250abe)) (q (w 0xb14270897710e6 0x1fc00b40e9887e 0x54c0748b6f017a 0x1e0c3d2800307ae) (w 0xc008803700c2 0x1adc2794037824a 0x121c2b08a991162 0x54a030c2f305ee))) (q (q (w 0x1fe26689d50e56 0x1fa05ec7850319 0xc1898133006e 0x1fe23b829d08ee) (w 0x5342dc871f0205 0x139406580d111be 0x2e14042805300a2 0x17e454c867109c2)) (q (w 0x1a7400b87f90976 0x13bc33286e103f6 0x275439340c38186 0xaf457d40e985fe) (w 0x31c09186650db6 0x264c2ca40f180a6 0x1a340af8bc3079e 0x3c410384dd0b8a))))) (q (q (q (q (w 0x39c22d84e1014a 0x1aa402985610f12 0x3c60a386a11532 0x3c43c286771329) (w 0x1aa450784e501ca 0x158454c862710ae 0x13843c184bb11ca 0x10b43b540e5899a)) (q (w 0x13e40c380c708de 0x58a078c4cd01e6 0x16e40bb800d00aa 0x12ac46f80d11066) (w 0x1384042805300a2 0x15625d85f904b6 0x139c22a800d0911 0x1e04508822501da))) (q (q (w 0xb143518a0f0bda 0x1e943a487ab033e 0x15654c861f00aa 0x1fc02a80f1002d) (w 0x13e2042c0370006 0x21402a80170642 0x1fc06180e5099a 0xc0748003006e)) (q (w 0x15603f8037099a 0x175a03fc3b70209 0xb1c3bb8745051e 0x15844f28977141e) (w 0x134417c8308810b 0x4081865509ae 0x16e40a6800d01a2 0x14425588df07fa)))) (q (q (q (w 0x187c272807f010a 0x1a8454c86b70ce2 0x106425d85f9028e 0x61409480810d46) (w 0x187c001845b09c2 0x601b80551532 0x31441383b70109 0x1a8c54c86b70c3e)) (q (w 0x54c0c28129017a 0x15454c861f0002 0x136a000c03709c2 0x202ac483038a) (w 0x110c28f4001824a 0x20605084e50922 0x600080110005 0x46a042c9eb04a1))) (q (q (w 0x187c06582c304be 0x122c36b40bd9532 0x19ea061c71509de 0x2e0c1ab88a10066) (w 0x29423b87c9004e 0x172412181210112 0xce3c1845b10d2 0x514087805f002d)) (q (w 0x1e1402380530492 0x4061803302a6 0x1e0c3a387890006 0x29406f82428067) (w 0x40454d824b0532 0xe4408404787d2 0x247c14680890872 0x11dc099848d091e)))))) (q (q (q (q (q (w 0x1bba01cc3e912a2 0x32c1488243014a 0x13bc0298709018e 0x14e01980010006) (w 0x29743b480f31539 0xcc01b80530f56 0x11dc5bd835680a7 0x90c0908671014a)) (q (w 0x5c01c80df1532 0x40018053008e 0x11e0a280168073 0x402029c2c50a35) (w 0x31405d405f81d6 0x116c270805f002e 0x54c01980010006 0x20ea019c1250072))) (q (q (w 0x2040bb86050412 0x70442b85a50bae 0x23940a3807f059a 0x1d1c3c481670a36) (w 0x10201cc76d0f06 0x271c01c81530f0a 0xcc27087470f06 0x14a01cc1dd0002)) (q (w 0xaa2020c06b0506 0x81c3a2828f096a 0x26c1628977141e 0x9241da809d012e) (w 0x1aa40c281291686 0x1cac4138a990c3e 0xdc0a9843f0066 0xc01c80418082)))) (q (q (q (w 0x54a01cc0330002 0x22406380538486 0x271c25583fd07e2 0x5c02087830eda) (w 0xcc00080030072 0xce25e85588003 0x2742000c1250001 0x201cc53f018e)) (q (w 0xe2000c0030022 0x209c0a94003887e 0x271c1c080f88073 0x1584040801f0eda) (w 0x1e243a3878d0f06 0x454c86a90ce2 0x17e23c858a8083 0x1a8c2c680550b15))) (q (q (w 0x13942b080a1058a 0x2a6435b86710a12 0xa3c243847880ab 0x1a8c507858d0b16) (w 0x1d2440b82c512ee 0x1adc30f850900aa 0x13ca020c0411532 0x20f42218055888e)) (q (w 0x2a6435b847d1336 0x91c27f852480ff 0x149c223833b0af6 0x14740c6876d138e) (w 0x1fc3c38367003e 0x1e243a3878d0ac2 0x1aa430f85090996 0x1d341aa40bb9532))))) (q (q (q (q (w 0x12641478487038a 0x25dc50786d70b16 0x187c2b082c50d46 0xb2a061ca990d6e) (w 0x30c1b3851d0a4e 0x1adc28484cb0176 0x10602080011532 0x1d2c294810b0779)) (q (w 0x13740408369048e 0x180c30285ff0c62 0x75c3a540bb8c02 0xb3c292844309b2) (w 0xcec1d1818d0af6 0x2ec113825b0506 0x283c195854f00f6 0x1aa448986a1120e))) (q (q (w 0x51c274862710ae 0x158427b862b1532 0x1e3c3c6841d0976 0x144a05dc7890e8e) (w 0x17a061c19d0a56 0x1adc243828b051e 0x2a6435186d70e12 0xc0202fc753058a)) (q (w 0x1dec3bb87450656 0xa2c14782c70a22 0x244c24384830506 0x1c2402f86a90d6e) (w 0xb1454c81470dae 0x10405d801f0ac2 0x5423740418002 0x18ac2a783cf053e)))) (q (q (q (w 0x31c0a386a10ac2 0x117c02a8356802b 0x17e0aa883a80ab 0x14e044809d00a5) (w 0x32205dc001003d 0x1fc050869b0ae2 0x19c407e883d1336 0xa0c0b381470b4a)) (q (w 0x27943c387470f12 0x142454c861f14be 0x187c52f89e50f1a 0xf6c36d40c59532) (w 0x1d1c3c4899b0216 0x279406289610f0e 0x2a6430f8a5f02ce 0x1d1c07e8786818b))) (q (q (w 0x1e04147811c8197 0xb14351897713ca 0x283c28483fd0196 0x31429f8a990c3e) (w 0xeaa065c0010176 0xdcc03e835d147a 0x1e1c3b6808f0df2 0x346044801d0632)) (q (w 0xa443a280730145 0xb144bb89e50c2a 0x1c065818501a2 0x31429f8113007e) (w 0x2a6427b861f0b52 0x10400084190176 0x31616786e08147 0x2bd44df815d09e9))))))))) (q (q (q (q (q (q (q (q (w 0x1e343b689c70c86 0x21a065c0410002 0x14fc30a8781012e 0x27941478a5f0eee) (w 0x32c16286a312ee 0x16a42d28a0f0176 0x2a6427b81470c3e 0x28e02080a302a6)) (q (w 0x34634d898b04cd 0xfdc27a805f0b35 0x17e06980d10132 0x11f441e84390041) (w 0xcec167805f0043 0x1e1c3b689c7141e 0x16943c487470f1a 0x454c861f028e))) (q (q (w 0x297a02fc0410176 0x1343ba40d193ca 0x4e403980070a2e 0x18540898a5704be) (w 0x2b406885410a7e 0x17c16289771656 0x4a427b85a90832 0x2ec0518a990c3e)) (q (w 0x17e50780ca809b 0x344321841b0ee9 0x1694026815300be 0x13dc0a3861f0b52) (w 0xda2026c0bb1532 0x283c26f8493142e 0x162a02fca990c3e 0x141a051c4d709aa)))) (q (q (q (w 0x39c25b848900ee 0x2243b68747092e 0x132417780f50f06 0x1d8c121812106fe) (w 0x13422d800107d2 0x31c05d89c70082 0x1dc34d898a815b 0x1c2425b85a5059e)) (q (w 0x2b40a9809d028e 0x1e343a387890082 0x2ec4e3876d0002 0x1c52065c53f015b) (w 0xd8428c8809091e 0x1f3437c8439014e 0x13240658089011e 0x13402080010ec6))) (q (q (w 0x32e05d89c70eda 0x2b4065896302a5 0x2c2a056c0bb0eda 0x1d8c05e84c9021a) (w 0x2f6162870900d6 0xf3c10383290621 0x11dc087846f08fe 0x221c138882713a2)) (q (w 0x187c06389e50e8a 0x13dc33085a90ce2 0x54c54c86b70146 0x2ec05682c5017a) (w 0x60008041009a 0x14fc1458073010d 0x412f86150f02 0x1c240bf86b70146))))) (q (q (q (q (w 0x2b416286a31532 0x243c03e40018082 0x4940004041814e 0x17e42dc850a8003) (w 0x21e25684f2809b 0x5ca056c7ff002d 0x29c218843507c6 0x153c1fc83dc8177)) (q (w 0x843df40bd8aa6 0x34601087a28197 0x9ac134823d09e9 0x17ba06fc1590096) (w 0x1d9437d81bb08da 0x39604a8099021e 0xc64053801b0081 0x37c08a401b80fa))) (q (q (w 0x10641086110222 0x202203ec56100fd 0x37e416835b0712 0x23ba02ac44300a9) (w 0x11ac23883cf1376 0x1a041cd40e786da 0x10c26e8393061a 0x1394413843f04e2)) (q (w 0x5a021c4f710ae 0x6cc00b40e9836e 0x3b60b5801681d7 0x5a02dc05b002d) (w 0x228c00b40f1916e 0x3d6480801681e7 0x5a07cc1dd0ea9 0x7740b640fd8efe)))) (q (q (q (w 0x40e0ee8a3481ff 0x5a082ca95002d 0x214400b41078be6 0x43653b80168217) (w 0x5a08dc8b9002d 0x115c00b411d84ea 0x4860e68016823f 0x5a091c30f002d)) (q (w 0x59400b412995aa 0x1760ee805c8267 0x5a09bc1c3002d 0x83c00b41459476) (w 0x5562a680168297 0x5a080c101002d 0x6a400b415d830e 0x2fe05f801682bf))) (q (q (w 0x54a00bc069002d 0x231c10980698026 0x58616287370452 0x136a05cc0010171) (w 0x7142b484fd06f2 0x126420786450302 0x1a421f82c505c6 0x4439b82290c7e)) (q (w 0x1cbc400873d0a12 0xe642a341658002 0xfe405983b10962 0x10fc51b84fb0972) (w 0x198403481fb16d6 0x13dc38482e30d52 0xb140b287331532 0x96c397873d1002)))))) (q (q (q (q (q (w 0xdcc00d40b38002 0xb3c0fe82e28037 0x2e612d80b882cb 0x58201ec43f0079) (w 0x11dc07341618ac2 0xb1430f88c7118a 0x20042b0816113ca 0x12ba073c22104b6)) (q (w 0x39c0348161887e 0xdc397825b1002 0x2cc01b86cd0166 0x27c0ab8268806f) (w 0xce10b80328167 0x39e0cd81fd1049 0x9a416681ff130d 0x187c172863904ca))) (q (q (w 0x5ae25d86111532 0x67406180330bd9 0x15f42af856b0bae 0x2dac21f8183095e) (w 0x241c54c86a9025a 0x1ce422e806909d2 0xf34400873f0e52 0x2a6430f800104b6)) (q (w 0x1b2a019c0b9006e 0xa140a886450306 0x18f4196817a8187 0x4b60fe8a170b62) (w 0x2e20b6c6c108a5 0x2cc10c4171879a 0xb140fe81ff0146 0xa0c0b8819f04ba)))) (q (q (q (w 0x16ac3088a990d6e 0x1a1401980690976 0x1cb2019c0b9006e 0xde0008033003e) (w 0x1cb2059c15f0245 0x2ca05cc0330002 0x2ce08d81170052 0x46e05c8145006d)) (q (w 0xc5c083854301e5 0x46c266810b1462 0x3ce05c803701da 0x2cc03182930151) (w 0x3cc00b810100b6 0x1cda00bc0370172 0x16441e805b8022 0x1d72031c001006e))) (q (q (w 0x8a42b082c50942 0xf1c00880590e6e 0x18c034872f101e 0x401b86cd00b3) (w 0x402c803680c7 0xa3c0ff845c80b3 0x604120852b0fc6 0x4439b82290932)) (q (w 0x17b452b807700b2 0x1cbc0cf8739058a 0x18c39f8a990c3e 0x5e0008033002e) (w 0x285a02cc2c50105 0xb1430d806389ba 0x1cb2041c6a3141e 0x2a60198001008e))))) (q (q (q (q (w 0x187c35b84e50105 0x2a427b8a9910ae 0x1ccc39c87290e5e 0x20e0008037002e) (w 0x1ce4397803300b1 0x33c023819f0002 0x1cb401b872f0106 0xc0202cc0330002)) (q (w 0xa3c16084470886 0x41408340838516 0x1cb407680a5017e 0x1ccc1db80390066) (w 0x402c86d3002e 0x25dc3974039806e 0x401c8a510a1e 0x53404186e08073))) (q (q (w 0x1ce439485c10c72 0x2954399872f076e 0x1b4c01c8201002e 0x203a01cc00100b2) (w 0x43968037008e 0x29ba023c0390066 0x1a14266819f110a 0x52009c013002e)) (q (w 0x149c0df89c3097a 0x1842c5822906aa 0x4c28485610cca 0x584170828b051e) (w 0x1a439c87290e5e 0x12ec2d58a990d6e 0xb740b040138002 0x1f8a009c0690026)))) (q (q (q (w 0x90403b81fd03fe 0x5634a8a57027a 0xb7c47f817d0d95 0x191400a82c1057e) (w 0x67c25d85f90972 0x17a403b846c802b 0x27c434a8a57009e 0xb8416e828f106a)) (q (w 0x4c067819f002a 0x1ca43978033087e 0x17e427080690e72 0x5c00087330976) (w 0x601b80470072 0x1c62009c0a10161 0xa6c00040159006 0xce0aa8000802f))) (q (q (w 0x201bcaf70001 0x3ac000403981fa 0x13e1168000808f 0x202cc2310001) (w 0x6bc000406185a6 0x2a60dc80008107 0x2059c0e30001 0x37400040b981c2)) (q (w 0x3761598000817f 0x2070c2b70001 0xad400040e38572 0x3ce15d800081d7) (w 0x8aa07ec0170349 0x5c1134101802e 0x41e00b81a0820b 0x206dc01701b5))))))) (q (q (q (q (q (q (w 0x6b4000410b8466 0x48e16a80008237 0x2078c0f10001 0x3e4000413d8ca2) (w 0x5164dc800081f3 0x2017c02f0001 0x232c00041559546 0x5c60fa800082bf)) (q (w 0x20b9c7ad0001 0x176c00041778f72 0x5f611c800082f7 0x20bfc7d30001) (w 0x5c587410d821a 0x60e44180008303 0x20c2cb6d0001 0xd400041878866))) (q (q (w 0x6365cc8000806b 0x20c7c2b10001 0x25d400041918606 0x6600c8000833b) (w 0x2090c1210001 0x62400041338266 0x67e11b80008313 0x20d0c0170b39)) (q (w 0x272c00041a3965a 0x4de09b8000834b 0x4220d4c1cf0001 0x28640004109802e) (w 0x6b619280008357 0x20d7c01707e1 0x5c07240018d2e 0x6ce00b898a81cb)))) (q (q (q (w 0x5aa020c0170081 0x3d408b4017802e 0x1d4288855281eb 0x3d20b5c09500e6) (w 0x2222017c1ab005e 0x287207ac153087e 0x23cc09041b78a22 0x37606e80f3057a)) (q (w 0x48602380b3033d 0x5141e7894701e9 0xd2401980ad004e 0x48406e80590296) (w 0x4744074059808e 0x16406ecb79178a 0x11c0ae81c680b3 0x5c448e80ea81eb))) (q (q (w 0x3d40fd8029124e 0x166059805901ba 0x1dec3ba818b0ee1 0x3d60b3872c81bb) (w 0x12ec14186270339 0x189c2ba8034823b 0x1dd425d883d00fe 0x3a4284811d0eee)) (q (w 0xa1c407411d80b2 0xd2074c0e9023a 0x12ec31380470506 0x47610b80ea806b) (w 0x12fc04083a30d81 0x1eec3df87c10676 0x189c3ba87a30e9a 0x1a2454c86710976))))) (q (q (q (q (w 0x17c408341218a6e 0x3740408499037a 0x1ddc3be87710ac2 0x2a643388121006a) (w 0xcc02c85370d26 0x10fc1ef40dd81d2 0x139441e80f71292 0x1dd43b8835310aa)) (q (w 0x19c401a87770efa 0x21540d340359532 0x19435d8271093a 0x1cdc11487330b02) (w 0x19ac06e80350e72 0x16454c84f70ce2 0x197201ac0e90066 0x192c09b830d0966))) (q (q (w 0x225c334880f049a 0xd4034896d0d0a 0x7c02c80e90066 0xd64008a628067) (w 0x14fa02cc0bf1789 0x13dc2d48113000e 0x1962398080800f 0x2cac049848102dd)) (q (w 0x95c1c680b509f6 0x1a7c0a980ab079e 0xa5c056847508e2 0x2b6438833a8157) (w 0x1df43b8866d0ee9 0x9c0558555015a 0xc9c0a7828701e2 0x48c0e382ab178a)))) (q (q (q (w 0x52c10b803f03b2 0x3cc01782bd022e 0x11c08f80e10356 0x64c013c0330072) (w 0xbc0fd84a2805f 0x16401380bf064e 0x43419e4027804e 0x71c09980290252)) (q (w 0xcc01380ed008e 0x99406b84b6804f 0x44a014c1470b4a 0x38a017c48901ca) (w 0x12a409f4033842e 0x9f413240398f7e 0x65c01940478436 0x16a42dc802e8067))) (q (q (w 0xbe29b85a709ee 0x13b4269813b00bd 0x25400e830709d6 0x56429b86890112) (w 0xa0c134804b007e 0x16940ac8509005e 0x9a200ec027028e 0x11c0b38a1107ee)) (q (w 0x16945b787a50e92 0x2bd202cc051028e 0x16400e81530506 0xbc0ac81470b4a) (w 0x5b200ec0270a12 0x5d433f40ab866a 0x2bc42b082830676 0x1aa400e87510f8a)))))) (q (q (q (q (q (w 0x132c0d18a990c3e 0x15ec055857c803b 0xa0c30f86a90676 0x169408e883a8157) (w 0x5643848147057a 0x9c00e873d1002 0x2b63bb84ce803b 0x2b405ac0fd03d9)) (q (w 0x1c40fe8a110bd6 0x14242448113009a 0x16a425d87770e8a 0x2b629b85a709ee) (w 0x1dd41d5834b01ed 0x21bc02f8343078e 0x283c056803f0096 0x2a64290861f0db2))) (q (q (w 0x1d143bb877b0e5a 0x4fa00ec027003a 0x296c23683a309a6 0x5ac04c819b097e) (w 0x12242dc8765005e 0x1a8429b86890b4e 0x51c2d28159008e 0x376269857a81af)) (q (w 0x1aa40b5828300be 0x15840a386a11532 0x99409c80d70096 0x51c2d2828304d2) (w 0x7fc05540d782b2 0x1d443e2856102ce 0x35e0138a9901ae 0x1454004852b0009)))) (q (q (q (w 0x200413440058eca 0x88c0028469001e 0xe8c474854f008e 0x158439f88ad02b2) (w 0x35c39487390e7a 0x1a842d285370d12 0x260138005828e 0x19942c5837d0c15)) (q (w 0x11e03d8109047e 0x11c0ad800f0635 0x13dc2d484890226 0x51c350854f0d6e) (w 0x1aa429b86890656 0x81c332400f9532 0x12c0848473047e 0x153c195807b001e))) (q (q (w 0x6dc28885610efa 0x1d143bb877b0e5a 0x1aa434486a10012 0x7454c8537028e) (w 0xf1c095401d804e 0xd0c023c3ad0762 0xa0c134407b807e 0x1a44b6809d02b2)) (q (w 0x225c01381470b4a 0x20040b040d7803a 0x7600e80d700d2 0x1b2a06bc1970355) (w 0x24a429b40e182b2 0x4441a1803881c7 0x98401f82cf0f52 0x4d42d4815702a2))))) (q (q (q (q (w 0x13dc36580e30dc2 0x1d4400e823b004e 0x2f201cc73d0f8a 0x44c04a82630952) (w 0x55c0f184890d72 0x1a8427b85a90c7a 0xfdc0d840bd828e 0x169405e81ed09be)) (q (w 0x130429b81470b4e 0xe450b8a110bbe 0x142400e823b004e 0x35c39e87c50ea2) (w 0x2540d84039803a 0xc1c03d8058817b 0x7f405e895d09da 0x12c022816703fe))) (q (q (w 0x142400e823b005e 0x1a2427b885702b2 0xe40a385a50a6e 0x35c070402f804e) (w 0x20ec030811c817b 0x56400e802f006a 0x51c2d28a990c3e 0x1dd2017c0270072)) (q (w 0xfc437807d0686 0x1ddc284823b015a 0x1dec00e80270e5a 0x26004802f805e) (w 0xeac1a583c30355 0xfc437893d078e 0x1df439685370d26 0x6dc2b0800e806b)))) (q (q (q (w 0x1d140a386a1006a 0x1444396877b0eee 0x9c01780090efa 0x2f444b4009803a) (w 0x74004896d004e 0x1a41708160801f 0x2602004c00f0012 0x1734445847d00aa)) (q (w 0x23ba007c5cb0ce2 0x2aa00ec0090996 0x74002402f8ac2 0x1d1402f4005804e) (w 0x1c089816b0eee 0x1a84002872d0a7e 0x31c25d81471042 0x160138009003a))) (q (q (w 0x208429f86430815 0x78c0b340078976 0x78c134400980b2 0xd613081ea803b) (w 0xe61b680a90a45 0x83402ac6110039 0xba02cc2830976 0x1aa4141856101ba)) (q (w 0x17e401a85b903fe 0x9c24484bb1532 0x7fc017403589c2 0x11c458f85d8805f) (w 0x2ec17e836104de 0xd601a800480c3 0x1ce4394802f01e9 0x9c01a802f9532)))))))) (q (q (q (q (q (q (w 0x9a03ec00509c2 0x9c017807d0012 0x2552004c00509c2 0x7b203eca1104fa) (w 0xac02c40ad88d2 0xfc0028009004e 0x54c21f800a80b3 0x124c03e84a28017)) (q (w 0x10941ea874d0302 0xc1c2a48153105e 0x43c03d834300b2 0x215c31386a1018e) (w 0x12ec0a380070cc2 0xfc002800909ee 0x9c01a80450096 0x54c04e800a800f))) (q (q (w 0x1c26681030022 0xbc01380050012 0x1e00284e1004e 0x189c09a8a0f05d9) (w 0x2e04080098976 0x215c39687770e8a 0x1c013877109ee 0x209c0428270805f)) (q (w 0x1aa42b08153110e 0xbc1e28a990ce2 0x142708007024e 0x12ec17a84aa800b) (w 0x20c08b400780a2 0x9e4079815f02d2 0x283c012402f84e6 0xd636080b0804b)))) (q (q (q (w 0x1c22022c2ed0101 0x215c05080c1006a 0x3041e0403589ee 0x4e00981fd03fe) (w 0x2b202cc61f0ce2 0x7fc50885e302c6 0x16541e781b480f7 0x285a03ec02f042e)) (q (w 0x18a042c5b908da 0x15ec16d86650146 0x13dc42b84e51102 0x283c54c86b70d52) (w 0x1c2b084bb0c4e 0x138425d85f90b72 0x1e0138051000a 0x5f413b84f10345))) (q (q (w 0x231c21c827b086a 0x18e2b382cd1016 0x28623e848b01b5 0x4c42238443010d) (w 0x222c3f282db0afa 0x21e2e685cf01aa 0x1e403b86a10b29 0x444025805f028e)) (q (w 0x7f40ff8087022a 0x15f40528b7a8147 0x188c46287e500fa 0xe2056c2e90c3e) (w 0x1bf405280bb0a62 0xe62b080ad0522 0x2b619382bd0001 0x10fc1cb85fd05ce))))) (q (q (q (q (w 0x2172058c0390f42 0x1e8c06680ad815a 0x142405180c70162 0x13843d287490ac2) (w 0x2cc05840bb804e 0x2ec088800f0f46 0x1e9427080270146 0x142400385610e92)) (q (w 0x1845bd400f800a 0x60c5c240618afa 0x9ec16d817d0c36 0x231435486b700c2) (w 0x80436f856100fa 0x2e144024061804e 0x2b8c0418183068e 0x10fc37e8195034a))) (q (q (w 0x1bf203ec0890122 0x2340be8117052a 0x285c19384a90306 0x279c3d18063019a) (w 0x54c0178061009e 0x1d243d280c700fa 0x9c10086df0112 0x1cc03a8594805f)) (q (w 0x12c0a3805f0d42 0x7fc043802f0226 0x1e94270802703fa 0xbe28485610e92) (w 0x201cc0b30071 0xc9c13d817d0246 0x1e8421f85fd101a 0x2b2000c5610072)))) (q (q (q (w 0xbc00087a310be 0x1c2b0800f0112 0x1dc2ca4001800a 0x1224025805f00f2) (w 0x3e0a386a10a7e 0x2840f6850d048d 0x1ec082800d0a9e 0x51c350810f00e2)) (q (w 0x28442ff8a170b86 0x1cc03a8968801b 0x3426f8112805f 0x36007802f142e) (w 0x66401cc04b00bd 0x36007802f001a 0x189c2fc8821141e 0x9c00087ab0976))) (q (q (w 0x1d243d284e104b6 0x600280070ac2 0x284426785eb0169 0x17e42dc850b03fa) (w 0x14000801e800f 0xbe2d180808003 0x11639c87290089 0x18e4167828f005d)) (q (w 0x189c50780450dc2 0x1ca427b84bb10ae 0x401387330e72 0xbe1b5818c8003) (w 0x9c0078089015d 0x4ec4d6404f87a6 0x2d0c02780618272 0x2a6435483c50872)))))) (q (q (w 0x662027c1470d42 0x25c04d805f010a 0x189c50785f9001e 0x1524030800f8976) (w 0x1a8402781530022 0x2272027c027028e 0xf1421c8a990d52 0x1334031c9ed09f6)) (q (w 0x343db4075809e 0x17e427b85a9001e 0x158425d8627141e 0x51c35080610a92) (w 0x96c01380750022 0x4002804f09c2 0x6c005003e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,13825368096),(1,986336149297684502),(2,12214755360),(3,71946615462322431854935268347443560462),(4,1012689961949938155448210554911),(5,871564797471404804109710393375),(6,7717781535),(8,1794255),(9,7140200492336590929236965915361305),(10,927827291051507744),(11,2312442299751138332531257260654624),(12,12281856078),(13,7933032308978427805810),(14,93693817303194937204064271),(15,1884343),(16,968323949811458074),(17,409845160357314579),(18,53171148297676898308571249285668233222),(19,46),(20,8486186851839771033647),(21,1040449725315358862),(22,1058472920454709362),(23,15772434639),(24,1058472920119418994),(25,103364428193835),(26,30226060274109751595630617),(27,15772467419),(28,30224879637448639662669839),(30,34760380900121621876555808),(32,1072090532207275337998464704534),(33,282282671412495580549855133728),(34,106388386945865135295823902),(35,106393515838857488785211408),(36,264946977058585738679398121486),(38,130869909538296972857040910),(41,8080367521303252688919),(42,130868286256344784326279183),(44,1020092818431449978114901540889),(45,13892272158),(46,116562259468335),(47,247602213989979256116591321094),(49,1040455773166624883),(50,106389161830705173692039174),(52,704545),(53,986406528108871734),(54,435608955238972847604334823373357428449302),(55,168777316712454),(61,3367558182780851576965540416536485095205355526),(63,522475837602881568),(64,1837662168725184544),(65,15772000427),(73,117659959230487),(83,119311441690777),(84,1925291),(85,1020097654983508352001684815904),(92,14698127515),(95,1286299),(97,396347006932828201),(98,3221594144),(100,2109618211271182804669458450497568),(101,69521278376587312035520538),(103,127001244287006),(104,65894390196733391468224538),(108,481935193209561105),(111,8523382168583600185458),(113,26391433527310),(114,262474420197709230964178378775),(115,11142315362309238022189),(117,12617924762),(119,118211728761030),(122,100058779615262),(124,8486331036854419079215),(125,15532671977602480005158),(127,1040455772025569327),(128,1378164161628233746),(133,12282388594),(137,1288047087694594062),(139,12081004712),(141,1417387),(150,31240868783359909914327059339065503328946188836898),(154,6714970653592272502815),(158,100616455241842),(163,420),(164,48384350765078),(166,43435876941838),(169,1753174),(170,120960977617053),(178,3758481453),(179,3691380768),(182,31738066351074601834184738),(184,100617327837352),(185,134155586691186),(187,101167352037490),(188,15772278989),(189,1053943480156758130),(191,124257230577778),(194,103915124400158),(195,12617965682),(196,100615649935474),(198,15772434634),(199,986388935117963421),(200,12684951709),(202,1040432130579177617),(208,282280554021248159845097685010),(209,15772434605),(212,100616924930162),(214,100616723734642),(215,34457595844717575797997599),(217,282280554353289553171869614098),(228,124523049178988697696329757),(271,522468140215894048),(276,14630494238),(320,3691380761),(341,1062978720179241074),(369,4026990640),(376,995413729242972310),(392,1540279456911474758),(394,963870381989871648),(413,175925887426592),(431,1040453024588947570),(442,16617195842202879167547792129278599191),(463,391843957598060575),(464,12322780866295170981919),(482,127008090284239),(489,1058472920723677391),(492,124259512541298),(498,118211795902578),(500,120410953375858),(506,963870381922762784),(509,124258908258418),(510,355810211233259546),(516,109411771653782901061181479),(519,6107619408),(544,963870386016690230),(580,17594266599438),(588,7785373756),(589,70730241089731879131857010),(596,14942272545964605792262),(597,355810211233259542),(599,7718240312),(604,7785349176),(605,432),(611,129208120270962),(612,15705358563),(614,15705333875),(622,222657816272968),(626,193519348686880),(628,416),(635,428),(656,3689560502618242146321),(667,424),(671,17594266632214),(682,100059584921630),(722,3449143),(723,3481903),(724,3514655),(731,896303953507817708089764036648),(732,166029410197518),(739,1396146124410445865),(741,3383583),(764,3547439),(776,3547447),(787,3547457),(796,3758489632),(802,6980042808),(816,3514711),(820,14630469665),(834,15704342561),(861,6174736416),(870,129208119345182),(875,50581561671711),(900,4026990624),(998,986407080079573106),(1018,193519885221917),(1022,1099007517198532722),(1024,12214280222),(1025,5905842205),(1027,30789479956497),(1031,1179681),(1032,10551893420373096783894),(1033,1058466873409683663),(1040,3547423),(1053,170427993702438),(1054,6107627552),(1055,1058473471284396146),(1060,25841274978329),(1067,3514721),(1069,3481935),(1079,927841582420713487),(1082,100615783858237),(1083,3449175),(1088,31738066224962816346284066),(1091,117659958714422),(1093,3416445),(1112,6174728272),(1120,287),(1121,792727553399988360),(1155,3416427),(1170,8043600154838469697559),(1202,1040449725517127830),(1206,12214255649),(1215,526977238139502632),(1229,6107562016),(1239,6107168793),(1267,119860592615502),(1273,127008023118031),(1280,118211393167510),(1284,927841588997636144),(1287,21475270688),(1291,14905419600110645796898),(1320,10201014302),(1328,129207784284330),(1332,129206509478086),(1349,96722773211589328304013344),(1356,413),(1373,968375087236792473),(1378,124806650757288),(1405,8117414155484147163281),(1414,6107619360),(1426,8195034411022887072626795648139296),(1429,12215058489),(1463,113261912113209),(1466,539769061058762446553242501160),(1468,1245217),(1506,1277985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2561602 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x8a40538a51043d 0xf141e98a690872 0x2c3402d400f863e 0x342b0800f0e6a) (w 0x3e002801f0002 0x3c26680630001 0x4401e8736801f 0xe44270800f0e6a)) (q (w 0x7c00687390002 0x160928001800a 0x63c075811b02e1 0x2de405c81950322) (w 0x2004257400d978a 0x1cdc2b08498801f 0x12bc40082dd001a 0x203c0028069087e))) (q (q (w 0x7c007400d8002 0x4034800d087e 0x31c0c44001800a 0x9c40881130112) (w 0x9c02880010032 0x2304002c0010032 0x1ddc00986f6801b 0x4e02084ba801f)) (q (w 0x45a00fc1fd002d 0x2a40b4825914c2 0x5cc0bf8177030e 0x6b201ec001098e) (w 0xb640f6804f832e 0x61c0a18141029e 0x9c00080f902ee 0x282409a802680b7)))) (q (q (q (w 0x264381806480c3 0x1c42dc800f011e 0x12ac42b86270bf2 0x14427b84bb07fa) (w 0x78c244400f804e 0x1bf43b8808f002e 0x2cac00787a50e92 0x9c000806103fa)) (q (w 0x164140400f96f2 0x1cb439c87291532 0x2de400786f10e66 0x31401a400f804e) (w 0x1ce4378884900b2 0x2a642d480050e52 0x400c802709ee 0xb8a007cb79001e))) (q (q (w 0x394010403582da 0x16604786f30e0e 0x11a030c011001d 0xf9422c403f807e) (w 0x122404489651402 0x2a644038671007e 0x401383c5063e 0x16ec410806c807f)) (q (w 0x1ddc37b84410c3e 0x6bc54c84bb0e8a 0x18401f81530126 0xe4400c8b2b004e) (w 0x102201fc001001e 0x241c00b858312fe 0x2a6427481fd0156 0x33c07a85551092))))) (q (q (q (q (w 0x1ca439c86f10e5a 0x2cac01384e1007e 0x400783910032 0x18e402a8488802f) (w 0xe201fc0270976 0x1ddc3ba84890046 0x9c030803f0e8a 0x3c1c880191656)) (q (w 0xbc440940238002 0x1a023c08907d2 0x17c25d8709059a 0x1bdc3bd808d0116) (w 0x249402c87450eee 0x9c2848023008e 0xe4400c80171656 0x1dd2011c001001e))) (q (q (w 0x78c13486f7135e 0x184401386390912 0x41c880190976 0x1c0c37981b2808f) (w 0x9c04780950052 0x26bc37b40298002 0x7fc02389250052 0xf6431c870903fa)) (q (w 0x2cac01380230992 0x3c1c88019002e 0x1e402f40238002 0x122429f81490096) (w 0xe7c3a287770882 0x9c01181530126 0x3c1c880191656 0x7c07a40238002)))) (q (q (q (w 0x401387390e52 0x1cf40ac801f8e5a 0x5c011872d0053 0xe4400c80271656) (w 0x3e5bc8001001e 0x12ec25580410f51 0x9a00bc0270002 0x632009c0010026)) (q (w 0xdc00084c706da 0xde1fa87748047 0x222c1d089e70b11 0x9ac306860910b6) (w 0x149c282883f029e 0xd2c2af8117042e 0x1ff401883fb0556 0xc1c21680a9031a))) (q (q (w 0x9c016808901fe 0xb600084c70346 0x2742558b0d0f45 0x8c013802d02a6) (w 0x15c40ff80c8805b 0x20f409a814d0aea 0x1dc4437899b00fe 0xb43a287770eea)) (q (w 0xbc0118509004e 0x1ea2016c001098e 0x2e3e287510016 0x20ec26981390365) (w 0x2c017c15901f6 0x169404a81fd03fe 0x5c0b3870910ae 0x9c14184f7028e)))))) (q (q (q (q (q (w 0x215c040400b8002 0x1ddc3b884f70012 0x9c00580098e8a 0x5e400d400b805a) (w 0x3c141803f0112 0xe400340178002 0x8425d856b01a6 0x1ddc3ba877b00fe)) (q (w 0x142401380170e8a 0x1e005802d0046 0x2740098b0d0f7d 0x1c0a980370017) (w 0xa2003c023005a 0x1c39688010d9a 0x2a2a003c001004e 0x2b140d480830a66))) (q (q (w 0x9ec14a829302fe 0x172c2d3861f00b6 0x9c00280510ba2 0x401e8019001e) (w 0x1141744005800e 0x187c338856b0aea 0x1cdc54c807f0d76 0x6400287390452)) (q (w 0x40138023000e 0x1e09280058a12 0x9a403981650341 0x169427f856b1076) (w 0x10fc0a386450972 0x1b3439e81591002 0x25b400387290e72 0x140348001004e)))) (q (q (q (w 0x405481ac800f 0x160028bc5000e 0x12245b7801d02cd 0x1e0a385a50956) (w 0x2e421c83fd0029 0x22402987cd018e 0x4e0138001000e 0x4c1e280df014d)) (q (w 0x9a009c00f0002 0x54c04e8011000e 0x1ec02640118026 0x26c04b8a0f0072) (w 0x12ec001861f0b4e 0x1ac0a98a990a6e 0x443a287770efa 0x13840028001004e))) (q (q (w 0x135c1ba8b748023 0x2204322857b0886 0x187c0a684e5141e 0xa0c54c86a90ce2) (w 0x16e40b381ff03fa 0x2c92009c5370b4e 0x1e8c4f387a50952 0x187c2dc81130026)) (q (w 0x26429b85a71532 0x43c068401382ce 0x16a4003801300a2 0x9c27484f71116) (w 0x3ba003c01109c2 0x1c1e2831f089e 0xa0c0d74007801e 0x1c0a98001004e))))) (q (q (q (q (w 0x1b640638afa800f 0x21bc3b880d90092 0x4e23e800f004e 0xac227805d13e5) (w 0x41af8013078a 0xc540138775001e 0x1b5c15e82d10e26 0x1c3be877508fa)) (q (w 0xa003c0050022 0xc2c26e4011813a 0x1341e78a170622 0x1c4c507803902aa) (w 0x198430f809708ee 0xc25d86bb1006 0x1dec44384f71532 0x54c00887450eee))) (q (q (w 0x9c264800107b2 0x1222001c007000a 0x940654011803a 0x187c3e287510f7e) (w 0xbc01340139532 0x26400985a50002 0x7f40ff8011012a 0x54c14181670676)) (q (w 0x169454c861f0016 0x1c0138003028e 0x19c01d801a800f 0x13424481fb0112) (w 0x1c4c069812f0072 0xec40e480570042 0x266c36c8887088e 0x1dd40048521107a)))) (q (q (q (w 0x12ec00387450eee 0x401380031532 0x160c2db4003801e 0x77c0fe89070156) (w 0x13a454c815102b2 0x1ca400f80f50aaa 0x200439680270e72 0xe00180050e7e)) (q (w 0x3c052849b0279 0xb92003c0010216 0x62413d80bf10ea 0x42c00780a51576) (w 0x3400140098002 0x10c027870c8017 0x1cd454c86710fea 0x400c845b000e))) (q (q (w 0x1cd2003c73f0e72 0x20f430f843f0012 0x2c00387371532 0x494001c0050006) (w 0x171c01980c2800f 0x1614458833102da 0x2e409682e3057a 0x1914000802708b6)) (q (w 0x15a40a388770b4a 0x2621f84b90ad6 0x1cc080809f00dd 0x9c0a885c704d2) (w 0x2e0a385a50002 0x103c19888810069 0x1ce45e280090cd2 0x12e42b5800b0c8a))))))) (q (q (q (w 0x1c3948801087e 0xc034802712da 0x9a403981a08013 0x240ac80e71076) (w 0x16942d3856b0016 0x10fc0a385370972 0x1c39487391002 0x1a14034800112da)) (q (w 0x1e00280270006 0x4f40bb80b71185 0x7b4071814f03f6 0x65c0078001004e) (w 0x5ea004c5370b4e 0x2e0078001052a 0x1a006c001030d 0x32002c0050016))) (q (w 0x140048051030a 0x203c0038019035a 0x9c0018119178a 0x2) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  intro h31 h32 h48 h55 h56 h59 h60 h61 h62 h67 h69 h79 h95 h96 h97 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u120 := (R u128 (R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2561602 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u32 Z1190 32),(R u34 Z2135 34),Z3559⟩,⟨(R Z484 u2 2),(R u32 Z1400 32),(R u62 Z2339 62),Z3773⟩,⟨Z720,(R u98 Z1739 98),(R Z2670 u56 56),Z3930⟩,⟨(R u18 Z982 18),(R u98 Z1932 98),(R u62 Z3194 62),Z4051⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),Z1248,(R Z2193 u59 59),Z3615⟩,⟨Z533,Z1455,(R u63 Z2394 63),Z3837⟩,⟨(R u32 Z785 32),(R (R Z1794 u67 67) u97 97),(R Z2749 u119 119),Z3954⟩,⟨(R Z1044 u5 5),(R Z1984 u55 55),Z3327,Z4103⟩⟩,⟨⟨Z305,(R u18 Z1297 18),(R u60 Z2233 60),Z3665⟩,⟨Z614,(R u32 Z1502 32),Z2511,Z3880⟩,⟨(R u82 Z906 82),(R u98 Z1836 98),(R u128 (R u120 Z2903 120) 128),(R Z3978 u79 79)⟩,⟨(R u18 Z1087 18),Z2041,Z3445,Z4128⟩⟩,⟨⟨Z400,Z1349,(R Z2299 u61 61),Z3722⟩,⟨Z654,(R u32 Z1623 32),Z2594,Z3907⟩,⟨Z940,Z1886,(R u62 (R u60 Z2966 60) 62),Z4024⟩,⟨Z1132,Z2089,Z3496,Z1132⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1211,(R u98 Z2151 98),Z3574⟩,⟨Z512,(R u32 Z1406 32),(R u48 Z2344 48),Z3789⟩,⟨Z725,Z1751,Z2700,Z3935⟩,⟨(R u82 Z998 82),(R u98 Z1942 98),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4057⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),Z1259,Z2200,Z3620⟩,⟨(R (R (R Z560 u67 67) u73 73) u79 79),(R (R Z1471 u31 31) u61 61),(R u63 Z2401 63),Z3858⟩,⟨(R u48 Z795 48),(R u34 Z1800 34),(R u62 Z2761 62),(R Z3961 u79 79)⟩,⟨(R u69 Z1052 69),(R Z2006 u111 111),Z3337,Z4108⟩⟩,⟨⟨Z310,(R u18 Z1306 18),(R u48 Z2241 48),Z3682⟩,⟨Z619,(R u62 Z1510 62),(R (R Z2537 u81 81) u97 97),Z3884⟩,⟨(R u82 Z912 82),Z1850,Z2912,Z3993⟩,⟨(R u18 Z1095 18),(R u120 Z2053 120),Z3456,Z4143⟩⟩,⟨⟨Z405,(R (R Z1366 u31 31) u59 59),Z2311,Z3737⟩,⟨Z674,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2616 u55 55) u59 59),Z3912⟩,⟨Z952,(R u69 Z1893 69),(R u62 (R u60 Z2977 60) 62),Z4029⟩,⟨(R (R Z1153 u31 31) u55 55),Z2102,Z3505,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u120 Z1218 120),(R u98 Z2160 98),Z3579⟩,⟨Z519,(R u60 (R u32 Z1413 32) 60),(R (R Z2376 u112 112) u126 126),Z3803⟩,⟨(R Z747 u31 31),Z1765,(R (R Z2721 u55 55) u61 61),Z3943⟩,⟨(R u82 Z1010 82),Z1958,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4062⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z1268,(R (R Z2219 u111 111) u123 123),Z3637⟩,⟨Z588,(R Z1494 u95 95),(R u48 Z2450 48),Z3863⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u34 Z1811 34),(R u120 Z2782 120),(R Z3967 u79 79)⟩,⟨(R u69 Z1059 69),Z2011,Z3382,Z4116⟩⟩,⟨⟨Z320,(R u82 Z1323 82),Z2258,Z3692⟩,⟨Z630,(R u62 (R u32 Z1516 32) 62),(R u34 (R u18 Z2551 18) 34),Z3896⟩,⟨Z922,Z1860,(R (R Z2935 u59 59) u61 61),Z4005⟩,⟨(R u82 Z1109 82),Z2065,Z3464,Z4155⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1389 u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3758⟩,⟨Z701,(R u34 (R u1 Z1669 1) 34),Z2636,(R Z3919 u79 79)⟩,⟨(R (R Z967 u67 67) u81 81),Z1905,(R u60 Z3085 60),Z4038⟩,⟨(R Z1176 u95 95),(R (R Z2116 u73 73) u97 97),Z3525,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1236,Z2170,Z3595⟩,⟨Z529,(R (R Z1446 u96 96) u124 124),(R u63 (R u48 Z2385 48) 63),Z3823⟩,⟨Z777,Z1777,Z2732,Z3949⟩,⟨Z1025,Z1971,Z3321,Z4088⟩⟩,⟨⟨Z287,(R (R Z1286 u73 73) u81 81),Z2223,Z3644⟩,⟨Z600,(R Z1498 u125 125),(R (R u48 Z2459 48) u64 64),Z3874⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1826 98),(R u128 (R u120 Z2899 120) 128),(R Z3973 u79 79)⟩,⟨(R u69 Z1069 69),(R u48 Z2026 48),Z3424,Z4121⟩⟩,⟨⟨Z336,(R u82 Z1332 82),(R (R Z2275 u112 112) u124 124),Z3706⟩,⟨(R Z639 u5 5),(R (R Z1552 u96 96) u126 126),(R u98 (R u82 Z2577 82) 98),Z3901⟩,⟨Z935,(R Z1877 u5 5),(R (R Z2960 u123 123) u125 125),Z4018⟩,⟨(R u82 Z1120 82),Z2080,Z3489,(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1393 u95 95) u123 123),(R u48 Z2330 48),Z3763⟩,⟨Z716,(R u34 Z1726 34),(R (R Z2646 u119 119) u123 123),Z3924⟩,⟨(R u18 Z972 18),(R u34 Z1917 34),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4043⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 Z2125 34),Z3543,(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u32 Z1196 32),(R u34 Z2137 34),Z3560⟩,⟨Z497,(R u60 (R u32 Z1401 32) 60),(R u62 (R u48 Z2341 48) 62),Z3774⟩,⟨Z721,(R u98 Z1742 98),(R u120 Z2679 120),Z3932⟩,⟨(R u18 Z983 18),(R u98 Z1936 98),(R u62 Z3195 62),Z4053⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),Z1251,(R Z2195 u59 59),Z3616⟩,⟨Z536,Z1464,(R u63 Z2396 63),Z3840⟩,⟨(R u48 Z786 48),(R (R Z1795 u67 67) u97 97),(R (R Z2750 u119 119) u125 125),Z3955⟩,⟨(R Z1046 u5 5),Z1985,Z3328,Z4104⟩⟩,⟨⟨Z307,(R u18 Z1299 18),(R u60 (R u48 Z2235 48) 60),Z3668⟩,⟨Z616,(R u32 Z1503 32),Z2512,Z3881⟩,⟨(R u82 Z907 82),(R u98 Z1837 98),(R u120 Z2904 120),Z3981⟩,⟨(R u18 Z1088 18),(R u120 Z2043 120),Z3447,Z4130⟩⟩,⟨⟨Z401,Z1355,(R Z2300 u61 61),Z3724⟩,⟨(R u69 Z664 69),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2597,Z3908⟩,⟨Z941,(R u69 Z1887 69),(R u60 Z2968 60),Z4026⟩,⟨Z1135,Z2091,Z3498,Z1135⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u120 Z1212 120),(R u98 Z2152 98),Z3575⟩,⟨Z513,(R u60 (R u32 Z1407 32) 60),(R u62 (R u48 Z2345 48) 62),Z3794⟩,⟨Z726,Z1754,Z2706,Z3937⟩,⟨(R u82 Z999 82),(R u98 Z1943 98),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4058⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),Z1260,Z2205,Z3632⟩,⟨(R (R (R Z564 u67 67) u73 73) u79 79),(R (R Z1473 u31 31) u61 61),(R u63 Z2402 63),Z3859⟩,⟨(R u48 (R u32 Z796 32) 48),(R u34 Z1801 34),(R u62 Z2762 62),(R Z3963 u79 79)⟩,⟨Z1053,(R (R Z2008 u111 111) u119 119),Z3339,Z4109⟩⟩,⟨⟨Z317,(R u82 Z1316 82),(R u60 (R u48 Z2242 48) 60),Z3684⟩,⟨Z621,(R u32 Z1512 32),(R (R Z2538 u81 81) u97 97),Z3885⟩,⟨(R u82 Z914 82),Z1852,Z2920,Z3995⟩,⟨(R u82 Z1103 82),(R u120 Z2056 120),Z3460,Z4144⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1367 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3739⟩,⟨Z694,(R u34 (R u1 Z1663 1) 34),(R (R Z2619 u55 55) u59 59),Z3913⟩,⟨Z961,(R u69 Z1894 69),(R u62 (R u60 Z2978 60) 62),Z4031⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2112 u73 73) u97 97),Z3517,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨Z184,(R u120 Z1224 120),(R u98 Z2161 98),Z3589⟩,⟨Z522,Z1423,(R (R Z2378 u112 112) u126 126),Z3806⟩,⟨(R Z748 u31 31),Z1766,(R (R Z2722 u55 55) u61 61),Z3944⟩,⟨(R u82 Z1011 82),Z1959,Z3317,Z4079⟩⟩,⟨⟨(R u69 Z275 69),Z1274,(R Z2220 u123 123),Z3639⟩,⟨Z590,(R (R Z1495 u95 95) u125 125),(R u48 Z2453 48),Z3866⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),(R u34 Z1812 34),(R u120 Z2783 120),(R Z3969 u79 79)⟩,⟨(R u69 Z1063 69),(R u48 Z2013 48),Z3385,Z4117⟩⟩,⟨⟨(R Z323 u5 5),(R u82 Z1325 82),(R (R Z2270 u112 112) u124 124),Z3697⟩,⟨Z631,Z1532,(R u34 (R u18 Z2557 18) 34),(R Z3897 u79 79)⟩,⟨Z924,Z1866,(R (R Z2938 u59 59) u61 61),Z4007⟩,⟨(R u82 Z1113 82),Z2067,Z3465,Z4159⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1390 u95 95) u123 123),(R Z2327 u125 125),Z3759⟩,⟨Z707,(R u34 Z1719 34),(R (R Z2641 u119 119) u123 123),Z3920⟩,⟨(R (R Z969 u67 67) u81 81),(R u34 Z1906 34),(R u60 Z3086 60),Z4039⟩,⟨(R (R Z1177 u95 95) u119 119),Z2117,Z3536,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z1239,Z2174,Z3596⟩,⟨Z530,Z1447,(R u63 (R u48 Z2388 48) 63),Z3830⟩,⟨(R u32 Z780 32),Z1778,Z2736,Z3950⟩,⟨Z1027,(R Z1979 u55 55),Z3323,Z4091⟩⟩,⟨⟨Z288,Z1288,(R u48 Z2224 48),Z3651⟩,⟨Z606,(R (R Z1499 u95 95) u125 125),(R (R u48 Z2460 48) u64 64),Z3875⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1827 98),(R u128 (R u120 Z2900 120) 128),(R Z3974 u79 79)⟩,⟨(R u18 Z1077 18),(R u48 Z2029 48),Z3432,Z4125⟩⟩,⟨⟨(R u69 Z342 69),Z1341,Z2276,Z3716⟩,⟨(R Z643 u5 5),(R u32 Z1617 32),(R u98 (R u82 Z2583 82) 98),Z3902⟩,⟨Z936,Z1880,(R (R Z2961 u123 123) u125 125),Z4020⟩,⟨Z1126,Z2083,Z3491,Z1126⟩⟩,⟨⟨(R u1 Z426 1),Z1394,(R u48 Z2331 48),Z3764⟩,⟨Z717,(R u34 (R Z1729 u2 2) 34),Z2647,Z3926⟩,⟨(R u18 Z973 18),(R u34 Z1918 34),(R (R u60 (R Z3093 u59 59) 60) u64 64),Z4044⟩,⟨Z1182,(R u34 Z2128 34),Z3546,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R u32 Z1199 32),(R u98 Z2145 98),Z3561⟩,⟨Z498,(R u60 Z1403 60),(R u48 Z2342 48),Z3786⟩,⟨Z722,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u120 Z2680 120),Z3933⟩,⟨(R u18 Z985 18),(R u98 Z1937 98),(R u62 Z3196 62),Z4054⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),Z1254,(R Z2196 u59 59),Z3618⟩,⟨Z548,(R (R Z1469 u31 31) u61 61),(R u63 Z2398 63),Z3841⟩,⟨(R u48 (R u32 Z787 32) 48),(R (R Z1796 u67 67) u97 97),(R (R Z2752 u119 119) u125 125),Z3956⟩,⟨(R Z1048 u5 5),Z1997,Z3333,Z4106⟩⟩,⟨⟨Z308,(R u18 Z1303 18),(R u48 Z2236 48),Z3670⟩,⟨Z617,(R u62 (R u32 Z1504 32) 62),Z2513,Z3882⟩,⟨(R u82 Z909 82),(R u98 Z1839 98),(R u128 (R u120 Z2905 120) 128),Z3983⟩,⟨(R u18 Z1089 18),Z2044,Z3449,Z4141⟩⟩,⟨⟨Z402,(R (R Z1363 u31 31) u59 59),(R Z2302 u61 61),Z3733⟩,⟨(R (R Z667 u73 73) u79 79),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2598,Z3910⟩,⟨Z948,(R u69 Z1888 69),(R u60 Z2969 60),Z4027⟩,⟨Z1141,Z2093,Z3500,Z1141⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1214,(R u98 Z2154 98),Z3577⟩,⟨Z517,(R u32 Z1411 32),Z2362,Z3799⟩,⟨Z729,Z1763,Z2707,(R Z3940 u79 79)⟩,⟨(R u82 Z1000 82),(R u98 Z1948 98),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4059⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),Z1262,Z2211,Z3633⟩,⟨Z565,Z1481,(R u48 Z2446 48),Z3860⟩,⟨(R u48 (R u32 Z797 32) 48),(R u34 Z1802 34),(R u62 Z2773 62),(R Z3964 u79 79)⟩,⟨(R u69 Z1057 69),(R (R Z2009 u111 111) u119 119),Z3341,Z4111⟩⟩,⟨⟨Z318,(R u82 Z1319 82),(R u60 Z2243 60),Z3686⟩,⟨Z622,(R u62 (R u32 Z1513 32) 62),(R (R Z2539 u81 81) u97 97),Z3886⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1854,(R (R Z2933 u59 59) u61 61),Z3997⟩,⟨(R u82 Z1107 82),(R Z2059 u112 112),Z3462,Z4147⟩⟩,⟨⟨(R u1 Z411 1),Z1370,(R Z2324 u111 111),Z3741⟩,⟨Z695,(R u34 (R u1 Z1666 1) 34),(R (R Z2620 u55 55) u59 59),Z3915⟩,⟨(R (R Z964 u67 67) u81 81),(R u69 Z1898 69),Z3001,Z4034⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2114 u73 73) u97 97),Z3521,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨Z185,(R u120 Z1227 120),(R u98 Z2163 98),Z3591⟩,⟨Z524,Z1428,(R (R Z2379 u112 112) u126 126),Z3813⟩,⟨(R Z749 u31 31),Z1769,(R (R Z2724 u55 55) u61 61),Z3945⟩,⟨Z1021,Z1962,Z3318,Z4081⟩⟩,⟨⟨(R u69 Z282 69),(R (R Z1282 u73 73) u81 81),(R (R Z2221 u111 111) u123 123),Z3641⟩,⟨Z593,(R (R Z1496 u95 95) u125 125),(R (R u48 Z2456 48) u64 64),Z3868⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1813 34),(R u120 Z2795 120),(R Z3970 u79 79)⟩,⟨Z1064,(R u48 Z2016 48),Z3412,Z4118⟩⟩,⟨⟨(R u69 Z329 69),(R u82 Z1329 82),(R (R Z2272 u112 112) u124 124),Z3703⟩,⟨Z634,Z1534,(R u34 (R u18 Z2560 18) 34),Z3898⟩,⟨Z926,(R Z1874 u5 5),Z2958,Z4011⟩,⟨(R u82 Z1115 82),Z2076,Z3467,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z421 1),(R Z1391 u123 123),(R (R Z2328 u111 111) u125 125),Z3760⟩,⟨Z713,(R u34 Z1720 34),(R (R Z2642 u119 119) u123 123),Z3922⟩,⟨Z970,(R u34 Z1910 34),(R u60 Z3087 60),Z4040⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 Z2119 34),Z3538,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1242,Z2185,Z3613⟩,⟨Z531,Z1452,(R u63 (R u48 Z2390 48) 63),Z3833⟩,⟨(R u48 Z781 48),Z1780,(R (R Z2747 u119 119) u125 125),Z3951⟩,⟨Z1032,(R Z1982 u55 55),Z3324,Z4093⟩⟩,⟨⟨Z293,(R u18 Z1290 18),(R u48 Z2228 48),Z3654⟩,⟨Z612,Z1500,Z2488,Z3878⟩,⟨(R u18 Z891 18),(R u98 Z1828 98),(R u120 Z2901 120),(R Z3975 u79 79)⟩,⟨(R u18 Z1081 18),(R Z2034 u56 56),Z3437,Z4126⟩⟩,⟨⟨(R (R Z351 u67 67) u79 79),Z1343,Z2283,Z3718⟩,⟨(R u69 Z652 69),(R u32 Z1618 32),(R u98 (R u82 Z2586 82) 98),Z3904⟩,⟨Z937,Z1881,(R (R Z2964 u123 123) u125 125),Z4022⟩,⟨Z1129,Z2086,Z3493,Z1129⟩⟩,⟨⟨Z478,(R u32 Z1395 32),(R u62 (R u48 Z2332 48) 62),Z3765⟩,⟨Z718,(R u98 Z1735 98),(R u60 Z2655 60),Z3928⟩,⟨(R u18 Z974 18),(R u34 Z1922 34),(R (R u60 (R Z3094 u59 59) 60) u64 64),Z4045⟩,⟨(R u32 Z1184 32),(R u34 Z2131 34),Z3547,(R u32 Z1184 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z1205 u56 56),(R u98 Z2148 98),Z3572⟩,⟨(R (R Z510 u66 66) u73 73),(R u60 Z1404 60),(R u62 (R u48 Z2343 48) 62),Z3787⟩,⟨Z723,Z1746,(R Z2697 u124 124),Z3934⟩,⟨(R u82 Z997 82),(R u98 Z1938 98),(R u62 Z3197 62),Z4055⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),Z1256,Z2198,Z3619⟩,⟨(R (R (R Z559 u67 67) u73 73) u79 79),(R (R Z1470 u31 31) u61 61),(R u63 Z2399 63),Z3854⟩,⟨(R u48 (R u32 Z793 32) 48),Z1799,Z2753,Z3958⟩,⟨Z1051,(R (R Z2005 u111 111) u119 119),Z3335,Z4107⟩⟩,⟨⟨Z309,(R u18 Z1305 18),(R u60 (R u48 Z2240 48) 60),Z3680⟩,⟨Z618,(R u62 Z1509 62),Z2525,Z3883⟩,⟨(R u82 Z910 82),(R u98 Z1840 98),(R u120 (R Z2908 u119 119) 120),Z3985⟩,⟨(R u18 Z1094 18),(R u120 Z2047 120),Z3451,Z4142⟩⟩,⟨⟨Z403,(R (R Z1364 u31 31) u59 59),Z2307,Z3735⟩,⟨Z671,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2615 u55 55) u59 59),Z3911⟩,⟨Z950,Z1892,(R u62 Z2972 62),Z4028⟩,⟨(R (R Z1151 u31 31) u55 55),Z2096,Z3503,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u120 Z1215 120),(R u98 Z2157 98),Z3578⟩,⟨Z518,(R u60 (R u32 Z1412 32) 60),Z2364,Z3800⟩,⟨Z735,Z1764,Z2719,Z3941⟩,⟨(R u82 Z1007 82),Z1955,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4060⟩⟩,⟨⟨(R u69 Z244 69),Z1265,(R (R Z2217 u111 111) u123 123),Z3635⟩,⟨Z571,Z1490,(R u48 Z2448 48),Z3861⟩,⟨Z814,(R u34 Z1810 34),(R Z2776 u56 56),(R Z3965 u79 79)⟩,⟨Z1058,(R (R Z2010 u111 111) u119 119),Z3372,Z4114⟩⟩,⟨⟨Z319,(R u82 Z1322 82),Z2253,Z3689⟩,⟨Z628,(R u62 (R u32 Z1515 32) 62),Z2541,Z3895⟩,⟨Z917,Z1855,(R (R Z2934 u59 59) u61 61),Z4002⟩,⟨(R u82 Z1108 82),Z2064,Z3463,Z4148⟩⟩,⟨⟨(R u1 Z414 1),Z1381,(R (R Z2325 u111 111) u125 125),Z3756⟩,⟨Z697,(R u34 (R u1 Z1668 1) 34),Z2630,Z3918⟩,⟨(R (R Z966 u67 67) u81 81),(R Z1899 u97 97),(R (R Z3017 u124 124) u126 126),Z4036⟩,⟨Z1161,(R (R Z2115 u73 73) u97 97),Z3524,Z1161⟩⟩⟩,⟨⟨⟨Z187,Z1235,Z2166,Z3594⟩,⟨Z525,(R (R Z1442 u96 96) u124 124),(R (R Z2381 u112 112) u126 126),Z3816⟩,⟨(R Z750 u31 31),Z1770,(R (R Z2726 u55 55) u61 61),Z3947⟩,⟨Z1023,Z1965,Z3319,Z4083⟩⟩,⟨⟨(R u69 Z283 69),(R (R Z1285 u73 73) u81 81),(R (R Z2222 u111 111) u123 123),Z3642⟩,⟨Z599,(R (R Z1497 u95 95) u125 125),(R (R u48 Z2458 48) u64 64),Z3873⟩,⟨(R u18 (R u1 Z836 1) 18),Z1824,(R Z2804 u126 126),(R Z3971 u79 79)⟩,⟨(R u69 Z1065 69),(R u48 Z2020 48),Z3417,Z4119⟩⟩,⟨⟨(R u69 Z330 69),(R u82 Z1331 82),(R (R Z2274 u112 112) u124 124),Z3704⟩,⟨Z637,(R (R Z1548 u96 96) u126 126),(R u34 (R u18 Z2561 18) 34),Z3900⟩,⟨Z934,(R Z1875 u5 5),(R (R Z2959 u123 123) u125 125),Z4017⟩,⟨(R u82 Z1119 82),Z2077,Z3488,(R u82 Z1119 82)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1392 u95 95) u123 123),Z2329,Z3762⟩,⟨Z715,(R u34 Z1723 34),(R (R Z2645 u119 119) u123 123),Z3923⟩,⟨(R u18 Z971 18),(R u34 Z1916 34),(R u60 Z3091 60),Z4042⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 Z2122 34),Z3540,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z1247,(R Z2191 u59 59),Z3614⟩,⟨Z532,Z1453,(R u63 (R u48 Z2392 48) 63),Z3835⟩,⟨(R u48 Z784 48),Z1789,(R (R Z2748 u119 119) u125 125),Z3953⟩,⟨Z1038,(R Z1983 u55 55),Z3325,Z4097⟩⟩,⟨⟨Z300,(R u18 Z1293 18),(R u60 (R u48 Z2229 48) 60),Z3661⟩,⟨Z613,(R u32 Z1501 32),Z2499,Z3879⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1829 98),(R u128 (R u120 Z2902 120) 128),(R Z3976 u79 79)⟩,⟨(R u18 Z1083 18),(R u120 Z2040 120),Z3439,Z4127⟩⟩,⟨⟨Z353,Z1344,(R Z2297 u61 61),Z3719⟩,⟨(R u69 Z653 69),(R u32 Z1620 32),(R u98 (R u82 Z2587 82) 98),Z3906⟩,⟨Z938,(R u69 Z1882 69),Z2965,Z4023⟩,⟨Z1130,Z2088,Z3495,Z1130⟩⟩,⟨⟨(R Z483 u2 2),(R u32 Z1399 32),(R u48 Z2333 48),Z3769⟩,⟨Z719,(R u98 Z1736 98),(R u60 Z2656 60),Z3929⟩,⟨(R u18 Z981 18),(R u34 Z1924 34),(R (R u60 (R Z3096 u59 59) 60) u64 64),Z4047⟩,⟨(R u32 Z1187 32),(R u34 Z2134 34),Z3553,(R u32 Z1187 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
