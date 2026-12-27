import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s2500260 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 131951059927056) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7046832169) (lf 44535523123217) (lf 7315742765)) (node (node (lf 5301723147) (lf 126455514972206) (lf 5301723147) (lf 5301723147)) (lf 26941189365777) (lf 48934106587207) (lf 136905574121688)) (node (node (lf 47832447000599) (lf 136354877866086) (lf 47832447000599) (lf 47832447000599)) (lf 66524279136281) (lf 190221015138330) (lf 3309867)) (node (lf 157231907782670) (lf 13490512009) (lf 1612345848116068390) (lf 3539297))) (node (node (node (lf 9597689991) (lf 131951596797976) (lf 9597689991) (lf 9597689991)) (lf 90067113590792198824411146) (lf 123709085573321) (lf 16040911055)) (node (node (lf 1187857) (lf 113262180548666) (lf 1187857) (lf 1187857)) (lf 132503030833297) (lf 972895731106496662) (lf 1958111)) (node (lf 963870386017198214) (lf 1126002723126591642) (lf 15034196172) (lf 3391803)) (node (lf 123156108083344) (lf 129206509461643) (lf 62129454243913) (lf 3375473))) (node (node (node (lf 900812294652502150) (lf 16643981340) (lf 900812294652502150) (lf 900812294652502150)) (lf 3288703019) (lf 1728595) (lf 1085498367919587536)) (node (node (lf 7674638256168252833928) (lf 16643981379) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102816485367955) (lf 53332287234073) (lf 3449251)) (node (lf 972865490711134344) (lf 1876181) (lf 123710025212065) (lf 3342663)) (node (lf 1876137) (lf 15906513101) (lf 136904835670185) (lf 3449251))) (node (node (node (lf 13624500363) (lf 15435874339) (lf 13624500363) (lf 13624500363)) (lf 1360113478899417126) (lf 6241820755) (lf 958517)) (node (node (lf 14161240211) (lf 15033213024) (lf 14161240211) (lf 14161240211)) (lf 31339772698647) (lf 123709622493337) (lf 3490077)) (node (lf 10403070090) (lf 127008023109831) (lf 126459139874978) (lf 3473751)) (node (lf 127005338443943) (lf 131405666967751) (lf 138004616011979) (lf 3539327)))) (node (node (node (node (lf 1204363) (lf 10939990040) (lf 1204363) (lf 1204363)) (lf 15637749927) (lf 62128917192781) (lf 132507057873101)) (node (node (lf 81605370723237347941498886) (lf 102266795671606) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 11216124826914660876304) (lf 1540279456911474758) (lf 16846241978)) (node (lf 5838659591) (lf 172627285393450) (lf 794717) (lf 3457327)) (node (lf 6509830173) (lf 15638143177) (lf 131407277777063) (lf 3424615))) (node (node (node (lf 10134610055) (lf 11677319196) (lf 10134610055) (lf 10134610055)) (lf 129204361732267) (lf 123709085573265) (lf 62129722695761)) (node (node (lf 82209907429036952849072136) (lf 15369453626) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16174686353) (lf 53332287348821) (lf 1056865)) (node (lf 31337759301641) (lf 1450145) (lf 14967038159) (lf 3522875)) (node (lf 417827) (lf 5436448843) (lf 66528037642313) (lf 3482023))) (node (node (node (lf 1812062219) (lf 12215148598) (lf 1812062219) (lf 1812062219)) (lf 11879686315) (lf 696403) (lf 1085497268139327664)) (node (node (lf 3422740499) (lf 15369617486) (lf 3422740499) (lf 3422740499)) (lf 1482805) (lf 103971162662587912732344344) (lf 3383707)) (node (lf 1946378251) (lf 56630151028807) (lf 123709890961617) (lf 3408207)) (node (lf 1026919682631073954) (lf 1695823) (lf 9150666052578913616040) (lf 3391869))) (node (node (node (lf 24740957921293) (lf 16107044899) (lf 24740957921293) (lf 24740957921293)) (lf 97318524510375) (lf 102762974726248130400632852) (lf 136355885383860)) (node (node (lf 46731190542357) (lf 131956428636256) (lf 46731190542357) (lf 46731190542357)) (lf 1396146674501730326) (lf 136904298930329) (lf 3440927)) (node (lf 51129237069837) (lf 1035941177416278150) (lf 860261) (lf 3277145)) (node (lf 127005875364007) (lf 122609439694991) (lf 138004481728683) (lf 10939924496)))) (node (node (node (node (lf 1105927) (lf 10201096216) (lf 1105927) (lf 1105927)) (lf 1044931881915957384) (lf 53331750363153) (lf 1080994217999302828)) (node (node (lf 113811198713999) (lf 123157516910646) (lf 113811198713999) (lf 113811198713999)) (lf 11879702697) (lf 122610110882003) (lf 1711438234930479196)) (node (lf 100615582834823) (lf 12550824107) (lf 761885) (lf 3162419)) (node (lf 18143888220177) (lf 5302231115) (lf 1071984270166999238) (lf 3178857))) (node (node (node (lf 13355901063) (lf 13825064988) (lf 13355901063) (lf 13355901063)) (lf 129205167055019) (lf 132505178579089) (lf 13577380161132188991536)) (node (node (lf 114909770817679) (lf 136351925076026) (lf 114909770817679) (lf 114909770817679)) (lf 3691421747) (lf 66526963769431) (lf 3162371)) (node (lf 48932092846101) (lf 680003) (lf 53332555735073) (lf 3195205)) (node (lf 1466531) (lf 7315529805) (lf 136905372803303) (lf 3391859))) (node (node (node (lf 5033385995) (lf 13825064995) (lf 5033385995) (lf 5033385995)) (lf 15906250925) (lf 679955) (lf 203417436569682)) (node (node (lf 5570453523) (lf 136353267253326) (lf 5570453523) (lf 5570453523)) (lf 1482931) (lf 119311441764505) (lf 3244303)) (node (lf 3959660571) (lf 47834057990151) (lf 1013431976714764496) (lf 3539279)) (node (lf 56628540153895) (lf 43435743043599) (lf 59930564976683) (lf 3506557))) (node (node (node (lf 1171471) (lf 100067235512366) (lf 1171471) (lf 1171471)) (lf 96218744414351) (lf 14295916693) (lf 13872528070710125199448)) (node (node (lf 98966248267922) (lf 15704342629) (lf 98966248267922) (lf 98966248267922)) (lf 12282380454) (lf 9150593986187708924056) (lf 3178789)) (node (lf 10478164982626875817996) (lf 5973286983) (lf 1908965) (lf 3473755)) (node (lf 8486285992611741450374) (lf 8781587041621250719886) (lf 8781713157805590528170) (lf 9664225296)))) (node (node (node (node (lf 2617434119) (lf 10201374744) (lf 2617434119) (lf 2617434119)) (lf 58827831877675) (lf 101553901283135817486237712) (lf 16175194287)) (node (node (lf 927820697673220230) (lf 128655075131446) (lf 927820697673220230) (lf 927820697673220230)) (lf 16174686383) (lf 119311441649815) (lf 208914994790492)) (node (lf 118209782145159) (lf 16845856939) (lf 53332555702301) (lf 3473719)) (node (lf 10805780625) (lf 7181262859) (lf 1071984270166769830) (lf 3391851))) (node (node (node (lf 40133852274697) (lf 1875996) (lf 40133852274697) (lf 40133852274697)) (lf 8633913991695816810658) (lf 8855446076609906966728) (lf 132507057856721)) (node (node (lf 7674566190327676371080) (lf 1876035) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3691405331) (lf 66526963769429) (lf 3293443)) (node (lf 119307817394327) (lf 1745097) (lf 12987084341976316379168) (lf 3342661)) (node (lf 1417379) (lf 14027432139) (lf 136904835915945) (lf 3252619))) (node (node (node (lf 11476787339) (lf 15033172003) (lf 11476787339) (lf 11476787339)) (lf 26941189349415) (lf 14228807826) (lf 2007157)) (node (node (lf 14161191059) (lf 126458199326806) (lf 14161191059) (lf 14161191059)) (lf 2007221) (lf 136903762043081) (lf 3424531)) (node (lf 221195) (lf 98531217785703672605851654) (lf 1013430876934635680) (lf 3375445)) (node (lf 56628540137479) (lf 1504245711217672206) (lf 1630362445917274154) (lf 3408255))) (node (node (node (lf 3154255887) (lf 117659421818926) (lf 3154255887) (lf 3154255887)) (lf 1071953480082866318) (lf 14832803989) (lf 136905641238745)) (node (node (lf 47830433718291) (lf 16643981413) (lf 47830433718291) (lf 47830433718291)) (lf 31339772813337) (lf 5570650139) (lf 3326245)) (node (lf 1288047087359016974) (lf 7047159881) (lf 57731273482311) (lf 3375457)) (node (lf 3825541159) (lf 1712209) (lf 1941613) (lf 9664503824))))) (node (node (node (node (node (lf 1138823) (lf 136349106503696) (lf 1138823) (lf 1138823)) (lf 7046897705) (lf 62128917192783) (lf 7584194637)) (node (node (lf 3154239495) (lf 128654538260526) (lf 3154239495) (lf 3154239495)) (lf 26941189333009) (lf 48934106587159) (lf 16712007896)) (node (node (lf 3691175955) (lf 131957099724906) (lf 3691175955) (lf 3691175955)) (lf 66524279119897) (lf 1810525) (lf 3359023)) (node (lf 1318945) (lf 14564335817) (lf 1612345298024710182) (lf 3309923))) (node (node (node (lf 10134560903) (lf 136349643374616) (lf 10134560903) (lf 10134560903)) (lf 90068884532266470469812234) (lf 132505178595529) (lf 16040911023)) (node (node (lf 44531361882121) (lf 117660227125306) (lf 44531361882121) (lf 44531361882121)) (lf 11879653521) (lf 999917878962077846) (lf 16779165918)) (node (lf 1253401) (lf 1532085) (lf 14832795852) (lf 3440955)) (node (lf 1335331) (lf 113263389532298) (lf 62129454243881) (lf 3408241))) (node (node (node (lf 1138699) (lf 11677319203) (lf 1138699) (lf 1138699)) (lf 7315234859) (lf 5839167571) (lf 1085498367919587504)) (node (node (lf 1204243) (lf 117661569302606) (lf 1204243) (lf 1204243)) (lf 102816619585683) (lf 66526963769369) (lf 3482023)) (node (lf 972865490711117960) (lf 125358554317000) (lf 123710025179345) (lf 3162443)) (node (lf 1482925) (lf 14027432077) (lf 9150666052579048063144) (lf 3187075))) (node (node (node (lf 7453250302387237781643) (lf 15436374118) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1360113478899417102) (lf 5704933397) (lf 8121131093)) (node (node (lf 14161436819) (lf 15369764960) (lf 14161436819) (lf 14161436819)) (lf 30239992635415) (lf 136903762026649) (lf 3522845)) (node (lf 12483518610) (lf 118211393151111) (lf 128658163130530) (lf 3490135)) (node (lf 100616656707719) (lf 122609573945487) (lf 138004616011947) (lf 83572547584016)))) (node (node (node (node (lf 1335435) (lf 95667712540696) (lf 1335435) (lf 1335435)) (lf 11879653513) (lf 53331750395921) (lf 132507057873069)) (node (node (lf 96216999387275) (lf 12214362166) (lf 96216999387275) (lf 96216999387275)) (lf 11879702701) (lf 1540279456911474710) (lf 8658002029)) (node (lf 5838921751) (lf 172627285393434) (lf 6510321693) (lf 3506479)) (node (lf 2214797329) (lf 14564270217) (lf 128108608413863) (lf 3457383))) (node (node (node (lf 11208351879) (lf 12214255644) (lf 11208351879) (lf 11208351879)) (lf 129205167038635) (lf 132505178595473) (lf 70926084186193)) (node (node (lf 97316511015049) (lf 126456320278586) (lf 97316511015049) (lf 97316511015049)) (lf 8855234388183685070992) (lf 66526426882133) (lf 8658034801)) (node (lf 48929945346057) (lf 1441952) (lf 123160269340878) (lf 3350935)) (node (lf 811043) (lf 6241755211) (lf 66528037642281) (lf 3506545))) (node (node (node (lf 2885804043) (lf 12482723875) (lf 2885804043) (lf 2885804043)) (lf 1417387) (lf 712787) (lf 7852548179)) (node (node (lf 5570224147) (lf 126457662455886) (lf 5570224147) (lf 5570224147)) (lf 3825639475) (lf 103972048106303450790821912) (lf 3424519)) (node (lf 3959660571) (lf 56630687899719) (lf 123709890961569) (lf 3440975)) (node (lf 1368103) (lf 44535523139655) (lf 1925227) (lf 3416479))) (node (node (node (lf 42333143965709) (lf 16107462768) (lf 42333143965709) (lf 42333143965709)) (lf 97318524510351) (lf 14564368595) (lf 134705476960436)) (node (node (lf 117108257235091) (lf 136354475212896) (lf 117108257235091) (lf 117108257235091)) (lf 1396146124410372118) (lf 136903761928345) (lf 3473695)) (node (lf 10477894764999764770828) (lf 1035945575462789254) (lf 893029) (lf 3359067)) (node (lf 127005338427527) (lf 122609439662223) (lf 138004481532075) (lf 95667175669776)))) (node (node (node (node (lf 1543626759) (lf 113259898847256) (lf 1543626759) (lf 1543626759)) (lf 1400875) (lf 62127843385361) (lf 16175194347)) (node (node (lf 113811198697611) (lf 12214640694) (lf 113811198697611) (lf 113811198697611)) (lf 97318524493969) (lf 119311441748167) (lf 208915800162412)) (node (lf 118207768879239) (lf 12550824091) (lf 6510321749) (lf 3309875)) (node (lf 53328528777241) (lf 7181279307) (lf 1071984270166999206) (lf 3211625))) (node (node (node (lf 13356032135) (lf 14362001436) (lf 13356032135) (lf 13356032135)) (lf 129204361715851) (lf 132506252353737) (lf 13577380161132188794928)) (node (node (lf 114910844559503) (lf 13825065027) (lf 114910844559503) (lf 114910844559503)) (lf 3959857203) (lf 53332287348761) (lf 3187075)) (node (lf 84628054144109948558278664) (lf 811075) (lf 12987084341976316444752) (lf 3227973)) (node (lf 1859747) (lf 5436448781) (lf 132506789404873) (lf 3424627))) (node (node (node (lf 5033517067) (lf 13825761358) (lf 5033517067) (lf 5033517067)) (lf 1417357) (lf 118211795902611) (lf 203417436569650)) (node (node (lf 82814444134824463330082835) (lf 123159664394326) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12148170901) (lf 123709622509769) (lf 3375377)) (node (lf 3959644179) (lf 56630151012359) (lf 1013431976714764448) (lf 3178833)) (node (lf 30239724199943) (lf 1504246261309063238) (lf 58830516477995) (lf 3539325))) (node (node (node (lf 1140973579) (lf 102266258800686) (lf 1140973579) (lf 1140973579)) (lf 131403384971431) (lf 14832836821) (lf 13872528070710125199416)) (node (node (lf 116560313360530) (lf 15705350250) (lf 116560313360530) (lf 116560313360530)) (lf 12282380438) (lf 6241804363) (lf 3195173)) (node (lf 2214813719) (lf 7047028807) (lf 1941733) (lf 3490139)) (node (lf 8486322021408760414342) (lf 8781650092566125297806) (lf 9224444023324234301610) (lf 113259361976336)))) (node (node (node (node (lf 4764917767) (lf 15369175064) (lf 4764917767) (lf 4764917767)) (lf 32438747488267) (lf 123709085573325) (lf 16040943847)) (node (node (lf 927837190414786698) (lf 131953610063926) (lf 927837190414786698) (lf 927837190414786698)) (lf 132503030849681) (lf 118211661586583) (lf 3129472)) (node (lf 819738705199775878) (lf 16845856923) (lf 6510321693) (lf 3506487)) (node (lf 123705863905425) (lf 99740291179273090748661770) (lf 1071983720075411622) (lf 3457387))) (node (node (node (lf 92918464454791) (lf 15435874332) (lf 92918464454791) (lf 92918464454791)) (lf 8633859947400709554314) (lf 8265082710607389065360) (lf 132507057856689)) (node (node (lf 7674638247921714299016) (lf 15435874371) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 92484965266054652776169490) (lf 53332287332377) (lf 3326211)) (node (lf 720660063086346376) (lf 1876169) (lf 12987084341976047943712) (lf 3162439)) (node (lf 1482915) (lf 14832738507) (lf 136905372803273) (lf 3375481))) (node (node (node (lf 13624270987) (lf 15033720928) (lf 13624270987) (lf 13624270987)) (lf 26941189349391) (lf 14363025554) (lf 991349)) (node (node (lf 10403111059) (lf 128657222615126) (lf 10403111059) (lf 10403111059)) (lf 1499191) (lf 119311441666201) (lf 3375385)) (node (lf 483355) (lf 98531217821732469624815622) (lf 1859683) (lf 3359063)) (node (lf 88859811084653856798556166) (lf 114912858300615) (lf 1630361895557480490) (lf 3441023))) (node (node (node (lf 5301739535) (lf 123156980039726) (lf 5301739535) (lf 5301739535)) (lf 1071953480082833550) (lf 16443416725) (lf 136905574121688)) (node (node (lf 1677910023) (lf 16644874360) (lf 1677910023) (lf 1677910023)) (lf 66524279136309) (lf 190221686292554) (lf 3309863)) (node (lf 157232310468630) (lf 14027399367) (lf 56631493189671) (lf 3408225)) (node (lf 2751782921) (lf 53331750412365) (lf 7584194667) (lf 15369109520))))) (node (node (node (node (node (lf 1204359) (lf 10200776728) (lf 1204359) (lf 1204359)) (lf 11879653543) (lf 53331750412305) (lf 7584194605)) (node (node (lf 5301723143) (lf 131953073193006) (lf 5301723143) (lf 5301723143)) (lf 62125695688721) (lf 48934106488855) (lf 136905574121688)) (node (node (lf 5838659603) (lf 136355146301546) (lf 5838659603) (lf 5838659603)) (lf 66524279021593) (lf 6510321749) (lf 3408175)) (node (lf 2214830105) (lf 15638077641) (lf 128108608643271) (lf 3342691))) (node (node (node (lf 11208302727) (lf 286748) (lf 11208302727) (lf 11208302727)) (lf 102816082665643) (lf 114912858284177) (lf 16040714415)) (node (node (lf 82208726765350394861289480) (lf 123157785346106) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 16174686377) (lf 999917328870719638) (lf 1056889)) (node (lf 48929945346069) (lf 1532077) (lf 15101321431) (lf 3473723)) (node (lf 319523) (lf 128656552321162) (lf 66527500755017) (lf 3441009))) (node (node (node (lf 1006739467) (lf 11678277678) (lf 1006739467) (lf 1006739467)) (lf 7315267629) (lf 5839167571) (lf 1085498367919390896)) (node (node (lf 1543675923) (lf 123159127523406) (lf 1543675923) (lf 1543675923)) (lf 819754100241744018) (lf 66526426767385) (lf 3514795)) (node (lf 1269787) (lf 1630279) (lf 123710025179297) (lf 3342667)) (node (lf 1876141) (lf 15906611405) (lf 8855486620552901755048) (lf 3219847))) (node (node (node (lf 1155085) (lf 15704342563) (lf 1155085) (lf 1155085)) (lf 1360113478899384334) (lf 7852466261) (lf 8121131061)) (node (node (lf 15944596496403) (lf 126458870415456) (lf 15944596496403) (lf 15944596496403)) (lf 1396146674501828646) (lf 136904298930377) (lf 3359007)) (node (lf 12483518602) (lf 127008023044231) (lf 1876069) (lf 3539287)) (node (lf 127005875314855) (lf 131405666967695) (lf 130307900137643) (lf 9663905808)))) (node (node (node (node (lf 1335443) (lf 100065759117336) (lf 1335443) (lf 1335443)) (lf 15637815465) (lf 62127843418129) (lf 132507057627309)) (node (node (lf 113809185431691) (lf 113261912113206) (lf 113809185431691) (lf 113809185431691)) (lf 97318524526737) (lf 1540279456911376406) (lf 8657936477)) (node (lf 100615582834835) (lf 172627285327898) (lf 761941) (lf 3522863)) (node (lf 6509830169) (lf 15638012041) (lf 127008828350631) (lf 3506535))) (node (node (node (lf 13355835527) (lf 12482723868) (lf 13355835527) (lf 13355835527)) (lf 129204227498123) (lf 132506252353741) (lf 62129454063665)) (node (node (lf 114908697059465) (lf 128655343566906) (lf 114908697059465) (lf 114908697059465)) (lf 1466419) (lf 48934106603545) (lf 8658034785)) (node (lf 48932092846103) (lf 581699) (lf 1843297) (lf 3547567)) (node (lf 1368227) (lf 7315497035) (lf 108807456308923179341512744) (lf 3539313))) (node (node (node (lf 5033287691) (lf 12483584058) (lf 5033287691) (lf 5033287691)) (lf 15906218155) (lf 5839151123) (lf 7852417075)) (node (node (lf 3422773267) (lf 128656685744206) (lf 3422773267) (lf 3422773267)) (lf 7852171315) (lf 123709622509781) (lf 3522823)) (node (lf 237595) (lf 47833655336967) (lf 123709890896033) (lf 3457359)) (node (lf 30239724216359) (lf 44535523139599) (lf 59930565173323) (lf 3441021))) (node (node (node (lf 9887797121270329483274) (lf 16643981347) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 97318524477583) (lf 14832804051) (lf 2039929)) (node (node (lf 117110136283283) (lf 15435874405) (lf 117110136283283) (lf 117110136283283)) (lf 100617327796375) (lf 8265118743802991411352) (lf 3490079)) (node (lf 85837127537679366701088780) (lf 1646665) (lf 958565) (lf 3391835)) (node (lf 127005875298439) (lf 8781650092566125297862) (lf 9224444023324234498250) (lf 100065222246416)))) (node (node (node (node (lf 2617368583) (lf 117657945423896) (lf 2617368583) (lf 2617368583)) (lf 32438747504683) (lf 62128917192721) (lf 16175194343)) (node (node (lf 113811198697607) (lf 15369420854) (lf 113811198697607) (lf 113811198697607)) (lf 132503030849705) (lf 119311441748119) (lf 208915800162396)) (node (lf 118209782161559) (lf 16845856947) (lf 53332555767837) (lf 3408183)) (node (lf 53328528777233) (lf 7181295691) (lf 8781695141208057757862) (lf 3309929))) (node (node (node (lf 13745036271623) (lf 15033171996) (lf 13745036271623) (lf 13745036271623)) (lf 129205167022219) (lf 123709085524113) (lf 13577380161131920359472)) (node (node (lf 114910844559497) (lf 14362001475) (lf 114910844559497) (lf 114910844559497)) (lf 32439284424723) (lf 66526426882121) (lf 3195139)) (node (lf 84628054252200188107210772) (lf 11953940565911115726914) (lf 12986944727638820388896) (lf 3260741)) (node (lf 434221) (lf 7315628109) (lf 132506789404841) (lf 3506547))) (node (node (node (lf 11476770955) (lf 14362001443) (lf 11476770955) (lf 11476770955)) (lf 1941677) (lf 14363033811) (lf 203417436438578)) (node (node (lf 10134659219) (lf 14362124374) (lf 10134659219) (lf 10134659219)) (lf 16443154611) (lf 136904298930391) (lf 3457297)) (node (lf 221203) (lf 56630687883271) (lf 1013431976714698912) (lf 3211601)) (node (lf 56628540203047) (lf 1504246261309063182) (lf 1630362445917470794) (lf 3359103))) (node (node (node (lf 25839664226311) (lf 11677491246) (lf 25839664226311) (lf 25839664226311)) (lf 792729753094504590) (lf 16443449557) (lf 13872528070710125068344)) (node (node (lf 1237015) (lf 16107044965) (lf 1237015) (lf 1237015)) (lf 12282282134) (lf 6241804315) (lf 3227941)) (node (lf 2214813711) (lf 5973352521) (lf 2007269) (lf 3539291)) (node (lf 8486322024707295297670) (lf 8781650092566125265038) (lf 9224435015574619766954) (lf 117657408552976)))) (node (node (node (node (lf 4765048839) (lf 126454038577176) (lf 4765048839) (lf 4765048839)) (lf 58827831894059) (lf 132505178595533) (lf 16040943823)) (node (node (lf 927837190414786694) (lf 136351656640566) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879686289) (lf 999917878962176198) (lf 2056431)) (node (lf 963853893275631750) (lf 138001260109995) (lf 6241820701) (lf 3522871)) (node (lf 15100813465) (lf 129206509478091) (lf 1908841) (lf 3309933))) (node (node (node (lf 92919001391241) (lf 15704342556) (lf 92919001391241) (lf 92919001391241)) (lf 8633913990596238000266) (lf 8855378520966094717072) (lf 132507057660081)) (node (node (lf 7674638256168252850316) (lf 15704342595) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 102816619602099) (lf 66526426865689) (lf 3350935)) (node (lf 972865490711134356) (lf 1745101) (lf 123710025212121) (lf 3211591)) (node (lf 1417385) (lf 15906480331) (lf 136905372803241) (lf 3408249))) (node (node (node (lf 11476885643) (lf 1876003) (lf 11476885643) (lf 11476885643)) (lf 26941189316623) (lf 1744981) (lf 8121131061)) (node (node (lf 12013723795) (lf 131955757547606) (lf 12013723795) (lf 12013723795)) (lf 31339772796967) (lf 136903762043033) (lf 3424537)) (node (lf 3959644179) (lf 118211393167559) (lf 7181492323) (lf 3408215)) (node (lf 100617059377319) (lf 122609573945547) (lf 138004616012003) (lf 3473791))) (node (node (node (lf 43433863553039) (lf 11677769774) (lf 43433863553039) (lf 43433863553039)) (lf 1071952929991475342) (lf 9003002018649834406036) (lf 16712106216)) (node (node (lf 3691192343) (lf 128658296356966) (lf 3691192343) (lf 3691192343)) (lf 31339772715033) (lf 190221686292506) (lf 3162411)) (node (lf 157232310468622) (lf 14564270279) (lf 1612345848116297798) (lf 3490145)) (node (lf 7046766631) (lf 53331750412361) (lf 62129722712109) (lf 126453501706256))))) (node (node (node (node (node (lf 1335431) (lf 10200834072) (lf 1335431) (lf 1335431)) (lf 11342766217) (lf 62127843434513) (lf 110016382146554406048989228)) (node (node (lf 5301985295) (lf 136351119769646) (lf 5301985295) (lf 5301985295)) (lf 62125695639569) (lf 47834326425623) (lf 16846250171)) (node (node (lf 3691175943) (lf 136355548954736) (lf 3691175943) (lf 3691175943)) (lf 1531963) (lf 6510321741) (lf 3440943)) (node (lf 2214830097) (lf 14027399305) (lf 128108608643239) (lf 3408231))) (node (node (node (lf 13355786375) (lf 1335324) (lf 13355786375) (lf 13355786375)) (lf 96218878664843) (lf 132506252353743) (lf 1974385)) (node (node (lf 82209907429036952849072140) (lf 12483076154) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 132503030800529) (lf 1777753) (lf 1056881)) (node (lf 48930482233367) (lf 12483723436) (lf 15101321423) (lf 3506491)) (node (lf 352291) (lf 1679437) (lf 66527500754985) (lf 3457393))) (node (node (node (lf 2885787659) (lf 12214255651) (lf 2885787659) (lf 2885787659)) (lf 7315234829) (lf 47834460741651) (lf 1085498367650955440)) (node (node (lf 1812127763) (lf 13825253454) (lf 1812127763) (lf 1812127763)) (lf 837768498751226002) (lf 103972048137830297584173128) (lf 3547567)) (node (lf 1946378259) (lf 47834058006599) (lf 123710025113761) (lf 3359055)) (node (lf 1876149) (lf 14832738445) (lf 9150634525732254580904) (lf 3375485))) (node (node (node (lf 15944059559947) (lf 15704809578) (lf 15944059559947) (lf 15944059559947)) (lf 1360112928808026126) (lf 7852433429) (lf 136905641074869)) (node (node (lf 29139004497941) (lf 128657893703776) (lf 29139004497941) (lf 29139004497941)) (lf 1396146674501828630) (lf 123709622395033) (lf 3408159)) (node (lf 51129505521691) (lf 963883583378350214) (lf 827491) (lf 3211609)) (node (lf 100617059360903) (lf 113813078204559) (lf 138004481728715) (lf 9663963152)))) (node (node (node (node (lf 89070240874630) (lf 102264782405656) (lf 89070240874630) (lf 89070240874630)) (lf 15637749897) (lf 62128917192777) (lf 1067481769849749676)) (node (node (lf 96216999387271) (lf 117659958689846) (lf 96216999387271) (lf 96216999387271)) (lf 132503030849709) (lf 1540278906820018198) (lf 7852630109)) (node (lf 118207768879251) (lf 1414162721943142426) (lf 761933) (lf 3244337)) (node (lf 6509830161) (lf 1663051) (lf 131407143297191) (lf 3539303))) (node (node (node (lf 11208417415) (lf 548892) (lf 11208417415) (lf 11208417415)) (lf 102816082649227) (lf 123709085556881) (lf 13577380161132188991568)) (node (node (lf 97317584773263) (lf 131953878499386) (lf 97317584773263) (lf 97317584773263)) (lf 32439284441139) (lf 53332287348809) (lf 8657969249)) (node (lf 31337759285257) (lf 614467) (lf 53332555800657) (lf 3178821)) (node (lf 1400995) (lf 6241787981) (lf 108807751488355205353373736) (lf 3359091))) (node (node (node (lf 2885902347) (lf 1335363) (lf 2885902347) (lf 2885902347)) (lf 1450157) (lf 5839151123) (lf 6644457523)) (node (node (lf 5570256915) (lf 131955220676686) (lf 5570256915) (lf 5570256915)) (lf 7852204085) (lf 136903762043093) (lf 3244301)) (node (lf 1946378259) (lf 56630687948871) (lf 123709622460577) (lf 3490127)) (node (lf 56628003282983) (lf 44535523106831) (lf 59930565173291) (lf 3473789))) (node (node (node (lf 112161729912970) (lf 16644333688) (lf 112161729912970) (lf 112161729912970)) (lf 131403519221927) (lf 16443416787) (lf 66528306077753)) (node (node (lf 117110136316053) (lf 15436914790) (lf 117110136316053) (lf 117110136316053)) (lf 100617260679318) (lf 9150562459341049888920) (lf 3522847)) (node (lf 10478164982626875818004) (lf 5436416071) (lf 1876195) (lf 3440987)) (node (lf 6715398561535624495238) (lf 8191291231262545068174) (lf 9224444023324234498218) (lf 102264245534736)))) (node (node (node (node (lf 4764852231) (lf 123155503644696) (lf 4764852231) (lf 4764852231)) (lf 58827026571307) (lf 101553901350691461298487368) (lf 16175194319)) (node (node (lf 783705509597364358) (lf 126456051843126) (lf 783705509597364358) (lf 783705509597364358)) (lf 11879702673) (lf 122610110881943) (lf 208915800096860)) (node (lf 118209782145171) (lf 12550758555) (lf 6510321741) (lf 3424567)) (node (lf 53328528744465) (lf 5302214667) (lf 1044962122311188646) (lf 3342697))) (node (node (node (lf 22541666230281) (lf 827420) (lf 22541666230281) (lf 22541666230281)) (lf 6862972516324592599178) (lf 132506252353681) (lf 132507192074449)) (node (node (lf 6493974569610265067656) (lf 15033172035) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3959873587) (lf 66526426882073) (lf 3227907)) (node (lf 84628054252200188107210760) (lf 1679561) (lf 12987084341976316444704) (lf 3293509)) (node (lf 10773348927599370633250) (lf 7315496973) (lf 136904835915977) (lf 3539315))) (node (node (node (lf 10403045515) (lf 14362632278) (lf 10403045515) (lf 10403045515)) (lf 1433647) (lf 117661972979858) (lf 203416228479026)) (node (node (lf 12013707411) (lf 15369683030) (lf 12013707411) (lf 12013707411)) (lf 1482901) (lf 123709622509721) (lf 3522833)) (node (lf 3959644171) (lf 98530627489893313900199942) (lf 1013431976446263456) (lf 3244369)) (node (lf 56628003266567) (lf 1504246261309030414) (lf 1630362445917470762) (lf 3383707))) (node (node (node (lf 43431850270727) (lf 113261375242286) (lf 43431850270727) (lf 43431850270727)) (lf 1071953480082866342) (lf 16443482325) (lf 13872528070709319761976)) (node (node (lf 1677910035) (lf 16108003440) (lf 1677910035) (lf 1677910035)) (lf 100617260679318) (lf 6241738779) (lf 3309861)) (node (lf 1812127759) (lf 7047094345) (lf 1892455) (lf 3318163)) (node (lf 1384489) (lf 8781650092016033906830) (lf 9224444022773874507946) (lf 123154966773776)))) (node (node (node (node (lf 79187223900077411688054791) (lf 128653061865496) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 58827026554891) (lf 114912858316945) (lf 16040943791)) (node (node (lf 927837190347636870) (lf 12482797626) (lf 927837190347636870) (lf 927837190347636870)) (lf 16174686381) (lf 999917878962176150) (lf 2056415)) (node (lf 963870386017198226) (lf 138001260044443) (lf 15034196180) (lf 3359035)) (node (lf 15100813457) (lf 129206375243915) (lf 66528037642343) (lf 3285391))) (node (node (node (lf 900812294115631238) (lf 16107044892) (lf 900812294115631238) (lf 900812294115631238)) (lf 1417261) (lf 8855446076609772716176) (lf 132506789224625)) (node (node (lf 7674638256168252850312) (lf 16107044931) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 100617462112403) (lf 66526963769417) (lf 3416479)) (node (lf 972861642219094152) (lf 1876173) (lf 123710025212113) (lf 3293511)) (node (lf 1482921) (lf 14832771277) (lf 132506789159081) (lf 3424633))) (node (node (node (lf 13624369291) (lf 1335397) (lf 13624369291) (lf 13624369291)) (lf 25841409253391) (lf 5973385299) (lf 958549)) (node (node (lf 14161207443) (lf 136353804124246) (lf 14161207443) (lf 14161207443)) (lf 31339772796951) (lf 136904298930389) (lf 3391773)) (node (lf 3959644171) (lf 127008023060679) (lf 106993846205060452603936802) (lf 3424599)) (node (lf 96218610196615) (lf 114912858300559) (lf 130307900334251) (lf 3506559))) (node (node (node (lf 3154239499) (lf 15369355310) (lf 3154239499) (lf 3154239499)) (lf 1450033) (lf 1761367) (lf 16712106200)) (node (node (lf 5838675991) (lf 131956831289446) (lf 5838675991) (lf 5838675991)) (lf 66524279136297) (lf 190221686226970) (lf 3244331)) (node (lf 157232310435854) (lf 15638012103) (lf 1612345848116297766) (lf 3514795)) (node (lf 3825606697) (lf 62127843434569) (lf 7315742797) (lf 128652524994576))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24263fb828510f5 0x242e19683330af9 0x24360d281ab0afd 0xfca487c3830685) (w 0x98a488c3f706f6 0x1f5c372491380f2 0x24563e087068dcb 0x167c47549178f12)) (q (w 0x130c40e491991ca 0x23a426188209237 0x56c0bd491d920e 0x248620f83f2923f) (w 0x246e480891b11c9 0x22923dfc7c10f7d 0xe0c278492382b6 0x136e26d8342924b))) (q (q (w 0x19c2381c7d70e05 0x1b943bc49278b3e 0x1a6a495c17f1253 0x1de2496c6c90faa) (w 0x1f5c3ea492f8fae 0x1a6c499c7791263 0x1c7a49bc53b126b 0x10543fe471f8fae)) (q (w 0x1b0c3c5493991fe 0x1eea49ec5831277 0x24fe34d89319262 0x17224a0c7bb0ce5) (w 0xa41fa49438412 0x251e1dc890e928b 0x1f5c3d0494987ea 0x1a6c31a894b8faa)))) (q (q (q (w 0x107c2128342929b 0x109636386ee883f 0x9824a7c23104f9 0x79c17a495183aa) (w 0x1c0c3d049538222 0x255e285883e92ab 0x1f824acc7df0d35 0x1bbe377869b0d8e)) (q (w 0x256e38487a90dd5 0xfd24aec10b123d 0x3d4179495f868a 0x258e0ad817c92c3) (w 0x226a4a4c94907ed 0x98a4b2c8ff03ca 0x1f0c3884967843a 0xdfc2c585c68e23))) (q (q (w 0xcc1af81f092d3 0x9e402d85f292d7 0x1a8c2c784a292db 0x25c64ad817c92df) (w 0x25ce0c680fd02fd 0x251a4bac4270c81 0x1374341497788d6 0x1f243e5877a92f3)) (q (w 0x25f6213855692f7 0x1f1a4bfc44b091d 0x1dfc3be49818d92 0x1d363d4874c9307) (w 0x1a6c1eb89858fba 0x23ec2748684930f 0xcaa4c4c5710aea 0x10cc2ab498b854a))))) (q (q (q (q (w 0x1d3e3bf874e931b 0x1b0438b498f8e16 0x264e49485389323 0x1de44cac7d70ed5) (w 0x26663628726932f 0x1b9c4cdc7cb0e41 0x26664cc8772933b 0x3a4cfc9950f8d)) (q (w 0x2134007485b90b6 0xcac1278326909b 0xcd435e87389343 0xd841f649a38df2) (w 0x1f6e3ed869a934b 0x1c2226dc4d109b5 0x240b149a78d86 0x106c1a1416382ca))) (q (q (w 0x26a6362871a82cb 0x1ba43afc7c10ebd 0x1d6a4d6c48d1357 0x2644374475b8fae) (w 0x18d436387ac935f 0x2126424800e9363 0x1c244d9c7a90fb9 0x26de13289b58d36)) (q (w 0x9944dcc6c70e19 0x89c13c49bb8eca 0x26fe15b82ea937b 0x224444784b11139) (w 0x270e3e587c89383 0x19fa4e2c6c50dd9 0xa440e449c789ba 0x235c42b88790646)))) (q (q (q (w 0x7224e4c24f1146 0x1b1438549cb8516 0x722362c6ed04ca 0xcd242bc8d710ae) (w 0x1af437c49cd8e5e 0x1ec432a46bd836e 0x149435146f98d7e 0x272e14889ca939f)) (q (w 0x274613287030ef1 0x274e43d822f10b5 0x17ca4eac23104ed 0x1a8a4ebc6870462) (w 0x266c38a49d98c4a 0x276e175830b0e2b 0x1a8a4eec2b70615 0x1f5c3a349df8a4e))) (q (q (w 0x1db24f0c7790e8f 0x27963ae89e38f96 0xd841fa49e789fa 0x27ae1ae83f493d3) (w 0x160a4f6c7890b01 0x112c27e49ef8c9e 0x27ce3a686ea93e3 0x1b044f649f587ae)) (q (w 0x23742d888d88d83 0x1aa435288ea93db 0x27e649d876093ef 0x72238bc9150e2d) (w 0x19fc34182d9041a 0x1a9c4104915849e 0x27f626a868293f7 0x27fe0d681b105e1)))))) (q (q (q (q (q (w 0x19b42748989122a 0x3ca48ac19d0656 0x5fa4c4c2d708f2 0x1c2638486c30dd6) (w 0xfd41f6805b012d 0xfb41dd83429403 0xb441784a038aaa 0x27fc4e5826f140b)) (q (w 0x28264d6817e940f 0x2622505c41b1405 0x28144e54a0d81aa 0x9f24e5c9ff03d2) (w 0x167c2c049ff83d2 0x2116422800e941f 0x239a429c853001d 0xb4c0794a118aba))) (q (q (w 0x284e0a6883485a7 0x24c50ac22f04f1 0x28663848264942f 0x134450dc453093d) (w 0x7c60d681f0943b 0x191432183850b8d 0x774148827a943f 0x288e0a5883a9443)) (q (w 0x1dfc3ef4a259156 0x5fa376c6ed0fbf 0x15d433e4a278dde 0xb0c1794a298ae2) (w 0xe243234a2b821a 0xee421f4a2d8706 0x28be1fa83f70706 0x20d2361c6c30f4d)))) (q (q (q (w 0x9542f947a78a22 0xf043084a318496 0xcf421f4a338ae6 0x874186443f8672) (w 0x1ece3e087b2946b 0xee41d24a378e46 0x15402c80b69473 0x1f5e3eb87ae80ab)) (q (w 0x1a5251dc5f90c85 0x1afc3e48a3d8cb6 0x1ebe4c087ae8d7f 0x183a4c0c3f907e9) (w 0x270c3de4a3f8ae6 0x1c5e38b82669483 0x1bc4521c7c30d61 0x87c522c1b70002))) (q (q (w 0x1f2c3d84a47842e 0x1ec43e587869493 0x29361c5803e9497 0x1ac635986b10001) (w 0x1e8a359c37b06d5 0xc41fa47a39386 0x294632d8654949f 0xbaa529c2b70611)) (q (w 0x1c5615b83090e2a 0x1ace1fb86b307e5 0x1c1252ac2490479 0x1c863908a578f96) (w 0x29660de81bf064d 0x296e458821d110d 0x1ca252ec4230685 0x7542c146c78d8e))))) (q (q (q (q (w 0x6cc2b785608e53 0x297e38f87c68ac3 0x2292530c51b0d21 0x298e15682b70642) (w 0x299602e805f0bed 0x17da533c5f90d25 0x18d2534c05900b6 0x195a535c415050a)) (q (w 0x295c3d84a6d856e 0x1e6e3d4879a8f63 0x295e125824f04f1 0x1e62537c20504f1) (w 0x1b1c18447998f96 0x16ce2d9864094e3 0x16524aac95504c5 0x1f0c3a14a738396))) (q (q (w 0x29d621385508e87 0x8461c0837f0421 0x7d253bc5fb0d2d 0xd0a53cc6250c42) (w 0x129424f835d099a 0x127c1be836894f7 0xd742514a7d894a 0xf6c2514a7f89a6)) (q (w 0xd0c235846d0aa2 0x116253dca7f14f6 0x17ec3194a7f800a 0x1e263e087889503) (w 0x2a0e310836107ed 0x12924d2c6211349 0xd0a542c02f0066 0x25dc2514a8788e6)))) (q (q (q (w 0x191410685c692ef 0x134c1a14a898c82 0x185c3514a8b899a 0x2a3e1b184a4951b) (w 0xd0a548c4270c89 0x186c2b04a9389ca 0x11b41a14a958bea 0x2a661568320952f)) (q (w 0x1a0a1edc3db0939 0x11b422c4a9b8b3a 0x2a7e1068682953b 0x28ca0b2c42102c9) (w 0x109c1f64aa184aa 0x1a1c2f64aa38c2e 0x1c364d8870c954b 0xcaa404c809001d))) (q (q (w 0xf8424e49b184fe 0x1b243e3869687c3 0x4521872e8d93 0xe401a872f866a) (w 0x4d409b80e901ca 0xad45224a438322 0x11b42a942af855e 0x10cc1a142b5893e)) (q (w 0x2aa62358458954f 0xefc2a94aab8946 0x268c0db4aad8aae 0x2abe127832a9347) (w 0x2ac62aa83830aa5 0xdaa559c1511065 0xdf41b342118422 0x147c19e8520956b))))))) (q (q (q (q (q (q (w 0x148620a853a8a3f 0x1fb23d5c77f0f55 0x2ae64388ab780f2 0x2aee0bd89290a6d) (w 0x158255ec0ff02f5 0xafc179458d8b1a 0x2b063e586e6957f 0x1552561c99d02f9)) (q (w 0x19d2562c19f085e 0x196c33ac69b1262 0x2b1e49a85369263 0x13ec564c9e30fb1) (w 0x1aa42848acb8d36 0xdc1828136959b 0xe441cb872e959f 0x2b4e4ce830c95a3))) (q (q (w 0x127a56ac14b157a 0x26bc0bf4ad789aa 0xf1430749af85ce 0x13ec364876a8c1f) (w 0x1dae15286428d93 0x2a8a56cc5fb0ba9 0xe040204aa38a4e 0x16c43234381804e)) (q (w 0x2b06560876c95b7 0x2b760ad84ff123e 0x110e22684430e5d 0x2b7e27384e10685) (w 0x2a4a570c59d0c8d 0x10b45534a9389be 0xe540a684fe954f 0x1904128860e95c7)))) (q (q (q (w 0x18341a14ae58c8e 0x14ea573ca2d0c86 0x52c0bd4ae99252 0x1f8c0c3880495d7) (w 0x2f4010804095db 0xd842524aef8182 0x142427f4af18a52 0x1894537827c95e7)) (q (w 0xfd40158a0094df 0x13f44cb853695eb 0x1a6c376817c95ef 0x1ed257cc0870ddb) (w 0x2bee3b986510efe 0xe6c35d872b0e89 0x1eac3be47458002 0x1eae4d487628efb))) (q (q (w 0x26ac0bf49a985ce 0x100c3174afd8916 0x26b64d6817a95ff 0x2c060f285b50b25) (w 0xcaa581c3fd0a75 0x8140f84b058546 0x1a6c3ef8762960f 0x1a6a584c48d0fbf)) (q (w 0x146c5634b0b8fb2 0x2c3e2858828961b 0xbd2588c0f50279 0x14245634b1383c6) (w 0x1f243e587d8962b 0x1a443ecc69b0f93 0x3be077813e962f 0x1e2a39cc7390669))))) (q (q (q (q (w 0x19fa3c5c69b1366 0x9342fb49b389be 0x1f5449785329633 0x1d8e3bf87628fab) (w 0x24be34d87c90d2d 0x1f8258dc10b1611 0x1a6c1878b1d8d8e 0x1c76396871c963f)) (q (w 0x2c8634d82e70fc2 0x2c8e24e8031093d 0xfb2592c3f907d9 0x1a4a593c3f3005a) (w 0xbaa3e4c69b0f92 0xda424e4b298e3a 0x2c9c1b54b2b9646 0x135433f4b2d87da))) (q (q (w 0x2cc626a8550965f 0x7c2599c93f124d 0x2cd617882f3005e 0x2cb259bc10b02f5) (w 0xf042a84b398c3a 0x11bc33f4b3b878a 0x2cfe1a18a93167b 0x15f24a5c94b0d35)) (q (w 0xaa41954b418b3e 0x2d163af848a9687 0x1a0a5a3c0df05e5 0x1ccc19a4b498b72) (w 0x18bc3d186908e67 0x164c01983669697 0x2d3e2ce8b4d8b22 0x250e2c889430b35)))) (q (q (q (w 0x2cb25a8c5b10cf5 0xd0c30e8165073a 0x2d5610485c496a7 0xcd25abc15b09fd) (w 0x7f42d747378e6e 0x2caa0fec57d0b06 0x1f5434d4b5989aa 0xf544f085388fab)) (q (w 0x5344144b5b80f6 0x1dce3bf877296bb 0x221258ecb1d0d35 0x2a225afc8811666) (w 0x1841d14b618c26 0xc2a5b1c5ef0bda 0x24cc29c4b1d963a 0x2d9628489338d36))) (q (q (w 0x2b2634d8ac909f9 0x2d9e2aa84730aad 0xf4a5b4c2130619 0x149c53a4b6b869e) (w 0x2db61b0849c94eb 0x1a6a5b7c5b10c81 0x67c3f54985930a 0x1b9c0be807b16e3)) (q (w 0x53427e876d0f96 0x5f23b6c1831052 0x2dd60a68b7380f6 0x2dde179802f05e1) (w 0x2de603d89f502f9 0xb4a5bdc07b0fd5 0x6c416340d781ae 0x7be0d681ee858f)))))) (q (q (q (q (q (w 0x19aa0fac1ad03e9 0x6cc2b142d38aea 0xb160d882c48ac7 0x8e211bc1af046d) (w 0x6bc11e4239835e 0x8ee0d7823a847b 0x25a20f9c1ad03e5 0x15d4334466b8ae2)) (q (w 0x170e2b885c28cd3 0x17222e2c5710b89 0x15cc30845c98ae2 0x171e2b885c68c23) (w 0x29e24b4c5291349 0x6bc52a49a5835a 0x29e62928b3094ab 0x249a4b5c1ad12d5))) (q (q (w 0x15a42d649278d56 0xd6e196835a8b5b 0x88a1cdc32f0735 0x15a42d74223834e) (w 0xaee0d482ba8b5f 0x882303c56b0c0d 0x6940ed4221834e 0xd66196835883b7)) (q (w 0x157a1abc32d06ad 0x43c50e455f8356 0x285e3128a16943b 0x2c4a547c529151d) (w 0x1abc2904b138222 0x1d1619787448a43 0x2b42523c1a7148d 0xcc42214ad1865e)))) (q (q (q (w 0x280e2938a028887 0x247a505c3371415 0x1ae40004b318316 0x1aee35d80008d73) (w 0x235ac6b50001 0x1b2c00f40018d6e 0x7e366801e8d6f 0x6da069c6d901a5)) (q (w 0x1bcc0db46cb8de2 0x1b6637a81b68d9b 0xcd20dbc6f7036d 0x1cd419a46f18e62) (w 0x11a63ac8468866b 0x1a6a379c7e10d35 0x1f2c36f469b8fba 0x1b763e086dc8dbf))) (q (q (w 0x34a35bc7c10d6d 0x1ea436a40d38f82 0x1b863bf86e08dab 0x1b8a36bc72d0dad) (w 0x1cb400f46e38e5a 0x1bd63e1873a803f 0x1ad237bc7c30df9 0x1f1436646b58f8a)) (q (w 0x1bc63e286f08d9b 0x1b62000c7b90001 0x1ee439946d98f72 0xcd63cf83348dfb) (w 0x1ae2396c7770e7d 0x1ddc39b46b98eee 0x1aee39586ba8e63 0x3a0d6c1ad001d))))) (q (q (q (q (w 0x6cc00741bb8376 0x68e0d1800e8367 0x3a0d7c1af001d 0x6e400741b18362) (w 0x1cae427800e8373 0x3a399c85f001d 0x21ac007473590c6 0x1cee413800e8e6f)) (q (w 0x3a39fc86f001d 0x1fa4007475990ce 0x1e00381c8801f 0x722005c00b0391) (w 0xccc2af400d801a 0x15bc2b141c98ace 0x158e104866a8abf 0x2c52335c18515a9))) (q (q (w 0xcfc50547778d52 0x1e7e2938a7a8eff 0x1cc23d4c6a916c9 0x15423dcc4b50956) (w 0x5dc1ec47c18776 0x1d7c3a68501091e 0x2c2c3ed869b13c6 0x1f161ca8b6a8f87)) (q (w 0xc2a3e5c9e30e91 0x171c32347dd9336 0x1f8651f8251037a 0x54418547e99512) (w 0x213e2888828904f 0x217e00580070361 0x140c27e81511051 0x219e1e2864490c7)))) (q (q (q (w 0x268a435c42d16bd 0x8ea437c5a50b4e 0x1a52505c3210496 0x18ca53dc92d0f8e) (w 0x2b040be4ad59296 0x1f763ee86e696d7 0x5f25bec14d166d 0x2e061ec8b7f93e6)) (q (w 0x1fac414807b029a 0x1a8a5c1c183033e 0x18543514b858c42 0x2e2602d83a4970f) (w 0x28fa5c5c3f507da 0x2e36320864704a2 0x221456c879b0d35 0x213c3484b8f9106))) (q (q (w 0x41435d4b918f8e 0x2e560bf81091727 0x54434b899f09fd 0x278c5854b978a22) (w 0x10dc5bd83d49733 0x14445714b7b87f2 0x2d3e2ad8b4e9737 0x8ea22bc0df08ad)) (q (w 0x1e8c3494b9d80b2 0x2b0e561830c973f 0x2c00680071089 0x1d3c03d83d4908b) (w 0x1fac43b8959072a 0x220c1fc842f0836 0x101c5bf83d49743 0x1c40be4b7f80f6)))))))) (q (q (q (q (q (q (q (w 0x2e960a285009747 0x20a45d3c14d1579 0x2ea60c1819d1016 0x22145d5c5fb125d) (w 0x12dc5a24bad9106 0x1e642ea4b458dd2 0x2b562fd8ad4975f 0x2af25d8c20505e1)) (q (w 0x109c2aa4bb38dde 0x2ede05a8142976b 0x2ee64ac89c502f5 0x13fc5ddc45115a1) (w 0x17e458b4bbd89fa 0x2f064cf84fc977f 0x2f0e27e89e50915 0x2f1622584b701fe))) (q (q (w 0x1d225e3c61b0d45 0x17ec3e28395175e 0x21dc5b188830aba 0x202c0a68bb28e93) (w 0x2f2656084fc975f 0x674405814d157a 0x17e43224bcb8306 0x2f0434a4bcd8d2e)) (q (w 0x2c5a5e7c1511783 0x196c53d4bd18bf6 0x140c5eac88717a7 0x19442e6869097af) (w 0x26543eb89c309f6 0x173632d87bb0f7a 0xf625ecc9e31735 0x2f645854bdb8e9a)))) (q (q (q (w 0x2f760a88ac897b3 0x1a54413864d09f9 0x1f1c4cd89e317bf 0x2f860a8892d1616) (w 0x19fc5eb4be390e6 0x21fc1a1847308ee 0x2f96156865497af 0x2f9e443884f17a5)) (q (w 0x2eba5f4c61d0d45 0x2ebe0c1843d0336 0x10f25f5c44b1591 0x2ee25f6c551033e) (w 0x9343084bef81ea 0x2fce4a1888097e3 0x2fd64ac89c51751 0x22025fbc0f50945))) (q (q (w 0x3fc5a24bf9969a 0x674405844b1752 0x2fee2ce8bf8968b 0x25825fec02b0359) (w 0x1d8c2454bff855a 0x129c600c0ff12b2 0xd1c5684c039016 0x1942603c351180b)) (q (w 0x2bf2604c55b0cb2 0x2bf625b80ff0316 0x2d3e3288b4f0ce1 0x1ec605c14d0dd9) (w 0x1e72607c829181b 0x303a303c6070e62 0x1e6c3b0479d8306 0xd3c2ae84890baa))))) (q (q (q (q (w 0x257a607c44b072a 0x2fca4afc48d00e2 0x2fce43f8345069e 0x2dca608c5fb0f91) (w 0x1d3c5bd4c138dde 0x2f1c5af4b7b92b2 0x62c55e4c158cb6 0x3066106832a982f)) (q (w 0x20a460dc14b16e5 0x30760c1819f0fd6 0x2fca5e7c511179d 0x180c4d14bf38ab6) (w 0x9fc31a4c1f8c0a 0xaaa337c66f0656 0x19da610c32b049e 0x19c43d087bb0cde))) (q (q (w 0x196433f466f8f76 0x1ecc611c6510cef 0x2a845b187db0ab6 0x309e31f832a984b) (w 0x261a614c5b10d05 0x30a44408987869e 0x309421b87eb00f6 0x21dc2ac83f90d42)) (q (w 0x149443c844b0a4e 0x2f9c26f8bd70aa6 0x18ba612c87f0686 0x2d742804c2b9296) (w 0x220c1ca89590ee6 0x21e443b844b184a 0x2f5c2a985250a4e 0x21fc1a18be709be)))) (q (q (q (w 0x2fa62938be896bb 0x20a45ac8baf10f1 0x1a8c309861b167e 0x137c5eb855116ba) (w 0x2cfe5f3887f0686 0x2ebe41485111795 0x21e2612c0ff144d 0x2d7459f852517ea)) (q (w 0x1dcc5cd8828967f 0x2fb25aec87712b2 0x21fc1a184df17ae 0x2d744414bed97ce) (w 0x1d041ac4b3f967e 0x24b45c84b5d8d76 0x220c2fd89b30cb2 0x2cfc53a888517d2))) (q (q (w 0xd0c5f384df17ae 0x110424f49b390fe 0x1a7c5f68552967f 0x2f5c43f834309be) (w 0x30725c8cbe71366 0x154c43b86f3084a 0x21fc1a184df0d3e 0x2fb65f389b317ae)) (q (w 0x21ca5fac60b0c85 0x2fb64d9868717da 0x2fb4441839516f5 0x1a7c2a888771722) (w 0x2f5c43f834309be 0x2d2a5bdcbe71366 0x19fc288859d0cb2 0x2f825c8c8290d06)))))) (q (q (q (q (q (w 0x30b64148bed8a22 0x2f7e288815117bd 0x1a1c44185fb1721 0x22141fc8c2d10e6) (w 0x15445bd8a7509be 0x137c5eb89b30d3e 0x26ce5f3887f0686 0x20a40a6865b1781)) (q (w 0x13f25bdc44b0a06 0xf5a5c8c14d0a22 0x1ecc3a7865117e6 0x1ec32d87db12b2) (w 0xfe4217842d0fd6 0x21e42258b7b0ab2 0x26cc55686a10a4a 0x2d1a5bdc88710ee))) (q (q (w 0x2dd43f54b4781c6 0x1bcc0cf842516eb 0x1db25e0c8290306 0x21da3b6c8290a22) (w 0x13ea5bdcb7b1782 0x15745fd4afb95f6 0xe542e68afb0ce2 0x21cc34388830abe)) (q (w 0x21dc43c844b179e 0x12922e6c65b0d3a 0x140c5e94bc1868a 0x2e8430d8b4e97af) (w 0x129c43588790896 0x26cc3ed87bf0f66 0x2e862fd869290d7 0x2c2c4e18c151106)))) (q (q (q (w 0x129c2aa842d110a 0x2f9e4d98bd70cb6 0x1f6c3d987bf169d 0x24fc3384bf396be) (w 0x1824320859d17f7 0x2d3c4404c158cb6 0x1f0c3d987bf069e 0x305444183950fb6)) (q (w 0x150c43c844b17e6 0x26cc5f386a10a4a 0x221c32d84a710ee 0x2b2e1ca8aca969f) (w 0x155428185cd1051 0x1a7c32d84a710d6 0x143430289a28b9b 0xc0c2d486950d26))) (q (q (w 0x24c433789c3060a 0x10b44428b0b125a 0x202c5eb855507f2 0x2d3c34f85cd09ae) (w 0x210c43a887d0cb6 0x129c44389b3074e 0x1cf41ad45cd96f6 0x211643f884486b7)) (q (w 0x122427d83cb0a65 0x25643af89e31306 0x1942435c7db1616 0x100c3ea44f389e6) (w 0x21ae225886a8fab 0x1a425a7c65b162d 0x14245e94be78bf6 0x1162616c88717e7))))) (q (q (q (q (w 0x30be251849d01be 0x20a2618c6870d45 0xe143214c338326 0xaa43234c358c8a) (w 0x30e60f282f4986f 0x30ee1d783ab07a5 0xab416f82f310e1 0x722438c0f50caa)) (q (w 0xeac2ea4c3d8f06 0x21c424543ab876a 0x1a544bd853690e3 0x30fe32d8be692f7) (w 0xf52620c0d7027d 0xdfc2c94c43871e 0x10940bd4c458b36 0xd942514c4781ea))) (q (q (w 0x312616882c486cb 0x264c0bd4c4b8642 0x2dec2538c14989b 0x221c1e48613085a) (w 0x3056616887b1366 0x202a627caa70aa9 0x300625384e71802 0x13ba628c50314f5)) (q (w 0x21fc6278551033a 0x314e4d9842d067a 0x314c281844b1595 0x30b443d8c151106) (w 0x2d146274c1590f2 0x21ec19c888710fe 0x196c43c8c51185a 0x2dea60acc15110e)))) (q (q (q (w 0x21ea629c5cd0a8a 0x21e42258c2d0eda 0x1db462885588edb 0x112c62984331802) (w 0x221c1e4865b182a 0x3006616887b10f2 0x173260ac34f0911 0x30b443d83c90eda)) (q (w 0x21ec5a288868edb 0x24c25a2c879185a 0x1ecc3af84a710e2 0x1a52438c65b0fb6) (w 0x2d145588c518a06 0x270c616887b0eda 0x1db6443865b1616 0x22025a2c22b0c21))) (q (q (w 0xdec55085910e92 0x156c2ac83f9070a 0x196c225865110e2 0xcdc3ed87b3110a) (w 0x1a7c6008879110e 0x1db41e48c530d42 0x221c5eb8c2d10f6 0x21ec37984251752)) (q (w 0x2a923a4c879185a 0x50a3b6c5f7168a 0x154a438c141141a 0x28362928c4f099a) (w 0x1544219842d1365 0xce41af8c2e8867 0x2f5e07a8b3e968b 0x300615684410ca9))))))) (q (q (q (q (q (q (w 0x2b143f5879d0b99 0x26cc3a485250792 0x2dea3cecc2d10f6 0xf243ce85cd0a96) (w 0x20a22e6cc2d10f6 0x2ac40c1819f16ea 0x30b443d87490a4a 0x148c2e68959138a)) (q (w 0x17362e683370672 0x5040a180d501e5 0x1d2630986a281ab 0x17b42fb83c517e1) (w 0x164401981ee8f3b 0x13642514b758b26 0x129c33f4b7b86be 0xd0a616cac717e3))) (q (q (w 0xd92629c4d9099e 0xdf45a64c558232 0x138c1a14c578b22 0x129c56344eb89d6) (w 0x11cc1df890e98b3 0x316e2dd8682921f 0x1a0a62ec6090c81 0xb4c33f4c5f8b6e)) (q (w 0x2a4095817e98c3 0x318e1c286828257 0x8825b8c40716e1 0x194237bc6cb0dee) (w 0x2b42632c7db0f66 0x16742c04c6782aa 0xb4a635c67b18d3 0x19dc34a4c6d85b2)))) (q (q (q (w 0x24b43e3850918df 0x31ce43d85cd18e3 0x156263ac5bd0d05 0x10ca63bc5031752) (w 0x2a9434f887310c6 0x31dc27d838f0bda 0x15844ac89c50ee6 0x182421686830b62)) (q (w 0x31cc3098c5b1366 0x26ca219c44b0b9a 0x156263bc339067a 0xf141e0862f16e2) (w 0x2dc649687a10bf2 0xe3c2f6855b1845 0x308e30d844b09f6 0x1a1c4398be11051))) (q (q (w 0x317c4d98b711846 0x1f6c3d9884f0ee6 0x2214341859d12b2 0x308e63985cd0866) (w 0x18bc32f83ff15a1 0x2ea42ab43ff8d22 0x5dc1eb462f87f2 0x21ca317c6a10c5e)) (q (w 0x17e43178aa502b6 0x1604063801907fe 0x22042b0834f091e 0x13f427d838f1846) (w 0x1d8c3b98789109e 0x1e843e389c50e9e 0x167449689590fb6 0x21f42198683110a))))) (q (q (q (q (w 0x112c63985cd1086 0x2d6453f83688033 0xdfc2928c770b62 0xee41dd8a7887ff) (w 0x2a9460e88728867 0x16744ac8b71138a 0xf241ff8885155a 0x26cc30d85850866)) (q (w 0x31dc617868306fe 0x173400c88790a4a 0x6fc169462f98e6 0x18bc59789b38b8a) (w 0x1a0c617837f07fe 0xf2400c88790a4a 0x666398c770b9a 0x213c565864b0d21))) (q (q (w 0xe544968b8f0f8e 0x6444188850bf6 0xffe2e686830b62 0xd3c43c8525185d) (w 0x2a6c2be462f868a 0x15743ed87890c5e 0x6444183ff1102 0x666398c770b9a)) (q (w 0x30da1ffc4491775 0x1ddc0cb87eb0862 0x185462984dd1016 0x21ac44288790b62) (w 0x129c2e6887f0faa 0x192e43d85090032 0x3052427cc330a6d 0x2c3c427486b8896)))) (q (q (q (w 0x202c496877910f6 0x1d8c435887909ba 0x129c325888112b2 0x21ea325c0190b9a) (w 0x202c4968779109e 0x2a9c62e484f89ba 0x112c2748c0294ff 0x173432584d510f2)) (q (w 0x1f7c43540198032 0x192e07e817a8b9b 0x1dcc245817309f9 0x18241a141738ec6) (w 0x18841b0859096e3 0xfb41be8b2c9777 0x213e253884e9807 0x112c4ac8173158d))) (q (q (w 0x129c43d884f10f2 0x24b43e38c6e82e7 0x22042ae857c909f 0x30761f68969068a) (w 0x19fa611c15b09f9 0xa7c4228c338cce 0xd8c4a284a2986f 0x317604683f6928b)) (q (w 0x213a62fc46f0685 0x1d0c1cd417382e6 0x16c40f8439b939a 0x5245ca47438b7a) (w 0x1df43194c7382fa 0x198415886528efb 0x122400d835898f3 0x56c0c04c7b8916)))))) (q (q (q (q (q (w 0x5ce0b98bd498fb 0x2f5619c835d185d 0x1cf263fc05907e5 0x7442bf4c818de2) (w 0x42c0bf4c838b4e 0x321e1c783f2990b 0x7ba644c3450af9 0xeec5434c8b8056)) (q (w 0x25643b984fe950f 0x323e1d083f2991b 0x1902490c39d1241 0x16c44b48c91877a) (w 0x2972649c41d0c2e 0xe7459c441d883a 0x2e241fa4a5d866e 0x1f8259cc36112d2))) (q (q (w 0x95432247e1877a 0x2e3264ac29f1713 0x1f845444c919922 0x325e1c783f68fc3) (w 0x60264cc5b50ed5 0x326e0ad84ff1582 0x213a64ec3bb152d 0x15f2427c777094e)) (q (w 0x2aa45784c9f86ee 0x128c06f8b6c9943 0x2bc2651c3610a52 0x250a652c0e101b6) (w 0x1ed2653c5910712 0x196432a4ca98ec6 0x21ec58781729957 0x2c3e10281ee82e7)))) (q (q (q (w 0x1222656c44b0915 0x196c5af4caf8896 0x27964f2848e9963 0x157a659c7df195d) (w 0xcdc4a183ed073a 0x221c5448cb0996b 0x31dc0b284d506c2 0x21fc00c887702e6)) (q (w 0x32cc43c4cb1894e 0x1dfc1e283451962 0x15542538523066e 0x31dc0b285270aae) (w 0x21fc00c887702e6 0x2d7c1b08cb49967 0x5cc63b81650a4e 0x221c43f801910ee))) (q (q (w 0x166c0578af496bf 0xef43f0855f0c8a 0x2be1fa83ed073a 0x2d7c0578bbf1961) (w 0x134c54588870cb6 0x31dc0b2852709aa 0x21fc00c887702e6 0x129c65988290a22)) (q (w 0x21e42258bca815f 0x14440b980af16bf 0x221a057ccb31052 0x220c61f8c1d1536) (w 0x21cc3c489c3154a 0x22145f087db1616 0x158459d88290a22 0x154429183bb12d2))))) (q (q (q (q (w 0x21fc63b8165015e 0x6443b81730a4e 0x14445528be2977f 0x31dc0b289690ac2) (w 0x6443b887f02e6 0x220c3c58c1c9797 0x2efc320859d1796 0x148c1dd8b3b1052)) (q (w 0x31dc0b280af0aa2 0x6443b852710fe 0x266418640af82e6 0x32cc0578b5e977f) (w 0x2be41481730a22 0xd2c32f80f90e5d 0x32bc328848b0036 0x13a443c880b0896))) (q (q (w 0x21d443e84a709aa 0x140c5d640f99086 0xe641c980f90aa2 0x1f6c5c787630f66) (w 0x594293855d12b2 0x220443f817318ee 0x185c30e88830c42 0x3e600c8877015e)) (q (w 0x196c61f84f3171d 0x1ecc30b88850aba 0x221c58589c30fb6 0x220c310888101f2) (w 0x2bc00c88770c3a 0x2be15682f08033 0x21ea07cc3290c89 0xc8c43941738d52)))) (q (q (q (w 0x278c5d4855510c6 0x21ac3b2875d084a 0x129c26a88790896 0x16f442285b11102) (w 0x1a9c44286a5110e 0x2da4439434b8032 0x1b9c34385f11336 0x5341ca8b731106)) (q (w 0xd0c41483bb1706 0x154461b862f0306 0xaa43f5834b0aae 0x21dc43f8645053e) (w 0x5cc2b088810b7a 0x1a9444385b10b76 0x13ce00c86a7110a 0x21fc549860d0695))) (q (q (w 0x1a9444386a7110a 0x2d645af434b8032 0x140c1a1882908da 0xd2c2ab85511676) (w 0x21fc2d885bb09e6 0x1a9c442817310ee 0xd2e00c86a5110e 0x220c2af8c0f17f1)) (q (w 0x135426f8a7f10f2 0x1a0c25384e51526 0x21fc1a586410bf2 0x1a9c442817310ee) (w 0x1a8c00c86a5110e 0xd244f18bbc8697 0x2dcc5bc86e706a6 0x60c4148511029a))))))))) (q (q (q (q (q (q (q (q (w 0xcac1a4c84310fa 0x21dc31f85b11102 0x21fc553845d07f2 0x10dc3f586a5110e) (w 0x1a9c44281730696 0x137c34144f38032 0x13cc00c86a5110e 0x1a9c442834b154e)) (q (w 0xd2e00c817310fe 0x2bea279c0fd135d 0x303c2ae868b0d1a 0x129c26a88790896) (w 0x18361ca86a5110e 0x534317cb6b1735 0x67c3f5882900f6 0x220c30685570306))) (q (q (w 0x221430a86131102 0x5cc1a580190d4e 0x2b8a306c8770032 0x1ec346c14d16d6) (w 0x11dc1a485529087 0x117426f87eb0cf6 0x2a9c21b86371102 0x1a9444288870c2a)) (q (w 0xfe400c887f0d4e 0x18de363830c8693 0x5cc1a583490c19 0x19021a4c01910ee) (w 0x621a5c343078a 0x112c5d7460d8d52 0x221c26a88790fd7 0x300a431c0190d4a)))) (q (q (q (w 0x15541dd83c516de 0x21fc54984d510c6 0x109c30b86a5110e 0xd2400c86a7110a) (w 0x3e2431c60d10f6 0x11dc33f40f98c2e 0x3e459d852310d7 0x155c53a86a5110e)) (q (w 0x1a9c442842710c6 0x183443d80190692 0xd2615b89da81f3 0x2a4a306c5b10b21) (w 0x2e4441448638836 0x112c245875d13c6 0x13a440580ff094e 0x3e40b9852510f2))) (q (q (w 0x1a9444341738032 0x5ce00c81731053 0x156243bc6a70031 0x22140b987eb184e) (w 0x21ec292887910ee 0x3e607c80190d52 0x19fc3f5c47718d9 0x5cc34180f910ef)) (q (w 0x1dea00cc0191052 0xb4a07cc5370d7e 0x1afe33e817388ea 0x1df620a877d0a41) (w 0x20a628d819512f5 0x13f243dc2d70279 0x37c0d6487d82a2 0x135c251497b805e))))) (q (q (q (q (w 0x2bee2258af6935f 0x252259dc2310641 0x2a3c1b184a308d6 0x16a42d58c1e951f) (w 0x2d7e32d889c8b57 0x55e0a981570d75 0x2da60aa81590d71 0x21225bcc2d10641)) (q (w 0x2e0e44a800d0016 0x2c3a5c7c65b0ca1 0x2e0a587c02b04da 0x23c13d4b83800e) (w 0x2eb614d82789753 0xfda5d7c28f04f1 0x7cc13e4bbd8126 0x112c4f34bcb94de))) (q (q (w 0xcc13e49e7995e 0x9ec52a827c97c3 0x282607f8a0894ab 0x2f8e26f8a7f1525) (w 0x1a8a5fcc1e10b25 0x115a607c6450bc6 0x265c27d445788d6 0x17bc1de83a2932f)) (q (w 0x27841ea4c1d8bee 0x2e0e44a8b8293c3 0x32b261bc4290aa9 0x32c64ac8c778ec6) (w 0x2e405e820b0701 0x83c1c68aee817b 0x8240f940c18182 0x32ce3df892695df)))) (q (q (q (w 0x2e0a65ac1e104ed 0x32b265bc3250646 0x5340be4cb98eb6 0x28d452f8a769977) (w 0x32fe0e58264997b 0x19fa660c7890afd 0x19424d9c6831366 0x19643404cc39496)) (q (w 0x33164dc8cbe8d03 0x331e24e897b0945 0x992525ca4b0ca5 0x8744aa470d8e1a) (w 0xee421d49559502 0x332e06e81b09993 0xfd251cca3907e9 0x8bc625497792ee))) (q (q (w 0x333e0f482f4999b 0x33460d781ad04f9 0x16442cd820903dd 0x3356390830c99a7) (w 0x166a390c7210611 0xd846694cd786c2 0x6fc16382f299b3 0x291266dc2f503e2)) (q (w 0x32f20e7c1d7039e 0xa143f74cdd8a36 0x338615b865499bf 0x98417582131531) (w 0x338e30e8c309533 0x17c2672ca2911f5 0x32041ab4ce78ac2 0x26e41304c81865a)))))) (q (q (q (q (q (w 0x15c45dd88ee99d3 0x25dc5784ceb8ade 0x25224bbc3611506 0x2912249c46b0926) (w 0x128a676c3330ace 0x1b2677c38906fe 0x1842036c0010d9e 0x1c8413346cf84aa)) (q (w 0xac016859a8e43 0x33ce0e580ae99e3 0x26e436382610612 0x2906520869299eb) (w 0xfd267bc1d511c9 0x185c2118b8d06fe 0x33ee2d8859299f3 0x33f613f81cb04c1))) (q (q (w 0x1552570c3f915c1 0x1d5420b4cff950e 0x28b45b84d018de2 0x340e431855496e3) (w 0xb1a682c37f06d5 0x1a45224d0785a2 0x3940b74a4580ce 0x1574329414f829e)) (q (w 0x185c2dd86409a13 0x17bc1de85f69a17 0x21c03c87f29a1b 0x344607e8a269a1f) (w 0x18d2689c34f07ad 0x21c5134d15880e 0x33de67b88909a2f 0x20c268cc10b0915)))) (q (q (q (w 0x34764508d1b8296 0x347e457814b107d 0x17ba690c51b0a6d 0x20fa691c6130c16) (w 0x1abc57f4d25829a 0x343436785ee95ff 0x1b06360874a8d9f 0x22c23a5ca710de5)) (q (w 0x203c44488a5122a 0x88435c870094e3 0xa4414580069a4f 0xa44145885e9a53) (w 0x9dc125823c9a57 0x2c003884c9a5b 0x1f2c1ea4d2f9152 0x6bc0d682768f97))) (q (q (w 0x2bda698c00b000e 0x15c5fe4d338962 0x34ba02bc27904ee 0x8bc0d74bfd801a) (w 0x34c60068d309a5f 0x28fa69ac61904ed 0x34de32186470782 0x2f3a69cc31904ed)) (q (w 0x34f62258d3b8cb6 0x34fe28d84050a71 0xd9a6a0c24b0641 0x112c5e74d43988a) (w 0x351e1a2859a9a8b 0x157a699c44b1a65 0x35262cc85970c36 0x352e2028415119d))))) (q (q (q (q (w 0x35360e2860b143d 0x353e42084c31009 0xb1a6a8caa70c8d 0x157c2c94d5381c6) (w 0x2294285882c9aab 0x35663a383d49aaf 0xf4a6adc62314f9 0xe541ea4d5d872a)) (q (w 0xd145ed87709abf 0x79c17b4bdb89f6 0x187c3438c1c85ef 0x358e1de8a8a9ac3) (w 0x19526b2c61b0b31 0x2ab42914d678fae 0xd3c4464d698aa6 0x35b62ae88969ad7))) (q (q (w 0x2dc05f83c300dd 0xf0e2398522816f 0x35be1cb83910885 0xa446b8c3230019) (w 0x8c46b04d738516 0x253e30f894e9ac3 0x17da6bac4a70aad 0xce421e4d778462)) (q (w 0x2d326bcc5571ad2 0x148a6bdc33b0ae2 0x1e9a6bec3370672 0x35f455847a78a12) (w 0x35fe26180f89563 0x34d430c82311a6d 0x35563438d549b03 0x360e21784350685)))) (q (q (q (w 0x3616014802f04f5 0xbd41788ccb0d42 0x362630f8bae9b0f 0x19f433f838916a9) (w 0xce45aa86829b17 0x36366c582d308ea 0x10ea6c7c6a70d25 0x100c29c4d91867a)) (q (w 0x36562cf86309b27 0x16ca4d7c525135d 0x185432145b38c2a 0x1d3c1ea4d978b62) (w 0x366e1ca8d9992b2 0x28c26cec07104f1 0x18542e34d9f871e 0x195a6d0c6450c92))) (q (q (w 0x2a9c2a84da38f66 0x369e1ca84fe9b4b 0x1d726d4c46f02c9 0x14945ac4dab9386) (w 0x330e661857c96b3 0x1164617800506d1 0x1a9c2fd8c2a9b5b 0x36be10e85d69857)) (q (w 0x268a4c7c98f04c9 0xfc201bc039006e 0x191a1f7c3ef0d42 0x18842e243f18c2e) (w 0x24f434d4db18c2e 0x544646493d8aba 0x22c425b880e991b 0x36d61c285c89b67))))))) (q (q (q (q (q (q (w 0x36de47184b119c9 0x36e625884b7102d 0x36e441184b311d5 0x234c26188149b73) (w 0x36f6148832a9b77 0x10f26a9c2d51aa5 0x14026dfc339067a 0x36ec46f4dc18896)) (q (w 0x12cc4614dbb9b72 0xb541784dc39026 0x127c6a982f29b8b 0x188c4ff4dc78cfe) (w 0x1ebe3d7869293ff 0x372624e837f1655 0x372e32282551a61 0x116202cc05904ed))) (q (q (w 0x3741634dcd88de 0xfa6e7c2f505e2 0x8cc4b64dd1870e 0x16602c827a92db) (w 0x374e19b8adf1319 0x375621384371a1d 0x34dc33e847516e1 0xc541784b718d06)) (q (w 0x32a432b4dd79b9e 0x9ea654c44b195a 0x33e26ecc20d0412 0xe944884cf9866e) (w 0x16f469b4911866e 0x192e0c2864a9bb7 0x377624e837f0d05 0x377e25386831b75)))) (q (q (q (w 0x3786152829f1705 0x378e44d84031119 0x22326f2ca8b0aad 0x1fc35d4de7810e) (w 0x125422b4de98e72 0x183e2b9860e88af 0x275a5aac57116a9 0x18545b749d78c3e)) (q (w 0x2a0e2948a8296df 0x32626f5c1991609 0x14a45b64c998c2a 0x2a063538a8096db) (w 0x342a42fc00d10bd 0x1a9451e44238846 0x29de3538a769a17 0x362265ac6231969))) (q (q (w 0x1a746aa4d898452 0x335e3108cd69aab 0x251217bc11905ed 0x14a45ea49458a52) (w 0x2e9e0c28ba697ab 0x356a676c1ab19d9 0x1abc6c94d5b8d42 0x25b630f896c9b27)) (q (w 0x1dfa6eec4d91bb9 0x14a459c477f867a 0xe6e197839a9673 0x2f2a5f1c61317c5) (w 0x1a9c65e4bcb8c4a 0x1db6343876c997b 0x349a4bbc52912ed 0x188466c4d27834e))))) (q (q (q (q (w 0x33763578cdc99b3 0x35326c5ca291b15 0x6f46ed4d4d837a 0x2cce3558b329bb7) (w 0x2d4a498c6a51261 0x7145734b538a4e 0x2d2e3538b4a95cf 0x29fa3eac6af0fa9)) (q (w 0x15ac60f4a7f8c26 0x1df6357877c983f 0x16aa607c613181d 0x1aa441445ab8ad2) (w 0x73e0d281ce9053 0x19ba437c56910dd 0xc04e466f8d56 0x14090409b8136))) (q (q (w 0x13645ea409d823e 0x4863128d5a823f 0x30fa3bfc5270efd 0x188459c4c3f8d56) (w 0x25de31089769673 0x124a666c0091999 0x184c6a644918922 0x2a3e2948a8e8927)) (q (w 0x2224aac6a712a9 0x2ff26a6c0010da2 0x2be44394bfd9152 0x356e2888d0a90e7) (w 0x15fa6f6c4470e61 0x162c5774def8aba 0x260c29b4df18066 0x10144184df38a36)))) (q (q (q (w 0x93411e4df58fca 0x19fa6fbc27700b2 0x35f46d24df99526 0x37f608e82f29bf7) (w 0x160251fc337147d 0x72c13d4dff869e 0xee41d14e0180e2 0x38162b98b629c07)) (q (w 0x38262b78e07867e 0x382e163800503e1 0x190a706c2d11bae 0xbca707c5710ae6) (w 0x77450f4e1185a2 0xbba709c61903d2 0x385600280291a0e 0x362a51fca3f0b8d))) (q (q (w 0x1843594e1783d2 0x386606e8d068d67 0xbd270dc2f505e2 0x17402b4e1d9c2e) (w 0x164c62285c880bb 0x11b421e8550988b 0x29da70fc339067a 0x140c6854e218a22)) (q (w 0x38960f28dce9c47 0x17bc2f68061046d 0x38a603b80a89c4f 0x1a8a715c2051b9d) (w 0x8146eb4e2d8d12 0x38c62818c4e9c5f 0x2312719c2d90cf9 0xbca71ac7f7080e)))))) (q (q (q (q (q (w 0x184271bc67d05aa 0x241271cc5ef1a1a 0x334271dc8fd0b3e 0xa44694800b001a) (w 0x3439a4e3d8516 0xa441458d290016 0x2c006873e9c7f 0x166a720c8fb000e)) (q (w 0x32b44694d439a86 0x39161ca85009c87 0x102723c3950bb5 0x109c0d04e49871a) (w 0x24405d4e4b8856 0x393e1048d369c9b 0x394619283231a61 0xbca35fc6bf0d05))) (q (q (w 0x177c3214e53822a 0x39562928c308bbf 0x2f1272bc44b0ca1 0x196c47d4e598a22) (w 0x3432d873e9cb7 0x397672d80070016 0x1c005800d0365 0xaf442f4e5f8ade)) (q (w 0x398e00681ac9cc3 0x11bc1694e658016 0x1f1a734cdc91ccf 0x14444204d679ace) (w 0x39b61c784fe9cd7 0x19ca737c4771365 0x18944ef4e718b3e 0x39d631186a29ce7)))) (q (q (q (w 0x39de0a481470d75 0x14e273cc0fb0d75 0xe842fb4e7b882a 0x29dc3d18a809cfb) (w 0x2eb630c8bac8f47 0xbca54aca950be5 0xbc0f18e7f9cc2 0x3a0634385ee83c7)) (q (w 0xbd2741c4b71959 0x1a0a742c02b0052 0x4721c1c3850706 0xb4a743c4d509d2) (w 0x79c13e4e89857a 0x292e525857e9d17 0x3a364a7861f14d1 0x17ba747ca490ca5))) (q (q (w 0x2a22748ce3904a2 0x28fc69b4e938bf2 0x3a5608b82f2947f 0x398274bc1e905e1) (w 0x3a6617982f503ca 0x2f4a74dc7a11501 0xa945484bd38d4a 0x3a762de86be9523)) (q (w 0x26274fc2911969 0x3a862fb8a6907be 0x1afa332c665036d 0x82c4384ea38b72) (w 0x67419585530417 0x3a9e1188e9e9d4b 0x277a754c19d0655 0x1a7430649df8c42))))) (q (q (q (q (w 0x1ebe3d786528c1b 0x3aae4ac874f07b1 0x206c005800d1011 0x1d62404c81b000e) (w 0x23cc006800b000e 0x3abe37789629d5b 0x3ac60068007035d 0x34005800710a5)) (q (w 0x77c13b4eb39192 0x14d20efc2a50c32 0x14d603e839513c2 0x1ec632987b104c1) (w 0x276a4f0c7b30dd1 0x142c29a4eb58202 0x20b445287ef1142 0x18545ba4535915a))) (q (q (w 0x16275cc5b11d6f 0x2a5c5914ebb83e6 0x3af630c8018952f 0x3afe08580fd1029) (w 0x3b06444821d1131 0x216a761c6ad1265 0x3b16005800d000e 0x3b1e0ca81930fc5)) (q (w 0xc015823d04f1 0x3b2e0a6882c9d93 0x3fc4514ecd82b6 0x3fc4474ecf901e) (w 0x2232768cebf101a 0x1fda769c8991abe 0x3a76ac18b031a 0x238c7624ed78016)))) (q (q (q (w 0x3400387349d8b 0x1ffa76cc8ef0016 0xab459a4edb80f2 0x33a667486f29dbb) (w 0x3b7e44e81d51201 0x14b445084050a69 0x65641687ef032a 0xfc229ac6150b25)) (q (w 0x21c4954ee18856 0x1a9c34d492b9b26 0x3b9604383d89dc7 0x192a773c10b05d1) (w 0x84c1304ee98296 0x7e416781b69dd7 0x44c0d74eed8ada 0x21c462410f821e))) (q (q (w 0x3bc60438a189ddf 0x2e4263ec08718f9 0x1fc35c4ef39582 0x3bde3b18e429deb) (w 0x2fc2670c44b19c1 0x1a5429b8ef98cb2 0xe1c056803e9df7 0x15d42b8867a815b)) (q (w 0xd3c1ca88fc8cf7 0x2b7a77ec3d707aa 0x101c56a4eff9072 0x2efc27f4f018d4e) (w 0x3c0e03c817c977f 0x24fc3394f0582b6 0x3c1e2898730927f 0x2cca784c65b0d25)))))))) (q (q (q (q (q (q (q (w 0x144c39c4f0b8cb6 0x12fc58145138a2e 0x145e28b8f069607 0x3c1e0f6811105e9) (w 0x1ce2786c5fb1e11 0xbec35e4f0f8b52 0x1c46434f1185fe 0x28560458a14990f)) (q (w 0x14e2789c79b0bad 0x24c13c4f158a12 0x3c6628d88329e2f 0x16c433e4f1b94ee) (w 0x3c7e274867e9e3b 0x3b8a790c0f5144d 0x1912791c5fb1e26 0x18dc3794f25886e))) (q (q (w 0xa5414788568c6f 0x3ca6437857e9e4f 0x155a51dc59d1475 0x2c72795c5270852) (w 0x140c2ac4f2d82b6 0xadc7964f2f894e 0x146c20289329e63 0x174427f4f339066)) (q (w 0x186435145d18d2e 0x3cde16c83269e6b 0x3b4279cc42715b5 0x271414c891f1d52) (w 0x1a9c39388d311ba 0x56c796830b0d52 0x3cee451888f056e 0xc3479ec99d0301)))) (q (q (q (w 0x1fd40c388329e7f 0x60c19582971e83 0x1b0c7714f3b9e76 0x1a9c20a8f149e87) (w 0x3d1628d89329e2b 0x3d1e35388d3082a 0x1ac27a4cd830aad 0x106c56f4f4b820e)) (q (w 0x4c1ba872e9e9b 0xecc0228467018a 0x5ec29b85390d2a 0x1f1c0b8816f02fa) (w 0x1c7c37089c51306 0x52c28d830b0e4e 0x142462640458d52 0x166a062c6a902b6))) (q (q (w 0x29321d9c27b07d6 0xb5c09e813b004a 0x119e0158aee87d7 0x21f2370c1650aa1) (w 0x52c58e471f8a16 0x16ec6a84a4d856e 0x313c26f85529aa3 0x3d4620a86329e9f)) (q (w 0x154c2aa84e11b05 0x3d5615b8b1c9ea7 0x247a7abcdbb158d 0x14dc3c08f59884a) (w 0x3d764cd89dc9eb7 0x41c0bf4f5f8dce 0x1a0c23a8ae69ec3 0x365c78e861516e2))))) (q (q (q (q (w 0x236446b88dd13da 0x160c1b985ae93db 0xf141a14ae78afe 0x1fd27b1c645145a) (w 0xaa47704f658552 0x234c3548f309dc3 0x3d2a7b3c8a3111e 0x7341574f4b8206)) (q (w 0xabe10a821b03a6 0x67c4908a931e55 0x230c3fa85270c3a 0x235c038808700f2) (w 0xadc352874a9ed3 0x9fc0ea89ec9ed7 0x1c944d3826304ce 0x33fc1f94725911e))) (q (q (w 0x185c67c819f1e56 0x375446187f50a4e 0x1c404380791ed2 0x23740ad830f0e4a) (w 0xc3e44782b711ae 0x237c18786a70e95 0xc3e44782b71ed6 0x25f2392c6a51e61)) (q (w 0x11ec636497d8a4e 0x60c274813d1e3e 0x6040be80f51da2 0x3da415b815b0fba) (w 0x236c447872511be 0x3d9c43c830f043a 0x1a52187cf3b1146 0x8743a547258a12)))) (q (q (q (w 0x27b659486f28e97 0x194a559cab31145 0x1e0c0db81c90cba 0x2ca613f82648cbb) (w 0x191267fc0831de9 0x67c61b4ef58c26 0x3d8e2398f629e77 0x191a7b3c6ef0301)) (q (w 0x1d9c2654f69884e 0x9442f944cb8de2 0x87418447678492 0x145e28b87949ed7) (w 0xbc402c8d851995 0x3c8a7b6c1e9199e 0x1e43fa4f238aba 0x362c16a8d8c9edf))) (q (q (w 0x3dce5ff830a9ee3 0x195a6c3c0591b0d 0x2ffc5dc4f758aba 0x3dde7ac86f297ff) (w 0x373a7bcc5871b9d 0x1e642ed4f7b8396 0x3dfe2ae8f7d9616 0x2b9a7c0c1dd1b9d)) (q (w 0x21c4b14f838f2e 0x3e1e01c80a89f0b 0x3e262d88be30d05 0xe8a7c5c0f505e9) (w 0x3dec1324f8d80b6 0x321e64385d89ef7 0x3e2a796cbff1e59 0x3d4a7c5c17f0396)))))) (q (q (q (q (q (w 0x33544b34f538336 0xfac1774cd5843a 0x190a1f5c2d1037e 0x91c0364b7196e2) (w 0x3dc07d83b7008e 0x2bac0b8830d0d2e 0x109437186c71386 0x11e0a587810ef6)) (q (w 0x1b62d882991669 0x1952123c44b14a1 0x79c6c343b78896 0x3e460388a269f1f) (w 0x256e0bf895b04cd 0xc840e580f50426 0x3e4e34f82f105e6 0x9ea7cac50f0e71))) (q (q (w 0x1e450c4f97812a 0x112c6b38d0a9f33 0x342a6b3c2ad0cb6 0x5ec37389c30f4e) (w 0x3e6e0a282f301ea 0x3e765c185bd1135 0x1de437389c31df5 0xcc42474efb8dca)) (q (w 0x9ec00c4f9f865a 0x1c40e5825d1f43 0xd141f7425d84fe 0x3e961188dda9f47) (w 0x29ba7d3c4a71959 0xd3c3944fa98126 0x3eb62de8b709f57 0x365a7d7ca570031)))) (q (q (q (w 0x24ca7d8c255049e 0x1ecc6554fb38f4e 0x13f4253876f0cfe 0x3ed60a6844b15ee) (w 0x2e427dbc07b144d 0x1b9c4f18fb98896 0x9f27decb7d1f77 0x1e45134fbf812a)) (q (w 0x3f0e7de88349f83 0x3212427c7a7109d 0x60c4274fc580e2 0x3ee44204fc78d52) (w 0x1de429b84b11f93 0x3f2e37386e513c6 0x2df464280790fc9 0x3f3e4fb86ef1f9b))) (q (q (w 0x2ae429b89291975 0x3f3c494c9c11056 0x1e9c4fb847f0032 0x21042588ac69f9f) (w 0x14da7e8c18316fa 0x3f2c7e84fd38962 0x3f2e0c187a713ee 0x20ac57dc14d15f5)) (q (w 0x11fc3d38fcb1382 0x3f1e7e389f70306 0x3eb262ccc590d05 0xe3401f4fad854a) (w 0x1fcc20188009f97 0x16f47304fd19a96 0x20fa7eac683064a 0x3ed43f24fd79f6a))))) (q (q (q (q (w 0x129c7ea8fd69f6b 0x1aa451485371e2a 0x1aa46374fd5855a 0x31be7ea877b1386) (w 0x8247eac3251cc1 0x4e40b982f50cfa 0xab415e8fb518de 0x1aa451481990306)) (q (w 0x3ed616c800a98df 0x1a0c33f8209035a 0xbc419281390222 0x31bc5148a2b05e6) (w 0xbd2637cfc70f4e 0x12141eb4fc78412 0x256449b8a270e9e 0x4c0398b92890b))) (q (q (w 0x1dd4212817d02f6 0x1ce40a6844b1722 0x230447c886d1082 0x102c20884b10952) (w 0x34c2205c5390a6e 0x2e4e51084119c7a 0x1c403c8019064a 0x102e49a840a9faf)) (q (w 0x200c3f284b115f5 0x27dc3d3840b15f7 0x2aee0a68aba8817 0x6640c18c6f0815) (w 0x31bc7e1889098df 0x3f5c6054fd98306 0x39827edc2bd11c6 0x1a9c47483251f5a)))) (q (q (q (w 0x1b9a7edc8e31fb6 0x3f7665d844b0df2 0x3f5c7ed88eb0cb6 0x3f6e15e82ad11c6) (w 0x1a0c33f82091f69 0xc847c989d29f6b 0xc8c4718f9b1fae 0x1a7c51582f30222)) (q (w 0x44442d8fb511d6 0xbcc17883250272 0x1fdc7ec8a2b1fb6 0x66463788e3106a) (w 0x16e42cc49d38306 0x31be68b88d08b33 0x29ea7c9c6a711d1 0xa9c3234f9b8a12))) (q (q (w 0x9e2153c42b0b7a 0x3ed6112828d851a 0x3a227ebc22b1a45 0x16c478e868308ea) (w 0x3f6e043817e9fb3 0x2c7584fdf81fe 0x2c2c52483b69d63 0x3f8673b8738876f)) (q (w 0x13f27f1c75f1959 0x5827f2c7730906 0x20020b0c00d0016 0x8d473e4fe780f2) (w 0x3fa60ea89b69cfb 0xea403f8f4b1399 0x13f427f8cbb08be 0x2b1c4f18375084a))))))) (q (q (q (q (q (q (w 0x2ee458589330de6 0x37a27f5c14d0a16 0x114422f83a90106 0x109427e84ff1976) (w 0x1bcc56389e306ea 0x5342858b0b1266 0x21027f6c8331bd3 0x230447c886d1bd2)) (q (w 0x22f44328de89fdf 0x2ee27f8c83d11e2 0x3f9656389591fca 0x122a55dc50b1575) (w 0x2b1c5dc876309ea 0x100c49b4ff392b2 0x22745be88409feb 0x145463987389fef))) (q (q (w 0x24dc563842507f6 0x6b41784c738de6 0x3fee003800b1ff3 0x21444638feb1061) (w 0xb127fec88d1166 0x10940be4fff8386 0x400e692817ca003 0x401642f8eb10641)) (q (w 0xc82346c50b0d19 0x401e34f8eb102c2 0x1ce2804ca130dd9 0xbd228ac5190a2a) (w 0x109465d4519998a 0x402e0ad8fe4998b 0x227c4538feb1059 0x2ee2806c8891096)))) (q (q (q (w 0x263c689500f8296 0x28dc670498f83aa 0x34745dc4a3793ba 0x3d428c50119a2e) (w 0x3f9228cca270de6 0x1ce27f2c82d029a 0x27145ca8c730952 0x25640a483fd07f6)) (q (w 0x227c4258873090a 0x121600c8087114e 0x3bec156896115d5 0x258610e8b1e90e7) (w 0x14625cacd0f0a31 0x1e428c4c73810e 0x1bb60a586eca027 0x265480ac9c317bd))) (q (q (w 0x406610e8636a02f 0x406e2b685690ce1 0x2ddc09c87430d05 0x389a80ec2f305e2) (w 0xfe41ea501f8ac2 0x408e0aa872ea043 0x13fa812c56b162d 0x2c2c49989e30752)) (q (w 0x21547f650278a0e 0x2cd27f6c8b511aa 0x8ac2f750299cc2 0x40ae350869f04aa) (w 0x3b5a803c85f200d 0x191276bc007001a 0x1afa816cc351992 0x56c444502f841a))))) (q (q (q (q (w 0x40ce62d8342a063 0x3fe27fdc85f1ff5 0x81c17a50358362 0x296e52d8904a06f) (w 0x99a4dac9b504cd 0xbaa81cc1a7034a 0x33cc13247178e2e 0x33ce6798266a077)) (q (w 0x1bcc4dc821d0e96 0x33ce6798308a07b 0x1d0a81fcc731189 0x315c6145041804a) (w 0x13fc1ff84fc98af 0x1a8434f8c1c87ff 0x410e0ea8dfe983b 0x411646685fb119d))) (q (q (w 0x20ca823c2d90cfd 0x1cea824c8410962 0x412e0058007001a 0x2c003800d0e6d) (w 0xadc2258656a09b 0x23d445f89a2a09f 0x95469b505190d2 0xadc3a550538c86)) (q (w 0x17bc1258e26a0ab 0x315a82bc6a10d3e 0x50262bc5b10d42 0x196c6325037a06e) (w 0x416e32c8c64a0b3 0x19fc1d68659162d 0x12bc25480510736 0x32b456684fd094e)))) (q (q (q (w 0x25643b987630896 0x2ca405f439b8a12 0x166c67880250396 0x351a05fc6a119a6) (w 0x137461443ad8396 0x142c5714b2998ae 0x334e12a864298af 0x351e0ac83990a01)) (q (w 0x3ac282ec2b71ed5 0x62441642498492 0x41860ea8deea0bf 0x23327b5c6c71ed5) (w 0x15747235063810e 0x20f40c48ff0a0cb 0x19f42718c6ca0cf 0x37bc83350698d06))) (q (q (w 0x41ae3ed878903aa 0x223444c8b9b1055 0x2c2c4f1906b20db 0x41be5cd883aa0d7) (w 0x278c83588cb11fa 0x41a42ce906b9616 0x17fc39c50718032 0x11240d3821f0d76)) (q (w 0x13fc2ed85d5019e 0x278c1a983951596 0xcb42ae8b0b0f32 0x62441850738a12) (w 0x24f48398ffd9ffa 0x75449e837303aa 0x146c34a50738ad2 0x41cc44e882b0cb6)))))) (q (q (q (q (q (w 0x24b43e3906b20e2 0x232a835c01920ce 0x278c833906b20de 0x3ac2833c0191616) (w 0x41ae34f8321064a 0x2c2c4f18b9b1069 0x419c837c8c511ce 0x5145318652a0cf)) (q (w 0x17546d382130d16 0x1a7c1ca85110bb6 0x1e1c3b987991492 0x20d42ce857f0f1a) (w 0x23940ea855d20d2 0x1aa446288e71122 0x1e1e00c906713ee 0x1e3644c8f311159))) (q (q (w 0x6462b905d1059 0x298e58589e31336 0x1e34531905d1141 0x298e00c8b0b1336) (w 0x298c4468c571055 0x1e363c68b0b13c6 0x624531c14b02f9 0x419e0ad89dca0bb)) (q (w 0xe541ea8c571be9 0x1a6c4f1874d1fe2 0x2412834cd0f1616 0xc945e98ead1d46) (w 0x2fa838c5090646 0xf641fc8df5068a 0x640438c5707aa 0x66483440bf872a)))) (q (q (q (w 0x2c2c4f180bf0306 0x1a6c3a686f31372 0x157c3c3878d20e2 0x2fe00c8ffd0032) (w 0x1dd23c6cf330fe9 0x2fc8374f33998a 0x23a27fec6a9017f 0x2ca64fb86a71652)) (q (w 0x41a61ca814d16fd 0x1e1c05f8ffd1651 0x3c143f940bf8abe 0x20f4043905c8f0f) (w 0x22c2594c8ad119a 0x3ff645588af1ce2 0x32ea7f5c1891fd5 0x1f9282ec50b1326))) (q (q (w 0x240a837c189031e 0x2e32838c8af043a 0xcec19f85710876 0x41d61929006a0e7) (w 0x41de3508e0f1bb6 0x1a5a3c6c78d1185 0x24cc3e383f91d26 0x4172749c6a1125a)) (q (w 0x1ffc41e86ad080a 0x3fea83cc8cd120a 0x12144514ffb801a 0x40f44508485905a) (w 0x3104729507b8032 0x40f42424c41822a 0x3dac3c044858032 0xaaa0cac53b032a))))) (q (q (q (q (w 0x2d0a155c1bf0386 0x146c77d4f6b8332 0x343c41e8b2920f2 0x1d2c24288a0a07b) (w 0x410409f44858032 0x121408a84dd05ea 0x30d421d833d01ae 0x3fec12a86450c86)) (q (w 0x40746ed82ad05a2 0x40f468786a11c1e 0x2fc7b5832b0306 0x60c83d44858032) (w 0xcf42538c408e97 0xfe421d803f032a 0x287c3228c351e0e 0xb4419381bd04aa))) (q (q (w 0x12143a58e53055a 0x60c3508e0f207a 0x2fc7b5832b1a1e 0x41ca0cac6a90032) (w 0x454295443b8d42 0x10ec7fd832907d6 0x654152829f1ed6 0x6247784195817e)) (q (w 0x2282242c8cd107a 0x5d4186474b810e 0x87413087051336 0x100c5404f078e96) (w 0x1e840c08d1d1a3e 0x9943858703138a 0x21c68e4f079e0e 0x1c144cd830d203b)))) (q (q (q (w 0x28643a5821d04c2 0x384407a84851e0e 0x9fc1938a050396 0x640cc832b049e) (w 0x33ca783c195017e 0x269c373899b043a 0x8743904cf38dd6 0x337e66f88ae8e43)) (q (w 0xbd415681cb0e42 0x41066878f2105e6 0x1c843818e9b115d 0xbd415681cb04ca) (w 0x1aa48208f2105e6 0x41bc81e8d0f1fa2 0x65478380bf0d52 0x4543c641958032))) (q (q (w 0x3fec4fb820905ea 0x274c69b832320ee 0x41bc350832b064a 0x3fea381cf6b0876) (w 0xa7c1528e9b8646 0x2fc7b5843b0e06 0x100c3d1443b832a 0x3acc41c88f70a36)) (q (w 0xc9413f8ffb1d5a 0x66458283230656 0x230c28d892a8e07 0x3d408a88dd1066) (w 0x233c14287f29e0f 0x3f443548fb2a07b 0x65421d870320de 0x306c41a4195817e)))))))))) (q (q (q (q (q (q (w 0x52c41a443b8306 0xcac13f8cd50e07 0x1fdc03e8cf30876 0x4547e350419ed6) (w 0x34dc19188d31d8a 0x1a84195832513a6 0x41ce1918ec49f8f 0x22947e3829f054a)) (q (w 0x3f1e47380192082 0x1fdc6878cf30875 0x33ce462832b0332 0x87467a86a70de5) (w 0x239c4528cf304fe 0x2fc4628fc711d2 0x1e8a679c1950032 0x66471a89090f4e))) (q (q (w 0xa7483950418656 0x41a2839c199160a 0x41cc3fb9069830e 0x23a467988352082) (w 0x65446288e71f8e 0x15cc82b40bf817e 0x1bcc6628df4832b 0x41bc6878cc59266)) (q (w 0x1aa400c8f6b0f4e 0xc2c157826499e7 0x1bac4cd89a7061a 0x61c0a58b730dce) (w 0x224445287f7106a 0x238442c88b7118a 0x647b58d0f19e6 0x5f2157c32b04fe)))) (q (q (q (w 0x17e434b4cf39ebe 0x13fc109838f0be6 0x1a8434f815b0c6e 0x24b43e389590ee6) (w 0x229c7f5882c9beb 0x37d4444884b113e 0x2fc35487a71beb 0x6245754fc78032)) (q (w 0x23a43538f30a083 0x3f1c798c891114a 0x40b451842af855e 0x40b6350869f0c16) (w 0x24cc4e289631aad 0x32ec416507392b2 0x41ca83cc96320ef 0xe3c5bf50739a1e))) (q (q (w 0x3f44839507b8296 0x22944ee8890a0e7 0x10ec0a586e71336 0x231445288350fee) (w 0xabe15781991f8e 0x17dc39b907b001d 0x1c006800b2096 0x397c71385731d62)) (q (w 0x1a8434f8bfd1d66 0x3f1e0c38c128877 0xc8c1928e0f200d 0x1a840cc82a9160a) (w 0x41f63508faca0f7 0x383c61a8c991d25 0x17e44974e938d42 0x60c4fb87a71d26))))) (q (q (q (q (w 0xcac191900720fa 0x40243508e0f064a 0xc8c803907d13ee 0x383c19583250306) (w 0x3a4e83d8d0f0d42 0x1a8434f8e07200d 0xa7c19190099cbe 0x2fc1578e93054a)) (q (w 0x381c7584e938032 0x397c350869f183a 0xc8c19290089c0f 0xabe15780bf20f7) (w 0x343c354906f1989 0x1a9c7e34cc59bd6 0x23a441a87f71426 0x3a4c3d38cc5118a))) (q (q (w 0xabe00c82af1bd6 0x1fd2662c51b1b25 0x3a4e46e88331e8e 0x1a84707902d1ff5) (w 0x397c0ca885e9e8f 0xb447a3824f032b 0x40b60c388349e8f 0x3dac7a38e530a55)) (q (w 0x6527a3c0bf055e 0x93c2958e5305a2 0x1f920cac2af017e 0xa1483fc7ef0296) (w 0xc2c45050819a3e 0x1b9c3a8899b07aa 0x1d46687817d2002 0x1d443bc8d591a39)))) (q (q (q (w 0x60c7e886a90a72 0x2dfa3a8c1991a1e 0x231447487f71426 0x28c41c787a70ea2) (w 0x394c15682d10876 0xcac0c181990a56 0x1a8434f8f47032a 0x41ec05f82af0032)) (q (w 0x10ee52c8195817e 0x33243a8c3391881 0x17dc686864709b6 0x81c2b083111c72) (w 0xbd461c82050412 0x1a8434f81151ca6 0x14ac6f581c1037a 0x2fc15781950876))) (q (q (w 0x6563548ac6817f 0xb640c1867f094e 0x14a41878fcf064e 0xabe05f87a70306) (w 0xfe421dc6a91265 0x1e9c15782550c8a 0x3dac350832b0306 0x1e40ad8f3e855f)) (q (w 0x22943fb810b043a 0xabc5bfc8e71122 0x14a400c830f1ed6 0x30b47e742af817e) (w 0x41bc19386a905b2 0x2fc294830f0f4e 0x2dfc15782a9049e 0xc3c00c82af0552)))))) (q (q (q (q (q (w 0x20fa157c0bf0a52 0x21a447a88bf1fd6 0x2eac41e4b7f9136 0x40325d5c7a70312) (w 0x2dfc5d58c39a016 0x14a418786a90f4e 0x56c35386369757 0x239c45288e9043a)) (q (w 0x2fc00c82af1756 0x2eae8378c38855f 0xc3c00c87a70d52 0x30e605f8f6b0a52) (w 0x224441a81871f85 0xc3c7b58c390fee 0x37d261cc0bf0a52 0x1e9c15780190d52))) (q (q (w 0x3faa157cc391e62 0x30e642a88b511aa 0x217445c8feb1071 0x32dc80386a90aca) (w 0x3faa686c323064a 0x215445a88d50d52 0x35664e98833111e 0x343600c8d0d055d)) (q (w 0x302a6fac32320e9 0x20cc3fa8f3180f2 0x30e661c88329e8f 0xc8c195824f200d) (w 0x1e482e4fc39452 0x1fd441988dd082a 0x1a840c1819913a6 0xc947624fcf8d52)))) (q (q (q (w 0xabc6868feb8646 0x27147e687ec855f 0x41bc49b8959082a 0x27142588ff69a1b) (w 0x41bc5bf89591a1a 0xcac6ac832696ff 0x6f40df86a1054a 0xcac1068c589a1b)) (q (w 0x1aa43508bab13a6 0x3a4c6f587a720de 0x14a46868deb20de 0x30e43548b7e9757) (w 0x2eac3d3906f1252 0x2fc2948d0d0d52 0x24a61578deb0032 0x1a8419589d3064d))) (q (q (w 0x1a9c8168a2693a7 0x1e44e982a511d2 0x224446987f70216 0x6fc0de8deb1252) (w 0x2fc2948019055e 0x24a68058fe4855f 0x355c2858f050fc9 0x2dfe4ac8929138a)) (q (w 0x1fd44518efb1e09 0x3dac83785291252 0x102a5d5ca291bea 0x3fb47b5840ba0de) (w 0x1e9c7b5906f1756 0xe6a5d5c0bf0a52 0x3fec70880f52032 0x20dc419829d02b6))))) (w 0x624837832b105a 0x28a429483c90306 0x1cdc0bf055e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(12,1425454),(15,130868802688602808906743815),(27,16617053857904990317674203731435069449),(34,247617326743437667335059800093),(35,58654781690239596987097304425046417424),(42,6494024117452704669832),(43,8781442908838840983698),(44,1071953480082833547),(46,8781442908837834277003),(54,75264524651093524567433384),(77,113261375783055),(78,117659959230615),(86,941344690694856838),(87,12282282035),(91,53199082463660704275710088),(94,62871485144761566481203340),(95,1008928925903339673),(96,70427603630808318149271692),(98,436893148279734294),(105,127242468005662085500534803),(106,7969948301930314014856),(107,14228545685),(119,7969952806079227412616),(124,4722911471757045727264),(135,968367938397724810),(143,136903627759817),(144,8818512056613516525702),(149,5801442612927300169786127634538510),(167,10478164982626875809811),(171,15089733922307694616582),(176,1026919682631073947),(177,1523867),(178,1026944424327389391),(185,16443449524),(202,53332488683552),(209,80273610948643),(214,91819019944070),(215,94018043199622),(216,98416089710726),(217,124804368777350),(219,14905419600110310195234),(220,95117554827398),(221,99515601338502),(228,194620672491619),(231,2089335797133173826439968242941962),(237,10847144907794660253702),(239,1085463728873611399),(241,8412557571358731853959),(247,819750800968704134),(248,1035923583082487942),(249,1035927981128999046),(250,1035927981531652230),(254,7302553858654636807934968194465862),(261,8154433755417255608473),(264,69521130730617819446427782),(272,10994520702001000833034),(273,10994736881380184383498),(283,837765199746654346),(284,1053944579064430763),(285,1053937981860438154),(286,1053944578930204810),(291,203417772023858),(292,1026919682966642856),(302,130845172359183),(326,8781438404139701903502),(339,9187564047073329619089),(341,1080963428250927248),(343,1008928924292726937),(346,68010268680587349425651862),(349,11289668611578937106450),(354,100067639189650),(355,102266662445202),(361,16443408564),(379,968374537145409671),(391,117660227911766),(410,14794739153262386675778),(420,265742617134972950),(421,596759038582136555363808968904),(427,12027664488512367419398),(428,12027736546106405347334),(429,14462706768234112671750),(434,8523395679932774531207),(448,109412682498185),(449,16711819465),(461,338958460360574595157371029968482250121249),(469,1630361895557636173),(470,1071983720074371111),(473,589329282504856493531709431974),(475,70376529518642),(481,14832836812),(493,67103352950441144355512523),(496,72241509049238551336198351),(501,6752323570481449058448),(503,936862535504150670),(504,1085495067505451184),(511,856684733725530249477381898246),(517,1117015862554665047),(520,71939498793112199188775054),(526,1085492868750647503),(527,1026937277300465809),(529,1121528814205788361),(530,3547423),(537,1121520016703463627),(541,53332488618016),(543,1080987070167130256),(545,247614305056154502556540813318),(555,14564352151),(563,1049465169229701263),(564,124523639479311455545344020),(578,579418201976414741237000880150),(584,71939498959767378251604110),(585,9150670557278186635437),(613,2434136767347830231678982132613144),(621,1026940026482163865),(629,1121521666105114777),(633,2066283061724913541134),(649,15052993577442286829634),(650,123314123386407213708361757),(651,13318999634513588977730),(652,6752084818121432760334),(655,1835229),(656,12987016787981636993041),(666,1085495069049110694),(687,1917155),(688,1884387),(689,136355079839911),(710,15235342503),(716,9187550532425552830630),(725,299615645683329272013247643682),(726,13282160193960348811304),(727,13282196226605859799080),(729,1085497268072218825),(737,1117024664621465768),(738,1080992019110232232),(739,1117020816129196200),(740,1117024664621220008),(742,576517383058546767),(744,114860718586808360956682266),(751,72846562340433964538658987),(771,2271899778577775247328590166507564),(774,9261387053816065310918),(775,130307833176236),(776,131957301805228),(791,3947959033738538729486),(795,70372703944730),(805,1288059731944095769),(814,67133518578305132504567109716080394274),(818,122105972420119519293669410),(820,16645005492),(821,391845605993062425),(823,124525262923408076350095440),(826,576527280542253112),(827,16711876725),(829,16711983320),(832,136904768684149),(838,3948040124370556002318),(845,3473536),(856,14351864145614343323654),(857,4827783005190447963240506927964294),(858,14499438098204019736582),(859,127242025229758921382625287),(860,14942159955973048975366),(861,15089733908562725388294),(862,15089887040847405711394),(863,16712007860),(864,1508763056686546982),(865,3481969),(866,1292559484488826894),(867,3547451),(868,576520132106010698),(869,14315123789751604543522),(870,14499591230488700059682),(871,9224453031623000866986),(874,3481873),(875,3547409),(876,14647165183078376472610),(878,3449113),(879,3416349),(880,68917073752787110309036239),(881,3547421),(882,3383583),(886,576493190044164110),(887,2351232),(888,14499591248083033849922),(889,3539072),(890,3187015),(891,2028384577127457100133599765872650),(892,229255959691314),(894,14647165200672710262850),(897,123151745245211),(900,166578159271950),(902,316946806048744545341571121166),(904,3186995),(906,265742617403506710),(907,16624574905800796888285198),(910,3547447),(911,1558298802887548957),(912,3947868971642804027406),(914,208915800162401),(916,13208332681418425950255),(917,80273610948675),(918,3318087),(919,2028448957264014187361744988487686),(920,14942313105852063088706),(921,80273610948709),(922,1035908187906162790),(923,1080944184179867760),(924,15052993570294320398402),(925,80273610948636),(927,1116972981198831736),(929,9187564044322335940742),(930,262466865186225991416331452422),(931,3383631),(932,137455128633566),(933,927843781712404495),(934,3481935),(935,3514703),(936,7969961824275611721864),(940,1053922586415644778),(941,3383639),(943,3449175),(945,3514711),(947,9224444022772263690413),(949,1085498367919587497),(950,72544330885527007166808251),(953,3514715),(955,6510280736),(958,34156139337730741036646417),(959,8781663602815117344928),(963,86445796809565585581400096),(964,3449191),(965,2941056),(966,64685132056529750777839648),(972,3416427),(973,3481963),(974,75566719235055623102767306),(975,68917073721254765286482070),(977,508965587939622960),(979,1835101),(980,6510215200),(981,2810167),(983,576524531226394674),(984,35062464555869065940647974),(985,3449203),(988,122408203798455938494070850),(991,3449209),(992,8302034751047790600395),(993,4722758341122505392198),(994,12322906983028797079631),(996,8590884972),(997,1562793056464879630),(1002,508960090381549647),(1003,3383667),(1004,3121280),(1005,3440768),(1006,157783878418458),(1007,2809984),(1008,5030634340744270197681624243069128),(1012,5030634340744270197681624243077320),(1013,2007261),(1028,810742502202212376),(1043,172627285393437),(1044,522470888994742289),(1057,3948017606372419149841),(1058,810743601982406702),(1060,819735405792378934),(1062,837749804301860922),(1063,1121519461108293664),(1065,927821796849270862),(1067,963869287847886934),(1069,1008886590141939808),(1071,1026919683100868776),(1073,9187505493132019638479),(1075,8892402621749313249456),(1077,136904030486741),(1079,2454431560583041301546289728946210),(1080,995414275643351176),(1081,5050773116052849695125516627214365),(1083,16711917784),(1085,972877036053012630),(1086,1558296054108479517),(1156,8264925050529462878257),(1157,196819561537603),(1158,196819561537571),(1159,125359158403281),(1160,71939720343209862184943754),(1161,1360113478899417105),(1162,136904298651801),(1163,2941231),(1164,9150621011627119288416),(1165,9150621011629736509529),(1166,9150666047626010296409),(1167,157234122457110),(1168,71939757236698009872507022),(1169,123157785346075),(1170,9150593986187708997784),(1171,13872496542763753201752),(1172,6862765309504745300000),(1173,34155733486838173420224534),(1174,3383424),(1175,8590819420),(1176,8120893496),(1177,576514084792041504),(1178,2891904),(1179,576514084523606048),(1180,8855473062466563088465),(1181,3481959),(1182,576519583088295974),(1183,576527280542384184),(1184,15200693644017212915768),(1185,614090803816416130059610947782),(1186,8781623074816718921863),(1187,1026940026280878283),(1188,589328375662890811123247399054),(1189,3022976),(1190,576522881690370096),(1191,1058448728514674830),(1192,11142297321521979711530),(1193,100617059246215),(1194,34156102367665457033764878),(1195,131948912320605),(1196,3506304),(1197,1734183115005916004366),(1198,1288077326143643680),(1199,6937173411010628892440901508579343),(1200,4722848400468722704410),(1201,157234122457102),(1202,8855198355534348337206),(1203,11142315338119512449038),(1204,1040449725382910154),(1205,7933005284633293947047),(1206,9224435015571264102539),(1207,75566387121594256193806486),(1208,166578159304718),(1209,1288082823433101326),(1210,8892402629997261234383),(1211,8523422700980246069390),(1212,136904768675993),(1213,116009685147786),(1214,1085491219751624864),(1215,188022327394326),(1216,8781650092015765012561),(1217,3514721),(1218,2744448),(1219,4722830401465389539342),(1220,14832279698),(1221,16174620832),(1222,8892344075504450085024),(1223,255041945181199821217651351566),(1224,3449143),(1225,10589007612394074669088),(1226,3383643),(1227,194069976989770),(1228,2842939),(1229,3416379),(1230,2580767),(1231,3121499),(1232,12483723424),(1233,2028448957264014187371642338213922),(1234,1076474122610204806),(1235,3481903),(1236,1544765462205054998),(1237,2810143),(1238,3247018808625516986390),(1239,1013428126947156118),(1240,1310769),(1241,9187559539076260069576),(1242,576486593645559822),(1243,576487143736918030),(1244,3547439),(1245,1544761063621574670),(1246,8781442908839042203787),(1247,1396148323769171990),(1248,9150593984536427307062),(1249,3416445),(1250,3514655),(1251,136905573982361),(1252,963867632808181806),(1253,1040456870530523311),(1254,14315123807345938333762),(1255,137454927225047),(1256,1589797059895279630),(1257,67708073957020809737478231),(1258,8781708627814328426662),(1259,1062978718233223343),(1260,137453853335727),(1261,2176963526167573512214),(1262,172627285434394),(1263,137454457462991),(1264,3039519),(1265,3416411),(1266,1562796904956870678),(1267,414379550068752410),(1268,71939609662749818444439694),(1269,71939277589827445923061902),(1270,576490992228941846),(1271,13208332673172088709158),(1272,190221686333466),(1273,2744607),(1274,1292577078822617102),(1275,16644833409),(1276,2941271),(1277,131951596937240),(1278,136904768757975),(1279,1040432130981970062),(1280,589326561757607511420547760262),(1281,4827778054336911403977479103758496),(1282,12282405030),(1283,1076485667549487279),(1284,3247018808625516978190),(1285,75566497644411818020651146),(1286,8892357587952868188320),(1287,13208413754460270542886),(1288,1053965465020031072),(1289,15033171995),(1290,8781492448984833335435),(1291,932347939015483531),(1292,1771099121151471960078),(1293,8191327264458348347539),(1294,999917329071677587),(1295,614091106047893552814687125672),(1296,1071957328373555342),(1297,126450682781723),(1298,126456320278555),(1299,70370891841550),(1300,2040037),(1301,102816619372691),(1302,1085498366644265136),(1303,4868367632043137972941084997845134),(1304,1126030764498567341),(1305,131957301846188),(1306,1414189110826229786),(1307,522465389490659354),(1308,589330189051575192122328989834),(1309,1085498363892047977),(1310,208915800203356),(1311,5030634340744380896161562373750952),(1312,207266532720748),(1313,3122240455364105195389349438561857214248787978),(1314,16616688715103144019930474951534026758),(1315,2170465435547780508135207559380998),(1316,3416435),(1317,4280113056093288415270),(1318,70372704051229),(1319,71939277558301695017074823),(1320,203417771982898),(1321,172627285434410),(1322,71939720181062681064751242),(1323,130853629173902),(1324,1523881),(1325,9150639005139001606187),(1326,71032878404550149388493005),(1327,3121467),(1328,14020102020550485614621),(1329,1288061931168702478),(1330,9224444022773874122891),(1331,208923115126900),(1332,9224444022773874024587),(1333,111225898279992692725637137),(1334,1666385743700254775),(1335,932341341543014542),(1336,6862729280155688550424),(1337,8781695141208057757735),(1338,1085491220020134095),(1339,208914793455708),(1340,1121520017039089872),(1341,8590884956),(1342,69521425950599287017750662),(1343,72846451646456524242059469),(1344,1657386792460615728),(1345,1040449725315760270),(1346,999917328870465671),(1347,1026942225639629000),(1348,614091106047893552814687387848),(1349,1026944424662982860),(1350,137455128527055),(1351,71939498950755776856178823),(1352,8892402629996791324841),(1353,1121521666642092236),(1354,1126029664986939562),(1355,564567761451555793583522513031),(1356,51513710743392335486092576092712124438),(1357,16711876713),(1358,14832787602),(1359,136903694622889),(1360,16108069073),(1361,1085491219147604166),(1362,8781713157805590528187),(1363,1085492869623087313),(1364,14564352146),(1365,8191322758658691088530),(1366,1013431976446238880),(1367,1417376),(1368,123709957939360),(1369,117660227125275),(1370,977398780709625990),(1371,819734300642893839),(1372,819750799357165583),(1373,4722803380414159495190),(1374,1288077324331466777),(1375,100617461874835),(1376,2842911),(1377,265735469906739214),(1378,1013431976714674321),(1379,576514084792107040),(1380,70374918864922),(1381,576519582350196815),(1382,6510231626),(1383,693282995252667918627511648273),(1384,247613398214211335395356065798),(1385,157783878352922),(1386,576522881891696688),(1387,9187491980683735875734),(1388,1630365194696540234),(1389,9187564047074940551344),(1390,414371851607998486),(1391,1026944424662892697),(1392,1085498363892015185),(1393,1558304301116940317),(1394,72846562335930364978766032),(1395,891425031574052344718489354278),(1396,10589007612393806233632),(1397,1288061931168702486),(1398,83572547657752),(1399,1049465169229701254),(1400,1040449725517127830),(1401,190222021771290),(1402,589326561757607511420547948688),(1403,38689205310397982976507930),(1404,576504186167099418),(1405,614061785537858125617128800272),(1406,4464503924086947323918),(1407,13577312604388730871887),(1408,8892402627248079167657),(1409,106390195037559123547332640),(1410,11342708881),(1411,1035925232752582790),(1412,576509136654090262),(1413,3408000),(1414,576514084523212829),(1415,100067437764751),(1416,972865490711117847),(1417,100616656593031),(1418,70375254458400),(1419,70376529690716),(1420,75566645443575728637034669),(1421,576509136654090295),(1422,70372704010266),(1423,576493191252230170),(1424,576491542320398358),(1425,999917878962176135),(1426,8781650092016033906769),(1427,8781650092566125297799),(1428,86446830106516266995687471),(1429,69521425955105635693084872),(1430,589328980125787105439929417928),(1431,136905574064343),(1432,1288061930698883089),(1433,544999334170386520),(1434,1035928531555958952),(1435,1288077325875019802),(1436,8634116676221453066444),(1437,9224430485583491883162),(1438,136903694917843),(1439,999917878961684563),(1440,13208413754460270772294),(1441,16174547089),(1442,1040453574210543817),(1443,14161469587),(1444,136904701575337),(1445,4280153591239116816464),(1446,71939646596776410226475208),(1447,70376865235036),(1448,1121530463808970968),(1449,581901340111485295569820836040),(1450,1080992019110232231),(1451,190221686227003),(1452,75264118786712700272099528),(1453,316941969902744246100085178385),(1454,2068998919981883390543564107759622),(1455,136351656615990),(1456,614091105974102072920221810888),(1457,75566645439072129009696972),(1458,70375254392864),(1459,1013431976244936864),(1460,1823994135250690054),(1461,190767415115790),(1462,1040450275608510671),(1463,1121528814205984976),(1464,75264524673638464094601388),(1465,1288072926284955665),(1466,71939646596776408078729384),(1467,12282380423),(1468,1126002723327918234),(1469,9187519002281500024982),(1470,1288077325875019805),(1471,554653357963701250724238581792),(1472,2914918868503589240846),(1473,819754099772031030),(1474,137454457438415),(1475,137455128600798),(1476,1085498366040080557),(1477,71939720343210412343918790),(1478,8892402628897749467340),(1479,203417772114002),(1480,23220338717),(1481,71939498806625747051315342),(1482,62266431867073098500399136),(1483,576520130897862685),(1484,2842752),(1485,190222692900893),(1486,1053937981860438159),(1487,202868486209644),(1488,1711438234930520171),(1489,157239759601690),(1490,190225914150986),(1491,157236001480729),(1492,8781442908838572466311),(1493,4888615379021687089676528409911343),(1494,1085463728873414798),(1495,8892402596458196713614),(1496,100617260769449),(1497,576508583206928409),(1498,8892344075504718569632),(1499,65289705795437891270377617),(1500,70370891874326),(1501,1044962122311327951),(1502,71939277553795349765021835),(1503,414371851608080410),(1504,999917328870326343),(1505,3394597274164025049110),(1506,544986138285391897),(1507,137454725947614),(1508,157786093273114),(1509,69520872399639044158505094),(1510,114856845266004371936641116),(1511,576524529481244701),(1512,576524531562012764),(1513,991324),(1514,118761685901513),(1515,999917878961135639),(1516,70375925473309),(1517,7342218517587398574094),(1518,576511335341711389),(1519,14021083914122245398557),(1520,8781546491630270398599),(1521,75264524660127665212891353),(1522,203421664575570),(1523,14020102020550821240924),(1524,137454725898447),(1525,70374918905882),(1526,8590417949),(1527,83021718093850),(1528,16712106073),(1529,8590925921),(1530,8892402629447505019053),(1531,999917878962077719),(1532,8781695141208057569449),(1533,576527280542384216),(1534,837768498281513018),(1535,824229103975792666),(1536,203423812575348),(1537,589328980125800619537413562570),(1538,2028456387322359833842423351623686),(1539,247614305093061503154592694290),(1540,203426094669906),(1541,70370891898894),(1542,576504185160441873),(1543,8892389111500186714283),(1544,70376529731691),(1545,576504185160417297),(1546,12618036865563303231567),(1547,1288077323928805393),(1548,15637749920),(1549,10551893426970166534161),(1550,8670987650768647307402),(1551,279807395206457740615961870370),(1552,1080959579356135568),(1553,190221686292539),(1554,576508583206920206),(1555,132506789224608),(1556,136905372786904),(1557,62129588469840),(1558,9187577497391689596960),(1559,999917878962192582),(1560,130857656107195),(1561,136903694917813),(1562,1085498367919333552),(1563,8302034753246746378385),(1565,1504253408134668358),(1566,222108463186019),(1567,1711434386438447196),(1568,7969961830322925674632),(1569,1504313881341321230),(1570,74962256325246109491724454),(1571,238054401114138),(1572,12215279762),(1573,9224214310052061986962),(1574,38689205310393581574504470),(1575,72846193360510996046315680),(1576,208922041385076),(1577,1121521666105204940),(1578,8523395679932774801543),(1579,1558304301452484637),(1581,136905372664009),(1582,71939277553795349764776075),(1583,1103507267192979656),(1584,136903694909620),(1585,136903694885065),(1586,70376529608786),(1587,247613398214211335395356139526),(1588,1612416766616059942),(1589,108208048433055081739894822),(1590,2007252),(1591,74961001451192103322517526),(1592,136903694221409),(1593,6752084835163930222624),(1594,136905372663977),(1595,235851150450710),(1596,203416228257845),(1597,846849518089030855946956030024),(1598,1288072928097067030),(1599,71939277558301698439864459),(1600,247614002861602096447494873094),(1601,13208413748962376736809),(1602,1288077325875019790),(1603,7342821603083662300930842992918543),(1604,1612398074985767010),(1605,819750800968704143),(1606,576511334804840477),(1607,71939757236698559762514059),(1608,8892402628897749467339),(1609,9187564043225576104141),(1610,132507124760749),(1611,8781650092015765012555),(1612,132506990731433),(1613,414371851607916558),(1614,1026942225236975816),(1615,13208332681419164295238),(1616,8523373161384344993938),(1617,1040450275608486035),(1618,1040449725315375251),(1619,614090803816416130059611087046),(1620,441401147832811542),(1621,203426093482034),(1622,188022394642454),(1623,188022394642502),(1624,70374650470422),(1625,15532703509397612847192),(1626,1040428282691272873),(1627,102816552386614),(1628,227055057428502),(1629,157232310493198),(1630,4169446096399981994010),(1631,1360178899908419598),(1632,1896072624640639014),(1633,4280113056093288677446),(1634,12987016787981033013277),(1635,8191327264457341853834),(1636,8265082710607321956496),(1637,98416425255046),(1638,9224214310052397531275),(1639,127005875363990),(1640,8781438389294415822982),(1641,1085498367650693293),(1642,3947868970543292301326),(1643,1040455773166624934),(1644,69823804979453883109982342),(1645,69520097640890996886749318),(1646,34156102444226650631807002),(1647,8855274904080005603375),(1648,1666395639640449079),(1649,129207516127419),(1650,1876088),(1651,8781713157805858963626),(1652,576487143736950822),(1653,125908511481958),(1654,29922832695026112912244742),(1655,1049460773398061206),(1656,1071983720074961031),(1657,265742616732319758),(1658,15975704559003095130154),(1659,8486511180284925698087),(1660,8892384607900492439694),(1661,9187564047074940698790),(1662,1360184405452513322),(1663,14942159963120948363279),(1664,2271877492634163252127011237855298),(1665,616563056637872164010139967648),(1666,1049465171377447046),(1667,12483715218),(1668,1666395640982986802),(1669,25502359644),(1671,113259361722383),(1672,576490991020875790),(1673,12322888959833724805134),(1674,111225898279992691517685777),(1675,576504186167099414),(1676,1540279456911474743),(1677,113254932635675),(1678,113262180548635),(1679,131953878499355),(1680,12987084341976047550493),(1681,9224457533572756381866),(1682,16107044891),(1683,163425616307353245215308726278),(1684,1026919682966675591),(1685,8412526043962652614802),(1686,71939720181063231424741514),(1687,842269349062525062),(1688,71939498793112749145948328),(1689,38690090776633718530637850),(1690,1085464278964977830),(1691,8892402628897749205164),(1692,9261337484529658880166),(1693,576527278260314141),(1694,576527278595858461),(1695,106390194929462833731313681),(1696,1126002723126616218),(1697,71939609680763667063554182),(1698,576524529816789021),(1699,190222692925451),(1700,127558852591782),(1701,1080977166776803345),(1702,1582191371073917348503010435743750),(1703,1116976276981882908),(1704,616566986126428281817613803696),(1705,134704335896755),(1706,1130531065322496166),(1707,123157785321530),(1709,25502359581),(1710,1504261104783188038),(1711,1504261104783187982),(1712,8670987641421523443850),(1713,8744783635362990448843),(1714,1058473471284658342),(1715,98414411612247),(1716,1013431976446296224),(1717,7600878270131204579382),(1718,1035927977034801206),(1719,247614305056168015007240699910),(1720,1026923530921771155),(1721,1026923531257372819),(1722,1013431975908999257),(1723,75566645434563579969233071),(1724,594279229125663114352598974608),(1725,8781690636508918890702),(1726,1810633),(1727,4722911471757045268505),(1728,72846340763301508094984358),(1729,1026944424327389329),(1730,1071953480082710663),(1731,8781654582419776725158),(1732,1085496714558021774),(1733,1121530463741853863),(1734,9187559539077065113767),(1735,208914994831468),(1736,8265100726655300206736),(1737,12987016787981905813536),(1738,111225898316026438285582384),(1739,1121528814205984944),(1740,576504738070741006),(1741,576519581544865806),(1742,1071953480082866191),(1743,1126030764498329675),(1744,74962293209714411527602344),(1745,231453774987314),(1746,72846193360510996046348500),(1747,1558304301116940314),(1748,9039931540541940572367),(1749,3121495),(1750,569519521424225368697598492872),(1751,13355929156955920621615),(1752,1076488417939357864),(1753,9150422813659485626426),(1754,1117024664621293736),(1755,125909114495063),(1756,1117015863091470423),(1757,1117015867252736089),(1758,11745435808),(1759,1080981022584717456),(1760,190221350682650),(1761,7896134288640320413774),(1762,134702456807590),(1763,75263823598275122662138006),(1764,70428415494743934782554318),(1765,596759038434472508239180587176),(1766,16443400338),(1767,102266863780006),(1768,941344690761965702),(1769,72846193360510994770821273),(1770,1085491219280551951),(1771,138000991682726),(1772,1071984816164249742),(1773,9187564047075141615785),(1774,1121518367436062921),(1775,1044958273214808153),(1776,1085467577835462710),(1777,8855364996965891448886),(1778,68917073752784360993030304),(1779,927841582420713487),(1780,316942876781513329819408138269),(1781,11342651537),(1782,1002761658176755697778466242579),(1783,1612347497450889254),(1784,128106460790951),(1785,15827882929327318499357),(1786,125359292375208),(1787,71939831077705953421156518),(1788,1121530462936506572),(1789,72846193360510995777880265),(1790,7896030720146233507974),(1791,13208337187767973437478),(1792,1071953480081793039),(1793,114912791191690),(1794,75566645434565230847443148),(1795,71032620078056829302931594),(1796,1126030764498788558),(1797,69520097627382948394500263),(1798,75868581520862035125321896),(1799,132507124932784),(1800,12282405014),(1801,614091105974070521880817033383),(1802,837770147146096775),(1803,9187577558970112794791),(1804,12483715223),(1805,12483748006),(1806,9187577558970112794774),(1807,594279229125663118201359810704),(1808,208914793455645),(1809,25503178873),(1810,1040433780786364585),(1811,619041959436878880846095171756),(1812,673463562802440916150167601159),(1813,837770148085899433),(1814,130857588998330),(1815,1130504123864981673),(1816,72846193360510995509018717),(1817,16712007861),(1818,8265069165717538734161),(1819,1121523862846480534),(1820,75566719235055623102365866),(1821,9150639029324163661929),(1822,8781677098768713244814),(1823,8486529193589360418918),(1824,1116991675178483832),(1825,12618581870388051640342),(1826,1558304300445851674),(1827,1630361895557521450),(1828,1049431082355728518),(1829,1085482423054246040),(1830,62871780364736984255660168),(1831,72846562335899574894665895),(1832,8781677102616936833192),(1833,118209782366361),(1834,1071985919031697595),(1835,203417436569687),(1836,544983385614008345),(1837,16644874357),(1838,1116991675178483829),(1839,124806650757288),(1840,8412557571359201657000),(1841,68915413320611904489603206),(1842,8412526040113757872262),(1843,16443400372),(1844,606661047665331078635353391284),(1845,16643981405),(1846,190229135458330),(1847,75264672256597153044693192),(1848,113643749955257346237980728),(1849,137454054662319),(1850,137454457438383),(1851,15089733908563463725062),(1852,123615100178949695544115210),(1853,106390195001530327400448017),(1854,75566645434563580304777355),(1855,8412557571358731862166),(1856,8781713157805590405290),(1857,1540297598852866070),(1858,12282093703),(1859,9187491977930661314694),(1860,1103498469489172659),(1861,8781474434036232470663),(1862,75566534713545298776735883),(1863,229255959822386),(1864,75566719235055623102406826),(1865,8855446079354524319776),(1866,118209782366355),(1867,127005875388591),(1868,8523422685585472848022),(1869,1026923531660001448),(1870,136905372369065),(1871,127005338452137),(1872,5071191731404348219024235809595526),(1873,136904701280425),(1874,1013431976445943961),(1875,1058472918575866025),(1876,15100936345),(1877,576504187979350030),(1878,1053941280395296874),(1879,70372703862798),(1880,1026919682631098536),(1881,927840490828922958),(1882,26296313540144352123371545),(1883,72846340961487379959759016),(1884,75264524642109965081100456),(1885,589328978649876424612765589638),(1886,16175194158),(1887,117657945169943),(1888,8633913996085943459883),(1889,544988887400448032),(1890,1008905284121591904),(1891,684626314707345437),(1892,589330187723269991831885373575),(1893,12482723867),(1894,1523739),(1895,963872585039691799),(1896,117659959230487),(1897,100953939941889616323723278),(1898,123154966257689),(1899,8412526040113757683728),(1900,1035926881885814886),(1901,1053921484755820559),(1902,1035928531287474227),(1903,9150620988537844391975),(1904,132506722099345),(1905,3473521),(1906,1504245711217672239),(1907,1396163716999208998),(1908,1288061932712206361),(1909,1360181098931675174),(1910,14905496164052754554914),(1911,1008919572671488015),(1912,2914801762269296590870),(1913,19260915741),(1914,1085497268340654256),(1915,15828315339213513621526),(1916,16711065689),(1917,10589552564991752372256),(1918,100953940049923780578500622),(1919,1013429226861436956),(1920,508965587066945553),(1921,1288055334098911249),(1923,4868288391486588109573314432065568),(1924,208915800203372),(1925,66528037625944),(1926,1711438235266064491),(1927,1010195646232350740450671951938),(1928,123617129618052973334986786),(1929,1914089222441812010),(1930,1585329197751205905),(1931,8781582520977380950155),(1932,117654254493782),(1933,14020489328469104926806),(1934,136905574195431),(1935,136905574064281),(1936,83021718093838),(1937,62129588461610),(1938,8892402629996791070865),(1939,8892294512816187367510),(1940,487304456093550977346198510397108112375842),(1941,1013428677307007121),(1942,824229104512663578),(1943,1013424276105830489),(1944,576486592974397457),(1945,190767415140366),(1946,137455128527023),(1947,16443195564),(1948,75264524673637914137714864),(1949,1013431976714690705),(1950,173174826385422),(1951,265735469504053262),(1952,117657408552993),(1953,3022961),(1954,576514083986341917),(1955,7895855052268545368096),(1956,68917073752784911016919185),(1957,14351864157160289263626),(1958,8412728726838752960665),(1959,75264524628598619127906464),(1960,111225898279994891748900881),(1961,8412728729588269785233),(1962,70372704051226),(1963,614085967227338116650052059168),(1964,238048227098646),(1965,38689205310397981433004054),(1966,229252134264858),(1967,157783878459418),(1968,1288059732145324039),(1969,72846562308902719162286256),(1970,1085485169819435024),(1971,70370489188366),(1972,8892402627797768069296),(1973,16174489745),(1974,1071983717189550255),(1975,963849490866233359),(1976,9187559539077065105575),(1977,1414230892267913239),(1978,1666390692912054322),(1979,70372703862806),(1980,8597223194669627138228),(1981,91280762393957613720428558),(1982,576519582752784426),(1983,576519583088328746),(1984,837770148085883049),(1985,1010267275345448851108805279782),(1986,1288072928097067040),(1987,673463562581079987266189926414),(1988,9187564045425673273569),(1989,1288130101359411214),(1990,113263389532303),(1991,8781654582419776725127),(1992,78623671582742),(1993,131956428775520),(1994,15052993575242659594306),(1995,8781582520977380917383),(1996,1771099121151471960081),(1997,8590884961),(1998,75264229273503114548084790),(1999,188022327369750),(2000,1071953479478657070),(2001,936862535503691847),(2002,616566986126243607292373459113),(2003,188031051685910),(2004,932341341543014539),(2005,108202661326189092844003375),(2006,9187564047074738929833),(2007,130853494702126),(2008,136905372786861),(2009,1008876691785383968),(2010,8781492448434943303822),(2011,576504185160384529),(2012,23220379677),(2013,19260956701),(2014,47832447057949),(2015,8781582520427289559175),(2016,576486592974340113),(2017,1121518915312484512),(2018,1288108114348269600),(2019,576504184959090705),(2020,190232155586647),(2021,1049431081818857606),(2023,4868332969419511244351270567026735),(2024,1080977169931051089),(2025,106390195037559124419862560),(2026,1026923531660058792),(2027,9224457533572756496557),(2028,9187564043223696859315),(2029,1288072927291637782),(2030,4280036465758135623694),(2031,10551929466763308433433),(2032,2028448957264014187361745726824454),(2033,231453103939606),(2035,1080943082922696719),(2036,4722830383871055749134),(2037,123157853044832),(2038,7895782977632077209632),(2039,9150161587289448636448),(2040,8633652745528999796768),(2041,4722803380417850507286),(2042,4722875442959758254112),(2044,824256598142697606),(2045,1026921332435419304),(2046,7626800101776549144912080545464376),(2047,100067572031634),(2048,238046415110158),(2049,1288161442339749902),(2050,75566276283484032883556506),(2051,8412719703144877359272),(2052,71032620078060678130532520),(2053,4722803382616873984032),(2055,576493190044164118),(2056,7600896298270924734486),(2057,6752084818121432760337),(2058,15386142975576752218141),(2059,15386444716751786041373),(2061,1693423836756484184),(2062,927843780974043151),(2063,619041959436878883045118427308),(2064,1504317179809054734),(2065,2028448957264014187361745592467462),(2066,70376529633372),(2067,576514083785015322),(2068,69521647185412536411717800),(2069,1058470172212813997),(2070,123151745032209),(2071,136901278703785),(2072,102266795638811),(2073,9187564041576375812300),(2074,100615112966278),(2075,7969817691493806317718),(2076,166029410197518),(2077,11142657607293146095630),(2078,8855364976073895190575),(2079,554659404031645361067084079136),(2080,1288082823701569558),(2081,108202698242195238399959087),(2082,1080992567254687822),(2083,16711876789),(2084,1117010361842343964),(2085,1026919682631073820),(2086,8855464075063215849584),(2087,1666385744035799095),(2088,594245071879327059109264850984),(2089,1085498367785369776),(2090,576519580135383087),(2091,8707921672963121168558),(2092,70376865153106),(2093,134698765140050),(2095,102261091418145),(2096,13208350699117684908079),(2097,1053955569616281615),(2098,1630361895893065770),(2099,21072666679),(2100,508965587066789905),(2101,68916999808162835729809562),(2102,1558374127756558390),(2103,9664471073),(2104,8855491099955487432747),(2105,4868332964280543299648039162339360),(2107,1288131751901921294),(2108,157242645282830),(2109,1058468521804521640),(2110,9187564041576845246633),(2111,102264245280784),(2112,8855274904079401607195)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2500260,get4 s2500260 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2500260 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11261cc0f52081 0x20fc457887390e6 0x316643488f5117e 0x22d446a88731145) (w 0xe6c494883310aa 0x2fc29482af0f4e 0xe6c7e78fc28737 0xe6e5d580bf0a52)) (q (w 0x21ce0c48bf31081 0x1e9c43989291fd9 0xe6e1cd80bf0a52 0x36dc439c1890eed) (w 0xa747fd88571072 0x3f3c19583231842 0xabc2948bab0736 0x6fc817439b817e))) (q (q (w 0xc9c83e8fce9757 0x6f40df8bab0656 0x37ac2054bf38382 0x41bc7f6852917e6) (w 0x2fc294839b1bd6 0x278c80a439b8d52 0x1bb2205c6e71336 0x22925f9c079030e)) (q (w 0x20d44718bed1bea 0x14625f6c0190736 0x1fdc13f8079030e 0x6fc0de8deb13a6) (w 0x20d429488d317da 0x2fc00c839b055e 0x61c7dd817c855f 0x3dac3fb80791426)))) (q (q (q (w 0xabc35388e9106a 0x14a400c839b11a6 0x3fc7f940bf817e 0x3f043fa42af8966) (w 0x274e5f282f28737 0x201255dcabb1081 0x41325f2c18d0312 0x130c4684bed91ee)) (q (w 0x3e143f74d0d9026 0x36de7c288ae9ab3 0x9926fac4c31161 0x130c3f14f059f16) (w 0x14e468684051006 0x9fc5ca4f8b8a6e 0x109436b812a972b 0x3b5e3fd8ed68257))) (q (q (w 0x3b1c40281970fc9 0x3b1e29488a0832f 0x3eee759852910ad 0x41da763cec71145) (w 0x37d44074fc38e96 0x85430386969beb 0xcbc1ca856d08ca 0x18dc3e383750806)) (q (w 0x24cc64690271f36 0x34346fa815b125a 0x2fc6dd8d4f0a52 0x2c5429687a704ae) (w 0x181e6878a2688cb 0x5fa646c51b1061 0x14247c54fcd80f2 0xa741548bec9f17))))) (q (q (q (q (w 0x3f9607f8fcc9f9f 0x5f455e80790fc5 0x3fde78187f49fe7 0xbcc33f84970a55) (w 0x2082806c2d105b2 0x1aea662c805198a 0x1ce403f80830192 0x12ec4b180452082)) (q (w 0x22cc45088311df6 0x1024463881310a2 0xdd43228c591b26 0x1a8429b853907f2) (w 0x14242968257017e 0xe3c5188b2898b3 0x56c18684ff043a 0x109436389951f86))) (q (q (w 0x142462c87810ef2 0x40347fd824f04aa 0x14b4350869f1452 0x1e9c616446588ca) (w 0x1e9c7ab852d1653 0x14b412b80bf05b2 0x5ba616c4650a52 0x20cc559891f024a)) (q (w 0x2fc49488151146 0x1f4c371852d04ae 0x19fc77d86590d2a 0x191262cc537094e) (w 0x11c4194efb9c96 0x205442a88b51146 0x14b412b80bf1252 0xcac0d080a118b2)))) (q (q (q (w 0x28a47fd824f0f4e 0x14a42968257017e 0x2c52023cc2d08ca 0x14a402389299b76) (w 0x14b412b80bf08ca 0x339428d8d7e808f 0xc947fd88091072 0x95c05f80470646)) (q (w 0x95c05f8be50a5a 0x82435f40478a5a 0x1992616c2f508cb 0x212c44f88b116d2) (w 0x5fc0be896301f6 0x3a647b846658ada 0x35fe0438cba98b3 0x213a638c4a718e1))) (q (q (w 0xfe45e6484f8a5a 0x1b944e187790a72 0x2aea5e6c6a10dce 0x82417a80f50cb6) (w 0x1a5434b85f90ed6 0x1e9c29b877b1386 0x213c02386a10a5a 0x34346bf8d4e9577)) (q (w 0x2fc1528bcd1576 0x1e9c427804704ae 0x100c48e40478a5a 0x14b429b85391a1a) (w 0x11c49ac935123b 0x14b412b80bf0f4e 0x14a44944047909e 0x95c05f884f008e)))))) (q (q (q (q (q (w 0x95c05f8be50a5a 0x64c41840478a5a 0x64c41f484f9026 0x1f5642787d51042) (w 0x237a427d0450d2d 0xe0c2d94929947a 0x11d434884ed0bf2 0x16c478e86830cb2)) (q (w 0x5f45608da68b67 0x2aee2848f5a947b 0xbc417981ed0239 0x339442f4bcd966a) (w 0x289c3af895e9aff 0x18a4338495f8fb6 0x18a63ed87bf162e 0x257e49b83f912bd))) (q (q (w 0x16b27abcabb1141 0x2b3c29d83770a2e 0x1efc36e87790ce2 0x1e40bf86e90dca) (w 0xb6435f4377831a 0xaba28bcf1d0b62 0x186c61842af831a 0x228c0228832959f)) (q (w 0x3d6e42a88b511aa 0xbd4252803314f9 0xbd42c784a49f87 0x5fc80e817a8b1f) (w 0x23746dd8ff4a01b 0x255280ac52d1186 0x255603c8415050a 0x2ea495c5091255)))) (q (q (q (w 0x36da05dc29d04a6 0x37d2129cd59050a 0xe3c56e4db7818a 0x3d5e6868f56a033) (w 0x334a80ec1a11841 0x40f2669c69d053e 0x26e4212826504a6 0x94e6878f8b0f02)) (q (w 0x2ce44b483bd0c89 0x128a59cc42b0552 0x1e483f502f994e 0x6ca826c17f02f6) (w 0x230a82ec1170232 0x377c201858b07da 0xe3c2d9853711ba 0x1b9456e89c30ef2))) (q (q (w 0x247c28483f90dce 0x16ce29688a3018a 0x214e429892b0e6d 0x1a0a6efc18d2021) (w 0x324e2d88c9318a6 0xe84541808d2039 0x3a546ef8c93035a 0x11c296861b0b66)) (q (w 0x28a4157818d0246 0x16ce12b8b3505e2 0x1624649ce330d7d 0x95c59a80470d46) (w 0x1264341501d85e2 0x32f283ac5b10c1a 0x22844678c8d1a3a 0x32f2242c4851de2))))) (q (q (q (q (w 0x2a0a65ec51b0296 0x1a2480e5077811a 0x3d4178802f0b66 0x36ec55d45b39c32) (w 0x353a55dc52d1146 0x1de429b8df517be 0x1b944cd89e31386 0x21c3d3817f0dce)) (q (w 0x634091852d1eae 0x5fc6db8ae89c33 0x2a0c4b4807107f2 0x2cd470c81ad0742) (w 0x46408b825705e2 0xabc07a85b31576 0x41322d9c123031a 0xddc5634abb8dde))) (q (q (w 0x237c6dd87f50cb6 0x48c29688b511aa 0x3bec1954377831a 0x2eec500863f0c72) (w 0x11c12b837706c2 0x157c07a82af0246 0x18543138577005e 0x36de07a8dde95d3)) (q (w 0x36dc6efc6891709 0x16cc0238257166a 0x15dc66b83768b67 0x1a2454643778abe) (w 0x386620189569b6f 0xb1a7abcc8d0a76 0x16cc06e82ed140a 0x40762d886be8b67)))) (q (q (q (w 0x95c3a482d11c1a 0x12947ad507d85e6 0x1afc163858b01c6 0x28a483e8f711c22) (w 0x41f617982ad05ea 0x341a83fce370d7d 0x95c3a18d07800a 0x42162c48e2ca107)) (q (w 0x41f483f90831ee2 0x11c51482f305ea 0x1e1e3c388a0a0fb 0xa0c14086650e49) (w 0x270c3c38d5904ca 0x1e043bd89b9084a 0x6340918d0f1f16 0x3d6c0718af08ccb))) (q (q (w 0xbcc1568e11058e 0x41f412b86651c1a 0x72c179818d055e 0x11c3a485b305ea) (w 0x38c2b184a48f0f 0x217c1638f5b19a6 0x1e1c1548e0f05a2 0x41f402387490c26)) (q (w 0xab417a818d055e 0x19923c3c5b305e6 0x72c0c682af20fa 0x33a2332c5b305ea) (w 0x356645188db043a 0x190a706c0471b6d 0x7c4252858f0b16 0xc9c00280e304aa))))))) (q (q (q (q (q (q (w 0xaa416882c71eb6 0xab43c38e0d0cca 0x11c12b82f305ea 0x1e1e0c682af0b66) (w 0x2bd4251846b0839 0x15dc578836119d6 0x2a165558a849c1b 0x1dda555c5b305e9)) (q (w 0x2ea7adc52d1b76 0xd0419e885f0872 0x127c1c0896b09e2 0x24071809f094a) (w 0x2ee70882f3058e 0x11c296825704a6 0x41f43c38f5b0396 0x48c0c682af0b66))) (q (q (w 0x179c492896884a7 0x33ac2518ca708d6 0x3d6c1298af106c2 0x15dc30d81ed0d46) (w 0x16cc83e80470a5a 0x1e1c091818d055e 0x3c2c46c42539556 0xd0646f8dbb11ba)) (q (w 0xd021c0cf570a6d 0x7c40028033150a 0x14b412b8aab04a6 0xabc2d9907d008e) (w 0x94e3c38123031a 0x14b417a81ed0175 0x1e1c12b9015008e 0x63415785b320fa)))) (q (q (q (w 0x2b1a05dc6650246 0xd062968dbb1e32 0x18841b08ceb205d 0x157c02385770176) (w 0x41f43c382530682 0x48c0c682af0b66 0x24144aa89068177 0x20ea129c8b11006)) (q (w 0x7c21a0c65b124e 0x95c17982f51a0e 0x317205dc5b30176 0x2d144a144398742) (w 0x15dc1b08ceb194e 0x16ce0df8e2489e3 0x13b205dca590175 0x1a0c23a837d20ea))) (q (q (w 0x16c478e860d05e6 0x2ba41bb460d9fb2 0x157c3068627055e 0x2ec0238b87159e) (w 0xdde07a852d0246 0x199651483252051 0x2b3c2af84f11eb5 0xe2463047878c42)) (q (w 0xaf435f85c50672 0x249a4b5cb35124b 0x200c49c88010cb6 0x7946eb8b869273) (w 0x6fc74e4a85837e 0x2ba61048dd69557 0x353a578c18d1629 0x63468680870d1a))))) (q (q (q (q (w 0x11c56789050246 0xddc251468d8986 0x36ec34683611672 0x1854567855f0c1a) (w 0x2ec091852d170e 0xdde0238af1094e 0xf5c1d480510e5d 0x5f4251834507b2)) (q (w 0x21c07a80f701f6 0x129c0c68d0d18de 0x14b46dd84c10976 0x23e443688c10246) (w 0x19947f7460d8986 0x2ec0c6825706ee 0x23721bbcaf10986 0x30ba346cdc31256))) (q (q (w 0x2c17886670b16 0x19fc3418a291cc2 0x315408b8853064a 0x129c02380f50d1a) (w 0x1a367ea82f28ccf 0x2472333ca290cce 0xf5c3a387790a12 0x24ac07a84a3068a)) (q (w 0x241c68680870806 0x11c29686671b76 0x129c05d818d0246 0xddc1578af10986) (w 0x56404186ba8ccf 0x1ce40bd817f02aa 0x2d2c3e98409084a 0x23742fd85090d22)))) (q (q (q (w 0x215445a88d511b6 0x2db42378c2e90a7 0x3d4346491d86c2 0x167432c891d10a6) (w 0x28a4341867f159e 0xd842514853808e 0x199c4298786923b 0x2ec0c68123008e)) (q (w 0x2bc426084bb094e 0x3202333c377055e 0x96c2c186330812 0x15742fd85d704be) (w 0xc9411a8e388f0f 0x1e1c48286870c3a 0x45c513873f0106 0x241c47c80f50232))) (q (q (w 0x2c2c3cc892d0f42 0x1e1e1e487db0f12 0x27143a7860d0d1a 0x36ec48d88fb12b2) (w 0xddc333856112d6 0x48c023852d04ae 0x130425d80bb031a 0xdde1578af10986)) (q (w 0x1a5c30b85f91df5 0x1d3c3e385090c1a 0xcac4ac892d138a 0x48c0238aab054a) (w 0x2a52333c37715e2 0xe8411a89691466 0x234466b855f0d0e 0x3d408c8ccb1256)))))) (q (q (q (q (q (w 0x3a641788dbb120e 0x129c29681e51692 0x29ea346c1c1037a 0x214e33f86590f4e) (w 0x2414343861d1cf9 0xd8c0e5873f127a 0x128c17a8b47068a 0x1d3c3068787093e)) (q (w 0x36ec48d8959138a 0x199c346856118e2 0x12ec26084c306ee 0x14b405d8af1094e) (w 0xabc0c68123008e 0x2c0038e628177 0x335c59c8e0c86ef 0x56c5f7460d8c2a))) (q (q (w 0xd8431089488ccf 0x1e1e37790788d1b 0x34da48dcdf30e4d 0x6f4152892b8b6a) (w 0x36841de8b8a94f7 0x2bc61b0861712d2 0x25644c186290a65 0x18a655586648a67)) (q (w 0x1df43f78cbd0fc9 0x246c51a477d8bf6 0x22bc4818d1f107e 0xbcc2128c389237) (w 0x11429b82ad0f02 0x2194478883d0a36 0x3fe259cc8ad117a 0x33743f24b47801a)))) (q (q (q (w 0x1df414290810fde 0xc424c8ab48efb 0x148414289d0956b 0x11441f49d180f2) (w 0x22bc45f886911ea 0x241465e88409697 0x257c8084bef920e 0x41f4623878092bf)) (q (w 0x56c5f2900b0a6e 0x30e605d880f0a12 0x1f92623cab31fed 0x1fc43fc87e7008a) (w 0x72c5a589d10fde 0x3d417982f5055a 0x14dc3c08425209a 0x25223f8c52d0f4e))) (q (q (w 0x162c0bf900d00e2 0x19f421280f509c6 0x28143c082f30cfe 0xc9c29b82d105b2) (w 0x664195824f0f4e 0x30e4514852d0fe2 0x16cc023861b0a2e 0x3d4658883289c7)) (q (w 0x412c16882f31ca6 0x60c0c4832b049e 0x16cc5148c3909c6 0x2014363901689c7) (w 0x14dc3c087790ef6 0x2526407850917ca 0x41e207cc50901f1 0x1e483c49d19a1e))))) (q (q (q (q (w 0x27447068c4715f6 0x109482680f505ea 0x95c3d385370f02 0x11c30d84e30a5a) (w 0x2ec4a48f6b20de 0x196c28485328f03 0x24a2299c8231042 0x394c4e180f512be)) (q (w 0x14dc168877b05e6 0xcac12787a7064e 0x11c29687f10332 0x2102299c0bb0a66) (w 0x25263d387f197a6 0x138c3c085330312 0x14d2271c52d0c36 0x16746698d3719fa))) (q (q (w 0x1bcc3dd89b90ce2 0x145c411865b125a 0x157c407881f043a 0x2c52299c615170e) (w 0x11c2998f6b20de 0x2012299c4e30176 0x203c410881f197a 0xb64842867c8f03)) (q (w 0xcac14e8327140a 0x2ce448d877d0332 0x138c2998781008e 0x33d43794afb8176) (w 0x20f4416827f043a 0x2bec0c181890656 0x1df448d4afb89c6 0x18844af477d9672)))) (q (q (q (w 0x394c6ac80f5090a 0x281416881cb05e6 0xcac13f829d064e 0x1e04023877d0332) (w 0x121627180bb0a66 0x9fc5e9853115a9 0xcac41f8841107a 0x2bec24281830312)) (q (w 0x2afa242c4e30a66 0x14b45bf44e3821a 0x2f946f48d4e8a63 0x14ce40c88071022) (w 0x4544e88e0d05e9 0x14c44ac8fed138a 0x11c837861504ae 0x2fcc42045319ed6))) (q (q (w 0x14ca3bec8b11006 0x129c61480bb0a62 0x266c51a4531890a 0x2ffc02245338dce) (w 0x203c5f288050296 0x2ec40c88071022 0x10fc57a9072808b 0xb646e782d30b16)) (q (w 0x1a0c30d825720de 0x14b402384a70cfe 0x3cda48dc4850a62 0x257e0cc832b049e) (w 0x114253867f1236 0x3bc163491b890a 0x2d140718459007e 0x4547298c55093e)))))))) (q (q (q (q (q (q (q (w 0x1df42588fed01df 0x41bc2d984a7008e 0x274648d8485008a 0x12c44688c8f0e7d) (w 0x412255fcfed1a2e 0x2d40558abf0312 0x394c0f6814301ea 0xb4450282d705e6)) (q (w 0xcac127832709c6 0x66430d84a7008e 0x4f423880d68157 0x35e08a8e53093e) (w 0x11448d80ab13a1 0x25544514045890a 0x4fc6878f208157 0x11ec21f803f15ea))) (q (q (w 0xb4c0f685890b16 0x14b483782d91b9e 0x16dc33f8257008e 0x129c5a487810d06) (w 0x2ec0228531090a 0x2ec33f878112be 0x1142988485094e 0x207c4aa87e288e3)) (q (w 0x237223dc80f1042 0x2ae46d87f50156 0x228a271cbef1161 0x236c46e8833197a) (w 0x138e06b84e30962 0x11ec25880ef0155 0x2ae2d984a704a6 0x2ac3c0819909c5)))) (q (q (q (w 0x129c298804508e2 0x11605d8047090a 0x2ae142894b1a29 0x3be5148d8d1b9d) (w 0x29aa129c2d11669 0xcc0f844718b3e 0x2cd47058dce88f7 0x138e59a82d1090b)) (q (w 0x17ec6ca453194b2 0x34223c0c7ff1002 0x2556481891b8cb6 0x257e47f8f0d11f9) (w 0x11602282570a61 0x2c5a4e8c2a32095 0x201428d8ac71df2 0x207c28b88210bf6))) (q (q (w 0x2ec0228047159e 0x338c53b881e94d7 0x331440288130a36 0x208449687790f8e) (w 0x95c4118a6b0c52 0x29ae02280bb008e 0x3a6440180f51f81 0x339419285171ed6)) (q (w 0x2bee4ab8ac6957f 0xe0649687790701 0x21a447a8de9107d 0x19fc32c8bd1117e) (w 0x1e9c7f88ac7094e 0x11c0228acf0a5a 0x1f1c2848a769673 0x2ce44838905125a))))) (q (q (q (q (w 0x1145358acf157e 0x4e44294abf808e 0x2eac6c6832b05ea 0x28a4314896b037e) (w 0x3fbc022852d04ae 0x412a429cabf14d6 0xcac19183251756 0x60c0c488411452)) (q (w 0x2f4a429c04510a6 0x214c402896b8a36 0x66455740bb8176 0x7944b788570f1a) (w 0x129c2588f0705ea 0x2e1c5c283230702 0x11c02288530176 0x3fb418a8e5294d7))) (q (q (w 0x214c55fcac70962 0x11405d852d0f4e 0x8342c94a6b94d6 0x146c41c459383ca) (w 0x1fec3bc8d3e9673 0x217c4968eb31072 0x2d161928f6b151a 0x3acc41c84031e89)) (q (w 0x338c1928bed10be 0x95c59a82bd168a 0x11c02280bb14d6 0x217c59c8c3e9697) (w 0x1f1c1928bed1d5a 0xaf45a28b4b125a 0x11405d8257166a 0x2ce6023885314d6)))) (q (q (q (w 0x128c103875106d1 0x12c407a878d05ea 0x343c58a8a27094e 0x214c5358f6b151a) (w 0x2ec59c8b13008e 0x6647e88fb2840f 0x129c2588f07206e 0x214c05d852d0702)) (q (w 0x11c67182071672 0x12c41cd4047808a 0x214c07a8115162a 0x37bc3ff43818176) (w 0x257c4aa84710b3e 0xbcc17a82ad0396 0x1f1c3d082070702 0x1e245858a49125a))) (q (q (w 0x214c53580470fb6 0x11e05d8b391bd6 0x14b402387a7157d 0x11e42980450176) (w 0x412a05dc97104c5 0x10544ab42079072 0x1eec56389371272 0x12c47494381925a)) (q (w 0xe06336852d0702 0x236432d84b11051 0x23ba20ac83b0ffa 0x11c672e8ead1a12) (w 0x27423a8d06f008d 0x20e41958323064a 0x60c3a881890f1b 0x241a022c045008e)))))) (q (q (q (q (q (w 0x40d23a8c8031ea2 0x65c7c548298742 0x20ca429c92d0ef2 0x2b1a49cc8050966) (w 0x2f7c42047d58faa 0x184c61849719162 0x29ae1078e4893a3 0x3bb2010c0210159)) (q (w 0x185458040ad834a 0x2c061518fce957f 0x3a32589c8ef1c7d 0x149c79d4b398d0e) (w 0x248630e8920968b 0xa9a5a5c6251f7d 0x1a847c742a78c2e 0x29fe19f8a7e96ff))) (q (q (w 0x3a8a5f7c02b1c29 0x185c5484bf3837e 0x29863548a609523 0x3db25ffc6211e71) (w 0x16f40364c398c46 0x311e3558d9480db 0x1a3262ec6a11b0d 0x383c50f468d8a52)) (q (w 0x31862358e1e943f 0x354237bc1a70ded 0x6643c64c6f8672 0x323e34386ce98e3) (w 0x3bea653c6a91f35 0x1a842c74cb18c2e 0x32f65148d8c8b1f 0x4aa662ca291ee1)))) (q (q (q (w 0x383c5b8412b8316 0x13c629484f096e3 0x2c0a66ec33b1ba5 0x1aa43924b038d5a) (w 0x2b563538ad48e4b 0x3eb267ece0f1ec5 0x145c3144d078382 0xab4238885e8a2f)) (q (w 0x342619c8d9088e3 0x34361e283bf0c91 0x397410385fb14c1 0x23fa69fcead17da) (w 0x38ba4aac90712aa 0x353e1958c210646 0xc2a6a8c24d1d61 0x361e3ba8d598d8e))) (q (q (w 0x1a4a6c6c5fb11cd 0x270c28e86710b56 0x2c2c5e983030f7e 0x364632d89310fb6) (w 0x32bc33885790ca1 0x1f343ad87d70f7e 0x6da3adc44b0f8e 0x1e478245fd8bfa)) (q (w 0x1f5e12b87f71212 0x2d726cac1830332 0x1234041807f089e 0x3f7c2d4817f0916) (w 0x205c599867101fe 0x216447588b71b72 0x1bcc212892d0f76 0x10946ca87db0ebe))))) (q (q (q (q (w 0x60c34d86f3134e 0x365602288eb0cb6 0x3d43898cff02fd 0xab416582f30576) (w 0xb6c6328653089e 0x1f6c3d986f3084a 0x3a6407a8e42889f 0xc94227855d11ca)) (q (w 0x216447188b7060e 0x1f6c3af804511a6 0x1114159886e889f 0x319432985ff0c02) (w 0x1e6c32d855d1b5e 0x1c4e3ed87b30d36 0x72c69b827f19d1 0x18545c3853519a6))) (q (q (w 0x229410e871311ca 0x1eec338859d089e 0x239c2af892d0cea 0x196c4698859116e) (w 0x2f3c41a444f808a 0x113c4e888a50896 0x11432d88d30306 0x3d424189d2889f)) (q (w 0x1e43ed8a270f66 0x113c6dd81990fee 0x23a4475865b0306 0x113e02288d31b2a) (w 0x1e44628ee10fed 0x1e46124483810e 0x5343f288050e27 0x21be37984251fe6)))) (q (q (q (w 0xc0c1828a450149 0x1b4c09480fb01ee 0xa14496839b1262 0x20cc3fa88dd00f2) (w 0x205442a88d5116a 0x1c4c46f40a590de 0x294094c8031046 0x201479887e2814b)) (q (w 0x3f847fb4713896e 0x4ac21280fb081a 0x1e414286f30736 0x1fd446e84bd098a) (w 0x215446a88b51066 0x4a40528713102a 0x20ec72c881c814b 0x21bc7a3412b944a))) (q (q (w 0x113c0cf819d0737 0x284c5dc444f8306 0x60c381817c8e27 0x2292381c959138a) (w 0x1e447487030a2e 0x60c12b87f70fae 0x25644e2869b134e 0x284c55e4517808a)) (q (w 0x271428b8199102e 0x234c227818312b2 0x3fc5754517808a 0x67c0c1886e8e07) (w 0x3d1c28b844f122a 0x113e28b819f0306 0x311a28bcbe31851 0x30823ebc5fb1296))))))) (q (q (q (q (q (q (w 0x262c7f5486f8b66 0x270c6ad883c9297 0x196c49387bd0fae 0x14443ad8d0a8f7b) (w 0x1d6e32d87bd107e 0x1ef62ab8b6709dd 0x2a542f7861d0745 0x36cc6a2880493a7)) (q (w 0x2f4a612c65b096e 0x237c4198d458a22 0x1b0e3618c469b2b 0x2f726d0c5111059) (w 0x210473588b10896 0x3fc77b895897bb 0x36be4698dbb102e 0x200c411818b0251))) (q (q (w 0x36e60c587e48253 0x2945e98511100a 0x2e9c10340a58252 0x294582880910ae) (w 0x25644e283250646 0x1e9c5e94129889e 0xd142cb4dc391d6 0x41143ad83d712be)) (q (w 0x98c1098a950abe 0x196c3498f4d1a1e 0x129c34d874d134e 0x251c1fc892d0f8e) (w 0x61c65d475b89c2 0x1d6c2888832952b 0x140c34985550bf2 0x24b43e38bd30cb6)))) (q (q (q (w 0x1d6c7e488de8eb7 0x704752820d040a 0xcac13f8d4f1842 0x95c6e18b0b13c6) (w 0x1d6e022844f0252 0x2c146388fb910ad 0xc9458589e30eb6 0x4a622781290646)) (q (w 0xdcc4128ad11061 0x2c7428080c90036 0x112c6568caf0a22 0x154c277845d02b6) (w 0x406c33885031b42 0x30945e9865b0852 0x24b43dd8ab10f7a 0x2c2c4f187db0ebe))) (q (q (w 0x1d6e14e832a89df 0x2946ca84ef17b9 0x1146d78129089e 0x30841558e2a814b) (w 0x4a4227832b04ae 0x154c5628efe89df 0x2f745e985030a22 0x113c6e184ef1b2a)) (q (w 0x2960228129014a 0x3902094c185107d 0x2baa277c3250646 0x2b7c2ab47bd830a) (w 0x2bb40c28db898e3 0x294154839b1a9f 0x2baa1cdc44f0656 0x20d407a89c5030e))))) (q (q (q (q (w 0x3b1445283eb12b2 0x3dac4c5894b0fee 0x39024a5c32b049e 0x365619182071a8a) (w 0x36be2a984e1189d 0x50c2708e3117a5 0xb5c1f58111007e 0x33747b58327038e)) (q (w 0x262c195824f1b2a 0x2941cd80451296 0x61c51344e1889e 0xfac03c884101ea) (w 0x93c2708e411006 0x262c1cd8f6b0656 0x3b12052c0a5089e 0xe6e12783231756))) (q (q (w 0x2294270cbdf1069 0x2c2c3e3899b13c6 0xcac022839b125a 0x2d1a1cdc44f014a) (w 0x252e6bf80070016 0x28a433683231756 0x27c05c4b47849e 0x360c56283c70efe)) (q (w 0x28a45e680091bf2 0x137c48a867d14d6 0x16240f6858b0cfe 0xb645028b350cfa) (w 0xe6c610832705a2 0x2eac5a3824f04ae 0x27e052844f0656 0xb4416c806d0cf9)))) (q (q (q (w 0x1afc2d8848480db 0x2d1c5d5809f00da 0x113c12b80a50656 0x2962fd8c46813f) (w 0x22d205cc4071a25 0x6b46a1439b9f3e 0x397c003800b001a 0x236c25b881e889f)) (q (w 0x2f36148801894d7 0x24a468984151201 0x1dec3a389c3109e 0x10567e885390ef2) (w 0x10544758d6711a5 0x3a1408e81990f4e 0xc44312827500e2 0xbc417a86a30586))) (q (q (w 0x640ee8dd71b9e 0x27c5e681bf0306 0x9d4742811c882b 0xbc417a831101ba) (w 0x3aa4193801903ba 0x2f340de81bf082a 0x188c00c4415813e 0x7946eb86a30ef7)) (q (w 0x10560df809f082a 0x24a61888f2105dd 0x29da520ca41124d 0x1c44944d679cd6) (w 0x24a60ee8a2104ee 0xc9a6cac09f1799 0x77430f82770462 0x36e60de81bf0032)))))) (q (q (q (q (q (w 0x374e0ee861f13a9 0x365420a809f1b71 0x365616181b0882b 0x36e60f486231889) (w 0x2c566dd81831629 0x37a64748f0b11c9 0x37ce45184b11149 0x234c4528d3d1069)) (q (w 0x12dc4104d3d8702 0x12dc40e4e0b91ba 0x347c55e4e0d91b2 0x403a70ac8dd1042) (w 0x1eea70fc84101fe 0x12dc32d89271972 0x228c45788ab1d9e 0x236265cc8b1101e))) (q (q (w 0x305a095cf0b0256 0x208468f883f0816 0x4ae09588dd1002 0x18d41fc8e230aa1) (w 0x167c49687a10f8e 0x4ac7068e0b094e 0x387c411412b9972 0x364441a440b91be)) (q (w 0x22dc42c88e9102e 0x3c2c57d88e890b3 0x24b43e3895f1b76 0x196c2fd8d8e95f7) (w 0x6641c088e911ce 0x60c49687c715f6 0x23ac284892e95f7 0x2bec48389050bf6)))) (q (q (q (w 0xc941188e3895f7 0x216260bc61f0d0e 0x34f242ccdbb162a 0x21660c188590332) (w 0x216458acbdd11bd 0x21662b08afb182e 0x1a8c57dca051bad 0x6442c81e90c46)) (q (w 0x249c76c4859813e 0x12dc34987cd0f7e 0x39745f688090bf6 0xc8c1928ead10ae) (w 0x36cc32d8a4097bb 0x228c45788ab0bf6 0x3c345354a41915a 0x29ae49687c71e16))) (q (q (w 0x23744108703107d 0x1f1c4e2895f14d6 0x2f74520892d12b2 0x13bc80788b08e07) (w 0x237c420882301fe 0x305c42247038e06 0x2072422c323064a 0x3c2c43088bb1b22)) (q (w 0x290649687bb0682 0x12f4262c4c5183d 0x1a4c33982870606 0x242c32d87f5102a) (w 0x38342cf8c25121a 0x1eec3e387891482 0x2eca143c92d0fb6 0xa1c46e88211a3e))))) (q (q (q (q (w 0x211465c840b0256 0x62095c5610e06 0x67c09582879872 0x10541948859033a) (w 0x3942205c183013e 0x6430c8e0f1252 0xca42058183013e 0x12f651f8a1e882b)) (q (w 0x1c0e49687c71e11 0x21165c381e915f5 0x287c2fc87a7125d 0x6430c884514b2) (w 0x102c04f8329082a 0x2a8c72587e0882b 0xbbc6c282110132 0x9dc02c85bf0622))) (q (q (w 0x374c0ee8a211a6e 0x6741928e51108a 0xa6430c8e0f033e 0x392c68286468423) (w 0x17945f780991546 0x186413b827b00b2 0xce45168dfa85df 0x392c32385bf8b8e)) (q (w 0x19ac45845e59c1e 0x1c0c46f88411046 0x37f2381c5f90426 0x1c0c13c80990012) (w 0xb4417781e70bca 0x287c12a8327097a 0x1864108884514b2 0x6740cf80190532)))) (q (q (q (w 0x84604f840b082a 0x2c4c3e684b11965 0x3b1469f8e411cba 0xc8c60b89c917da) (w 0x158419583250522 0x3112177c3070032 0x1a8c2af8d551832 0x102e56781e90c46)) (q (w 0x27c00c821105de 0x37a40cb838085df 0x10566dd8297162a 0xa446dc856f1395) (w 0x22944e28aea8bcb 0xe04381c959106a 0x41bc81687f68703 0x3d458a8381108b))) (q (q (w 0x179420a832707d6 0xbbc19582970516 0xbbe108809f0032 0x311a1c0c09f0031) (w 0x305c75685fb173e 0x2fb413f85611626 0x102c12783230522 0xe0414884ef1cba)) (q (w 0xcac108824f0646 0x388c2a943818422 0x61441d440b894e 0x4ac57681291e16) (w 0x642f28291052e 0x102a095c2ef013e 0x844177812b0fb2 0x2ee2095c381162a))))))))) (q (q (q (q (q (q (q (q (w 0x200468f840b830e 0x50a20acf0b107e 0x102a42cc5571ba2 0x105441d87fd144a) (w 0x3d40888859094e 0xa4419382d707d6 0x1794177828b052e 0x4ac04f83810032)) (q (w 0x61c807440b8422 0x200c1f5884101ea 0x48c2058a711c82 0xa4414b828b0256) (w 0xbbc296821105b6 0xcac04f83810032 0xa64195412b8422 0x4ac1c0c01905df))) (q (q (w 0x1a8a04fc09f0422 0x104c398412b8c3e 0x188c02c8d2c8423 0x239a1f5c5e503d2) (w 0x23a447288eb0fae 0x17ec76d85188817 0x104e49687a10c62 0x200220ad0131005)) (q (w 0x404c3fe490ba026 0x24348098780921b 0x67c49687a1082a 0x1e060c180450816) (w 0x3ab2486c27f0032 0x311c20985fb160a 0x104e49687a10b3e 0x104c13f8b011215)))) (q (q (q (w 0x35d4599441384fe 0x167c31a865b07f2 0x4a609488209217 0x9fc4af84131216) (w 0x1f1c3d083250646 0x61420a4413925a 0x208c2778841160a 0x114205890d0826)) (q (w 0x1f5c441440b84fe 0x104e44288871102 0x239a205c27f0816 0x1ffa20ac8e91e1a) (w 0x1f5e142865b1742 0x1e4440cf2105e5 0x1f5c4aa8801055a 0x60c0228415033e))) (q (q (w 0x292449687c70f02 0xa1440147d79616 0x1f5c4758907033e 0x200a3c0c0450f02) (w 0x1f5e0cf88411e62 0x220e7568e5d1821 0x6420587810655 0x242e13f85188817)) (q (w 0x60c81f819f1729 0x9fc022840b19c6 0x24be0c288349253 0x28fe0228817207e) (w 0x15542fa84cd128d 0x1a4c28185f90aa6 0x98c109865b17a6 0x15846108d0f0382))))) (q (q (q (q (w 0x269c49687c704fe 0x31ca2fac09f0d36 0x1e344048eb3030a 0x21023c6c323160a) (w 0x17d44858823030a 0x28fc557878d1a1e 0x1a1c671827f1252 0x4b44a045f58816)) (q (w 0x246468b8b33125a 0x23ac40b88c50cb6 0x11623c6c8e911ca 0xbcc7e182c318c2) (w 0x343c6718a2701ea 0xcac0c1878d033e 0x27c2058ce30bea 0x1ff2205c019008a))) (q (q (w 0x1f3a2fac8ff050a 0x15743d746c38d86 0x2fb23c6c5fb0cb6 0x9fc5898ead014a) (w 0x1e8419187af8522 0x9d23e7c325125a 0xbd418880f51f22 0x39745d0490b85e2)) (q (w 0x242c0ee8ead17da 0x1f3c19581830646 0x1f3e192892d0f8e 0x1f3c4838d671209) (w 0x1f3e49687c70816 0x2fda3d7c28b0f5d 0x187c618490b868a 0x102e20587cf1233)))) (q (q (q (w 0x1e0619587810031 0x9fc20980451bd1 0x35c25384d709de 0xbd43c0890d040a) (w 0x104e04f840b022a 0x23bc2cf855d1495 0x3ab45f68e5d1cc2 0x104c19281dd1c82)) (q (w 0xbd40e582bd055a 0x27c2058e53022a 0x40fc0c1813a8827 0x64268804501e6) (w 0xcc01289af198e 0x9fc10281f10006 0x40fa079c11505ea 0x6402388e91212))) (q (q (w 0xcac0c18199033a 0x104c671891901e6 0x102c7298a2b057a 0x8142424047813e) (w 0x6fc12940f39b9e 0x1eba079c78101e6 0xa2c1488bed1e86 0x71c5038e2c8277)) (q (w 0x4ee02380f30276 0x234447586891ce5 0x17ec78087a10ea2 0x241c4828803125a) (w 0x3cc13f82970276 0x2f042c040f3808e 0xb1c0e582ed01c6 0x20f209dc2d11b9e)))))) (q (q (q (q (q (w 0x3202129c8ad15d6 0xebc1e7836f0cc6 0x17ec53b8c2b0d26 0x289c2b38253002e) (w 0x3d40e5857f0b02 0x167c09d82f305e2 0x1f1c379842508fe 0x4ee3ed8789125a)) (q (w 0xbc423081cb1e51 0x157415682b318ca 0x2f4c34985ff0c02 0x196c4818955115e) (w 0x257c09d8869117e 0x1f6c3e38a490f12 0x268a09dc92d1616 0x72c2bf85a30b42))) (q (q (w 0x197c1d582191c36 0x1a4c34b85d70cc2 0x15743e3893b0f36 0x24144968ee30bf6) (w 0x23e448389011162 0x60c09d886d1182 0x3cc04f80470656 0x4ee10e8cf481e7)) (q (w 0x20745128f730f79 0x86641d88ab033a 0x404a108c40d0421 0x94e3f7801919be) (w 0x187c673826b07e5 0x251408b88288567 0xacc1ce8a8b0f3e 0x18d468a83f91142)))) (q (q (q (w 0xace13f861f1152 0x249c22483050989 0x26543df8b911ffa 0x17e415987a10f4a) (w 0x167c32d884b113e 0x1a42159c8af1156 0x2ff416482b30d86 0x22bc13f828b0522)) (q (w 0x249a159c65b1156 0x1efc0b78ffd0262 0x342c3e987cd0dc6 0x6744078da1029a) (w 0x20b40c1896b114a 0x11c45588af0cb6 0x22946d082b28263 0x203c14b87ef12d6))) (q (q (w 0xc9c1688e53166a 0xcac70d824f040a 0x3cc04f882d0262 0x196c6534131808e) (w 0x1f1c37986c709c2 0x4c458589e3125a 0xc164f18bde8567 0x1f94339812d1661)) (q (w 0xc141a0865b100a 0x1bcc36384250b3e 0x2c2c49687c70f76 0xacc0ce819f0432) (w 0x11c37984250d8e 0x10f42ab412d8262 0x13845458d788433 0x20a40dd8853073e))))) (q (q (q (q (w 0x278c78485f90be2 0x24b458586c70f8e 0xa5c13481c70de6 0x3a5459a82f70c3e) (w 0x81419382d11ca6 0x27c1958e1b049e 0x4c4023856101e6 0x4b46a2883e81e7)) (q (w 0x140c5e940f381e6 0x4c61148278825b 0x18a159c1bf1f01 0x25c217bc065071e) (w 0x24b43e386f30d8e 0xd06585830593c6 0x2f42023c0f3008e 0x2b3c473865b0f4e))) (q (q (w 0x188427840f3808a 0x163c2668458873f 0xb0c17a869d12de 0xc5435143ab85e6) (w 0x181c07a82f30756 0xe7c0c180f3033e 0x27c0238acf0abe 0x34945b940f38032)) (q (w 0x67c40086f3084a 0x233c442804511d2 0x157c1cf818301e6 0x3ce04f8047159e) (w 0x36e431185931871 0x11c567855f01e6 0xeae3ec841481e7 0x1bcc80090810a31)))) (q (q (q (w 0xe7c1d5819f1a1e 0xeae02281830abe 0x1c42a78f210945 0xe7c2f38a8307da) (w 0xf3e30d818306c2 0x646878eaf04a5 0x1a8c6e1819f079e 0x11c04f83ab0c36)) (q (w 0x3cc00c80450306 0xeae7908cce84a7 0x157c2f489ff00e2 0x60c1298e751b72) (w 0x3ce02380f30b66 0x862129c0451b85 0x165c1af8499155a 0x7040f2820d1d32))) (q (q (w 0x866195824f1842 0x94c10c8b051105 0x3cc191832b049e 0x11c567855f073e) (w 0x2c0410c435f813e 0xd7c191832b11d2 0x157c1cf8019008a 0x3cc04f8047159e)) (q (w 0x1d2c0c2851886bf 0x9921e7c82d101e 0x1bcc4dc813b20c6 0x642af839f079e) (w 0x20a483b905c8277 0x2f7c418440b873e 0x1f1c4f18265010e 0x24b458589b90d8e))))))) (q (q (q (q (q (q (w 0x4ec20583cf0de6 0xb447088e531d2a 0x386c19381cb03da 0x93c1af886f0032) (w 0x11c04f832b04fe 0x2a2c15a413b81e6 0xf0a15ac42f1b06 0xd845a28f2b0efe)) (q (w 0x1794195435f8c42 0x3ce02380f30276 0x9da09dc2911871 0x39d42af85e90bca) (w 0x188c0f4813b1b72 0x29c0b487a28277 0x1eb421286d716e6 0x200c14284071502))) (q (q (w 0x60c0cf88411a1e 0x241410c80a791a2 0x5a64438907159e 0x29c0b48b0509dd) (w 0x2b3c2af8905073e 0x1b9a053c887120e 0x52c03c817d060a 0x60c0cf88411006)) (q (w 0x11447580a71162 0x3cc04f8047110e 0x5a4053886e82d3 0x11c443804511d6) (w 0x35a10cc0f3013e 0x61441180d789ae 0xd7c46880871d5e 0x11447588b11082)))) (q (q (q (w 0x864079809f008e 0x11c04f80a702d2 0x3cc443804511d6 0x3a3a023c0470276) (w 0x2c2c156865b0aba 0x11472988e511ce 0x27c4e880190342 0x30047e140a7808e)) (q (w 0x343c51380f505e6 0xfc2079cb0b1492 0x4ee0df82a515d2 0x9fc73090130ff5) (w 0x2a3409d84bd166a 0x640c18e4b0c2e 0x4ee023832513a2 0x60c09d865b01e5))) (q (q (w 0x29c04f8019033a 0x824241817e814f 0xbcc59a82f101ea 0x27145248653055a) (w 0x2564585865b0aba 0x6402288e511ce 0x27440c180a7033e 0xc8c23840a7808e)) (q (w 0xc945858a49166a 0x11c4e880a71316 0x60c3eb40a78a62 0x13ba079c04511d6) (w 0x3cc1a0813b9316 0x29e02380a7110e 0x3d4571860d1189 0x20d44ac8bb90ee6))))) (q (q (q (q (w 0x157c4738a130f4e 0x37544f48d0e81e7 0x32fa0b4c61500e2 0x383c74c421984fe) (w 0x289c28c80f504fe 0x5a40c18615064a 0x27440c180f3033e 0x27c02380a7008a)) (q (w 0x94c00c40f38032 0x12942c58cd2860b 0x19541688441064e 0x2e1c17982f5055a) (w 0x289c07a8b0b1492 0xd7e4e290788683 0x67c0b481830f0d 0x11c053809f060a))) (q (q (w 0x81a079c0f30032 0x2a1419283231a8a 0x353c32d83408787 0x2d0c1e180d702d2) (w 0x27c05380f3060a 0x2d0c3be409f808e 0x6404f80470276 0x1e465d409f81e6)) (q (w 0xbc2053c82d0fde 0x383c728831503ba 0x27c30c86a30532 0x186471640d7808e) (w 0xb44038888081e7 0x124c2f18d3104f2 0x383c52c8a1f01e6 0x27c30c86a30532)))) (q (q (q (w 0xe040c180d7008e 0x30e4023809f04ae 0x11e023809f0532 0x2cd204fc1850dd9) (w 0x12c447440d79762 0x22c209dc90711ba 0x9fc4a641699be6 0x20ea1a0c3f90656)) (q (w 0xb0c74a43c395d6 0xfc60c78520879f 0x2082205c96d1159 0x6bc71c440d81fe) (w 0x10561fc8fa28827 0x15741a284411985 0x120e31283f688e3 0x131611882c30641))) (q (q (w 0x1402268c04d1b81 0x6ac32b44e18196 0x18463f44f18352 0x14860458bac8a33) (w 0xfda298c44b1ee9 0xef4544458f8c2e 0x2e2c1f68337067e 0x17961c78b248b67)) (q (w 0xa542f3c1dd04ed 0x10741f646078c32 0x19561ef83a28c1b 0xcaa331c3451279) (w 0x185c2d946918c7a 0x1b0e3088ce68b67 0x1b5e71e89bd0015 0x2f523a8c4d50cf5)))))) (q (q (q (q (q (w 0xe0c21e477d89a6 0x1e1e67386888f03 0x1e7e3f085711921 0x1e8e5c685710fd1) (w 0x1e962b885730c81 0x328c66381b319ad 0x209c45047af86c2 0xe7454547cd9062)) (q (w 0x2a243048a8a8f9f 0x29d426987cf12d2 0x39bc33f47cf8c3a 0x17c428c82368faf) (w 0x70c1dd83c5154a 0x187423b82d30686 0x1f8625b88128fb3 0x104e0d981b90825))) (q (q (w 0x4d409b80e7006d 0x1fa6636867e806f 0x14d4414c2051bb5 0x2cba29aceb90b62) (w 0x8bc5e5485388ee 0x22061bd849c90df 0x1912441c8f70685 0xa425148879bee)) (q (w 0x1a9c483490d805a 0x24a602389278d4a 0x2b0461149418d3e 0x3b5440b4947923e) (w 0x5445df4197832e 0x15bc702495f872a 0x25be0ea89b492db 0x25c6202899316e5)))) (q (q (q (w 0x2d82433c3bf10cd 0x369a4c9c3bf078a 0x3024cfca77133e 0xcaa060c3bf078e) (w 0x363447449a3953e 0x26f61ca8ad8936b 0x155a4f4c4350aad 0x15c45ba49ff8336)) (q (w 0x233a503c56f0382 0x27a2515c8d10d56 0x3ccc5c849e9833e 0x29060a6864a947f) (w 0x292e4118841113a 0x29e4168ef3014d 0x29ae34185bd0cc9 0x20f2538cb911061))) (q (q (w 0x13ec53883951722 0x240c692862e9503 0x2a16043896e8c5f 0x2a7e3fe81d50fd9) (w 0x24aa552c40516b5 0x2ea2495c615037a 0x11045ed4ae383d6 0x3cd2574c49f0946)) (q (w 0x34444094aed8a4a 0x1aa44624afb911a 0x188c0f085989627 0x2c5607e8fda8b33) (w 0x2caa552c18f1549 0x3baa592c46d08e6 0x75444d4b3184fe 0x2a1444d4b3391fe))))) (q (q (q (q (w 0x1aa47c94a8591fe 0xa2c148900696b7 0xa8c14e900696c3 0x2cac5928dac971b) (w 0x2e5632d88d0964b 0x297e6ad8a5f104d 0x26b25cfc0291d15 0x9e400c49ad81fe)) (q (w 0x2ea643b85529743 0x372a4d4c9a90915 0x2eb634e829905a2 0x4040ea89bb0919) (w 0x2ec62a3832a9377 0x123a4d5c9ab091d 0x19942714bb3869e 0x2efe01581f289c7))) (q (q (w 0x26ee1a7807d1375 0x19fc59a82d50909 0x2a4c3414bc19852 0x16c46cb86470782) (w 0x394476443c19c1e 0x7cc01582790496 0x2f6e6ed83c11c1e 0x9dc1258e510479)) (q (w 0x383c6ed8bdb00b2 0x303c2a7867e80b3 0x10b431c8b6297b7 0x2fbe2a2867e97bb) (w 0xcac19382d917b6 0x7ca5edc0590462 0x34d413c802b1556 0x2f6e1e08bdb17ef)))) (q (q (q (w 0x119e69a846704f1 0x2f6c30582290c86 0x29c202cc3c100b2 0x236a1e0c8c30896) (w 0x2f6e1ea83951dfa 0x5fa600c8770aa1 0x215c1a7844b1356 0xc947688ed91d66)) (q (w 0x251a332caab0cca 0x304622580ff0a22 0x122476884a71781 0x40043b24c19891e) (w 0x112c053815b1832 0x20ea60cc2571556 0xd3c40e88ab1822 0x251a60ccd0f1832))) (q (q (w 0x228260fc44b01fe 0x306441888131822 0x3044242830e9823 0x2aac12b8d0f0cca) (w 0x241638dfc8ccb 0x16452b8e850132 0x6414c8d31064a 0x67c0ce81830cca)) (q (w 0x1a22163caab1452 0x3cd41a186450c12 0x19fc5f784df0a9e 0xa6430c8c6f05b2) (w 0x267465d46659452 0x304641988a3104e 0xb4c23b8a75058d 0x2f0433f86190cca)))))))) (q (q (q (q (q (q (w 0x1a2260cca591852 0x28a42a28b8717c6 0x3b2a5c3c5b11832 0x16425f1c17b123e) (w 0x129c1a28b511812 0x29243af8cad091e 0x3b445f186e70dd2 0x11fc30a85b1170e)) (q (w 0x2d462258183033a 0xf041a78b911075 0x13ea604c44b08fe 0x29d45518503071e) (w 0x123c25383451812 0x1ba44f1875f195a 0x112c5a88be30dce 0x1b1c4134b518306))) (q (q (w 0x2e441568c098eea 0x3b3c07f880505e6 0x112c5a880f51da2 0x3cd25a8c19d08fe) (w 0x304403c8019175a 0xbcc2a78545055a 0x1fd41878a591832 0x2d440cf818311ae)) (q (w 0x19fc23787e8975b 0x185c43347e989aa 0x14946d28523164a 0x13543f4849e90cf) (w 0x11625d6cbad0a4a 0x115c06f8b3d967a 0x30a41b44457975a 0x1494591849d18b6)))) (q (q (q (w 0x306660c830e984b 0x3b72612cb51184a 0xc3c6088a59170e 0x95c6878c2509aa) (w 0x30965a8819f0306 0x386c0f48665058d 0xb1e14c861900b2 0xb1c29284d50939)) (q (w 0x16470d81e906d2 0x18646c28e0f18de 0x2eb461280190532 0x21ac433405988ae) (w 0x109c3d28c290532 0xb1e53a8d7d0c2e 0x10cc1d287d90cfd 0x46c004809707e6))) (q (q (w 0x2c8c55582c71782 0x115c5d6819f033a 0x30a42b08d7d0a4e 0x185c21387a514ea) (w 0xb1e5a88c1900b2 0x2e1c59685112031 0x1394419830f1146 0x185c21382c709aa)) (q (w 0x2eb407a80590a4e 0x30a202ccb510306 0x149460042c789aa 0x2d621b4c42709aa) (w 0x316c16383690fd2 0x35c408e42c789aa 0x398417982f103c6 0xda61928aab1452))))) (q (q (q (q (w 0x32dc42b8fbd040d 0xda40c18aab0646 0x164192819d058e 0x5860b09004858f) (w 0x2fb2219c70904c5 0x112c51f44578d4e 0x1a9c41f88dd0ccb 0x226c7de88dc8e13)) (q (w 0xb1c0c186a7107e 0x1fa61a7897e8fb3 0x1eba433c07b02fd 0xf5a435c529121a) (w 0x130439c490b9216 0x20a46aa44bb8976 0x13062d886150d0e 0xa1a414c85302c9))) (q (q (w 0x219a429c27f050a 0x371433f490d81ea 0x109448682f4947f 0x345438687ad0396) (w 0x33f42ab47ad810e 0xafe15f8e94921b 0x317a08bc1171435 0x286e341867f0b76)) (q (w 0x14e2596c08707ad 0x399a5a8c3fb0a0e 0x2d66179849f05aa 0x2e1e145822904ed) (w 0x3a540d085210359 0xa6419582d11ca6 0x33bc2e24bad83ce 0x2ebe30c8bae9783)))) (q (q (q (w 0x47260cc0790865 0x1cba612c0030012 0x2b6a067c461019e 0x14a448e4adb8c2a) (w 0x139e27389e8923b 0x10202ec00900b9 0x2b7c2ac40418716 0x2454023419b8336)) (q (w 0x19561dc86548717 0x2e2489c2851225 0x26452b49f393e6 0xb0c06d83209863) (w 0x1a7c16182f318bf 0x28e651c848298c3 0x60259dc6871675 0xeb42474c6f9356))) (q (q (w 0x1a844c8875f05d6 0x19142b08bdc875b 0x1a8434f8d970c86 0x10945d34c738a4e) (w 0x328e560864a98ff 0x2cb2659cfe30edd 0x42c1a44cb9868a 0x330e2ae8904997f)) (q (w 0x3f12560cac10a01 0x36242084cef8306 0x1ec4fa886699eb 0xc04986b293eb) (w 0x13f211cc239047a 0x1aca11ec9e3028a 0x1ace11d8b9d0006 0x29725cec44b18dd)))))) (q (q (q (q (q (w 0x108c20e834316de 0x5345608b7c8847 0x9f400c4d118896 0x15fc4fc848a9a2b) (w 0x369a696c1d50202 0xe542ea4d3d8ee6 0x75415b87b09a7f 0x26a615b89a88f63)) (q (w 0x1d342458d6f07a9 0x1bac1a883470ebe 0x1ec0bf89f50dd2 0x359e0a88a3693eb) (w 0x258a6b7c0870031 0x15426b8c15b1582 0x1bac281874d2042 0x35d61ca817d147a))) (q (q (w 0x2f8a6bcc44b18c9 0xee45b14d858dde 0x151c1a04d898bda 0xd062ce8527119e) (w 0x50a6c6c1dd18b9 0xdec2c840eb81d6 0x67c1954b4d969a 0x31ee2258c7a9b1f)) (q (w 0x149c4ac877314e1 0x28ac29288c30896 0x60c7974a2b8a4e 0x1dcc0bd8cad1846) (w 0x112c0ad89c50ec6 0x195c6ac87b694e3 0x28cc6c447b782b6 0x364616c8e169ab3)))) (q (q (q (w 0x29c42a183410d05 0x230c4508a2b12b2 0x233a1a0c5270a4a 0x32ac78f4a718d4e) (w 0x3fc1798813055a 0x1f6c1a087b301ea 0x1494461844b1456 0x149c46786a70a4e)) (q (w 0x42c35383409957 0x230c4678cab111a 0xa321a0c5270a4a 0x38f413d428d8452) (w 0xa8c6c74cab8d42 0x32b407f88129b43 0x1f7c6d2c4a709d2 0x36b63b1848e8fbf))) (q (q (w 0x369433f86590d25 0x2c2c4ac89c30ec6 0x28ac46786a7208a 0x369629385251186) (w 0x2d8c6d9c33d18d9 0x149c6d286a10d3e 0x36cc815861096c7 0xd061a08da516c6)) (q (w 0xd04308c7df0cfd 0x230c51588cf0d4e 0x28aa1a0c5270a4a 0x149c29288c30c22) (w 0x112c46786a720b6 0x156c29385251186 0x1a7c6a043418682 0x1be637c8b0a8c23))))) (q (q (q (w 0x14342808d472045 0xd441a389e30a1e 0xe543e18b0b1596 0x1a846c78c308fbf) (w 0x24002828b0a4e 0x81c5ec8eac9457 0x1f7a5b1c5272012 0x25b44798c318896)) (q (w 0xcfc2b2885d1172 0x1ccc3958c3092db 0x1c71c87590346 0x215c758800d0016) (w 0x68e5f686a71cbe 0x2fb442b86a712da 0x15b42b38c648e57 0x69c0d585da8e67))) (w 0x1ccc19687de92db 0x1e644b6844b0f86 0x399c3951616 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(12,1425454),(15,130868802688602808906743815),(16,114910240563337),(27,209530010094338696736556621852831749666599765115322385),(32,977373488317800582),(34,100613904670767),(35,136354341511296),(42,6494024117452704669832),(43,8781442908838840983698),(44,1121528813467418785),(46,1071953480082743435),(54,1121528810648805553),(77,113261375783055),(78,117659959230615),(79,576493189842804750),(82,13577348635934730281008),(83,6862837358850163990560),(85,4722875446807444709393),(86,1819518574713471015),(87,12282282035),(91,53199082463660704275710088),(92,100949475365900790123339790),(93,1771099123350495248398),(94,62871485144761566481203340),(95,123160269013145),(96,70428083376767420421308561),(98,436893148279734294),(103,16617236416925606785221221818539524102),(105,127242468005662085500534803),(106,7969948301930314014856),(107,1035928531555983534),(117,7969952794534355296392),(119,9187559539074246566068),(121,1085496167956431023),(124,576527279267184672),(135,968367938397724810),(139,8191327264458348617875),(143,136903627759817),(144,8818512056613516525702),(148,131951596797985),(149,137454725873839),(150,1810553),(152,8781708621766947348622),(157,9150666047630171045977),(167,10478164982626875809811),(171,15089733922307694616582),(176,9224398960386234482856),(177,1523867),(178,1026944424327389391),(180,9150593984536695742522),(185,16443449524),(202,53332488683552),(203,123155504037921),(205,68917073743773313178738833),(209,5071196684071273534756099699572815),(214,91819019944070),(215,94018043199622),(216,98416089710726),(217,124804368777350),(219,14905419600110310195234),(220,95117554827398),(221,99515601338502),(228,194620672491619),(231,2089335797133173826439968242941962),(237,10847144907794660253702),(239,1085463728873611399),(241,8412557571358731853959),(247,819750800968704134),(248,1035923583082487942),(249,1035927981128999046),(250,1035927981531652230),(254,7302553858654636807934968194465862),(259,98967590600732),(261,8154433755417255608473),(264,122407908650548009959440401),(268,1360184405452513294),(272,10994520702001000833034),(273,10994736881380184383498),(283,837765199746654346),(284,4827792911128909064962135377150123),(285,1053937981860438154),(286,229258577018962),(291,203417772023858),(292,1026919682966642856),(297,1117015865172164655),(302,130845172359183),(323,127005875372078),(326,8781708621217057087630),(339,1121528812259319953),(341,1080963428250927248),(343,70375254450201),(345,102266863739049),(346,564568668182809485801707192465),(349,11289668611578937106450),(351,118209782390931),(354,100067639189650),(355,136905372737697),(361,16443408564),(375,16174669984),(379,6272586617478516924429),(386,1117015865172541568),(391,117660227911766),(410,14794739153262386675778),(416,131956496654414),(420,265742617134972950),(421,596759038582136555363808968904),(427,12027664488512367419398),(428,12027736546106405347334),(429,14462706768234112671750),(431,235857726668814),(434,8523395679932774531207),(436,9187564033877848023192),(443,1026919682631073959),(448,16174546990),(449,16711819465),(453,1013431974231220352),(461,188030850195478),(463,9150666051479267893455),(469,8523220017001479274510),(470,8539466439748039542110470267093014),(473,589329282504856493531709431974),(475,70376529518642),(480,190229874589774),(481,10552573494155211440150),(487,118210050842771),(493,67103352950441144355512523),(496,72241509049238551336198351),(501,74962256307231708298010799),(503,936862535504150670),(504,1585329197751664657),(511,856684733725530249477381898246),(517,619041353129028925741836615738),(518,1080947480969535511),(520,71939498793112199188775054),(521,75566719235055617733378182),(522,932356183070220359),(526,1085492868750647503),(527,1026937277300465809),(529,5050916749743495842775906939207887),(530,3547423),(537,1771099123350495215630),(540,71939757236698009402744971),(541,53332488618016),(543,1080987070167130256),(545,247614305056154502556540813318),(551,589329282578602936880413900968),(555,1080962878159519873),(562,136901278638247),(563,596759038619039029267589882026),(564,124523639479311455545344020),(568,7785422279210133422183),(573,1035937327380496551),(577,8191286724913870004366),(578,8486340044054479618216),(584,71939498959767378251604110),(585,9150670557278186635437),(605,123314123386405014953541657),(606,614091106047884545611942690984),(608,9261387053816064991401),(610,75566534537902714285932691),(613,2434136767347830231678982132613144),(616,1558293301570953227),(621,1026940026482163865),(624,1558286154745438227),(625,1121522763334795432),(627,1013431975439179921),(629,1121521666105114777),(631,136351992578168),(632,24830951459),(633,2066283061724913541134),(649,15052993577442286829634),(650,123314123386407213708361757),(651,75264524660127665414242529),(652,8781650092566125043851),(655,1835229),(656,1085463728873414795),(664,1666390692912095282),(665,1292591920887226394),(666,616566986126455306714852278446),(687,1917155),(688,1884387),(689,136355079839911),(710,15235342503),(711,8892330556458291216526),(713,8781690634856765464745),(716,1121523314097250473),(725,299615645683329272013247643682),(726,13282160193960348811304),(727,13282196226605859799080),(729,614091105900292574227858055366),(735,41210956519376759227952971489052328104),(737,1117024664621465768),(738,1080992019110232232),(739,1117020816129196200),(740,1117024664621220008),(742,576517383058546767),(744,114860718586808360956682266),(751,72846562340433964538658987),(754,8781650092015764512843),(755,8781474434586324058281),(762,8855473062466562695215),(766,1000289707918863523600560095266),(771,1085468127255675049),(774,596759038434535576228230414534),(775,130307833176236),(776,1004405533187612826),(788,9187564042673941045422),(791,72544182757550837675040782),(795,70372703944730),(805,1288059731944095769),(810,114912589373578),(814,67133518578305132504567109716080394274),(817,896286701772398630),(818,47830903529486),(819,83021718315040),(820,16645005492),(821,391845605993062425),(823,124525262923408076350095440),(826,576527280542253112),(827,16711876725),(829,16711983320),(832,136904768684149),(838,69823878775441777262977166),(840,132507057660064),(845,3473536),(856,14351864145614343323654),(857,4827792911128909064962134571843755),(858,14499438098204019736582),(859,127242025229758921382625287),(860,14942159955973048975366),(861,15089733908562725388294),(862,15089887040847405711394),(863,16712007860),(864,1508763056686546982),(865,594283158614255257109002551466),(866,1292559484488826894),(867,3547451),(868,576520132106010698),(869,14315123789751604543522),(870,14499591230488700059682),(871,9224453031623000866986),(874,3481873),(875,71939498793112198920126603),(876,14647165183078376472610),(878,3449113),(879,3416349),(880,68917073752787110309036239),(881,3547421),(882,3383583),(886,576493190044164110),(887,2351232),(888,14499591248083033849922),(889,3539072),(890,3187015),(891,247605539200129040543652315146),(892,70376529477682),(894,14647165200672710262850),(897,8264979084927756926998),(900,1080981566970396686),(902,316946806048744545341571121166),(904,3186995),(905,1008876691717881878),(906,265742617403506710),(907,16624574905800796888285198),(910,3547447),(911,1558298802887548957),(912,3947868971642804027406),(914,25502318689),(916,13208332681418425950255),(917,5071196684070756989893238813163599),(918,3318087),(919,2028448957264014187361744988487686),(920,14942313105852063088706),(921,70375925538895),(922,1035908187906162790),(923,1080944184179867760),(924,15052993570294320398402),(925,80273610948636),(927,1116972981198831736),(929,9187564044322335940742),(930,262466865186225991416331452422),(931,3383631),(932,137455128633566),(933,927843781712404495),(934,3481935),(935,3514703),(936,136904567431383),(940,1053922586415644778),(941,11611144337),(943,3449175),(945,3514711),(947,9224444022772263690413),(949,1085498367919587497),(950,72544330885527007166808251),(953,3514715),(955,6510280736),(957,16040910894),(958,123709488226505),(959,8781663602815117344928),(960,9187559527530716823696),(963,75868876893973035913527466),(964,3449191),(965,2941056),(966,4722911480554145505330),(972,3416427),(973,3481963),(974,75566719235055623102767306),(975,614091106047884545614090428616),(977,614091106047884545614090436808),(978,132507124932816),(979,1835101),(980,6510215200),(981,2810167),(982,30408686831815101908129636793345900561),(983,69823657410009292784877702),(984,287233222569890881542723854378),(985,3449203),(987,53881573171250),(988,122408203798455938494070850),(990,1288061930967343126),(991,3449209),(992,8302034751047790600395),(993,4722758341122505392198),(994,12322906983028797079631),(996,8590884972),(997,1562793056464879630),(998,1414243545174884402),(999,5030634339837354449519372133859535),(1002,72543149920053637432442968),(1003,9187559539076595646664),(1004,9187491976283474370689),(1005,3440768),(1006,157783878418458),(1008,7600743172038122463310),(1012,1540287703248658454),(1013,2007261),(1016,16643751964),(1028,810742502202212376),(1043,172627285393437),(1044,75264044999739704304345295),(1057,3948017606372419149841),(1058,15033565217),(1060,819735405792378934),(1062,837749804301860922),(1063,114856808354500723274907726),(1065,1040432126820229137),(1067,963869287847886934),(1068,4564091871487261640088991546081414),(1069,1008886590141939808),(1071,1026919683100868776),(1073,9187505493132019638479),(1075,1288072926284922897),(1077,8523368657784717566090),(1079,569514986882342018429739950214),(1080,995414275643351176),(1081,6510280733),(1083,16711917784),(1085,972877036053012630),(1086,1558296054108479517),(1088,8191327264458147504329),(1089,1080980472493310064),(1091,596759038655833440422230089894),(1156,8264925050529462878257),(1157,827011049595584393299989028878),(1158,596759038323855116733842325664),(1159,125359158403281),(1160,71939720343209862184943754),(1161,1360149213027319825),(1162,136904298651801),(1163,2941231),(1164,129207515963567),(1165,1666398389762056242),(1166,1040450275608486038),(1167,157234122457110),(1168,8670969627573977489550),(1169,123157785346075),(1170,75264487744096777625034920),(1171,16644964481),(1172,136355549790391),(1173,1085496168560328873),(1174,3383424),(1175,123151745032217),(1176,8120893496),(1177,576514084792041504),(1178,614090802635468669987398058016),(1179,576514084523606048),(1180,963853889651286044),(1181,3481959),(1182,576519583088295974),(1183,576527280542384184),(1184,138005354250423),(1185,614090803816416130059610947782),(1186,8781623074816718921863),(1187,414376249654509590),(1188,16644833308),(1189,8412539555310954938488),(1190,576522881690370096),(1191,1058448728514674830),(1192,11142297321521979711530),(1193,100617059246215),(1194,111834788980406327463247922),(1195,131948912320605),(1196,3506304),(1197,1734183115005916004366),(1198,1288077326143643680),(1199,3948017606374231195677),(1200,4722848400468722704410),(1201,157234122457102),(1202,8855198355534348337206),(1203,11142315338119512449038),(1204,1040449725382910154),(1205,8120967197),(1207,4722830383870988599310),(1208,38689205310393031818690577),(1209,1288082823433101326),(1210,8892402629997261234383),(1211,8523422700980246069390),(1212,136904768675993),(1213,116009685147786),(1214,1085491219751624864),(1215,188022327394326),(1216,8781650092015765012561),(1217,3514721),(1218,2744448),(1219,4722830401465389539342),(1220,14832279698),(1221,16174620832),(1222,8892344075504450085024),(1223,255041945181199821217651351566),(1224,3449143),(1225,614091105937186065674684440776),(1226,3383643),(1227,194069976989770),(1228,2842939),(1229,3416379),(1230,2580767),(1231,508965587939614746),(1232,12483723424),(1233,136903694557344),(1234,1076474122610204806),(1235,3481903),(1236,26599578134318276101464086),(1237,1292580927314640918),(1238,3247018808625516986393),(1239,1013428126947156118),(1240,1310769),(1241,9187559539076260069576),(1242,1080992568462647392),(1243,576487143736918030),(1244,3547439),(1245,2089306092920087690501150726103057),(1246,1630365194696540239),(1247,1396148323769171990),(1248,9150593984536427307062),(1249,3416445),(1250,3514655),(1251,136905573982361),(1252,963867632808181806),(1253,1040456870530523311),(1254,14315123807345938333762),(1255,137454927225047),(1256,132506923548859),(1257,75566571647587285265105034),(1258,8781708627814328426662),(1259,1062978718233223343),(1260,137453853335727),(1261,2176963526167573512214),(1262,172627285434394),(1263,137454457462991),(1264,3039519),(1265,3416411),(1266,1562796904956870678),(1267,414379550068752410),(1268,1013431976446206097),(1269,71939277589827445923061902),(1270,576490992228941846),(1271,13208332673172088709158),(1272,190221686333466),(1273,86744596985428897320542222),(1274,2028458864109169680796149860188177),(1275,16644833409),(1276,2941271),(1277,131951596937240),(1278,136904768757975),(1279,8302034751047790174353),(1280,589326561757607511420547760262),(1281,4827778054336911403977479103758496),(1282,12282405030),(1283,1071983720276607150),(1284,3247018808625516978190),(1285,75566497644411818020651146),(1286,8892357587952868188320),(1287,13208413754460270542886),(1288,1053965465020031072),(1289,15033171995),(1290,8781492448984833335435),(1291,932347939015483531),(1292,1771099121151471960078),(1293,9187564041576375804108),(1294,999917329071677587),(1295,74962293218737005958398120),(1296,1071957328373555342),(1297,126450682781723),(1298,126456320278555),(1299,70370891841550),(1300,2040037),(1301,1013432523450327187),(1302,1085498366644265136),(1303,4868367632043137972941084997845134),(1304,1126030764498567341),(1305,131957301846188),(1306,1414189110826229786),(1307,522465389490659354),(1308,589330189051575189372006416522),(1309,1085498363892047977),(1310,3948017606372419125262),(1311,1121515066753458342),(1312,157233853997081),(1313,3122240455364105195389349438561857214248787978),(1314,16616688715103144019930474951534026758),(1315,2170465435547780508135207559380998),(1316,3416435),(1317,1288165845084864632),(1318,70372704051229),(1319,71939277558301695017074823),(1320,203417771982898),(1321,172627285434410),(1322,71939720181062681064751242),(1323,130853629173902),(1324,1523881),(1325,9150639005139001606187),(1326,71032878404550149388493005),(1327,66524413313053),(1328,1711431637323751453),(1329,1288061931168702478),(1330,9224444022773874122891),(1331,208923115126900),(1332,9224444022773874024587),(1333,75264524637600868231209134),(1334,1666385743700254775),(1335,932341341543014542),(1336,131955220815950),(1337,8781695141208057757735),(1338,1085491220020134095),(1339,208914793455708),(1340,1121520017039089872),(1341,1085498367785361577),(1342,69521425950599287017750662),(1343,8892389116998885998797),(1344,1558374127755821138),(1345,1040449725315760270),(1346,594280738806801738289658585130),(1347,1026942225639629000),(1348,614091106047893552814687387848),(1349,1026944424662982860),(1350,137455128527055),(1351,71939498950755776856178823),(1352,1085497267669557417),(1353,1121521666642092236),(1354,157232109068302),(1355,564567761451555793583522513031),(1356,51513710743392335486092576092712124438),(1357,16711876713),(1358,14832787602),(1359,8486322008206566809616),(1360,16108069073),(1361,1085491219147604166),(1362,4722803382616337235985),(1363,1085492869623087313),(1364,14564352146),(1365,16712081577),(1366,1013431976446238880),(1367,1417376),(1368,123709957939360),(1369,117660227125275),(1370,119310837670039),(1371,819734300642893839),(1372,819750799357165583),(1373,6862837384138193109014),(1374,1288077324331466777),(1375,1085494518957400233),(1376,157785422118938),(1377,265735469906739214),(1378,1013431976714674321),(1379,576514084792107040),(1380,70374918864922),(1381,576519582350196815),(1382,6510231626),(1383,129208120230075),(1384,247613398214211335395356065798),(1385,157783878352922),(1386,62129588273200),(1387,9187491980683735875734),(1388,1630365194696540234),(1389,1121528813870252208),(1390,414371851607998486),(1391,1026944424662892697),(1392,1085498363892015185),(1393,8781690607368437637255),(1394,72846562335930364978766032),(1395,891425031574052344718489354278),(1396,549710667369743574252695142414),(1397,1288061931168702486),(1398,1126032413095026863),(1399,1049465169229701254),(1400,337600155725599819002295588076814880604328),(1401,190222021771290),(1402,589326561757607511420547948688),(1403,38689205310397982976507930),(1404,576504186167099418),(1405,62266395009613750113402894),(1406,4464503924086947323918),(1407,13577312604388730871887),(1408,98967925956720),(1409,12987052816778052313120),(1410,11342708881),(1411,1035925232752582790),(1412,576509136654090262),(1413,3408000),(1414,576514084523212829),(1415,100067437764751),(1416,972865490711117847),(1417,123159127793742),(1418,10551893424772149936153),(1419,70376529690716),(1420,75566645443575728637034669),(1421,576509136654090295),(1422,70372704010266),(1423,576493191252230170),(1424,576491542320398358),(1425,999917878962176135),(1426,69521425977624183921295560),(1427,8781650092566125297799),(1428,9187577550170328145952),(1429,69521425955105635693084872),(1430,1504246261309030447),(1431,136905574064343),(1432,1360184405720948774),(1433,8855473083357954695207),(1434,1035928531555958952),(1435,1288077325875019802),(1436,8670987630975357599883),(1437,1058448728716075162),(1438,136903694901394),(1439,999917878961684563),(1440,13208413754460270772294),(1441,16174547089),(1442,123709823770769),(1443,136901748514993),(1444,136904701575337),(1445,932341341542989959),(1446,71939646596776410226499790),(1447,70376865235036),(1448,12987084341975443939360),(1449,581901340111485295569820836040),(1450,1080992019110232231),(1451,190221686227003),(1452,9039904513996642246806),(1453,16107962497),(1454,2068998919981883390543564107759622),(1455,136351656615990),(1456,8412719703144877400239),(1457,557140422192757665350670090319),(1458,70375254392864),(1459,1013431976244936864),(1460,1823994135250690054),(1461,190767415115790),(1462,1040450275608510671),(1463,1121528814205984976),(1464,9187564047075007398060),(1465,1288072926284955665),(1466,71939646596776408078729384),(1467,12282380423),(1468,1126002723327918234),(1469,9187519002281500024982),(1470,1288077325875019805),(1471,1004403334030155911),(1472,2914918868503589240846),(1473,819754099772031030),(1474,137454457438415),(1475,1071985915675910310),(1476,1085498366040080557),(1477,71939720343210412343918790),(1478,8412719703144877400209),(1479,203417772114002),(1480,23220338717),(1481,71939498806625747051315342),(1482,136353267228750),(1483,576520130897862685),(1484,2842752),(1485,190222692900893),(1486,391851652233216014),(1487,8781474434036232544391),(1488,1071953479747092526),(1489,157239759601690),(1490,190225914150986),(1491,157236001480729),(1492,1121520017173315744),(1493,16711557289),(1494,596754806714375921679625175207),(1495,1085463729074946190),(1496,123710025113776),(1497,12618036865013211848726),(1498,8892344075504718569632),(1499,65289705795437891270377617),(1500,70370891874326),(1501,1044962122311327951),(1502,71939277553795349765021835),(1503,1035927981128999055),(1504,72544146395566073649102998),(1505,3394597274164025049110),(1506,544986138285391897),(1507,137454725947614),(1508,157786093273114),(1509,69520872399639044158505094),(1510,11879653422),(1511,576524529481244701),(1512,576524531562012764),(1513,991324),(1514,118761685901513),(1515,999917878961135639),(1516,70375925473309),(1517,100953940049993599566864398),(1518,5071199159951610445527366676127950),(1519,14021083914122245398557),(1520,8781546491630270398599),(1521,157242645282838),(1522,10201341985),(1523,14020102020550821240924),(1524,137454725898447),(1525,70374918905882),(1526,1080962878159519856),(1527,1121530462735163553),(1528,16712106073),(1529,16711999657),(1530,8892402629447505019053),(1531,616566986126437265374952415402),(1532,8781695141208057569449),(1533,576527280542384216),(1534,837768498281513018),(1535,9187564043226247192752),(1536,1121520017173315792),(1537,589328980125800619537413562570),(1538,2028456387322359833842423351623686),(1539,247614305093061503154592694290),(1540,190769227251741),(1541,70370891898894),(1542,576504185160441873),(1543,8892389111500186714283),(1544,7896044180360734703630),(1545,576504185160417297),(1546,12618036865563303231567),(1547,1080993118353318063),(1548,1771099123350495215633),(1549,10551893426970166534161),(1550,8670987650768647307402),(1551,414378998433579033),(1552,1080959579356135568),(1553,190221686292539),(1554,117657945956491),(1555,132506789224608),(1556,136905372786904),(1557,62129588469840),(1558,1121496924610175126),(1559,999917878962192582),(1561,136903694917813),(1562,1085498367919333552),(1563,8302034753246746378385),(1564,127005875372207),(1565,1504253408134668358),(1566,222108463186019),(1567,1711434386438447196),(1568,7969961830322925674632),(1569,1504313881341321230),(1570,74962256325246109491724454),(1571,13577348635934797389872),(1572,12215279762),(1573,9224214310052061986962),(1574,38689205310393581574504470),(1575,72846193360510996046315680),(1576,208922041385076),(1577,1121521666105204940),(1578,8523395679932774801543),(1579,1558304301452484637),(1580,5050914271443794542669397123981462),(1581,136905372664009),(1582,1004403334030155942),(1583,9224214310601817776275),(1584,1004405533523132563),(1585,136903694885065),(1586,70376529608786),(1587,247613398214211335395356139526),(1588,1612416766616059942),(1589,108208048433055081739894822),(1590,2007252),(1591,3210102802479558344718),(1592,68917073752780512433537177),(1593,75264524664632913906360496),(1594,136905372663977),(1595,235851150450710),(1596,203416228257845),(1597,103375185313602399407554632),(1598,1288072928097067030),(1599,238050106122265),(1600,247614002861602096447494873094),(1601,13208413748962376736809),(1602,1288077325875019790),(1603,7342821603083662300930842992918543),(1604,1612398074985767010),(1605,819750800968704143),(1606,113256207982670),(1607,8855509141299683352746),(1608,8892402628897749467339),(1609,2040040),(1610,132507124760749),(1611,8781650092015765012555),(1612,132506990731433),(1613,414371851607916558),(1614,1026942225236975816),(1615,13208332681419164295238),(1616,8523373161384344993938),(1617,1562779309213696025),(1618,1040449725315375251),(1619,950369),(1620,441401147832811542),(1621,8412719699296251068558),(1622,188022394642454),(1623,188022394642502),(1624,8892393606851329269912),(1625,190771173711894),(1626,1040428282691272873),(1627,102816552386614),(1628,1504311682318065711),(1629,157232310493198),(1630,1121528264047100071),(1631,391845606865551386),(1632,1896072624640639014),(1633,1117021358502240355),(1634,1121528264047091879),(1635,8191327264457341853834),(1636,8265082710607321956496),(1637,98416425255046),(1638,9224214310052397531275),(1639,127005875363990),(1640,8781438389294415822982),(1641,138004884422829),(1642,3947868970543292301326),(1643,1040455773166624934),(1644,69823804979453883109982342),(1645,69520097640890996886749318),(1646,8892344075503443116185),(1647,8855274904080005603375),(1648,1666395639640449079),(1649,129207516127419),(1650,1876088),(1651,8781713157805858963626),(1652,576487143736950822),(1653,125908511481958),(1654,29922832695026112912244742),(1655,1288118013711278135),(1656,1071983720074961031),(1657,265742616732319758),(1658,596759038692816997263594553486),(1659,8486511180284925698087),(1660,8892384607900492439694),(1661,9187564047074940698790),(1662,8892402621749917253808),(1663,14942159963120948363279),(1664,2271877492634163252127011237855298),(1665,616563056637872164010139967648),(1666,1049465171377447046),(1667,1121528814339719337),(1668,1008923428546789520),(1669,25502359644),(1670,1085495068377850032),(1671,113259361722383),(1672,391853853202710557),(1673,12322888959833724805134),(1674,1071950180943773742),(1675,576504186167099414),(1676,1540279456911474743),(1677,113254932635675),(1678,113262180548635),(1679,131953878499355),(1680,12987084341976047550493),(1681,9224457533572756381866),(1682,16107044891),(1683,163425616307353245215308726278),(1684,1026919682966675591),(1685,8412526043962652614802),(1686,2109625644049796111800782264066073),(1687,842269349062525062),(1688,71939498793112749145948328),(1689,38690090776633718530637850),(1690,1085464278964977830),(1691,8892402628897749205164),(1692,9261337484529658880166),(1693,576527278260314141),(1694,1932103070188691482),(1695,1630362445917470799),(1697,71939609680763667063554182),(1698,991261),(1699,190222692925451),(1700,127558852591782),(1701,1080977166776803345),(1702,1582191371073917348503010435743750),(1703,10201727009),(1704,1067478468093370536),(1705,134704335896755),(1706,1130531065322496166),(1707,123157785321530),(1708,619042563973575664457064497324),(1709,25502359581),(1710,1504261104783188038),(1711,1504261104783187982),(1712,8670987641421523443850),(1713,8744783635362990448843),(1714,1058473471284658342),(1715,522465389490659357),(1716,1013431976446296224),(1717,7600878270131204579382),(1718,1035927977034801206),(1719,11677589519),(1720,369335855334293518),(1721,1026923531257372819),(1722,557140121030885104059314028558),(1723,75566645434563579969233071),(1724,70376529608791),(1725,8781690636508918890702),(1726,1810633),(1727,810746350761476216),(1728,72846340763301508094984358),(1729,1026944424327389329),(1730,102263171579926),(1731,190769227251738),(1732,75566645439072129009721550),(1733,1121530463741853863),(1734,1004403334030155945),(1735,15100936337),(1736,9187559513235387703463),(1737,12987016787981905813536),(1738,842273747645841542),(1739,1121528814205984944),(1740,576504738070741006),(1741,576519581544865806),(1742,1071953480082866191),(1743,1126030764498329675),(1744,15100878993),(1745,231453774987314),(1747,1558304301116940314),(1748,9039931540541940572367),(1749,3121495),(1750,1932092074401251350),(1751,72846193360510996045889689),(1752,1076488417939357864),(1754,1117024664621293736),(1755,1085496167956603066),(1756,74962256293718160435437736),(1757,1117015867252736089),(1758,11745435808),(1759,1080981022584717456),(1760,190221350682650),(1761,16644833376),(1763,75263823598275122662138006),(1764,70428415494743934782554318),(1766,16443400338),(1767,102266863780006),(1769,8670811988390934077609),(1770,1085491219280551951),(1771,138000991682726),(1772,1071984816164249742),(1773,9187564047075141615785),(1774,1121518367436062921),(1775,1053969321297567930),(1776,1085467577835462710),(1777,8855364996965891448886),(1778,68917073752784360993030304),(1779,927841582420713487),(1781,11342651537),(1782,1002761658176755697778466242579),(1783,1612347497450889254),(1784,128106460790951),(1786,9150422813660022513722),(1788,1121530462936506572),(1791,13208337187767973437478),(1792,1071953480081793039),(1793,114912791191690),(1795,71032620078056829302931594),(1796,1126030764498788558),(1798,8486466127797655748697),(1799,132507124932784),(1800,12282405014),(1801,614091105974070521880817033383),(1802,86447051503473951616401440),(1803,9187577558970112794791),(1804,1080917243124654159),(1805,12483748006),(1806,9187577558970112794774),(1808,208914793455645),(1811,619041959436878880846095171756),(1812,673463562802440916150167601159),(1817,16712007861),(1818,8265069165717538734161),(1819,1121523862846480534),(1820,75566719235055623102365866),(1821,9150639029324163661929),(1822,8781677098768713244814),(1824,1116991675178483832),(1825,12618581870388051640342),(1826,1558304300445851674),(1827,1630361895557521450),(1829,1085482423054246040),(1830,62871780364736984255660168),(1831,72846562335899574894665895),(1832,8781677102616936833192),(1833,118209782366361),(1834,1071985919031697595),(1835,203417436569687),(1837,16644874357),(1838,1116991675178483829),(1839,124806650757288),(1840,8412557571359201657000),(1842,8412526040113757872262),(1843,16443400372),(1844,606661047665331078635353391284),(1845,16643981405),(1846,190229135458330),(1848,113643749955257346237980728),(1849,137454054662319),(1850,137454457438383),(1851,15089733908563463725062),(1852,123615100178949695544115210),(1853,106390195001530327400448017),(1855,8412557571358731862166),(1856,8781713157805590405290),(1857,1540297598852866070),(1858,12282093703),(1859,9187491977930661314694),(1860,1103498469489172659),(1864,75566719235055623102406826),(1866,118209782366355),(1867,127005875388591),(1869,1026923531660001448),(1870,136905372369065),(1871,127005338452137),(1872,5071191731404348219024235809595526),(1874,1013431976445943961),(1875,1058472918575866025),(1876,15100936345),(1877,576504187979350030),(1878,1053941280395296874),(1879,70372703862798),(1880,1026919682631098536),(1881,927840490828922958),(1882,26296313540144352123371545),(1883,72846340961487379959759016),(1884,75264524642109965081100456),(1885,589328978649876424612765589638),(1886,16175194158),(1887,117657945169943),(1888,8633913996085943459883),(1889,544988887400448032),(1890,1008905284121591904),(1891,1004404977257005114),(1894,1523739),(1895,963872585039691799),(1896,117659959230487),(1897,100953939941889616323723278),(1899,810742502202146832),(1900,1035926881885814886),(1903,9150620988537844391975),(1904,132506722099345),(1906,1504245711217672239),(1907,1396163716999208998),(1908,1288061932712206361),(1911,1008919572671488015),(1912,2914801762269296590870),(1913,19260915741),(1914,1085497268340654256),(1916,16711065689),(1921,1288055334098911249),(1924,208915800203372),(1925,66528037625944),(1927,1010195646232350740450671951938),(1928,123617129618052973334986786),(1929,1914089222441812010),(1930,1585329197751205905),(1931,8781582520977380950155),(1933,14020489328469104926806),(1934,136905574195431),(1935,136905574064281),(1936,83021718093838),(1937,62129588461610),(1938,8892402629996791070865),(1939,8892294512816187367510),(1941,1013428677307007121),(1942,824229104512663578),(1946,137455128527023),(1950,173174826385422),(1951,265735469504053262),(1952,117657408552993),(1953,3022961),(1954,576514083986341917),(1956,68917073752784911016919185),(1957,14351864157160289263626),(1958,8412728726838752960665),(1959,75264524628598619127906464),(1961,8412728729588269785233),(1962,70372704051226),(1964,238048227098646),(1966,229252134264858),(1967,157783878459418),(1968,1288059732145324039),(1970,1085485169819435024),(1971,70370489188366),(1972,8892402627797768069296),(1973,16174489745),(1975,963849490866233359),(1979,70372703862806),(1980,8597223194669627138228),(1981,91280762393957613720428558),(1982,576519582752784426),(1983,576519583088328746),(1985,1010267275345448851108805279782),(1986,1288072928097067040),(1987,673463562581079987266189926414),(1988,9187564045425673273569),(1990,113263389532303),(1994,15052993575242659594306),(1995,8781582520977380917383),(1996,1771099121151471960081),(1998,75264229273503114548084790),(1999,188022327369750),(2000,1071953479478657070),(2002,616566986126243607292373459113),(2003,188031051685910),(2004,932341341543014539),(2005,108202661326189092844003375),(2007,130853494702126),(2008,136905372786861),(2010,8781492448434943303822),(2011,576504185160384529),(2012,23220379677),(2013,8228058599376661692494),(2019,576504184959090705),(2021,1049431081818857606),(2022,1288055334098878481),(2024,1080977169931051089),(2025,106390195037559124419862560),(2026,1026923531660058792),(2027,9224457533572756496557),(2029,1288072927291637782),(2030,4280036465758135623694),(2031,10551929466763308433433),(2034,10551929449170115698705),(2035,1080943082922696719),(2036,4722830383871055749134),(2042,4722875442959758254112),(2045,1026921332435419304),(2046,7626800101776549144912080545464376),(2047,100067572031634),(2048,238046415110158),(2049,1288161442339749902),(2051,8412719703144877359272),(2053,4722803382616873984032),(2062,136905372786868),(2063,619041959436878883045118427308),(2066,70376529633372),(2067,576514083785015322),(2072,102266795638811),(2073,9187564041576375812300),(2074,100615112966278),(2076,166029410197518),(2077,11142657607293146095630),(2078,8855364976073895190575),(2080,1288082823701569558),(2081,108202698242195238399959087),(2082,1080992567254687822),(2083,16711876789),(2086,10552375358860546015254),(2087,1666385744035799095),(2088,594245071879327059109264850984),(2089,1085498367785369776),(2090,576519580135383087),(2091,8707921672963121168558),(2092,70376865153106),(2095,102261091418145),(2096,13208350699117684908079),(2098,1630361895893065770),(2099,21072666679),(2100,508965587066789905),(2101,68916999808162835729809562),(2102,1558374127756558390),(2103,9664471073),(2104,8855491099955487432747),(2108,157242645282830),(2109,1058468521804521640),(2111,136904768413846),(2112,8855274904079401607195)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2500260 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20b23efc0870301 0x25b6415832320ce 0x1f9440280ff10cd 0x30c60c1819f033a) (w 0x14040c083d1091d 0xbcc0ad80f507a3 0x25b419182d1105a 0x228a4b6c44b1722)) (q (w 0x14944198bdf0646 0x270c4e2876312da 0x2c2c4ac899b13c6 0x1a8429385250e56) (w 0x385c00c496d8d3e 0x61413f806d1de2 0x24545f788150656 0x72c16c8bd311be))) (q (q (w 0x20cc17982f101ea 0x144416883c90a56 0x214c46e4d419066 0x643a187f51de2) (w 0x93c5158d8f090a 0x61406d885720d6 0x1afc40a811d0412 0x235c5e988df122a)) (q (w 0x72c17980f516ee 0xf24295851105e2 0x215a515c8331a82 0x2ee26d2c205049e) (w 0x401c5d582a5124e 0x278c27f838f0ece 0x2dcc51e86e711b6 0x643fa8087030e)))) (q (q (q (w 0x373c07a8b61171a 0x1a7c46b8da505ea 0x3504419814d0d42 0x4403181b08ecf) (w 0x194522838f0136 0x13fc0fb8dd301ce 0x401c0b78171029e 0xc4418986df13c6)) (q (w 0x1b9c46d82c3064a 0x2dcc40a8a3d1822 0x1fd40c1819d00f6 0x14443b38d8f0656) (w 0x28ac1568833029a 0x235c45a885511aa 0x466a083c90a56 0x18e295819d155d))) (q (q (w 0x19621586170c89 0xc94152832310ad 0x215a0d8c32b029f 0x9dc65a858717ea) (w 0x2d0a189c2311e4e 0x35044d047678306 0x234c40a838b0682 0xc3c0c18189030a)) (q (w 0x1d9c46e86a71066 0x215a3b3c3230717 0xe2c1928767160a 0x2a921c5cf410306) (w 0x18543234767872a 0xb41b34a2b8b6a 0xc8c1928856947b 0x2a9605f84ec948b))))) (q (q (q (q (w 0x2d862fd86a70f91 0x2e3613c8bbf04ed 0x2a625dfc14d1771 0x291254cc9b90e3a) (w 0x3b445df4c118546 0xc3a5dfc1991066 0x2efc1954d419822 0xcaa5dfc38b1a82)) (q (w 0x3dbc608c19f1822 0x32ec4194d4190f2 0xe2c35386f3084a 0x2efa6d2c8791ede) (w 0x369460888d30d5e 0x38c1624bbf861e 0x369678d88da9823 0x36ce40a8a411065))) (q (q (w 0xc3c12b83071391 0xcac0ce8db29393 0x1f1c6d288d31392 0x223c4ac892d138a) (w 0x15826d2c6a7177e 0x8c45228e391d4e 0x36ce343861f064a 0x36926e2c0712001)) (q (w 0xc3c5df86271b66 0x34e634e8d38977f 0x1a6c3cd83950bb1 0x16541bd8a3c9b4b) (w 0x16d40f08a2b04f6 0xa64323437b8c32 0x32d4522830e8b2b 0x28f618782311392)))) (q (q (q (w 0x28f44e4892b1489 0x24ae5df88dd061e 0x89469b859d127d 0xa6435286190462) (w 0x2c43438ea0927f 0x77c3238d370656 0x2e342338279037a 0x234a0efc2990c32)) (q (w 0x2054754883312d6 0xa640ef893f0602 0x2efc46e830f111e 0x376c52248159256) (w 0x77c14c86190462 0xc3c40a88df03bf 0x20564958bbf11ba 0x2efc46e81df061d))) (q (q (w 0x24ac40a865b11be 0xc4c0df8a4483bf 0x2efc46e86190ac2 0x77e18781df0abe) (w 0xc4e32d86a50f91 0x32645f985f911be 0x2efc46e830f148a 0x16c45b847c98ac2)) (q (w 0x24ae5b288d2902b 0x2efc46e838b086e 0xe2c495493f87f2 0xa0c2d6492b87f2) (w 0xc044b782630ce6 0x131c26482130cb6 0x1e543b486870bee 0xe54398833511b6)))))) (q (q (q (q (q (w 0x14b4553845d0722 0x235c45a88d51256 0x26e449687bb11ba 0xdc41ea838f0de6) (w 0x1d3c3fa807d07ae 0x132646183f912b2 0x25bc1338a7311b1 0x1a1c2fb8bdd0426)) (q (w 0x1fd403e839511b6 0x24da495c38f1186 0xd1449588d30992 0x1fd403e83d507ae) (w 0x25644dc874f127e 0xe2c18788c30de6 0x21e45df88dd111e 0x13261fc87c903be))) (q (q (w 0x24cc213850911a5 0x109c46983f90716 0x13265df88dd0992 0x9fc131807d1ec9) (w 0x16f478488de9257 0x29424e4c5f9148a 0x3ae415c88df08a2 0x7340e988d9148e)) (q (w 0x1f416482651fd2 0xa9449587f510ae 0x235413f829f0552 0x2efc46e888f116a) (w 0x1ecc37989b90f92 0x24ae0ef88790fb6 0x2374323814f061d 0xfd20a7c4c9177e)))) (q (q (q (w 0x16d45224a3d961e 0xc3c5df88dd029e 0x236c3c59060948b 0x191459885ee8f17) (w 0x1bcc3e389b91392 0x7543c58687125a 0x53c2ce8a4511b2 0x2374447830f0992)) (q (w 0x1f240ef8879177e 0x230c2fc8d3e829f 0x236446d855d0c2e 0x184c34d879b0c2a) (w 0x13260a78bbf11ba 0x236c264892b0c91 0x1e2c2ce86171186 0x223c43c861511b2))) (q (q (w 0x77c5df88dd0c26 0x1f46af44c9829e 0x13241fc893f0fea 0x236c46189590e9e) (w 0x23740a786130c2e 0x53e0ef8879177e 0x237c46982c70361 0x237418786a50d52)) (q (w 0x39da0a7c14f177e 0x6c60be817f020e 0x77e13c805d0131 0x223444c844b1c89) (w 0x1fb460d882a861f 0xfb2264c183033e 0x13439745ef8776 0x21f45ab80cb08be))))) (q (q (q (q (w 0x5f40098773204e 0x52c5dc8959138a 0x1e2e4998ac706ea 0x1f2625484af0e71) (w 0x3d123e2c9850f89 0x33f42aa48798d52 0x23661a78b08911f 0xfd4495c37d150d)) (q (w 0xa5c195493387e6 0x21c4008885127f 0x24ac2ab49c980f6 0xd041f983f50aaa) (w 0x1c447b89c9119e 0x12dc69289ac9257 0xd7446e8683120e 0x674410818306fe))) (q (q (w 0x249a1aec54b068a 0xd741a184770cfe 0xd7647b854b0776 0x23742a5c4d5124d) (w 0x15442538d25135a 0xfcc1fa834506ba 0x208403d88cf0682 0x60c0cf819d1002)) (q (w 0xd7603883f91256 0x1ec4428625119d 0x24ae0cf880100f2 0x249c1e384e90179) (w 0x2f647b837d0686 0xfbc1dd8a93124d 0x221403c8801017a 0x155403888f70c4a)))) (q (q (q (w 0x1a844958b670aae 0x2f44e488ce817b 0xfe41ae80bd9256 0xf2c65984fe86bb) (w 0x4a44d6882086fb 0xf1e253892709d2 0x249c274840d06f9 0x34942538503078e)) (q (w 0x11341aa86b086fb 0x23fc48187530732 0x187420b84ff09fa 0x233c1b789e30c42) (w 0x2e9c1be8a090dce 0x13a44108d25030a 0x23742918927074e 0x140c253883f0a96))) (q (q (w 0x1a842aa855716ce 0xd741fc8869117e 0xd14504437d91d2 0x2a4c41081290efe) (w 0x249c25388f709d2 0x149c2ab854b11ba 0xf1e09487088733 0x268c0d1440d88fe)) (q (w 0x3c7c274806305b2 0x11fc47b869f081a 0xd741cc88cf124e 0x13a41e341a387f2) (w 0xfe41ae81a30aae 0x155a0d1c92708fe 0x23721ccc5250a96 0xfe41be83990346))))))) (q (q (q (q (q (q (w 0x28c0b541a391d2 0x3a4230816c8147 0xe6628184fe86fb 0x20fc0a4851109fd) (w 0xe661cc8a78878f 0x5f437389e3078d 0x20fc0c1835d0292 0x28221e3c8e90346)) (q (w 0x4ca206c37506de 0x13fa2a5c0ff095a 0x1b9c4f1883f0a3a 0x1dfe1ae818302fa) (w 0xfe41ccc39911b9 0x249c0be86e713c6 0x23a41ae81a30306 0x4cc2408b90910b))) (q (q (w 0x1ac407280a301fe 0x105c5c0888506a2 0x22fc37889cd0eaa 0x67c40088f510d2) (w 0xf1c0ce8821107e 0x1b7437389e30dbe 0xd740c1817d0dd2 0x28e47481a30efe)) (q (w 0x278c1fc840d0731 0x13fa1ccc17d0dce 0x278c1cc80a3075e 0x60c1ae817d0dce) (w 0x23a40d1819d1042 0x3a42a540a3924e 0x1d5c35886fd006a 0x349405143998ea6)))) (q (q (q (w 0xebe07f8c6e8147 0x13941fc8d7d0aa1 0x2e721e3c8e9124e 0x23741e5854b81fe) (w 0x20841e385250682 0xd7469280a3033a 0x2c921e3c8e90346 0x1d4e2928a7909aa)) (q (w 0x1d4c2a5c54b11b9 0x20841fc83c90796 0x34940518927033a 0xf1c47481a306ba) (w 0xe642268b908ea7 0x1f5a1ccc40d082e 0xe6446e8a7909aa 0x23d443488bf0ea6))) (q (q (w 0x20fc0cf880107f2 0xea4493819d1042 0x1b7437389e30146 0x60c692817d0dd2) (w 0xf1c47481a306ba 0x233c4b488dc878f 0x10061fc8401081a 0x233c4b4839911b9)) (q (w 0xfe447a8869117e 0x208441f819f1002 0x28c1d4838f033a 0x1ba436e86e713c6) (w 0xd740c18d2502fa 0xe661e388e90346 0x1a40fc80e720a1 0x131c0b88a430266))))) (q (q (q (q (w 0xd435b83350ed2 0x13f41ff844901f6 0x152c23f8a790a06 0xf1c20083990796) (w 0xfe447a8869117e 0x208441f819f1002 0xe3c493866d033a 0x278c36f80a30752)) (q (w 0x5f437486dd0dce 0x68c1ae81831a4a 0xdb43eb406991d2 0x140c0b680e91a02) (w 0x23d445f8a7909aa 0xea4493819d1042 0x34940be86e70dbe 0x20fc033835d0306))) (q (q (w 0x67c1fc80691002 0x39e05188e90346 0x34041be84ad0915 0x39c46e80ff081a) (w 0x67441088f5117e 0x1b9c36f80a30752 0x34940be86e90ebe 0x1a4033835d0306)) (q (w 0x68c0cf8801107e 0x1a4051839711d2 0x23741a283ae81cf 0x18844b4837d07da) (w 0xe5c46783411a02 0x1a403380e70802 0x34940be86e70dbe 0x2084051838f0752)))) (q (q (q (w 0x67c0ce8801107e 0x22fc1ae81a30306 0x19e47483f911ea 0x1a60ee88f71cfd) (w 0x1a2051c61f1d01 0x3702034c2f5064a 0xc945f640e78ee6 0xbc4074c1dd0646)) (q (w 0x4ce350892881f7 0xbb40998d2b04ed 0x317c47b80fb057a 0x2e4a07dc94100d2) (w 0x3ec11288f70646 0x9ac62e89288267 0x4ce07d813304e2 0x4cc139831105e1))) (q (q (w 0xb645f640fb81f6 0x332c17881dd1c2e 0x4ce07d832500d2 0x5b6695831104e9) (w 0xbc01482f1057a 0x1a447b8133000a 0x1dcc5cd883e8267 0x240c2ae86530f6a)) (q (w 0x4cc47f85611672 0x196446782f1055a 0x2d2455a859884e7 0x309459781a0866b) (w 0x9d4045832b0272 0x9cc33f867d041a 0x8bc0348fa9066a 0x23dc7ea80fb0266)))))) (q (q (q (q (q (w 0x3caa034c0e905e2 0x144441e40e99266 0x9ce0a6883c8267 0x58219ac1cb136d) (w 0x42c17541618646 0xdb615b8b1e86bb 0x29021becb470655 0x267441343999de6)) (q (w 0xf1e15b8ee9075f 0x32d21e5c6a712b1 0x52c79e4401852a 0x175445e440d904e) (w 0x171220bc32f0666 0x179462644c78712 0x3dda2a5c15b15ba 0x1e405d45e581fa))) (q (q (w 0x9e4102894e8177 0x195235bc2310c3e 0x149c05f465580b6 0x42c4d58c848ea7) (w 0x1dfe4878cfc8ed3 0x4723daccc10fb5 0x14e2442c4d51e3e 0x260c0bc8a131fa2)) (q (w 0x1a543e987d1084a 0x1a9c6df85510f4e 0x1a462e808b142e 0xf9453c406980e2) (w 0x67c08e809b139e 0x289a0bcc029033a 0x3d40bc83e596b6 0x332c034818300e2)))) (q (q (q (w 0x60c3eb89b3062a 0x2d244d1820d0b82 0xbb407a82c31556 0x19fc32c86830052) (w 0x1a4192885e80d3 0x3f52034ca29057a 0x22141f241799452 0xaf41be81730306)) (q (w 0x5e4555807101ea 0x1a6161802900d2 0x34d40bcc28f10bd 0x35da1f2c2bd0c0e) (w 0xaf465547d38c3e 0x28a46ca8e8505da 0x26ae0c18d16933b 0x2726350869f1ab1))) (q (q (w 0xe8c2dc85610ed9 0x3a24192833d10be 0x4441b4837d17de 0x149c51486a10232) (w 0x285e15e8d950d7e 0x1f92055c6a70155 0x20fa522c7f51fba 0x196452280ab0c5e)) (q (w 0x67c5f780191a1e 0xda41be83410306 0x1afc2ce8a170a4e 0x46408882bd055a) (w 0x390a055c99d1b2a 0x1d7c05580f5008a 0x285e6ca81190fb6 0x114508ca1111c9))))) (q (q (q (q (w 0x129c33f86590ca6 0xab43ed87b3142e 0xda45ad4a178156 0x2ac6ca81190222) (w 0x3f5c0034a17942e 0xc4471c4a458b7a 0x1afc5228925037a 0x1a8434f82bd142e)) (q (w 0x646ca85611452 0x32a44694925933a 0x285e5ad82ad008a 0x19640228d7911a5) (w 0x3d450b84a70cfe 0x285e5ad80190232 0x285a522cd171189 0x166c6a4855b0b62))) (q (q (w 0x1a844ce80ab124a 0x2ae6ca803105da 0x1e9c4698a1317d5 0xda400c8b5b008a) (w 0x28a40b681110232 0xaf41768d951d0a 0x32b46a049258586 0x26763ed8a270ebe)) (q (w 0x267435380bd0e11 0x2f60c184a70a9e 0x1a9c5b082731771 0x20fc4958fdc8e13) (w 0x2fa40c1870911ba 0x26cc60086591b7e 0x1a8c0cf80bd0cfe 0x1afc18a85b90b82)))) (q (q (q (w 0x19b4192832b1afe 0x4641b480f5055a 0x3a14514816d0222 0x2ac49282c3057a) (w 0x2ae5a382ed1b2a 0x33ea05ec22f07c9 0x1a1c69141118c2a 0xaf480e862886d3)) (q (w 0xbb40558a29017a 0xfd42a78a2e817b 0x17065ad80448b73 0xbb415e82c302d9) (w 0x18a600c80691452 0x29e20b9c1731109 0x147a384c11d0f02 0xc3f5867f110a))) (q (q (w 0x1fae5548b3c8f03 0x17041be89ab1189 0x2f431480f516b6 0xdf40cf87088b83) (w 0x19fc744833d122a 0x1e0400182bd02e6 0x170416180ab017a 0x1706442867e82e7)) (q (w 0x18a67e88e3511d1 0x472384c18306f9 0x30043518e6707c2 0x149c2e08e87122a) (w 0x640228712823b 0x3d418a811d16b6 0x1c240b980bd0006 0x2ac514806902da)))))))) (q (q (q (q (q (q (q (w 0x1a615e82c305da 0x32f2055c49906d5 0x1a417a40bd83d2 0x5b62c386be823b) (w 0x217c74e8c5905e9 0x94a0b9c069057a 0x3942129c01913ee 0x94c14c86071c1e)) (q (w 0x3ab2176c3110d42 0x36e471c88ef0f1a 0x1a7c42f8e5f1afe 0x179a1f0c2ad0d42) (w 0x1a8407d83e10522 0xc441768305057a 0x28a07dc9f7064a 0x33940b940a38462))) (q (q (w 0x3ee19280fb0cda 0x77619181dd1ff5 0xaf63368ce51d35 0xc9415e81bf08c9) (w 0x94a15ec0fb05e2 0xbc419282bd03ba 0x2f4447b425381f6 0x131413484bd1d5a)) (q (w 0x1a8434f80db18c2 0x36e0e081c71cba 0x62447b8f151dad 0xc8402e8299052e) (w 0x260c06d81ad045e 0x20e428d8d0b0fa2 0x2ddc17982f10d42 0x70434f8325038e)))) (q (q (q (w 0x1ab4022887f1d2e 0x3ec12988e311f6 0xa64707405d857a 0x363207dc6a101b7) (w 0x27dc3c542538522 0x142443688c111f2 0x62402e88b11082 0xa5c83742699082)) (q (w 0x329a15ec1830656 0xaf400c42ed9cb6 0x100c2588fba87c3 0x3ec47b8ec3158e) (w 0x3ee15985091ff6 0x215446a878b1065 0xb447294499916a 0x56c6998498898b))) (q (q (w 0x126613489f7098a 0x201c40c878b1009 0x27dc56384c31022 0xf8407d849904d2) (w 0x17400c89f704d2 0x27dc07c44998f4e 0x5a207cc26907c2 0x126407c8df5098a)) (q (w 0x9a41f089f701f6 0x102a07cc05d0032 0x295c3f780990ece 0x14a4195819904aa) (w 0x37d40b48ec712a6 0x27dc350869f0962 0x174284828b04d2 0x13fc6cf88ac81f7))))) (q (q (q (q (w 0x1a7c416814d18ae 0x20b20b4cec70d42 0x1de44ca81691f72 0x3e428480fb0a6e) (w 0x17400c89f707c2 0x5a63508a5681f7 0x5a44fb80711d5d 0x641f080f901f6)) (q (w 0x3ee4fb895881f3 0x32ea0b4c6a90ddd 0x9a63508a5700e2 0x1c413489631059) (w 0x17415e86a114ae 0x394c469416982d2 0x2c446281a11a26 0x9a603883f907c6))) (q (q (w 0x9a432283cb11d1 0x266c3a68827055a 0x298c37386eb138a 0x20d40c188e500e2) (w 0xcac61c825514ae 0x5a4452828b0d42 0x392c295416980ba 0xa6432284970272)) (q (w 0x1a846c5867f0702 0xbcc6e1826984ae 0xb4450282d91d2e 0xf2e0b482531d8a) (w 0x199a1f0c52911a5 0x4540d0440b8306 0x3ee441a41158a56 0x278c08a852911a6)))) (q (q (q (w 0x60c07a891f0dce 0x26b208ac05d114a 0x2ee41a789f717e2 0x6ec46282bf11a6) (w 0x84c13c808b0122 0x2bac373899b061a 0x205c16c88e50296 0x6645bf8c39106a)) (q (w 0x1a840c18115052e 0x94c762805d114a 0x311a08ac0f502d2 0x362c47288eb1e86) (w 0x9fc50282d91396 0x95c1c0832b11d2 0x3b141e585f911c6 0x38421e5c16904a6))) (q (q (w 0x94c76283cb022a 0x95c07c411582d2 0x18e472643cb822a 0x1bc6c582690a56) (w 0x13b40d08c25067a 0x19fc2dd81390082 0x5a41e58e331b16 0x28145bf8e11037e)) (q (w 0x3e2020c32905b2 0xb6402084970cfe 0x106708811504ae 0x104037c9cb1871) (w 0x362c1e54041838e 0xcac50282d91396 0x95c0e380410702 0x33941298ffa8083)))))) (q (q (q (q (q (w 0x5a412b80f90cda 0x2292020c041022a 0x341c5ad80450816 0x3fec00c86a1185a) (w 0x10402e866d19ca 0x3e45d5832a81f3 0x3e63368ce51ff6 0x247c46280ff07c1)) (q (w 0x1d6c0cb41159f0a 0x1c9c4e281150306 0x2fc40b815b0616 0x1740208019114a) (w 0x1bac4d38f7a82d3 0x24240cb8f9884d3 0x5b482b43cb8fee 0x1b9c4cd8a3511ce))) (q (q (w 0x60c12a814b15d6 0xf2c14e832b106a 0x17445280bf0032 0x1040de8b3511d2) (w 0xbcc07a82f10396 0x5a607c8169055a 0x1c9c04389c514c5 0xab46588827118a)) (q (w 0x9547d88835166a 0x5a414f832b0306 0x2fc02e8019114a 0x5a607c81bd0082) (w 0x1040de8fb10909 0x1145ad80f900ba 0x3e6020801902d2 0x205c452809f1069)))) (q (q (q (w 0x6405f88c5010e 0x3fc4978f76813f 0x229404f852911a6 0x27e02280bf102e) (w 0x2fc0b4c92f102d 0x271407d416d8082 0x205c0b680f9022a 0x10400c88a5017e)) (q (w 0x27dc02240fb80ba 0x3e4020801901f6 0x3ee354804481f3 0x286208ac0410032) (w 0x3c74271416d9a1e 0x45416c8dc3037e 0x2d6c08ac04101f2 0xf2e33d8f48853b))) (q (q (w 0x233c41f80870c5d 0x102e20383d687c3 0x3ba24cc19f127d 0x3ba261c28b1872) (w 0x7a470b84c585b2 0xfd22f3ce1b008e 0x16e2303c3f70772 0x11c33f867d0b16)) (q (w 0x271431a8e148b73 0x18be49689590f42 0x814333c24f1cc9 0x1ab601780471452) (w 0x3d419581831b09 0x16e461046ad8d5a 0x1c0a2dcc1bf05b2 0x2532381c183033e))))) (q (q (q (q (w 0x16742c583f507f2 0x11c1958e3304fe 0x2d12384c0450e06 0x23a40cf842901d2) (w 0x6fc0f885b90e12 0x1140238a290d5a 0x3a601780f50032 0x60c55d87030655)) (q (w 0x1143108b070656 0x16e601780f50032 0x1ab647489091431 0x30944b48da916d9) (w 0x1ab448a8e870b82 0x60c04b800900b6 0x3d451481e51842 0x1706038802f0396))) (q (q (w 0x1142e084c51b15 0x11438144c58032 0x61451346ad81ea 0x4342aa8817106a) (w 0x2cc1f681bb150e 0xe242c586ad0656 0x7c416c8e330cfe 0x640228a29037e)) (q (w 0x234038802f01ea 0x11c2dc80e9098a 0x2c14333832a8167 0x131405986ad0ccf) (w 0x28a401785b901d2 0x2baa059c019008e 0x1e9c53b40e9875e 0x2ce0598e1a875f)))) (q (q (q (w 0x371a262c24f1afd 0x3e622dcc04709aa 0x20ca356c7ef1d9e 0x1c0e3f288051fca) (w 0xbcc17a8ddf1989 0x3082384c0b3008e 0x1ab2389c32b040a 0xfe4317476799be)) (q (w 0x18be2ce858b1402 0x1d9c31790811639 0x72c00c87130306 0x18742dc8915055a) (w 0xbcc662907f03da 0x11c05982f50e12 0x10a45b38a028c5f 0x162c3178767833e))) (q (q (w 0x1874662907f0b6e 0xbcc17a8a290e12 0x1312317c0470166 0x19b41958b0505a2) (w 0x1c44bb8484898b 0x3fc4e288d302fa 0xab441380e90e4e 0x229441a814b05e6)) (q (w 0x12140de8326890b 0x66440b81831452 0x11c05982f3098a 0xb4400c80450c5e) (w 0x26da242c0b305e6 0x12143fb890900f2 0xbd40e5862f11d2 0x2ce00c80450166))))))) (q (q (q (q (q (q (w 0x20c4687826914c5 0x2cc81e88a10306 0x386a134c5e70032 0x179c13484858e26) (w 0x343c3ee8a6284d3 0xcac0c188311a3a 0xaac134462f9142 0x6405982ad0c5e)) (q (w 0x60c0b642698bce 0xbc407a81cb0e26 0x2cc81e826905e6 0x2faa134c5e70032) (w 0x2b1446185031a36 0xb6433f8df909aa 0xcac582824f1d66 0x22844628269033e))) (q (q (w 0x179c00c80450166 0x1d9a059c0471452 0x139471986210b16 0xcac795866701ae) (w 0xbc5148499033e 0x29c45ad82f105e6 0x1aac72040d78166 0x67c5ad426997da)) (q (w 0x2cc49380d7098a 0x60c81e816c81af 0xaae49380b282db 0x14445ab858b192d) (w 0x2cd417985c10d7e 0x278c41382ad05e2 0x1e40be86e71336 0x347c26188010032)))) (q (q (q (w 0x70c5578183107e 0x3a2261c6a9115e 0xbc417a82ad01ea 0x218c2c58af4898b) (w 0xb6433f867d1b16 0x64451484c51b22 0x24544108801107e 0x22bc5ad84c317da)) (q (w 0x347c299817c8987 0x60c4578b5b1256 0x187400c8c211206 0x2cc46784c30c4a) (w 0x1a9c1558a5901ae 0x2bc41340b38166 0x1e453186e71336 0x1a9445888031082))) (q (q (w 0x2be4fb819f0306 0x324206bc6a51c81 0x2cd2155c3f30bc2 0x130e16882d91e3a) (w 0x2cd40178fb11cc9 0x3ec4271453385e6 0x28a433685331afe 0x162c32044c38986)) (q (w 0x2ac42918a03078a 0x1554499802b160e 0x109c3d2897d16ce 0x298c38143c58c2e) (w 0x99438589c50a67 0x170403882aa8b83 0x11ec5dd86410d5a 0x67457a858d0ac6))))) (q (q (q (q (w 0x9fc15483c50306 0x72c54686170032 0x130c02389f7084e 0xef42f08b8a8557) (w 0x3da4322856307da 0x11c4fb84270556 0x185c5468e1b0986 0x14cc76742ab8166)) (q (w 0x27dc02343bd82fe 0xaae52c82aa878b 0x234205dc14b0175 0x11ee02383ed8d4a) (w 0xcac036829f1d65 0x3e2459a44c39316 0x1f3451a82ad119a 0x343c53186e71336))) (q (q (w 0x67c4188a591a3a 0x2cc23d84c30306 0xaac45088c90032 0x231458980448a67) (w 0xaae00c82ab0a66 0xc2c611864d0e49 0x1b9c4cd89e31386 0x14ce284896302b6)) (q (w 0xfe417980f51899 0x9e467a8c0f05a2 0x14240ad853300e2 0x60c46286191c1e) (w 0xa6458980470986 0xaac79a88a10d12 0x16f45b844c38166 0x2c4c02384c3037a)))) (q (q (q (w 0x2cc15586190532 0xcac02c847a8987 0x130c05982ab0532 0x68404883f480b3) (w 0x19fc09c80ab1c96 0xb640f382f30b76 0x186450282d11c66 0xf1414c8c390656)) (q (w 0x19141ef87868157 0x34c41258a5704aa 0x18647078a8d0156 0xf12055c2991872) (w 0x16fa055c0ab1556 0x3da470786091bf2 0xb646db84270c8a 0x191412a8a591a62))) (q (q (w 0x16461c80ab084e 0xaac14c86191c1e 0x2f1440940598166 0x2fbc0ce851111a2) (w 0x230c19582d91062 0x149c450815b0a4a 0x2ec408a40ab80b2 0x1643508b8900b2)) (q (w 0x16408a80ab064e 0x1b9c4f183c08157 0x20c40c38a630167 0xaa400c87f31a1e) (w 0x149445080ab0532 0x2ae02c81150a4e 0x10414e809f0031 0x16602c80ab0682)))))) (q (q (q (q (q (w 0xc940b98cbd05e1 0xf145148b850646 0x1194178409f80ba 0xc9418a83231d8a) (w 0x231404f805d078a 0x1645ad8019008a 0x2ae1918e64813f 0xc940b981dd05e1)) (q (w 0xf14514809f02e7 0x5ca04fc05900ba 0x16449481739452 0x24a20eec09f0682) (w 0x2d5214ec09f0682 0x377403482f10b16 0x1a0c33f8b59093a 0xaae1e784d50fd6))) (q (q (w 0x8240f683251cc9 0x28a416c86bf197a 0x204c07f88c2879f 0x162c2a78af502da) (w 0xf3c6c5867f0cfa 0x67c48a80190396 0xa7415581dd06fa 0xaae02c809f0682)) (q (w 0x41fa08ec11d05e1 0xaac0348cc50b12 0x1a602c829d023a 0x18841e7c3231979) (w 0x1a417980f502da 0x67c0ee80190556 0x4740e5809f06fa 0x2aa034c059053a)))) (q (q (q (w 0x47419281e31556 0x27e03480591452 0x11ea055c6a509dd 0x5b6034809f151a) (w 0x375a0eec0ab008d 0x7740df82a51c9e 0x27c0b6869d0d0e 0x5b60348059064a)) (q (w 0x149c0eec3231d65 0x16214ec05900ba 0x343c57e42ab864a 0x368400c88130fe6) (w 0xa7412982a51d52 0x230c468844b0556 0x1a8402e89cf0a4e 0x1a402c816d0d3e))) (q (q (w 0x3ffc11d4059813e 0x1a630b860c80bb 0x29fa04fc5731aa1 0x1a1c3e9416d867a) (w 0xa76115836884a7 0x29ea155c6a91a41 0x18945de43698c2a 0x11ee3118ae288cb)) (q (w 0x39ea261c6171ed1 0x188c5fc45338d5e 0x1636288895e8ac7 0x1dfa2dfc6a51a75) (w 0xdf470d45c19c1e 0x179e3d28ae48bc3 0x3852306c7a51511 0x14a43d7462f8252))))) (q (q (q (q (w 0x199e26e8c408c83 0x29aa356c4270f9d 0x63c4b847099852 0xcde19b89928ecf) (w 0x28e2233c61908cd 0x14946f2477f8c4a 0x1e1e538884e8f03 0xad23c6c6a717a1)) (q (w 0x1aa458642b58a4a 0x1f3630c88868f5f 0xdea067c331019d 0x353c381437b852a) (w 0x138e55584e28e07 0xda3e7c52915e1 0x161c2f840378322 0x16c67386430fa3))) (q (q (w 0x186413b860b175e 0x9e23e9c28f0452 0x341a3eec2310c3e 0xcfc19b484f837a) (w 0x21563528b4e866f 0x14d2357c6af1fe9 0x149459245358c2a 0x1f3e51587ce90ff)) (q (w 0xc12442c10b1765 0xc164fb83c50082 0xf162928c311065 0x1fd43f28c7f0de5) (w 0x32ec1e248878fc6 0x1ec37783c58306 0x67c0ce8059110e 0x221e18280470a4a)))) (q (q (q (w 0x1ec461c34f1739 0x240446f80ff029a 0x1a9441188411006 0x14940cf819d00b2) (w 0xa6461c8887060a 0x296a484c887124e 0x8dc60e89258d4a 0x161c07a8c2512b6)) (q (w 0xb4450282f30396 0x191c51580d70156 0x249c0ce81830792 0xc142a385250d42) (w 0x221c4848019010e 0xc8c057423780b2 0x237c07f8ef10396 0x60c02c86a51046))) (q (q (w 0x641828525033a 0xa947fd88871212 0xc142a387a504fe 0x2be44386a1124e) (w 0x237c07f814d1185 0x1a9441188411202 0x14940ce80af046e 0x242400c8087060a)) (q (w 0x2412057c059110e 0x278c35288411736 0x1b9c19283bc846f 0xa7c322860b046e) (w 0x242400c8087015e 0x16435085250a8e 0xc140cf819d0306 0x2412057c887124e))))))))) (q (q (q (q (q (q (q (q (w 0x21044018e6b1086 0x60c02c82378d4a 0xef64438305033e 0x237c7358c1f1161) (w 0x62421c6a51046 0x4c603880870262 0x35c41c78f790be1 0x8b42208019014e)) (q (w 0x3c40dc847d0fa6 0x210c62a8aa7022e 0x2b3c2a7854d0262 0x124c32186691dea) (w 0xa7c1de86130c16 0x60c02c81c3038a 0x249c182819f033a 0x13fa053c887015e))) (q (q (w 0x1cfc0a6817105ee 0x84c35288411cd6 0xf2412b895b0136 0x1b9c4f186df02c6) (w 0x193434c409b82fe 0x39ac45888271722 0x384c2fc86a51082 0x278c4e1809b0032)) (q (w 0x4640bf86e71336 0x281417981cb01ea 0x67c0c1805905a2 0x296406b82bf038e) (w 0x221c49380a7060a 0x269c81d88268137 0x32ec37386eb1336 0x6435288411162)))) (q (q (q (w 0x249c0c1827f0532 0x8da04dc09b110e 0x60c02c809b13a2 0x2bc4938305033e) (w 0x1a94401409b910e 0x210433288de814f 0x1ec04d81830d4a 0xc140cf8887014e)) (q (w 0xe04493409b80b2 0x26c02c8087015f 0x45e03d8ed681e3 0x343c00c8dbd12d9) (w 0x3c402380590792 0x295c1c0809b060a 0x1641e48d0f0032 0x11c35080710136))) (q (q (w 0x126418240f181e2 0x1646b780f10233 0x58e14f832a81e3 0x13fa0b8c6a51161) (w 0x1a94420422d8f96 0x26c0b1423782a2 0xef61918b6285ef 0xef419383351409)) (q (w 0xc14023832b04fe 0xbdc1c0898b01e2 0x60219ac0590136 0x3d40e583bd8d8a) (w 0x9fc0788a0505e6 0xb441c0809b0656 0x2ac0b8823701ae 0xcd417b809b1316))))) (q (q (q (q (w 0x381c704800a85ef 0x1a84292872a866b 0xf2413480471282 0x9a617b830500b2) (w 0x112c0a68a511081 0x29244e281810022 0xab407a8b0b12b2 0x11c29282f105ea)) (q (w 0x2c146de8713124e 0x164191832504d2 0xbdc078809b060a 0x228c1c58eae8023) (w 0xbdc04d8484808f 0x20ea134c2570022 0x121641f87e50172 0x1fba249c1871815))) (q (q (w 0x11c242849317be 0x266c4f189c30e9a 0x1caa023cb0b0d36 0xfac0f48a05170e) (w 0x9a400c8dbd008e 0x3c404d80590792 0x1494350869f0022 0x46417b8927060a)) (q (w 0xcac10c8a04808f 0x269c4d080f10136 0x249c02380190d36 0x4600882f70136) (w 0x11e34f86a10669 0x24a204dc4990031 0x252a008c2f70022 0x3c6008866d19ca)))) (q (q (q (w 0x344c10489fd11b9 0x1ec0c190028233 0x86602c819f1002 0xc8c5f6811912c9) (w 0x16416d811d064a 0x27d446e41198022 0x4402c84a709aa 0x20040c1886911ea)) (q (w 0x3c2134c0f5033e 0x9a433f8a5905b2 0x22bc41382ad05e6 0x1d34373899b0232) (w 0x200403d82190dd6 0x1aa40338059033e 0xbde00886a716b6 0x1f4205ec0bd0021))) (q (q (w 0x6459a90710b12 0xbdc0e18255017a 0x84c17982690d06 0x209c1868a59055a) (w 0x53408c88af098a 0x266c3a683d5071e 0x1ec10c86e70dd6 0x1aa40cf80671002)) (q (w 0x4402c818316b6 0x271431740bd8d4e 0x6404382650e16 0x72c33f8e1709aa) (w 0x268448a8a0505b2 0xdf4195827f16b6 0x4402c86a7017a 0x466353883e817b)))))) (q (q (q (q (q (w 0x21c02c40bd817a 0xb645028e170032 0x44195824f01e2 0xb6470b8019136e) (w 0x93c0788a050396 0x2f4008832b04fe 0x866008832b1756 0x9a602c8fb70fe9)) (q (w 0x20ec3fe8a251f8d 0x60c05e826911b2 0x13542538059033e 0xbd2134c2190022) (w 0x9a407a82f3198a 0x37fc1e142698022 0x72c4e2893b01ea 0x28fc4ac869b05e6))) (q (q (w 0x16405e80ef05aa 0x44341859d0cfe 0x9a613482190306 0xbde2928f210b71) (w 0x1ec60981831566 0x3cb2182c18300b2 0xc143f283358296 0x8640c1819f04d2)) (q (w 0x2f417b4269817a 0x219a17bc2190306 0xbdc76788a313e6 0x9a43f788ab00f6) (w 0x60c008891500b2 0x3cb2134c219033e 0x9a417bc8af1a3e 0x9a610c8183017a)))) (q (q (q (w 0x8640c180bd05ed 0x1eb42ce8c9285ef 0x101c0c180bd0032 0x9a400882f710a6) (w 0x1ec1d580590432 0x9a410c8183017a 0x17a452a426980b2 0x1fba17bcb9f0b36)) (q (w 0x2f413487e5066a 0x86610c819f0306 0x9a6192832301e1 0x4410c811d03ca) (w 0x4410c811d079e 0x446628b348433 0xc140df8cbc860b 0x60c2f043058022))) (q (q (w 0xc1417a80f51a2e 0x2f400c801100b2 0x21c2068834860b 0xbd415688a501ea) (w 0x4402c82f1023a 0x86405e8019008a 0x266c4138834866b 0xab416188a51616)) (q (w 0x86405e8019008a 0x205c4978a448587 0xb0c17980f5021a 0xc1419a81ed10b6) (w 0x1641e48019008a 0xbda086c219017a 0x1a8c6658e850062 0x188c74b8ccf023a))))) (q (q (q (q (w 0x19f20f6c01103d2 0xacc16a8a3f098e 0x86402081ed01de 0x4408e82f1021a) (w 0x362c16c8cbc8567 0x86402081ed0587 0x43608682b30022 0x38da0f6c9850171)) (q (w 0x6fc51380f51782 0x3be05e801101de 0x239403d81ed11a6 0x86405e88e90fee) (w 0x2f475742b380b2 0x29f46a98e1c85ab 0x4402c83c905e6 0xb5217bc10d0006))) (q (q (w 0x1fd216ac05900f6 0x31480580f505ee 0xf247e882d50a12 0xacc022801900b2) (w 0x3bc45140c5817a 0x22ac45780bd03da 0x31402c87ef00f6 0x19fc24b8c24818b)) (q (w 0x10405f82d919b6 0x86400880c501f2 0x10608680090006 0x104062c2c30239) (w 0x31400840418022 0x3be1618010818b 0x281413a8227064d 0x43414b808b01de)))) (q (q (q (w 0x20d2020c0c50082 0xbd415680f501d2 0x7c2074c8a505e2 0x6402280e914b2) (w 0x86405e80c50082 0x1b5a020c10d0006 0x9bc136820505b2 0x19b46728d8b160e)) (q (w 0x60c19585e10006 0x10608680110082 0x19b4672806f0669 0x298a037c0410022) (w 0x3160c180870d8a 0x3d4043814b0779 0x11445288351c22 0x1040f48019017a))) (q (q (w 0x16410c806f0396 0x72c02c80c51342 0x640228835114a 0x864020806f03d2) (w 0x21c37640c5817a 0x31413f832b0306 0x11441a88a500b2 0x10403781e90032)) (q (w 0x79413480bd0432 0x31b2020c04100de 0x1c243a1867d08ea 0xc9408e81e304ae) (w 0x443368ce50082 0x1be0b98010808b 0x11603780450031 0x138c037cfb11029))))))) (q (q (q (q (q (q (w 0x2f600880410c26 0xbcc01787431925 0x1c82062c0110082 0xab447388a5010e) (w 0x3ec12b8059018a 0x95c05e80450396 0x1b603680f0817b 0x4405e829f054a)) (q (w 0x11470d40bd8082 0x8cc81a40bd817a 0xd3c46982bf175a 0x164719859d0b02) (w 0x72c14c8c3911ca 0x440208e1b03ce 0x31602280bd0032 0x17c41d184311991))) (q (q (w 0x182c11487d31dea 0xf2435f80f10b76 0x1584555861900b2 0x6402082991872) (w 0x3d62074c011017a 0x314179878f01ea 0xcac0c180e905a2 0x10405e80190532)) (q (w 0x3ca062c045114a 0x2f400c80c5022a 0x1d9a062c041008a 0x1aa40a580e98a36) (w 0x344a077c7f51066 0x3a2078c34f0d82 0x28943fe883b0d52 0x3c407788a281d3)))) (q (q (q (w 0x34240d0866701d2 0x72c1fc80b10042 0x1c469a86450b3a 0x295c125825519a6) (w 0x186402c83c9037a 0x30e419581151e6a 0x11405e80190532 0x8602080c50022)) (q (w 0x20ca02cc2ab0e75 0x1de402c8e950556 0xcac0c1817f0dca 0x10405e80190532) (w 0x3d47428071018a 0x36ac34b405985e6 0x1643d386a9195a 0x22c05886450bf2))) (q (q (w 0x3d425381390342 0xb4416c82f30cfe 0xa641958619064e 0x4402280bd0032) (w 0x1160108041018a 0x3ac435482d91651 0x8402282791442 0x60c30c866d19ca)) (q (w 0x2f400c82990656 0x8606280110082 0x1b2022c19f1685 0x444c5832b049e) (w 0xb1c00840598082 0x46020802100b2 0x1ed2010c61500dd 0x3c5a020c8e51422))))) (q (q (q (q (w 0x2f940b440598c4a 0x358453486b680db 0x191470185f280df 0x182c11487d3051e) (w 0x2c65b584fc8117 0xfa05ece9104f1 0x31609f813d0332 0x3a62b1820d1969)) (q (w 0x1a0a077cfb50031 0x56c56140f18b16 0x205c2f288a481e7 0x8a45c640f99122) (w 0x43607e895a81f7 0x1e3208ac14d1055 0x142c3c541398a12 0x5ce04388ce82d3))) (q (q (w 0x5fc00c80710d6d 0x5e614a817883c7 0x18d431884032089 0x17b404f85f683cb) (w 0x18342698550813f 0x7b60e589be83cf 0x7c617587ab091d 0xd2a10cc10b112d)) (q (w 0x53a113c473121e 0x27e424742298022 0x1ae4042817e8467 0x5260a481471e96) (w 0x23fa134c403115d 0x862136c8cf131e 0x122c2448d191ad6 0x14ec1fe851284df)))) (q (q (q (w 0x196c5b042b38a6e 0xb0e34e85e6857f 0x16c430a82271851 0x21f44cc89dc85a3) (w 0xbc615b8a5e85ab 0xbce26a897d10fd 0xbd61c2863f0b89 0x20ac3f690691131)) (q (w 0x279443e42f79136 0x2e646d343058896 0x1ffc0c3883c866b 0xdf65e4817a8697) (w 0x30a20f1cfdf03c5 0xeb4391438589d2 0xe8e08589dd056e 0x1a8403880871741))) (q (q (w 0x22345b987ec8757 0x2ee44ac810b138a 0xa945d88a2a877b 0xf3e1fc85588787) (w 0x2f6a1f5c1c918c9 0x37c22d4431930a 0x11d66ec801888b7 0x5f2242cda50ffd)) (q (w 0x53c7ed810b022a 0xb1c08c4489810e 0xfd402d86408927 0x20aa02dc94512d2) (w 0x131618084978022 0x131e1aa81d90b05 0x2f62262c4c51009 0x3b5a271c7f70d52)))))) (q (q (q (q (q (w 0x2004192898b0646 0x2e6a28dcbd90d4e 0x6743f1814d1946 0x443f684e30a36) (w 0x2e5c2d880a689c7 0x191432385f908ce 0x9e40388d5f07f2 0x1dc430c82990e9a)) (q (w 0x267c6d380191002 0x16340a88213043a 0xe5400884e30fde 0xec42ea44e38a22) (w 0x7e42bf43a98752 0x1a9c52641f98406 0x1f943f787ed0a37 0x1aa458b453b9002))) (q (q (w 0x22b42ae88aa8b13 0x16366b688988b17 0x303a034c39d00d1 0x1e5c2d7459b84d6) (w 0x174c3c48faa8b5f 0x26141ec896f0fb6 0x1c0411145b9869e 0x5645b4815b0ba7)) (q (w 0x25bc7f48f670482 0x13c1a9872e8bc3 0xdbc22884491c8e 0x15746d383d90752) (w 0x1d341ca8d5f1596 0x25643b9869b0f36 0x17961078fca8753 0x395a1d0c3a108c9)))) (q (q (q (w 0x167464444658cb2 0x17b62fd85d88bd3 0x170c2e3838912f9 0x159c72b88d48713) (w 0x91c40145c38ada 0x18be2848854848f 0xefe1df83bb164d 0x314a320c029149d)) (q (w 0x24c43746659452 0x3d2c7ed46678006 0xe3410785c88cd3 0x1976165865c841f) (w 0x20bc412850d0b55 0x24c433882fb0d26 0x1eec2818553094e 0x674355892d0f8e))) (q (q (w 0x1a66008882b0cb6 0x31943dc834f1879 0x1ccc2258cad091e 0x1494419810b0a1e) (w 0x4441586990682 0x196c313882f106e 0x25643b187f11292 0x352234cc8410d56)) (q (w 0x219c0e5883106c2 0x67c3f280fd05d2 0x1c744ac89c50306 0x1674738883b0de6) (w 0x1aac49687bb0ce6 0x20cc29285530cb6 0x1fc42818805096e 0x1a642628931094e))))) (q (q (q (q (w 0x125e24b89491082 0x13162aa8f4d0aa5 0x44234cc44b1351 0x28f2088c3771cbe) (w 0xd845dd8cd70c7e 0xbc547463f8c2a 0x1afe66b8cd91916 0x155a360c6070685)) (q (w 0x220459546c589aa 0xd8467586c08daf 0x138e27187e48d83 0x2b443c1865f07d5) (w 0xfae1cb83950d72 0x1d7c0b78125091d 0x13f43ba876f0dc6 0x3942092c44b13ce))) (q (q (w 0x158405e46e38652 0x1a1c30f87dd0532 0xd471440bd8462 0x6ac72388648ddb) (w 0xc9469b4701834e 0x383c37147098c32 0xcac6ed87138c32 0x32ec3f847218c32)) (q (w 0x1c4c6ec80710dde 0x60c3d3872113ee 0x1c8638486190656 0xcd647383351189) (w 0x175a395c15b19e5 0x4d23a1c1a70356 0x306201bc03708c6 0x61c781413581fa)))) (q (q (q (w 0x1d9e2748ea488c7 0x1a6c513879b190d 0x14141fe87388edf 0x2d4425d8ac7126e) (w 0x25f23b8c9591306 0x24342aa4775911e 0x5542708bb88f07 0x1c82270c9590ee6)) (q (w 0x100c43c47218532 0x149c0ce84c48f17 0x149c4998556898b 0x113408283d08f57) (w 0x10042da85de87a3 0xdee14a86a106f6 0x113624180610efd 0x1eb613d8df107e9))) (q (q (w 0x8146b247b58c8e 0x3e342f84205841a 0x3bd42c3842d084e 0x1ed23dcc6230c86) (w 0x67463847b58c32 0x1f461568b3a8f97 0xf623e9c63b08cd 0x62c43347f1872a)) (q (w 0x209e0b38d0a902b 0x25a440e8f0b1045 0x206c54584a7073a 0x3c2a419c81309aa) (w 0x1354421c823094e 0x18342fc831290a7 0x62189c8230c2e 0x214c410486f84ee)))))))) (q (q (q (q (q (q (w 0x134c40e831310a7 0x206c409816509aa 0x445874313899a 0x157c1cf8cd70f9e) (w 0xc4c34684d509a6 0x206c40984cd02ca 0x1a3619b86ac8627 0x25a434688331041)) (q (w 0x204c0b28313073a 0x133440d8a8b09aa 0x1354421881c8627 0xcdc30481e68d1b) (w 0x1a344108613154e 0x206c54584d50a4a 0x1a945fd4337899a 0x135441184a70cb6))) (q (q (w 0x206c545816d0b3a 0x16ac398865c8d1b 0x1a54349850d0c0a 0x196c40c8811100e) (w 0x1f6c3d9892d0f8e 0x19c42d482030d56 0x196c498892d0f76 0x206c54583a7094e)) (q (w 0x1aac19b85770b96 0x1a3441084d51046 0x14347888f0e866f 0x196c3c686750ce2) (w 0x17ec3dd8da5042e 0x204440386ab125a 0x4440683a71032 0x208c410880b103e)))) (q (q (q (w 0x14943518e750c2a 0x206c54584d5094e 0x1f8a302c3370626 0x3b9400c849900f6) (w 0x16742c883451d56 0x1a6c3dd874d0ce2 0x196c3528395125a 0x129c302869d0abe)) (q (w 0xcdc40f84d51046 0x144442a43378626 0xcdc429881c8c0b 0x202c03e8fe88cbb) (w 0x44406827f0532 0x19d453386488ceb 0x19c4022859d0fc6 0x129c49687bb0f8e))) (q (q (w 0x2a9c19b881d0626 0x1a9440d84cd0cba 0x208c32d84d51046 0x196c411431389aa) (w 0x87c33486ca8cbb 0x3fa44b781830502 0x201c33a807d0656 0x4440688191022)) (q (w 0x1832334c0450fc6 0x109c30b860f1afa 0x202c334881314ea 0x1a9437984250626) (w 0xbec17f881d103e 0xc94008880d1046 0x2bec0a4817c8c1b 0x1c454886cb036e))))) (q (q (q (q (w 0x60c6ec85f90c02 0x34c48298693100a 0x186414c83230656 0xbfc17d83250c1a) (w 0x206c40c8811100e 0x1f1c37984250cba 0x1a94008880d125a 0x414a0a4c823103e)) (q (w 0x128a306c6190532 0x75417480f50cc6 0x19cc2ce860d1016 0x24b438e87bb0292) (w 0x1494008880d0de6 0x207c41186a50626 0x39520a4c65d103a 0x1f8a0a4c1490c26))) (q (q (w 0x67c40988051836 0x31442a98a750306 0x1bcc49684250f8e 0x208c35283130a4a) (w 0x208c32d8149101e 0x10b450d86d68293 0xc4c292881b14f2 0x316c43f442d8292)) (q (w 0x10b60a48313085a 0x52421682c712f9 0xd8402d41498626 0x16e30a8525084e) (w 0x60c0cf8c0d0fc5 0x201461488230d4a 0x16c40985250aae 0x207a216c3130292)))) (q (q (q (w 0x1ec4078d7513a2 0x4440682f1029a 0x52402d88130a4a 0x10b421b87e30626) (w 0x39d202dc8230306 0x16c402442d8d0e 0x19764c28d5c80b7 0x208c02d812d1419)) (q (w 0xc4c0a48c291036 0x5260a6880480b7 0x2072331c55d1379 0x207c2cf8687178e) (w 0x19a63558ad50c6a 0x207c302c5fb0c09 0x19a414280191232 0x20141fc892d0f42))) (q (q (w 0x16c41086ab0aa2 0x2152334c5250626 0x1c3233ac5030bf6 0x167c03d8407050a) (w 0x2074409880b03aa 0x1a1c5e38be91232 0x1aac008880d0a4a 0x19a2346c05b1042)) (q (w 0x2084346881f0cea 0x154a334c82300b6 0xc4c292819f025a 0x4b433487e2825b) (w 0xc4c43b412d9046 0x242c4334669825a 0x2a6c615467580f6 0x19d44098ce3103e)))))) (q (q (w 0x1bcc4ac84250e9e 0x4b402d88210d4e 0x1f8c2a883f90306 0xc4c3348553033e) (w 0x146c402412d8a4a 0x4b44078011101a 0x273202dc05b1042 0x2232189c5050a0e)) (q (w 0x205a28dc7ed00f6 0x40444d46698d52 0x7fc13246759042 0x1ba44c881cd1dce) (w 0xffc6eb134e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,183),(12,1425454),(15,130868802688602808906743815),(16,136905372786864),(27,209530010094337335607088938098977896168170038042476561),(32,70730646958606405369331750),(34,16175079569),(35,8670974130622171545768),(42,6494024117452704669832),(43,8781442908838840983698),(44,932341891634380939),(45,123709487775768),(46,70728875868538639284846730),(49,1004420378473635993),(50,1085497266461343889),(51,1080934836585889873),(52,596758131740170865256349409478),(54,15033630753),(55,619041959399944849306980573353),(69,75566756128543769179316397),(77,15100682286),(78,117659959230615),(79,75566645434563579969175720),(81,1062978719843836079),(82,13577348635934730281008),(83,136349106577424),(85,136351992578177),(86,1819518574713471015),(87,136350180319278),(88,414376247842521102),(89,157794281570382),(91,53199082463660704275710088),(92,100949475365900790123339790),(93,17833426938439130822189073),(94,1058472368820052110),(95,123160269013145),(96,70428083376767420421308561),(98,65289373713508319360090246),(103,2028471242300489109506482273075206),(105,127242468005662085500534803),(106,7969948301930314014856),(107,1116991675178483841),(109,132507124932783),(115,235851083235354),(116,1040455770481967273),(117,7969952794534355296392),(119,8781492447333552603182),(120,1121523315305406631),(121,32438411853838),(124,67706708906953357392609312),(125,589330491578065396123341004968),(134,16624464202816157068238862),(135,968367938397724810),(136,75264524642111064458494120),(138,12214255643),(139,6641602578039987363855),(140,16107184156),(142,136901748514982),(143,136903627759817),(144,8818512056613516525702),(146,27808503899874864528572441),(148,131951596797985),(149,137454725873839),(150,1013428126208950296),(152,8781708621766812360719),(153,15704342621),(154,16624501118824501647450129),(156,63779258589281),(157,9150666047630171045977),(164,10200768536),(167,14362787926),(171,15089733922307694616582),(176,1126025263718957224),(177,16174653600),(178,1026944424327389391),(180,316942876781513336416477904925),(182,1085496718383653069),(184,136351925149754),(185,1080977167783157775),(188,8892357563211104788655),(202,53332488683552),(203,123155504037921),(205,68917073743773313178738833),(209,8855157802246981025873),(214,91819019944070),(215,94018043199622),(216,1012721392766761445256486690830),(217,124804368777350),(219,14905419600110310195234),(220,95117554827398),(221,99515601338502),(228,194620672491619),(231,2089335797133173826439968242941962),(237,10847144907794660253702),(238,927844339119620174),(239,589321724873593301603923918982),(241,5801351034986359328315544640364566),(242,7464521016092432781081596798967856),(243,41210956519377665922304170012649906384),(246,1396207697665646614),(247,819750800968704134),(248,26297162157928486757777430),(249,1035927981128999046),(250,1035927981531652230),(252,1612345298024603689),(254,7302553858654636807934968194465862),(255,10588822941716588077070),(258,1058472919314079913),(259,98967590600732),(261,8154433755417255608473),(263,136355549880457),(264,122407908650548009959440401),(268,1035927976699158551),(272,10994520702001000833034),(273,10994736881380184383498),(275,72846562326920966230974664),(276,1753174),(278,3394561240968422703118),(281,1616840100485316630),(283,136348099371035),(284,4827792911128909064962135377150123),(285,1053937981860438154),(286,229258577018962),(291,13651707586423332159504),(292,1026919682966642856),(297,1058470170803527855),(302,130845172359183),(308,8855274878243026100282),(310,39881505337821465389931389586980069390),(311,103371644007166285533864018),(313,15704342555),(323,127005875372078),(326,8781708621217057087630),(334,1085496717980688557),(339,1121528812259319953),(341,1585320401054203933),(343,70375254450201),(345,8276094666766854454064430677770272),(346,68917073721255861844885649),(349,11289668611578937106450),(350,11744845857),(351,8121098347),(353,9261351021170822717648),(354,100067639189650),(355,136905372737697),(360,9187564043226448634056),(361,16443408564),(362,3394570237171286122522),(374,16644874337),(375,16174669984),(376,66524413354013),(377,616566985831266863640556929184),(378,1049465171041722536),(379,8855491097758611922998),(386,3394592761217005363222),(391,104580717400733504317603866),(393,14315123814493904764994),(410,70730425516612727025139738),(411,8523409191281412472856),(416,131956496654414),(420,265742617134972950),(421,128652524994593),(427,12027664488512367419398),(428,12027736546106405347334),(429,14462706768234112671750),(430,1396163716932059174),(431,235857726668814),(434,8523395679932774531207),(436,132506856513705),(438,576493191587774490),(443,1026919682631073959),(445,596758131850855834397678362793),(446,414376247842521110),(448,16174546990),(449,16711819465),(450,1121528813870391449),(452,74961998034796980729086112),(453,14362001441),(460,45083667963929),(461,188030850195478),(463,9150666051479267893455),(464,8670969627573507973259),(465,571996610686293628677744156698),(468,2596413379569350503910120593047566),(469,1004399485336018959),(470,8539466439748039542110470267093014),(471,208922242588779),(473,589329282504856493531709431974),(475,70376529518642),(478,62266394973584953698418714),(479,8781650099712950902919),(480,190229874589774),(481,1085494518890619049),(482,10552551042684373557262),(483,32439284244505),(485,75263934305761714184126609),(487,1013430876934242385),(488,104584702257689168430972947),(493,67103352950441144355512523),(496,8855491110950603710496),(498,596756014607177867081553363110),(501,174241521548910757381289440600334453063686),(502,136353267327054),(503,936862535504150670),(504,1585329197751664657),(511,856684733725530249477381898246),(512,1085494515534741673),(517,12322933991431280402446),(518,265739867751890958),(520,71939498793112199188775054),(521,75566719235055617733378182),(522,932356183070220359),(523,199027308986435),(526,1085492868750647503),(527,1026937277300465809),(529,5050916749743495842775906939207887),(530,3547423),(534,1058472920924774575),(536,70730646913570407484874766),(537,1771099123350495215630),(540,71939757236698009402744971),(541,53332488618016),(543,1080987070167130256),(545,247614305056154502556540813318),(550,70730351734178520023523470),(551,589329282578602936880413900968),(555,1080962878159519873),(557,14363025559),(561,1288055333897584657),(562,203426093613143),(563,72846377850447738093035690),(564,124523639479311455545344020),(568,7785422279210133422183),(570,1071984815761375278),(573,1040428282691068039),(577,8191286724913870004366),(578,70727473686269166304444432),(580,10552501480542980923424),(584,71939498959767378251604110),(585,1121520013078962204),(587,16643923996),(588,15100928145),(605,123314123386405014953541657),(606,614091106047884545611942690984),(608,9261387053816064991401),(609,1085495068646301872),(610,1026944424864243865),(611,13208332681419566800903),(612,86446497957022803459268662),(613,2434136767347830231678982132613144),(616,1558293301570953227),(621,1026940026482163865),(624,70373710495763),(625,79172018495504),(627,1013431975439179921),(629,1121521666105114777),(631,136351992578168),(632,24830951459),(633,2066283061724913541134),(649,15052993577442286829634),(650,123314123386407213708361757),(651,75264524660127665414242529),(652,8781650092566125043851),(653,927841588460568591),(655,1835229),(656,1085463728873414795),(664,1666390692912095282),(665,12987016787981905428497),(666,75264524655623515695136942),(669,1080966177365295120),(677,39549036082100280704744116900505845782),(687,1917155),(688,1884387),(689,1044962122311000233),(708,63778922963036),(709,1053968769124950074),(710,1053968768856514614),(711,8892330556458291216526),(713,8781690634856765464745),(714,1085498367650955439),(716,1121523314097250473),(717,72846451601409529496297615),(725,299615645683329272013247643682),(726,13282160193960348811304),(727,15053083657681976754216),(729,614091105900292574227858055366),(732,316944992623153177490748727310),(735,66525956890653),(736,1085498366912831664),(737,24832032869),(738,1080992019110232232),(739,1117020816129196200),(740,1117024664621220008),(742,576517383058546767),(744,114860718586808360956682266),(745,14905446625006609326090),(751,72846562340433964538658987),(752,21269798123012238441691365367435345926),(754,128102769434758),(755,8892402628897749573840),(756,1612416773058781282),(758,1630365194696343594),(759,71939277616849043687317702),(762,8855473062466562695215),(766,1000289707918863523600560095266),(770,66528037658653),(771,8781650092016235233422),(774,132506856521903),(775,130307833176236),(776,1004405533187612826),(788,1080987069696835665),(791,8121057377),(795,70372703944730),(799,596756922740564275981603750065),(800,8781650092566124880007),(805,1288059731944095769),(810,14027415695),(814,576519581544865862),(817,1630365194696581199),(818,136903762043084),(819,8486434621845811880075),(820,123155503915032),(821,391845605993062425),(823,124525262923408076350095440),(826,8855256894083166822423),(827,16711876725),(829,16711983320),(832,136904768684149),(840,132507057660064),(844,3247018802579813883926),(845,3473536),(855,508960090113040416),(856,14351864145614343323654),(857,4827792911128909064962134571843755),(858,14499438098204019736582),(859,1058448728514699406),(860,14942159955973048975366),(861,15089733908562725388294),(862,15089887040847405711394),(863,4827785482884358021329360430416040),(864,4827785481070563450026997383807078),(865,594283158614255257109002551466),(866,9187491980683735859360),(867,3547451),(868,576520132106010698),(869,14315123789751604543522),(870,14499591230488700059682),(871,9224453031623000866986),(874,3481873),(876,14647165183078376472610),(878,3449113),(879,3416349),(880,68917073752787110309036239),(881,8781677102616869666977),(882,3383583),(886,673463562802440916150704545799),(887,2351232),(888,14499591248083033849922),(889,3539072),(890,3187015),(891,247605539200129040543652315146),(892,70376529477682),(894,14647165200672710262850),(896,199027308748835),(897,10552501464054668582940),(900,8892384613396708196527),(904,3186995),(905,8892172913427090833569),(906,265742617403506710),(907,16624574905800796888285198),(910,3547447),(911,1558298802887548957),(912,1085496168090656943),(914,25502318689),(916,13208332681418425950255),(917,32439284269070),(918,3318087),(919,2028448957264014187361744988487686),(920,14942313105852063088706),(921,70375925538895),(922,1035908187906162790),(923,1080944184179867760),(924,15052993570294320398402),(925,80273610948636),(927,1116972981198831736),(929,199018853261347),(930,262466865186225991416331452422),(931,3383631),(932,137455128633566),(933,927843781712404495),(934,3481935),(935,3514703),(936,136904567431383),(937,122609439457433),(940,1053922586415644778),(941,11611144337),(943,3449175),(945,3514711),(947,1121520017172930713),(948,3210102802481504583694),(949,1085498367919587497),(950,72544330885527007166808251),(951,39549036084578880866458558207044616214),(952,1010197761372883679792179970073),(953,3514715),(954,596759038323855109586949636256),(955,6510280736),(957,16040910894),(958,123709488226505),(959,70730351734178520023285898),(960,8412728725739174199456),(961,72846562295392469431746720),(963,14020606488586513776718),(964,3449191),(965,508960089508675613),(966,63779258589276),(972,3416427),(973,3481963),(974,75566719235055623102767306),(975,614091106047884545614090428616),(977,614091106047884545614090436808),(978,132507124932816),(979,1835101),(980,6510215200),(981,589328375773589287764990623886),(982,4827790432830462314599321404039310),(983,53332219789341),(984,287233222569890881542723854378),(985,3449203),(986,596754201993319784273983955086),(987,53881573171250),(988,40047780603588694697486276202069287055),(990,1288061930967343126),(991,3449209),(992,8302034751047790600395),(993,4722758341122505392198),(994,4722848424660461813839),(996,123314123386405015691821122),(997,8412728729587464896665),(998,72846414644858892733243558),(1000,1058448728514576435),(1001,72846525437937515333279914),(1002,72543149920053637432442968),(1003,9187559539076595646664),(1004,9187491976283474370689),(1005,3440768),(1006,1058448728581857422),(1007,1288072927291588630),(1008,7600743172038122463310),(1012,1540287703248658454),(1013,16711835794),(1016,1504261104716005390),(1028,810742502202212376),(1034,1288072925815160849),(1043,1711434381069099035),(1044,75264044999739704304345295),(1058,15033565217),(1060,819735405792378934),(1062,837749804301860922),(1063,136905372844201),(1066,8121057372),(1067,963869287847886934),(1068,4564091871487261640088991546081414),(1069,1008886590141939808),(1071,1026919683100868776),(1073,9187505493132019638479),(1075,1288072926284922897),(1077,8523368657784717566090),(1079,1071953479747289134),(1080,995414275643351176),(1081,6510280733),(1083,16711917784),(1084,53331682918429),(1085,972877036053012630),(1086,1558296054108479517),(1087,69521536658088626178605256),(1089,1080980472493310064),(1090,12618036865013211848759),(1160,71939720343209862184943754),(1161,1360149213027319825),(1163,2941231),(1165,1666398389762056242),(1166,1040450275608486038),(1167,157234122457110),(1168,8670969627573977489550),(1169,123157785346075),(1170,9150639005139001679915),(1171,16644964481),(1174,3383424),(1176,8120893496),(1177,589328375662908828270603133070),(1178,614090802635468669987398058016),(1179,576514084523606048),(1180,963853889651286044),(1181,3481959),(1182,576519583088295974),(1183,11745362065),(1185,614090803816416130059610947782),(1186,8781623074816718921863),(1187,414376249654509590),(1188,16644833308),(1190,576522881690370096),(1191,1058448728514674830),(1192,11142297321521979711530),(1194,111834788980406327463247922),(1195,131948912320605),(1196,3506304),(1197,1734183115005916004366),(1198,1288077326143643680),(1200,4722848400468722704410),(1203,11142315338119512449038),(1204,1040449725382910154),(1205,8120967197),(1207,4722830383870988599310),(1209,1288082823433101326),(1210,8892402629997261234383),(1211,8523422700980246069390),(1212,136904768675993),(1213,116009685147786),(1214,1085491219751624864),(1215,188022327394326),(1216,8781650092015765012561),(1217,3514721),(1218,2744448),(1219,4722830401465389539342),(1220,14832279698),(1221,16174620832),(1222,8892344075504450085024),(1223,255041945181199821217651351566),(1224,3449143),(1226,3383643),(1227,194069976989770),(1229,3416379),(1233,136903694557344),(1234,1076474122610204806),(1235,3481903),(1239,1013428126947156118),(1240,1310769),(1241,9187559539076260069576),(1242,1080992568462647392),(1244,3547439),(1245,2089306092920087690501150726103057),(1248,9150593984536427307062),(1249,3416445),(1250,3514655),(1251,136905573982361),(1252,72544220164528519331299500),(1254,14315123807345938333762),(1255,137454927225047),(1256,132506923548859),(1257,75566571647587285265105034),(1258,8781708627814328426662),(1259,1062978718233223343),(1260,137453853335727),(1261,2176963526167573512214),(1262,172627285434394),(1263,137454457462991),(1264,3039519),(1265,3416411),(1267,414379550068752410),(1268,1013431976446206097),(1269,71939277589827445923061902),(1270,576490992228941846),(1271,13208332673172088709158),(1272,190221686333466),(1275,16644833409),(1277,131951596937240),(1278,136904768757975),(1279,8302034751047790174353),(1280,589326561757607511420547760262),(1283,1071983720276607150),(1284,3247018808625516978190),(1285,75566497644411818020651146),(1286,8892357587952868188320),(1287,13208413754460270542886),(1288,1053968771675086944),(1289,15033171995),(1290,8781492448984833335435),(1292,1771099121151471960078),(1294,999917329071677587),(1295,74962293218737005958398120),(1297,126450682781723),(1299,70370891841550),(1300,2040037),(1301,1085494517749383337),(1302,1085498366644265136),(1304,1126030764498567341),(1305,131957301846188),(1307,522465389490659354),(1309,1085498363892047977),(1312,157233853997081),(1313,3122240455364105195389349438561857214248787978),(1315,2170465435547780508135207559380998),(1316,3416435),(1317,1288165845084864632),(1321,172627285434410),(1322,71939720181062681064751242),(1323,130853629173902),(1324,1523881),(1325,9150639005139001606187),(1326,71032878404550149388493005),(1328,1711431637323751453),(1329,1288061931168702478),(1330,9224444022773874122891),(1334,1666385743700254775),(1335,932341341543014542),(1336,131955220815950),(1339,208914793455708),(1340,1121520017039089872),(1342,69521425950599287017750662),(1344,1558374127755821138),(1345,1040449725315760270),(1346,594280738806801738289658585130),(1347,1026942225639629000),(1349,1026944424662982860),(1350,137455128527055),(1351,71939498950755776856178823),(1352,1085497267669557417),(1353,1121521666642092236),(1354,157232109068302),(1355,564567761451555793583522513031),(1356,8782902384923779895589596767240214),(1358,14832787602),(1359,8486322008206566809616),(1360,16108069073),(1361,1085491219147604166),(1362,67708074123674889355853998),(1363,1085492869623087313),(1365,16712081577),(1366,1013431976446238880),(1367,1417376),(1368,123709957939360),(1371,819734300642893839),(1372,819750799357165583),(1373,6862837384138193109014),(1374,1288077324331466777),(1375,1085494518957400233),(1376,157785422118938),(1378,1013431976714674321),(1380,70374918864922),(1381,576519582350196815),(1382,6510231626),(1383,129208120230075),(1384,247613398214211335395356065798),(1385,157783878352922),(1386,62129588273200),(1387,9187491980683735875734),(1388,1630365194696540234),(1389,1121528813870252208),(1391,1026944424662892697),(1392,1085498363892015185),(1395,891425031574052344718489354278),(1396,549710667369743574252695142414),(1398,1126032413095026863),(1399,1049465169229701254),(1401,190222021771290),(1403,38689205310397982976507930),(1404,576504186167099418),(1407,13577312604388730871887),(1408,98967925956720),(1409,12987052816778052313120),(1410,11342708881),(1413,3408000),(1416,972865490711117847),(1417,123159127793742),(1418,10551893424772149936153),(1419,70376529690716),(1420,75566645443575728637034669),(1421,576509136654090295),(1424,576491542320398358),(1425,999917878962176135),(1426,69521425977624183921295560),(1427,8781650092566125297799),(1429,69521425955105635693084872),(1430,1504246261309030447),(1431,136905574064343),(1433,8855473083357954695207),(1435,1288077325875019802),(1437,1058448728716075162),(1439,999917878961684563),(1440,13208413754460270772294),(1441,16174547089),(1442,123709823770769),(1444,136904701575337),(1445,932341341542989959),(1446,71939646596776410226499790),(1448,12987084341975443939360),(1449,581901340111485295569820836040),(1453,16107962497),(1454,2068998919981883390543564107759622),(1455,136351656615990),(1456,7785554027),(1459,1013431976244936864),(1460,1823994135250690054),(1462,1040450275608510671),(1463,1121528814205984976),(1464,9187564047075007398060),(1465,1288072926284955665),(1466,71939646596776408078729384),(1468,1126002723327918234),(1469,9187519002281500024982),(1470,1288077325875019805),(1473,819754099772031030),(1476,1085498366040080557),(1477,71939720343210412343918790),(1478,71939572589096243238879400),(1479,203417772114002),(1480,23220338717),(1482,136353267228750),(1486,391851652233216014),(1488,1071953479747092526),(1489,157239759601690),(1490,190225914150986),(1492,1121520017173315744),(1498,8892344075504718569632),(1499,65289705795437891270377617),(1500,70370891874326),(1501,1044962122311327951),(1505,3394597274164025049110),(1507,137454725947614),(1509,69520872399639044158505094),(1510,11879653422),(1511,576524529481244701),(1513,991324),(1514,118761685901513),(1515,999917878961135639),(1517,100953940049993599566864398),(1519,14021083914122245398557),(1520,8781546491630270398599),(1521,157242645282838),(1522,10201341985),(1523,14020102020550821240924),(1524,137454725898447),(1525,70374918905882),(1526,1080962878159519856),(1527,1121530462735163553),(1528,16712106073),(1529,16711999657),(1530,8892402629447505019053),(1531,616566986126437265374952415402),(1534,837768498281513018),(1535,9187564043226247192752),(1536,1121520017173315792),(1537,589328980125800619537413562570),(1538,2028456387322359833842423351623686),(1539,247614305093061503154592694290),(1540,190769227251741),(1541,70370891898894),(1544,116010692018355),(1545,576504185160417297),(1546,12618036865563303231567),(1547,1080993118353318063),(1548,1771099123350495215633),(1553,190221686292539),(1555,132506789224608),(1557,62129588469840),(1559,999917878962192582),(1561,136903694917813),(1562,1085498367919333552),(1563,8302034753246746378385),(1565,1504253408134668358),(1566,222108463186019),(1567,1711434386438447196),(1569,1504313881341321230),(1570,74962256325246109491724454),(1571,13577348635934797389872),(1572,12215279762),(1573,9224214310052061986962),(1575,72846193360510996046315680),(1577,1121521666105204940),(1581,136905372664009),(1585,136903694885065),(1586,70376529608786),(1587,247613398214211335395356139526),(1588,1612416766616059942),(1589,108208048433055081739894822),(1590,2007252),(1591,3210102802479558344718),(1593,75264524664632913906360496),(1594,136905372663977),(1595,235851150450710),(1596,203416228257845),(1597,103375185313602399407554632),(1598,1288072928097067030),(1600,247614002861602096447494873094),(1601,13208413748962376736809),(1602,1288077325875019790),(1605,819750800968704143),(1606,113256207982670),(1607,8855509141299683352746),(1608,8892402628897749467339),(1610,132507124760749),(1612,132506990731433),(1613,414371851607916558),(1614,1026942225236975816),(1615,13208332681419164295238),(1616,8523373161384344993938),(1618,1040449725315375251),(1619,950369),(1620,441401147832811542),(1622,188022394642454),(1623,188022394642502),(1624,8892393606851329269912),(1626,1040428282691272873),(1627,102816552386614),(1628,1504311682318065711),(1629,157232310493198),(1631,391845606865551386),(1633,1117021358502240355),(1635,8191327264457341853834),(1637,98416425255046),(1638,9224214310052397531275),(1640,8781438389294415822982),(1642,3947868970543292301326),(1643,1040455773166624934),(1644,69823804979453883109982342),(1646,8892344075503443116185),(1647,8855274904080005603375),(1648,1666395639640449079),(1649,129207516127419),(1650,1876088),(1651,8781713157805858963626),(1652,576487143736950822),(1654,29922832695026112912244742),(1655,1288118013711278135),(1656,1071983720074961031),(1659,8486511180284925698087),(1660,8892384607900492439694),(1663,14942159963120948363279),(1665,616563056637872164010139967648),(1666,1049465171377447046),(1669,25502359644),(1670,1085495068377850032),(1671,113259361722383),(1672,391853853202710557),(1673,12322888959833724805134),(1674,1071950180943773742),(1675,576504186167099414),(1676,1540279456911474743),(1682,16107044891),(1683,163425616307353245215308726278),(1684,1026919682966675591),(1686,2109625644049796111800782264066073),(1687,842269349062525062),(1688,71939498793112749145948328),(1690,1085464278964977830),(1691,8892402628897749205164),(1692,1130506322619785382),(1694,1932103070188691482),(1697,71939609680763667063554182),(1698,991261),(1699,190222692925451),(1701,1080977166776803345),(1702,1582191371073917348503010435743750),(1703,10201727009),(1706,1130531065322496166),(1707,123157785321530),(1709,25502359581),(1711,1504261104783187982),(1712,8670987641421523443850),(1713,8744783635362990448843),(1715,522465389490659357),(1716,1013431976446296224),(1720,369335855334293518),(1721,1026923531257372819),(1725,8781690636508918890702),(1726,1810633),(1728,72846340763301508094984358),(1729,1026944424327389329),(1731,190769227251738),(1732,75566645439072129009721550),(1735,15100936337),(1737,12987016787981905813536),(1739,1121528814205984944),(1740,576504738070741006),(1741,576519581544865806),(1742,1071953480082866191),(1745,231453774987314),(1746,576520133112619050),(1747,1558304301116940314),(1750,1932092074401251350),(1751,72846193360510996045889689),(1752,1076488417939357864),(1754,1117024664621293736),(1756,74962256293718160435437736),(1757,1117015867252736089),(1758,11745435808),(1759,1080981022584717456),(1760,190221350682650),(1761,16644833376),(1762,238053864243226),(1764,70428415494743934782554318),(1766,16443400338),(1770,1085491219280551951),(1772,1071984816164249742),(1773,9187564047075141615785),(1776,1085467577835462710),(1777,8855364996965891448886),(1779,927841582420713487),(1781,11342651537),(1782,1002761658176755697778466242579),(1783,1612347497450889254),(1791,13208337187767973437478),(1792,1071953480081793039),(1793,114912791191690),(1796,1126030764498788558),(1798,8486466127797655748697),(1804,1080917243124654159),(1808,208914793455645),(1811,619041959436878880846095171756),(1817,16712007861),(1821,9150639029324163661929),(1822,8781677098768713244814),(1827,1630361895557521450),(1832,8781677102616936833192),(1838,1116991675178483829),(1839,124806650757288),(1840,8412557571359201657000),(1843,16443400372),(1844,606661047665331078635353391284),(1846,190229135458330),(1849,137454054662319),(1850,137454457438383),(1851,15089733908563463725062),(1852,123615100178949695544115210),(1857,1540297598852866070),(1867,127005875388591),(1871,127005338452137),(1874,1013431976445943961),(1875,1058472918575866025),(1876,15100936345),(1877,576504187979350030),(1878,1053941280395296874),(1879,70372703862798),(1880,1026919682631098536),(1881,927840490828922958),(1882,26296313540144352123371545),(1883,72846340961487379959759016),(1884,75264524642109965081100456),(1885,589328978649876424612765589638),(1886,16175194158),(1887,117657945169943),(1888,8633913996085943459883),(1890,1008905284121591904),(1894,1523739),(1896,117659959230487),(1897,100953939941889616323723278),(1899,810742502202146832),(1900,1035926881885814886),(1903,9150620988537844391975),(1904,132506722099345),(1906,1504245711217672239),(1907,1396163716999208998),(1908,1288061932712206361),(1911,1008919572671488015),(1912,2914801762269296590870),(1914,1085497268340654256),(1916,16711065689),(1921,1288055334098911249),(1929,1914089222441812010),(1930,1585329197751205905),(1934,136905574195431),(1935,136905574064281),(1937,62129588461610),(1938,8892402629996791070865),(1941,1013428677307007121),(1946,137455128527023),(1951,265735469504053262),(1957,14351864157160289263626),(1959,75264524628598619127906464),(1961,8412728729588269785233),(1962,70372704051226),(1966,229252134264858),(1967,157783878459418),(1968,1288059732145324039),(1971,70370489188366),(1973,16174489745),(1979,70372703862806),(1982,576519582752784426),(1983,576519583088328746),(1985,1010267275345448851108805279782),(1987,673463562581079987266189926414),(1994,15052993575242659594306),(1995,8781582520977380917383),(1998,75264229273503114548084790),(1999,188022327369750),(2000,1071953479478657070),(2002,616566986126243607292373459113),(2003,188031051685910),(2005,108202661326189092844003375),(2007,130853494702126),(2008,136905372786861),(2012,23220379677),(2022,1288055334098878481),(2025,106390195037559124419862560),(2029,1288072927291637782),(2030,4280036465758135623694),(2031,10551929466763308433433),(2035,1080943082922696719),(2036,4722830383871055749134),(2046,7626800101776549144912080545464376),(2051,8412719703144877359272),(2063,619041959436878883045118427308),(2066,70376529633372),(2067,576514083785015322),(2072,102266795638811),(2073,9187564041576375812300),(2076,166029410197518),(2080,1288082823701569558),(2081,108202698242195238399959087),(2082,1080992567254687822),(2083,16711876789),(2086,10552375358860546015254),(2087,1666385744035799095),(2088,594245071879327059109264850984),(2089,1085498367785369776),(2090,576519580135383087),(2091,8707921672963121168558),(2092,70376865153106),(2095,102261091418145),(2096,13208350699117684908079),(2098,1630361895893065770),(2102,1558374127756558390),(2104,8855491099955487432747),(2108,157242645282830),(2109,1058468521804521640)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2500260 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x239c346c4e910ed 0x30cc75646ab8d52 0x1a84031884f154e 0x1aac50685530ab2) (w 0x239c16384e912fa 0x31ba031c8f30d52 0x112c1a7815b010e 0x149c0a788cd1da2)) (q (w 0x1aa447380110a4a 0x276c080814e8d57 0x20f4558815105e6 0x23f40ea86ab1e9e) (w 0x157c0318535103e 0x226412b82c7056e 0x1aa447388f30022 0x22b449280639206))) (q (q (w 0xc8c75642f384ae 0x2414163898b064a 0x239c48182f30d4a 0x2292179c6a70d52) (w 0xbcc10e86ab8d52 0x1b5e225814e8d5b 0x1c360e381c101ad 0xcac3e7c2a50155)) (q (w 0x202e26a87e3924e 0xb0c2ce844b1a59 0x1d7411e8a988587 0xb0c2258cad0eca) (w 0x3b6408081d50aba 0x262c6f08b6f1012 0x8f613f85030022 0xf82161cc6d0cf9)))) (q (q (q (w 0x200408c88210322 0x1f8c23982c29067 0x183c11e8457041a 0x129c179832b155e) (w 0x13a42a48011029e 0x8f6191880b0fc6 0xb0e53883411a05 0x226c400807d04d9)) (q (w 0x53c35381a30792 0x1d1c6af426d8022 0x1474223846888e7 0x291c097803920a2) (w 0x85c36986ed0152 0x64403e88bf11ea 0x200403e8472825f 0x290c17c812e888f))) (q (q (w 0x19d41d384470db6 0x226c41081a31002 0x1a9c44188f5117e 0xa8c161867d0cb2) (w 0x4640e081f7041a 0x14b410f81a708ae 0x9fc008814f094e 0x4be26f84e509d2)) (q (w 0x26ec75985271769 0x202476b85351db2 0x262c0228de11cbe 0xbcc12b84e9025e) (w 0x53c11e8323094e 0x9fc55780111016 0xa9406b412f8656 0xcac557812f124e))))) (q (q (q (q (w 0xf3c4c7412f8646 0x3b5c76c807d10ee 0x11413f8323196e 0x77419280110656) (w 0x262c055855f0a6a 0x25f419282570022 0xb4443f41dd825e 0xda443f423d8cf6)) (q (w 0x154c4c6823d0156 0x25f40ee814f0a4a 0x2ea20eec12f0022 0x249c008814f0a4a) (w 0x268c19284568587 0x2002168c9270646 0xac452343cf8d4e 0x7340e984478572))) (q (q (w 0x226a234c2e905ce 0xb42239c0110d4e 0x25f2097c12f03ba 0x3eac65688a1094e) (w 0x1c6438d893b0ec6 0xd5400f878e83bb 0x1fbc03a8035098e 0xbf415c8045148e)) (q (w 0x77417482eb05f2 0x87444f88a70202 0xfe44c7401f83aa 0x1fbc450855900fa) (w 0x3dac13f897d10ee 0x7c407832b09d2 0x7e10e88ab02e2 0x28344c68a8d0479)))) (q (q (q (w 0x7c0a7852509aa 0x157c34485350b16 0x22a40b886a7115e 0x95c008812f1d82) (w 0x3b1200fc2f3043a 0x1d619180458d52 0x2d6c097c3251316 0x11a200fc01f0d5a)) (q (w 0x7760bf86e91322 0x37b211ec6a711e9 0x2a40db8a470072 0x69c410806705f2) (w 0x3f409640a9842e 0x418447f42d19da2 0x1a0c5a4859d0d4e 0x1e2423982f309aa))) (q (q (w 0x1e40c1817f0dd2 0x131e00f819f079e 0x1e5c2a4c55d15cd 0x23fc17482f90d7a) (w 0x2d2435388211666 0x8f43368217034e 0x1ba43c4899103ee 0xb441e7807902fe)) (q (w 0xc8c192845708e6 0xbcc0c1819d033e 0x19ee008801f16b6 0x291c1a6844520a1) (w 0x2a21a6c21701a2 0xd3417581d304b2 0x69c410803705f2 0x34641d386a7042e)))))) (q (q (q (q (q (w 0x19ec2538a93091a 0x1b54263814f0736 0x1bac36e89910ebe 0x7dc168817f0dd2) (w 0xc9419184570382 0x124c1e7823d00f2 0x60c179801108e6 0x2d6c0cf819d0a5a)) (q (w 0x1cc201bc927003e 0x1ac23082111f0e 0x51c069816b02de 0xbe40db8a4701ca) (w 0x1ba410b81a709e6 0x1b7c50c81d3039a 0x5fc37586d50dce 0x11a2035c07901fa))) (q (q (w 0x1ba44c8806b05ba 0x3f403c817f1432 0x203c41687ef19be 0x1ab4838819d033e) (w 0xdc76088a7113e 0x60c179821d0022 0xc040ee4037803e 0x203c3f78a5b00f2)) (q (w 0x1ab40ce819f058e 0x87412b88a7113e 0xdc00f818305e6 0x264423482f280d7) (w 0x60c03c817f0dd2 0x152448040a9803e 0x2aa069c0111dbe 0x1e2431380d306d2)))) (q (q (q (w 0x60c03c817f0dd2 0xdc0358301003e 0x85c17c86bd0f2e 0x69c05482fd05e6) (w 0x34e35488e48153 0x7c05482c70341 0x28609180a1006e 0x2a616386a9116d)) (q (w 0x7c05486a51181 0x1aa447040a9806e 0x1a9447c82c701cb 0x7c05480370142) (w 0x1e4c16586cc8143 0x33dc0fc8ae705d6 0x157c29a88e51422 0x69c12b801108d2))) (q (q (w 0x264431382f3042e 0xb1c072866d0f12 0x51e3548037003e 0x6740b5c6a51045) (w 0x674096416f93ee 0x2840a3816e825b 0x1e40bf86e90152 0x112050c01f0306)) (q (w 0xda478e80a985b2 0xc944fb81d501a6 0x157c29a4147806e 0x7764fb81a18022) (w 0x2c4a108c6a90fed 0x1c3c30b82891de2 0xa942de86d91a6e 0xb2c191804503ee))))) (q (q (q (q (w 0xc940a382e905d6 0x60c1798217034e 0x28407289f70c4e 0x264400f803700d6) (w 0x844153807481cb 0x1ba47ed8b13064a 0x2840c189f701ca 0x1ae00f803700d6)) (q (w 0x1ac0cf82c7014d 0x1ae01b801f0142 0xb1c050c6a51139 0x1aa444840e58022) (w 0x39600880e5028f 0x128c32c847101a5 0x271c0ee859d093e 0x205c05f897909ba))) (q (q (w 0x4b40eec9f70d52 0x42c0a780fd01ea 0x7c01b80e500d6 0x4b6008825705e6) (w 0x4b4356819d101d 0xdc072806b01fa 0x7e179821d003e 0x239a01bc32500e9)) (q (w 0x245c830406b8d52 0x440a3407592a2 0x306407e80a081cb 0x60c163816f014e) (w 0x1a9c094412d8022 0x7de07e805a828f 0x337a05dc1870175 0x3b42144c433081a)))) (q (q (q (w 0x124c14480fd00b6 0x440c1819d033e 0x3ca144c473124e 0x1a9c47f40f3830e) (w 0xbce03c83ce85bb 0x28217cc2c70655 0x95402240a18022 0x84415482a700ca)) (q (w 0x27dc04380791626 0x7760ee814e80cb 0x256a17ec6a91069 0x34c0ea806500da) (w 0x95c00f89f70342 0xd36072866901fa 0xbf40a58ad31dd1 0xe6e07283230d56))) (q (q (w 0xd3600f8669069a 0x84435580bb05f9 0x9fc19482a9025e 0x53c0a58cbe825f) (w 0xb6435589c705fa 0xd340ea80110646 0x27dc07281a101a6 0x3d40ee43a784ae)) (q (w 0xcac0c1895b190a 0x194133870b138a 0xd34091812f074e 0x3940d080d303aa) (w 0x95c008806b13ee 0x1e40864065803e 0x5bc05080a703aa 0x1941958183058e))))))) (q (q (q (q (q (q (w 0x266c529406b803e 0x4be3528900821b 0x14d20d0c0ab06d2 0xb1c4c58ed91cbe) (w 0x4419283230342 0xbe617c806483bb 0xd3629384270ee9 0x1e40a580fd1e7d)) (q (w 0x1a94195816f1082 0x5c405380a1003e 0x19403581dd05f2 0x1e4079406b84ae) (w 0x1946c7806a81e7 0xbe629286c480d7 0xe9e30b842707e5 0x9fc45580bb1075))) (q (q (w 0x157c29a801f00d6 0xc8c206c2570022 0x2a7c14f82a51db2 0x95c008855f0a6a) (w 0x20aa222c06b0552 0x378419188890176 0x9fc54f844503aa 0x14d400f806b0552)) (q (w 0x111612b80110abe 0xe541a28aa31119 0x16342ed8583071e 0x11860088899112e) (w 0x3ab403183231159 0xc8c7238eb280c7 0x2ff434587b088d3 0xd1455184691c66)))) (q (q (q (w 0x175c2c1859d071e 0x1e642ae80750bb6 0x98438387890e0a 0x1ff40ee840c80eb) (w 0x1e24230806300ea 0x98438287070f32 0x442af8535088a 0xa7c152862704ae)) (q (w 0x1ac154806504fe 0x1a944824063803e 0x18c3e7806a80eb 0xe242f3855483bb) (w 0x9862938617084e 0x1e64130906507d9 0xa9409789510e0a 0x7c032827f025a))) (q (q (w 0x1d403582a90142 0x8dc6d3426180c6 0x42c0c0440d8a06 0x28340a780a102b6) (w 0x1c2c4f189c5081a 0x4403e82630e0a 0x1c3400f827f025a 0x1ac15480a7053e)) (q (w 0x18c0ee817100ea 0x1c466a440d80ca 0x25f42aa8933046e 0x10341f68527084e) (w 0x7740b882610c2a 0x4b4031870d00ea 0x1ac13f82a9053e 0x5ea031c01f00ca))))) (q (q (q (q (w 0x1ae07e80659ebe 0x298c096c6a7115d 0x240a0eec1830232 0x18ac0d142618d4e) (w 0x7720d1c3d50bb2 0x256c38582d1138a 0x11cc00f801104ce 0x776031818316b6)) (q (w 0x75416e89df1065 0x18c34e8b5b08e6 0x2c1422b440d8d4e 0x2d6c0cf83250646) (w 0x1d3c1ca81a2888b 0x98c382870b0f32 0x984354801f04fe 0x67c34e89df14e2))) (q (q (w 0x9820d1c06316b6 0x68c1954461872a 0x75416e840d033e 0x68e0318b5b08e6) (w 0x1354768814702fd 0x2d6c49386a10aae 0x99c38589c50022 0x18c0d181dd003e)) (q (w 0x443538674828f 0x29c423083d4881b 0xfe45ad892710c6 0x11a63508ba888c3) (w 0x2d6c4938a2908c2 0x1c2c3a781dd028e 0x18c00f81a304ce 0x6742748468828f)))) (q (q (q (w 0x18c4938b5b028e 0xadc0a8882a828f 0x68e008830d0612 0x98c54f82851665) (w 0x18c493446184ce 0x18c15182f288d3 0x67c1794471828e 0x51c03184710656)) (q (w 0x19fc2728db088e3 0x21c16c8e3314e2 0x11a40a3806308ae 0x67c3ad446988e2) (w 0x51c031846905e6 0x1aa0a3c06316b6 0x1eac5a2406b82b6 0x3cc66f44698852))) (q (q (w 0x7c14482e31832 0x4641e7818308e6 0x6740cf82f303ba 0x2c2079c06316b6) (w 0x349435f85110dae 0xa142af8bf307c2 0x281c07982d11832 0xbcc0ee81d505ba)) (q (w 0x6740cf83cf0232 0x7c12b80110306 0x2d6c2398927028e 0x3ce19580b180c6) (w 0x1c4043846914e1 0x52c05d83cf19aa 0x9845ad8147003e 0x3cc13f80b100c6)))))) (q (q (q (q (q (w 0x42c27482c28177 0x61c09a84331042 0x22bc22283cf05e6 0x7c35388f70176) (w 0x18c5ad8473124e 0x464079827f0162 0x71422b401f80c6 0x7c2031c1c70382)) (q (w 0x754080834f0896 0x13f2058c011029e 0x140c41d8a231812 0x2ee477844b1e9e) (w 0x1dcc281887d1061 0x232438d844b1e9e 0x2ec0ea80b105d6 0x53c34f8101056e))) (q (q (w 0x49c09240b18022 0x20ac0a8830513ce 0x225c7a7834f0a06 0x1a7c0588895111a) (w 0x20b2058c011029e 0x2c4444844b0732 0x440a7801f0d0e 0x16c450385168163)) (q (w 0x7c34e82570022 0x29743d28a928177 0x7c058842712fa 0x2c605d869d0d3e) (w 0x25f44c68b250aa5 0x1a7c05d80b109aa 0x2ee26a8ba88163 0x1b1c18581510231)))) (q (q (q (w 0x11cc15b8cad0eca 0x53c2068ba9094e 0x1a1c058812d0176 0x2c600f80110d3e) (w 0x57410a86b90159 0xc2467081d302be 0x1b1c52482eb0616 0x1d740d583330e3a)) (q (w 0x1a646568ca90eca 0x19dc51b40ad856e 0x11cc05684a702b6 0x318c43f40bb881a) (w 0x2f1c2a9855717d2 0x410a079c52509aa 0x29c2092c34f0466 0x7c2ce812517d2))) (q (q (w 0x3cc0a7868308e6 0x9b2092c011003e 0x29c4195827f088a 0x49426f84e516a6) (w 0x112c206852d05ba 0x7c03180f3029e 0x2fcc83d41258022 0x7c0928acf13be)) (q (w 0x3cc0a780bb025a 0x2ee058801f0022 0x3ce3a4853d10ed 0x49614f860b18e5) (w 0x38cc2d8863b203d 0x494023832b0646 0x7c30982570a4e 0x3cc7a741259316))))) (q (q (q (q (w 0x1e942138e0881e7 0x2ec309812501e6 0xb52058c01f0162 0x140c407880502a2) (w 0x20340798f4f0d0e 0x16c0a7881b0896 0x1a7c09240bb8022 0x27ec058801f0176)) (q (w 0xb1c4fd40b18162 0x5344ee40bb8162 0x266c08c8acf025a 0xbcc07e817f0dce) (w 0xb1c0cf8183003e 0x29c2079c0bb0162 0x14c36783d50c3a 0xadc09682230d0e))) (q (q (w 0x1bfc3cb8ae70ab6 0xba416586d90d7a 0x26443c4874d05d6 0x19c14182810426) (w 0x256c37486eb10d2 0x7540bf86a71432 0xf3c17982dd01fa 0x19e00f85cb047a)) (q (w 0x3cc296866d0176 0x2c40c1819f058e 0x3ce05882c708e6 0xac415c835119d9) (w 0x3f743b48651072e 0x11c11f844b1b82 0x19642db83431866 0x149c0c18bef0d06)))) (q (q (q (w 0x15145a4806308e6 0x29244f18119029a 0xb1c1a083c50dce 0x4d60088525029e) (w 0x51e19e81c305a5 0x51c0aec2d908ad 0x2d240ff8bef026a 0x11cc1798067078a)) (q (w 0x14941a08545029e 0x67c16380bb01e6 0x4433680b10306 0x2102033c52d003e) (w 0x1d7c2258e831722 0xf1437386e913c6 0x1494768814f02de 0x149c1f680870022))) (q (q (w 0x9fc57040b180ce 0x24ec1328d132086 0x1d943b089b90e9a 0xf0c49340bb83aa) (w 0x19c05081d5025e 0x4d655780d681e7 0x5c4053818b0e55 0x4d419583230552)) (q (w 0x21c050892701e6 0x5ac058852707da 0x62c05340f380ce 0xcac13f82a91de2) (w 0xfb4058816b01e6 0x14942938ed1124e 0x3c92058c0670022 0x10dc3c140f38552)))))))) (q (q (q (q (q (q (q (w 0x18ec3c141358552 0xf1c420415f8c72 0x19c0b580a100ce 0x7c05889d102e2) (w 0x19c49386a500ce 0x2c60ce8dae80cf 0x11c19180ad02e1 0x19c0ce84a702c6)) (q (w 0x42c4938c99003e 0x27840c040ad8142 0x5be085815b209e 0x156c0b7907b02e1) (w 0x1a7c05685591b12 0xfb40a7807d0162 0x28400884c5141a 0x184c07980a71932))) (q (q (w 0x7c4938067033a 0x135c5918858815b 0x1104225814f0a4a 0x2774393877309fa) (w 0x28400882d7046e 0x2ac0b8861301e6 0x7c493819d1932 0x35c03380ad0a06)) (q (w 0x53a0c5c9271932 0x16143d9849d209e 0x27742f887230ab6 0x1f4116838f0496) (w 0x2a9c1f6846d046e 0x17041fc84270a7e 0x62c14f8ef50c86 0x28400880ad0a06)))) (q (q (q (w 0x7c30980f3014e 0x249c64c80ab02e2 0x62e0e2870c815b 0x57c75285dd1d6d) (w 0x95c0088525178e 0x182456f8613033a 0x19c0c58927015a 0x1a443e541ab803e)) (q (w 0xe8a0eec18b033a 0x5c411b816f0ab6 0x5be22580a10156 0x5bc0f8c2a51d51) (w 0x6ac0a781dd010e 0x2b7c4be83ed0022 0x7c0c580ad0c12 0x2b64938067033a))) (q (q (w 0x4f40a1802310b1 0xd0c0798479033a 0x62c0ee80b115be 0x5b40ce8cdd03e2) (w 0x184c0ce8cdd0b8e 0x249c0f880ad003e 0x56c5ce40b180ce 0xd3c0858171010e)) (q (w 0x28409780ab07da 0x2c42928527029e 0x4449380ad03e2 0x268c0ae40ab80ce) (w 0x13a434f81251e3e 0x19c0ce80ab155e 0x8c4c4813c815b 0x2d41c3803f000a))))) (q (q (q (q (w 0x3a942a9855710e2 0x13a40ce832b015a 0x40ca011c0670156 0x52c1a4403f9866) (w 0x339c1ed8b2a80cf 0xc942b0824b20ae 0x365c77a834308de 0x11414f860b186a)) (q (w 0x95c6298c75007e 0x15d4011801f0c26 0x1aac6b382fc8157 0x16f401f8045064a) (w 0x15d432c802301ca 0xfe00880ab029e 0x2ae309829f17e9 0x8c16c8aab0089))) (q (q (w 0xfe00f803f0156 0x2ac5b882a50151 0x7c309803f0cf2 0x8c054403f8046) (w 0x2ac2de876a8157 0x184c01f8609028e 0x2ae33e803f803e 0xbac15b80370d55)) (q (w 0x75465687650e3a 0x39401f8f1d01a6 0x2ac25380230b7a 0x1a7c01b8e26815b) (w 0x8c00f861304ae 0x1c6c4e28c7c8163 0x3940ea82b705d6 0x1a458940b58046)))) (q (q (q (w 0x24ec2c08345016a 0x1aac15b82eb0e32 0x7542b080b113a2 0x16740728f1d01a6) (w 0x8c05585bd0ae2 0x133c00f8609007e 0x44056814f18a6 0x2ea034c0ab0ae2)) (q (w 0x2c4c60a821100fa 0x2a94211844b1ed6 0x184c008814f09da 0x129c2b880d301ca) (w 0x2ac2dd833d0c12 0x7c01f8f1d04ae 0x3f4334407d8046 0xfc072807d138e))) (q (q (w 0x19a203ec0690046 0x314c275814f0202 0x394008806900fa 0x1a605585710046) (w 0x19fa03ec14b1ebd 0x19a2034c03f00d2 0x13ac0a8814f1d6a 0x4415b867f18a6)) (q (w 0x34c0ea81c5007e 0xbf419286ab01ca 0x92c67383b90046 0x182c77a86131b2e) (w 0x7e034829f003e 0x27dc00f802316b5 0x7dc75f401f8046 0x1354656814e8047)))))) (q (q (q (q (q (w 0x39cc00c403f894e 0x2ae6ec868280d3 0xbaa056c01f015d 0x72c01581df0fa2) (w 0x360426187dd0462 0x26440de86190c1a 0xa6475480230dd2 0x28400f8019124e)) (q (w 0x27dc52c80ad033e 0x1ba43c48dee815f 0x8c403a812f0b3a 0x64008829908ce) (w 0x2bc2da8a59003e 0x15ec3f840b1924e 0x1b9c3cc80b11c8e 0x1c409786eb0e9a))) (q (q (w 0x1d410986191bb2 0xa642da84670462 0x640578011124e 0xfb2058ca59003e) (w 0x82469c80b11ce6 0xa644fb8a59015e 0x2be00f8019124e 0x1c40c1802302fd)) (q (w 0x2a4429387ad02be 0x28400884270986 0xa644fb8ea90c32 0x2bc00f8019124e) (w 0x29c01188668163 0x28419584990306 0x249c14c89f71d52 0xfb4057801f0032)))) (q (q (q (w 0x149c3da40af8162 0x1c403d83ed084e 0x249c14c89f70022 0x25a2058c01f0032) (w 0xd64504814f1ac6 0x15dc0ed86fb0e5a 0x171c0fd8039006a 0x442538a2d026e)) (q (w 0x5ac05786190316 0x32c426184270dba 0x64493829907da 0x1ba44c882e9003e) (w 0x67c05380b102fe 0x60c05089f70046 0x166c3074035815a 0x72c69a80350aa2))) (q (q (w 0x5fc374899105d2 0x8c0cf80a70162 0x2b465881830142 0x130c00884270f5a) (w 0xa644fb85270c32 0xfb400f8019124e 0x21041e388b0806b 0x70c01a83010646)) (q (w 0x35a01ac0a102d6 0x32c401a803984aa 0x64493829907da 0xd605680af003e) (w 0x34d201cc0af0071 0x249c14c80b583da 0x1ba44c8801f0032 0x67c05380b102fe))))) (q (q (q (q (w 0x60c05089f70046 0x43437340bb815a 0x67c05380b102fe 0x60c05089f70046) (w 0x84c05a40d3815a 0xa64191817101a6 0x264400f8019124e 0x29c058817f0dd2)) (q (w 0x2844fb8023033e 0xe601c80ad0306 0x1d341188d5f00e9 0xfe4058817f0dd6) (w 0x186414c80390c8a 0x29c00f8019124e 0x2844fb8023033e 0xd60568183006a))) (q (q (w 0x84c01a80d302e1 0x1ee40d08170806b 0xd469a82790176 0x27dc01c8a1f0aee) (w 0x6449386190532 0x27dc75480af003e 0x7c00c89270532 0xe616c867f006b)) (q (w 0x186401a801117ed 0x8400f80190532 0x7c00c8299006a 0xd403e849280eb) (w 0x643128a71102a 0xf3c2398023003e 0xcac0ce89fb033e 0x1a0a050c07516b6)))) (q (q (q (w 0xc8c26a867f1cd2 0x1894050812d0fb2 0xcac01a80110d42 0x7c00c807516b6) (w 0x2bbc4fe87d88143 0x28413b82790056 0xd400f80190022 0xae03a8b5b0656)) (q (w 0xbac37182b70259 0x1c40bf86e91322 0x32d413b82790396 0x674011802b0c46) (w 0x7c00c832b0306 0x1d4031847316b6 0x115c71980348057 0xac14880750516))) (q (q (w 0x4b2050c01f0032 0x11cc191811900ce 0xac148828b08ae 0x1354768801f0032) (w 0xd403a8b5b09d2 0x115c82381cb0022 0xac14880750516 0x19e01a801f0032)) (q (w 0x1d4145832308ad 0x7c00c802b0522 0x1f603e8a62814f 0x61c23980a7025a) (w 0xac14b83cf0232 0x19c13e807100ea 0x19e00f80190c46 0x17141458e3308ad))))))) (q (q (q (q (q (q (w 0xa4401a8b5b09ca 0x19c00f80190056 0x21dc2ac40a780ea 0x28417a8329015b) (w 0xac1488067014e 0x7c00c807516b6 0x411c124402b806a 0x7c00c832b0522)) (q (w 0x19e0158063006a 0x11cc19183c70259 0x19fc6df8c6c80eb 0x1f644e78a790c4a) (w 0x27ec03a83270632 0x44033819d0926 0xac1258499006a 0x19e00f801916b6))) (q (q (w 0xd42a685411801 0x922033c06716b6 0x19c19582910072 0x18c015801f0032) (w 0x19e00f83808073 0x2a203ac24b0055 0x19c163867f18ea 0x1c5201cc039006a)) (q (w 0x1c9c4e28c851c02 0xac10982b70612 0x7c00c86190532 0xb1c072810b0306) (w 0xda050c03500ce 0x1d401c40379f4a 0xa6401b802a8073 0xb1c00f80190c32)))) (q (q (q (w 0x4b201bc03500ce 0xcaa053c1190cd6 0xd45ad80110fb2 0x84c19180a68153) (w 0x27ec008814f0056 0xd401c8b5b09d2 0x19a41cd8044814f 0x84c01c84dd1556)) (q (w 0x19c16380750056 0x2840a74045806a 0xb1c01b86ab008a 0xde01a801100ce) (w 0xdc5ad84d50151 0x3ac201bc039006a 0xa2c0158291014e 0xe45ad84d500c6))) (q (q (w 0x6401b8299006a 0xae377801f803e 0x2a544204035966e 0x200c01bc959138a) (w 0x7c53780710122 0x366c482403989de 0x446244045803e 0x5e46ce4063800a)) (q (w 0x198c34789070752 0x23ec43688f91182 0xab43ed87b30ca6 0x1e6c2ae83950baa) (w 0x237c090801f0d36 0x38c66588d10a62 0x2404031873f0582 0xab401c87db0f66))))) (q (q (q (q (w 0xe46b08905003e 0x1dc40140638ac2 0x1a3c2908d270752 0x175422889070486) (w 0x195c32986631c8e 0x1ecc3cd83950aba 0x1a1c3ed869b120a 0xc1c43688f91182)) (q (w 0x10c01c88d104ae 0x446664067803e 0x18c48082ad00ce 0x2b2c3478c6480c7) (w 0xe5434d879b0baa 0x327c32e4067803e 0x349c37f83530dfa 0x1e241ca8f7d0442))) (q (q (w 0x79a03ac01f0fb6 0x11428188eb07f2 0x13c0258da715e6 0x112c22488df00ea) (w 0x17fc300806708a2 0x198c2ea89070bf2 0x1a6c7be87730f36 0x1a742ae839512b2)) (q (w 0x2cec19089050d3e 0x23e4460890100c6 0xe44688257060e 0x7c01b404b803e) (w 0x60c195403780e2 0xdc401829700c7 0x271465d8840806f 0x1c401b801f12b2)))) (q (q (q (w 0xb64070847c806f 0x50a033c0ed16f2 0x7c57c4075841e 0x7c2b6902480ef) (w 0x17e02f8e028143 0x1c432a809f17b5 0xfe429286a10d3e 0x149c350844e814f)) (q (w 0x7c68b40a98a4a 0x11c3998eac815f 0x2562058c01f0a4e 0x1ccc48140b5803e) (w 0x7c4a640bb803e 0x35e00f8a2681a7 0x150c2a38c270d05 0x39659b830e81c7))) (q (q (w 0x93c16c80d317d9 0xfe419589a304fe 0x1a0c2ce867f0a8e 0x2322071c0e30a86) (w 0x71c0e081c50162 0x8a455380ed8a4e 0x32e400c40f38a4a 0x602080c291040a)) (q (w 0xef403d8d4f1622 0x397c16b8ecd0a76 0x149c195824f0202 0x8a42a3854307f2) (w 0x1d3c4e280f30682 0x157c292801112b2 0x3b4a080c01f0ac2 0x38ea086c10b0a36)))))) (q (q (q (q (q (w 0x18d42ce8b4d0e66 0x362405d832b04fe 0x1a7c49687a10202 0x8a41fc85270d42) (w 0x2a841a080e30a4a 0x3ce00f854701e6 0x2b42080c01f1825 0xf4408588471126)) (q (w 0x3d9a08cc15b0302 0x229c425810b18ce 0xd1c1a881191112 0x8a403d83d707aa) (w 0x27143ed875f0a4a 0x7c4ac87730e9e 0x4860c388308233 0x46444688a112ba))) (q (q (w 0x3cc22e822907f2 0x444ac89c50a4e 0xe0208cc01f0a4a 0x1fbc3f6810b18fa) (w 0x25644e281190fe6 0x8a40798dbf0022 0x7c2a385250a4e 0x1494399814e81e7)) (q (w 0xc8c71e4119803e 0x6408c87ff0fba 0x3cc35080711a1e 0x4663fd85270fe6) (w 0x55456884ab0915 0xd1c1a884f9024b 0x4641eb83d51ece 0x1f6c4ac875f0e9e)))) (q (q (q (w 0x1fe4071880307f2 0x42c3f385270fe6 0x7c292814f0fda 0x18f402f89d68233) (w 0x1a7c0338b7900ae 0x150c29f85270d42 0xdec2b040578462 0x2a9c02b804700de)) (q (w 0x382429280f30116 0x11e34f86a10a4e 0xf5202bc01f130d 0x11743a783d7180a) (w 0x211c4498aa712b2 0xfe4082810b0212 0x3340c0405f803e 0x2d7c4e28ad10df2))) (q (q (w 0x110c553895908ba 0xd1c02f88471126 0xe441cb814f06a2 0x69438b4067803e) (w 0x2a9a045c1a70352 0x284568412d88ba 0x3d9c0aa84f7025a 0x22c00f8351068e)) (q (w 0x1d3c1ea805f00ce 0x7c1fc814f12b2 0x6041ea84f9091e 0x25643af89c50e9e) (w 0x11c00c805f0fb6 0x53c071811900f6 0x149c70483f90a4a 0x11e00f869f0d42))))) (q (q (q (q (w 0x17e350869f1461 0x641098913107d 0x17c51989d70be6 0x46407986a10d3e) (w 0x1bcc51389b9030e 0x46403d8047071e 0x46403d8d99003e 0xfaa023c01f07f2)) (q (w 0xf5c1ea8347090e 0x224c44589590e9e 0x4140858109108e 0x46403d8057008e) (w 0x7c1fc8525029e 0x23c42218124808f 0xd441cb83910302 0x4346af8701068e))) (q (q (w 0x1d3c3cd83d707aa 0x256434d875f138a 0x149c02380450fb6 0x38c292814f07f2) (w 0x11600f811900f6 0x1141a0854705dd 0x22340598c84808f 0x37542938525029e)) (q (w 0x1141a080470032 0x149c08c80450242 0x20fa023c011008b 0x2c644e44057892e) (w 0xf54218838f1b12 0x149429386a10d3e 0x11c21b834107f2 0x38ec481405f803e)))) (q (q (q (w 0x27c1d58c4280cf 0x70c0de824d04a2 0x1a8434f8d891392 0x10dc1a083f90a4e) (w 0x21c7d7409f808e 0x36d45a6805f014e 0x149c35081c3037a 0x25643a780e30a4a)) (q (w 0x7c02384370682 0x19c6ff88fc8143 0x2ce1ca85ec814f 0x19c053825d01a5) (w 0xfe4350805f0166 0x1e6c3ed878901c6 0x1d3c04f80bb0d36 0x11c21b834112b2))) (q (q (w 0x15405b4067803e 0x83c1b3802d041a 0x19c5a689430b92 0x149429386a10426) (w 0x10d421b80e30a8e 0xf5a016c0ed008e 0x17241a2820d0756 0x149c3508b4d1286)) (q (w 0x10d407183f90a4a 0x15602384370682 0x18cc06985cf1c75 0x17c03383ab04fe) (w 0x2ec050802d00aa 0x25643d0874f013e 0x38c1fc80ed125a 0x7c02384370682))))))))) (q (q (q (q (q (q (q (q (w 0x8a2016c5250452 0x112c82c40558a4a 0x38c482805f803e 0x2402033c055005a) (w 0xa4c6da8b4d00be 0x21c10980190756 0x1a843e28d5f1c8e 0x38c1fc85250a4e)) (q (w 0xb402384370682 0x19c34d879b00aa 0x7c4c2801f013e 0x143c3018b16805b) (w 0xe5c2804055803e 0x5541e8406782b2 0x2862ad805e813f 0x2b4435d8f9509f5))) (q (q (w 0x27143b9809f00ce 0x112c3ed89590ebe 0xd4405088f910da 0x19e00f832d068e) (w 0x17c07181a31161 0x275c2ad86f30d8e 0xa3451985f30426 0xf5c0388b2d0032)) (q (w 0x19c1e9838f0d3e 0xb42b78d8308ba 0x38c02384370682 0x11e00f86a107f2) (w 0x11a033cc0707a9 0x8a400f89590e9e 0xb6016855f0a4a 0xdb415b825f13d9)))) (q (q (q (w 0x30cc1e54047803e 0x2860cf852509aa 0x19c2053c01f0a6d 0x7c33940b3803e) (w 0x34e00f86328177 0x18c2071c01f0d2d 0x7c34940ed803e 0x43600f853881e7)) (q (w 0x1b2208cc01f0d29 0x7c5904121803e 0x4b600f8af6824b 0x1f0a097c01f1635) (w 0x7c4964137803e 0x51e00f8bce8287 0x1f6a0aec01f0de5 0x7c585415f803e))) (q (q (w 0x5b600f869a82d7 0x2f7a0b7c01f1771 0x7c2e64171803e 0x68600f89368317) (w 0x31920d1c01f1279 0x7c58b41a5803e 0x70e00f8eaa8357 0x3dfa0edc01f0ba1)) (q (w 0x7c67441dd803e 0x79e00f8fe883bf 0x18da0f6c01f204d 0x7c15741f7803e) (w 0x7fe00f8ffc83f7 0x3aba102c01f1ea9 0x7c3ea420d803e 0x84600f8f76841f))))) (q (q (q (q (w 0x2b22110c01f12dd 0x7c5424223803e 0x8ce00f8b50845b 0xdb211bc01f17d5) (w 0x7c2a5423d803e 0x93600f87328493 0x3df2128c01f1815 0x7c6d2425d803e)) (q (w 0x5a600f816884c3 0x3d9a136c01f1fa5 0x7c0204277803e 0xa0600f86f88083) (w 0xef2141c01f0909 0x7c49a4289803e 0xa4e00f8960851b 0xaca14fc01f17cd))) (q (q (w 0x7c07c42af803e 0x79600f81e481f3 0x1782159c01f0669 0x7c1d442c1803e) (w 0xb1e00f85b88587 0x1dc2168c01f076d 0x7c1f542d3803e 0xb5e00f876e85ab)) (q (w 0x197216ec01f09c1 0x7c82a42f3803e 0x7e00f8aba85eb 0x1162a980450ab1) (w 0x2d2010c2990041 0xc3217ec5111a7a 0x5460a8851103b6 0x3c4a0edc6590231)))) (q (q (q (w 0x2334182c16d0aba 0x178c344430b9196 0xc9e15b835c861b 0x22aa186c3190619) (w 0x8a19ac8ad0346 0x66449f4347833a 0xd762cf8dee8693 0x22221b3c0711301)) (q (w 0xdb645688ab20c2 0x112c05a87631a31 0x229435788a086f7 0x62441e4387915e) (w 0xa4e15b82928723 0x22720c9c1930329 0x22421cbc50317a6 0x137426a880d0326))) (q (q (w 0x20ac2538503072e 0x226c14c87088327 0xe5e2ce8899057e 0xa6432185f901e5) (w 0x15847538cb68733 0xe5c30f8399182e 0x1eec3e380b30b3a 0x22742538b5f0286)) (q (w 0x20ac25387ae872f 0x224426e806d0733 0xe621cbc39709aa 0x1fb21ccc82b0312) (w 0x9420c8c191158a 0x6442928ac51572 0x149454584d700b6 0x20ac44a83991122)))))) (q (q (q (q (q (w 0x6421cbc3970326 0x2a2c292882b0326 0x64626b805b112a 0x2cc28e83030b55) (w 0x2d7c5e9893101e6 0x20ac253888b108e 0x50c3e387bb113a 0x16c2668c4f1136)) (q (w 0x14940c984d509ae 0x84c12e4303912a 0xe745e588990b1a 0x181c1f98363071e) (w 0x1c455c89770c4a 0x22343de8a6301ea 0x2b14181854f0992 0x2d44e281910326))) (q (q (w 0x149454584d700b6 0xe5c444882b112a 0x64e43988908323 0x64641584a70322) (w 0xc0e05a87631f4d 0x64a1cbc191029e 0x3b420c9c82b094e 0x6441cb819309d2)) (q (w 0x64e6ad882a8323 0x64444e81430f8e 0xe5e63b80b48323 0x6442ac43999da2) (w 0x60c0c387ed085e 0x624448439b9056 0x3d4a1cdc82b0736 0x22443f6819b005a)))) (q (q (q (w 0x6140c48187101a 0x66e41588950736 0x2edc754439b8a3e 0x14942ab8d8308f2) (w 0xe760c1889509ae 0xe742818237029d 0x61c3f6819b029a 0x20ac1cd8185101a)) (q (w 0xe6e3a6816c8337 0x8121cecd570875 0x1e40f343a38296 0x18641128b8c8753) (w 0x11e409e43b7837a 0x60c5a18844827b 0x216c0c4873a8773 0xf0e0238276877b))) (q (q (w 0x22921e2c44b1785 0x376420843c78746 0xf3e23584548797 0x2242180c3011261) (w 0x1ecc0af43d18eee 0xf8660284fa87b7 0x355c2858f5d1055 0x23aa1f5c16b046e)) (q (w 0x36b405a43ed8a12 0x108e28889f0881b 0x5aa217c29915b5 0x8da218ca771386) (w 0x185c4ba4433829a 0x3b9221ac5730ae2 0x56c1024443872a 0x15bc30d8b74888b))))) (q (q (q (q (w 0x36a224c5710382 0x28a417640db8d3a 0xea614283a885db 0x339442a85111071) (w 0x238c21a88f70bf6 0x81444a443585da 0x238c2938ce31152 0x22a40ad801105da)) (q (w 0x149c21a88f319c6 0x225221ac2ed11c6 0x8a227c01120c2 0xd4c16080f5135e) (w 0x225445c885d068a 0x6421a88c9010e 0x3b642e582ed11c6 0x7040e280110892))) (q (q (w 0x23241a788d7038e 0x442248ed9086a 0xb060e381c1038a 0xfe4316864911ed) (w 0x15cc2b88581165a 0x5b43a6815f0f12 0x22540f3827f03aa 0x6421a88c9010e)) (q (w 0x3b6416084518022 0x7140e081c70892 0x111c32942c18022 0x113c2d385791cba) (w 0x15940e281c1038e 0x1ecc3c488951172 0x23241a9801102be 0x238c3a888fb086a)))) (q (q (q (w 0x88422888d705da 0x640438895058e 0x23cc21a88c90022 0x67c05b42c78582) (w 0xc13f82851dae 0x7bc645802504ca 0x71c0e280870396 0x232400c815d1372)) (q (w 0x23dc17688e3086a 0x15c416388ef1d6e 0x960e080110ade 0x942cb83450885) (w 0xb0447982c711de 0x15c42b7816d0e9a 0x9600c84351192 0x1d3420584991dad))) (q (q (w 0x16440b688f7068a 0x71c73a862301b6 0x15c40e281c10ade 0x149401284351192) (w 0x19ba0f7c2ed11c6 0x101c2ab84a70286 0xcfc19d87fb087a 0x238c3a888fb0a4a)) (q (w 0x189c21a88c905da 0x23ec012859f0932 0x3b6417688e30ea2 0x71c0e081c503de) (w 0x9406d8f3483df 0x67401180d681b7 0x4444a81ef0306 0x238c29280db11ee))))))) (q (q (q (q (q (q (w 0x126408b41ef85da 0x940e281c1038e 0x10d446482ed11c6 0x188c6bd41ef83de) (w 0x7bc01284350ade 0x155c253812e850b 0x23dc05c8ed7033e 0xfe41a7889501b6)) (q (w 0x215c1428ed91a26 0x23240e081c7038a 0xbb4471816d0e9a 0x2e621a81ef0022) (w 0x232417680b111c5 0x7140f78857086a 0x232206dc1c1038e 0x7040e28435022e))) (q (q (w 0x126406d80b9038e 0x9617688e3004a 0x2e601287cb1a9d 0x43206dc42913fd) (w 0x56c5604117932e 0x71645281c1923e 0x1fb43fe90610ffd 0x312c02e8a0a838f)) (q (w 0x7be7e687fe80bb 0xa160bf8ad51fcd 0x432160cfe701ad 0x45a163c7f70a12) (w 0x19041fb83f9071e 0x71428480290062 0xfdc1c7803181ea 0x46c0cb849b0052)))) (q (q (q (w 0x116c29480df0022 0x251421f89d10882 0x37c30e80110236 0x14a424a849b185e) (w 0x14a4671411788b6 0x4344a388a4832f 0x229427b89dc85db 0xbb42848891038a)) (q (w 0x1b941fc899b0ef2 0x95c8268a010dce 0x9220e2c61d0882 0xe8442d884d0a12) (w 0x18740cb81c50032 0x45c08988450a52 0x126c06f801101ea 0xe3c090411788b6))) (q (q (w 0x1a1c4e985f70bf2 0x216c2848947109a 0x3d4089810f0366 0xcf406f861d0882) (w 0x14a424a849b185e 0x338c018412188b6 0xa41fb838f0c3a 0x44090811b0936)) (q (w 0x116c294861d01be 0x1c464d40318882 0x27441c783f5109a 0x187420985f70856) (w 0x361c61141218366 0x1a1c426815b056e 0x43c42d85090242 0x66c22080f50226))))) (q (q (q (q (w 0x14a424d81170062 0x48606f801108b6 0x1b20c6c18d101d 0x45c21c80310242) (w 0x187422d849b0a52 0x69434088028063 0x71c2ae835d0b3a 0x57c3c483a90ffe)) (q (w 0x113402c411783aa 0x14a466c863f0126 0x11345e541218abe 0x331c09081f50126) (w 0x33640fa41218a52 0x65c14b8058832f 0x10fc04683f700c2 0xbc4d28b8b0242))) (q (q (w 0xc42af8011198e 0x125424d8c2f067a 0x9f2017c45b0a52 0x1663128093089a) (w 0x60427e80471aad 0x1dcc5f1819b1d9a 0x16400c80b5138a 0x14a424d844101ea)) (q (w 0x44018845b005e 0x57c15b8da280b3 0x1d6439a884d0aba 0x486089806c80c3) (w 0x335c220819b00c2 0x116c008855f005e 0x60606f80590062 0xfbc1fc87a901f1)))) (q (q (q (w 0x212207cc0290226 0xe940c080f900c2 0xcf406f844100b2 0x14a424a849b185e) (w 0x157c22d802f19ae 0x312a017c0110062 0x51403883f70d3a 0x1660d7816f01ae)) (q (w 0x1a740b7814500b9 0x164014877f07ee 0xbc00880df01ea 0x126c617833d074a) (w 0xc422d8529092a 0xbc09083bc805f 0x3492017c45b01be 0xe3c3e3858f14ee))) (q (q (w 0x13ec1118b91107a 0x50c42287a7011a 0x13ea02cc0b50ee6 0xe3c05a87730f4e) (w 0x1863d3810c80bb 0x284c02e83ef07f2 0x1c40b781430ef2 0x3d4017805901ae)) (q (w 0x116c24d85290882 0x61c39d402f8062 0xa4048800f01ae 0x1dfc06f80f500e2) (w 0x3e22d849b0a52 0xc61f787c10749 0xb042fa81171571 0x27140f7828501ae)))))) (q (q (q (q (q (w 0x1140c18019016a 0x106c23683a51506 0xfe42148165084e 0x9429484410062) (w 0x46c06d80968063 0x3d400780310052 0x1254294801101be 0x3e017845b0936)) (q (w 0x12542948a9d0aa1 0xc606f802f08b6 0x109c20d83df0d85 0x21ac0d781b90062) (w 0x116c24a80df0052 0xa6007861d005e 0x4aa018c61d04f9 0xfdc29480310bd6))) (q (q (w 0x7a018c61d0a52 0x642a98ce30306 0x10842148c9d0062 0x187401483f507ee) (w 0x14a407a897b001e 0xbc22d849b092a 0x11b40b2400f804a 0x940ce84c50aae)) (q (w 0x4400780030236 0x14a424a802f01be 0x7540d1400388b6 0x7e2848588801f) (w 0x136a014c0250685 0x940b2402f804a 0x1160128a8a8063 0x3202cc025154d)))) (q (q (q (w 0x94005400d804a 0x1e01280068017 0x2a3a02ec0251419 0x944bb408d804a) (w 0x37e012885e81b7 0x124207cc0251a51 0x946c1410d804a 0x486012841c822f)) (q (w 0x32720b2c025150d 0x946b94181804a 0x6be0128d30832f 0x39820d9c0251c79) (w 0x9472841c5804a 0x7d60128a96838f 0x3ac2124c025200d 0x9415a4285804a))) (q (q (w 0xb060128410856b 0x1e020b0c02502c1 0x9420f42ed804a 0xcfe01283768677) (w 0x89a1a1c02507c9 0x940bc4227804a 0xdde01287aa82f3 0x4421d0c0250d7d)) (q (w 0x943704111804a 0xef601286e2874b 0x2a21efc0250989 0x9441440a9804a) (w 0x9601283ca87cb 0x20d47628323078d 0x224419582910516 0x9fc62343c78022))))) (q (q (q (q (w 0x22941d188348797 0x22446ed83bd0747 0xa6430c83c70022 0x10417080ba880f) (w 0x1efc038817f0cb6 0x57c2ce8dd9138a 0x224482984bd016a 0xa6430c83c70306)) (q (w 0x10620388eb0022 0x414c020824b08cd 0x10600882990c32 0x186413c807100f9) (w 0x7de10981f680fb 0x229441a814b00fa 0x60c4488369077a 0x4414c8619078e))) (q (q (w 0x1e9c21840418082 0x106473804111d2 0x2e3a033c06707ad 0x57c3d983310666) (w 0x2ffc17988b280fb 0x10bc14c872107f2 0xb6c196855f1d72 0x1f446085cb06d2)) (q (w 0x6410e825c80fb 0x52e44f8333065e 0x19141ec83e31165 0x105c13c85f900e2) (w 0x9743a787990426 0xcbc19680b502d6 0xa6430a85cb0666 0x20ba10ec07d0296)))) (q (q (q (w 0x3e7c3b284252082 0x1ed2125c89f0216 0x104213834d19de 0x3e7c3b284250496) (w 0x92e14c82db0216 0xe5b680031239 0xcc419780f50381 0x36c0388d708383)) (q (w 0x22d4198832f0382 0x18c30a889f0496 0x36741ec41c18532 0x2d412e874f0426) (w 0xa6410e81c11166 0xcbc196807d0296 0x1f62e586150666 0x158a0a5c1fb1021))) (q (q (w 0x18542da8cb50bbe 0x142c0a682228383 0x7ee45b8331105e 0x149445981371169) (w 0xcbc19681fb0a4e 0xccc53641378662 0xe6c77241fb8662 0x7ee1ed81fa843b)) (q (w 0x876197832d0439 0x22f2125c10b0819 0x227c09b807d13a2 0x874459407d83f6) (w 0x28c3e98594826f 0xb6c0fd889f0462 0x87603e85610c26 0x2e321cdc1fb113d)))))))) (q (q (q (q (q (w 0x28c1ee863d00de 0x7ec44f823104a6 0x158430982db0d3e 0x3cd2051c21d00fa) (w 0x28e051839b0d0e 0x160c0fdc93b02d9 0xcb4051887503aa 0x28e03e88bb0666)) (q (w 0x16742fc82990c85 0x1e243cd857d0baa 0xcb430c815f02da 0x28c45e8333065e) (w 0x21d210ec07d1176 0x28c45e821d001e 0x3e196807d1176 0x1f6199832d0e51))) (q (q (w 0x2b6445d8acf1179 0x5b43c4879b00fa 0x22fc199832f02be 0x52c45b407d801e) (w 0x14a42938753116a 0x21d409b887500fa 0x2e9459d407d8736 0x2b62051c331065e)) (q (w 0x28c45e816d0f36 0x3c45f8333065e 0x3e03e80b50ee6 0x3c15683db0cad) (w 0x3e1cd83310666 0x3e00780111115 0x5f203ec1990655 0x39e2051c08102b2)))) (q (q (q (w 0xe5a07bc00f01ee 0x157a09bc2811df2 0x3f40b7414b8d0e 0x39c05a421d902e) (w 0x253c35b81f281cf 0xcb6332868285b7 0x1adc52b8b790581 0x3ea197c61f0462)) (q (w 0x1a844ea40fb837a 0x4e632d8138837b 0xd141b0812f029d 0x11656280448663) (w 0xcce0a780f501b5 0x1240aa801716b9 0x35c0b7840d095e 0xd86007844b072e))) (q (q (w 0x1bdc08381f905cd 0x9742ea82431a4e 0x1e642ae864d09f2 0x57c3c4899102d6) (w 0xb9e007815502b2 0x16942be83710165 0x12461d872e8737 0x2b440e184fb0a02)) (q (w 0x3c22584b50956 0x28c7a583128093 0x6840ca89c507fa 0x33320e1c00f016a) (w 0x1a8434f8d6114ca 0xc4c1b882f2878f 0xd6a1ebc00f0a5e 0xf541ec86b507fa))))) (q (q (q (q (w 0x2d406b874f020e 0x13741cf435b801e 0x157448143d98006 0x2d43a7806687b7) (w 0xf762938c3680cf 0x23721f1cd2502dd 0xf1625384d7078a 0x62203c17304ed)) (q (w 0xf147958407127e 0x4a40c388010a22 0x349441f83e30306 0x144459f8222878b) (w 0x237426b852501ea 0x349441f80230216 0x4444d43c5878a 0x1cc20c43c5878a))) (q (q (w 0x1bf47a587570146 0xf8e00785050626 0x2203c00f148d 0x3c35c4001801e) (w 0x104600786ba8817 0x1ce220bc00f1399 0x3c378441b801e 0x107e00786b0883b)) (q (w 0x2da2217c00f0d69 0x3c0ab4435801e 0x10e60078d2682af 0x39da0e7c00f039d) (w 0x3c289443f801e 0x111e0078cfe8887 0x1452224c00f1e95 0x3c25d444d801e)))) (q (q (q (w 0x6c600781b0889f 0x1f22228c00f0995 0x3c0b44455801e 0x115e0078d4c82d3) (w 0xb0a157c00f055d 0x3c16942c3801e 0xb5600782d485a7 0x2b5a007c00f0625)) (q (w 0x1a1c19743138a4a 0x116e3128f96865f 0xe921d9c6210765 0x187c07d43a58a4e) (w 0x1be30f806e81f7 0x78a0b4c18902d1 0x188436040ff81fe 0x11a6650800283c7))) (q (q (w 0x226c44885330fd9 0x11be08580d688d7 0x2ae43ff82930fdd 0x2d44e2817d1e06) (w 0x189404642938032 0x90c21c408d812a 0x90e1ca8e470baa 0x10320fdc1fb1bdd)) (q (w 0x20420c44718896 0x107420f875500e6 0x1ce2828507001e 0x6f2040c41f0d95) (w 0xdec3c70b0e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1787947744971800582),(1,127008090284239),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1747451637511462984),(8,183),(12,1425454),(15,7785513057),(16,136905372786863),(17,123705259122711),(18,8781699616766715854990),(20,14228750536),(21,287),(22,15101321425),(23,119311441690777),(24,123709286916303),(26,47832447057946),(27,136351187067000),(28,9150517408498885935224),(31,12618694466434170798102),(32,128657894269024),(34,8302034753247417917585),(35,2176963524517500731407),(36,471006293541822030622522963700111489777670),(37,74961887160650264221007992),(42,7785553997),(43,16644964380),(44,132506252378321),(45,123709487775768),(46,1085491220020125856),(47,8120975447),(48,1585390220646940704),(49,1441825),(50,265742616732319766),(51,247614305093066008950760161294),(52,137454054662190),(53,32439284269081),(54,15033630753),(55,75566534713555744942579881),(57,18611220422137665523062324834819235846),(58,74962256302719860588355732),(59,43433863675930),(62,11812413585),(64,247603725516224686323537100806),(69,247723820377620494),(70,968387731083411591),(77,15100682286),(78,117659959230615),(79,12766687287315572318227),(80,1121520016703266961),(81,157235464634379),(82,13577348635934730281008),(83,1585320401323098144),(84,8523409194577598709928),(85,9187550524177672118414),(86,1121520016770597024),(87,43433863675926),(88,68010305411922267738923087),(89,1693419988130267224),(90,428),(91,53199082463660704275710088),(92,8302034746649475153953),(93,1693419988130267192),(94,1058472368820052110),(95,123160269013145),(96,70428083376767420421308561),(98,65289373713508319360090246),(103,2028471242300489109506482273075206),(105,1657386792527724592),(106,7969948301930314014856),(107,2147663886),(109,1040449725315334286),(111,98968060395688),(113,25502253148),(114,856740954015589664296890794010),(115,5839077402),(116,1040455770481967273),(117,7969952794534355296392),(118,1657386792527921200),(119,8781492447333552603182),(120,1121523315305406631),(121,25502318700),(123,1841990940970115082),(124,98967926202503),(125,8671005642625155195053),(127,708172733762983316444768632857),(128,43432856993809),(134,8781627578416547618958),(135,968367938397724810),(136,9187564043223227007144),(138,12214255643),(139,123709286916241),(140,25502318684),(142,136901748514982),(143,136903627759817),(144,132505379938511),(146,30790016974870),(148,131951596797985),(149,137454725873839),(150,3579082729849385910298),(151,48384350666807),(152,8781708621766812360719),(153,15704342621),(154,8892402623949275660433),(155,1121444141474398230),(156,66528037658721),(157,9150666047630171045977),(158,8154433775207860871318),(161,413),(163,63777177821213),(164,10200768536),(165,16846184635),(167,14362787926),(168,14021083914120836112413),(171,1842004685469474822),(174,432),(175,420),(176,137451504238760),(177,16174653600),(178,121510599155912),(180,450413293010698269),(181,416),(182,424),(183,2147696662),(184,1711558094985060381),(185,1080977167783157775),(188,1085466478256726191),(192,121510196502728),(197,56630755123279),(198,837753100084658209),(200,14564114486),(201,208919424081974),(202,53332488683552),(203,102816216899731),(205,12214255649),(208,53332220182560),(209,58830784872486),(210,7785431122),(213,7785513052),(214,91819019944070),(215,8781460923787441963176),(216,123623216840922668328001550),(217,1071955679240380558),(219,14905419600110310195234),(220,95117554827398),(221,99515601338502),(222,4766943206740143795281756134178991),(224,8892389116445841547433),(225,247617327555184481319606550551),(226,842273747646120104),(227,1071959527463968936),(228,194620672491619),(231,255045873156951779398740230154),(237,25503375452),(238,58830784905258),(239,26391433527334),(241,571995401465889127551577735270),(242,911196413097220790224933363760),(243,463901001410535438),(246,53331481591834),(247,86446829827249105673650198),(248,132506252026009),(249,1035927981128999046),(250,67103537422388229521866887),(251,11476099098),(252,1612345298024603689),(253,58830852251686),(254,7302553858654636807934968194465862),(255,931005871798895159290219675704),(258,3959873562),(259,98967590600732),(261,8154433755417255608473),(262,3959685134),(263,8855364980473217122392),(264,3959685142),(268,1035927976699158551),(270,8264825944945488822298),(272,463901001343385614),(273,6174687258),(275,8892402627797499715784),(276,1753174),(278,72544035498868367010684970),(281,1585320400450592800),(283,6174728218),(284,4827792911128909064962135377150123),(285,1053937981860438154),(286,32439284351002),(289,7342497225311909192203862630547462),(291,13651707586423332159504),(292,1004405533321822376),(293,47834259308599),(294,7181361231),(296,2147721230),(297,1058470170803527855),(302,58830449360938),(304,59380809195562),(308,8855274878243026100282),(310,12987052816778924843040),(311,103371644007166285533864018),(313,15704342555),(315,1745010702),(320,7785300018),(321,8633724804221341351952),(322,98967590625448),(323,127005875372078),(324,7600878292671192629274),(326,74962256181087482048905248),(329,70729023456002026030497818),(334,1085496717980688557),(335,1711431637659377756),(339,1121528812259319953),(341,1585320401054203933),(343,123323420558933362301591584),(345,8634085146068742012954),(346,8302003221998886633617),(349,11289668611578937106450),(350,11744845857),(351,8121098347),(352,8781460923237484789902),(353,32342566154381060164829198),(354,100067639189650),(355,12987516713378261499920),(360,7785340978),(361,15052993577441346977817),(362,2069053392366221684770700399886342),(363,4827763193918320328196320303251478),(365,71032878246906568029356166),(366,4966318099),(371,19442129911227859670652998225307746331),(374,1013428127618662560),(375,16174669984),(376,66524413354013),(377,58829241442374),(378,58827831959599),(379,8855491097758611922998),(380,1121520016703488160),(382,58829173923866),(384,66526359511065),(385,14563336214),(386,59380809392170),(389,8634112167667311427626),(390,16846266539),(391,104580717400733504317603866),(393,1121520016703504534),(403,1396163717200535590),(406,136904768676044),(407,1058448728514576526),(408,8523328116590300037175),(409,8523328107241766830103),(410,8634112156669644849190),(411,8523409191281412472856),(413,116562259992721),(415,98967590600871),(416,131956496654414),(417,72844680538322124993282214),(419,123705863102487),(420,11745304721),(421,128652524994593),(422,8892402623948269158560),(427,12027664488512367419398),(428,12027736546106405347334),(429,138851324337674628005423502894393509134346),(430,13208413754460539248678),(431,235857726668814),(432,30831187460379394424700950),(434,8523395679932774531207),(435,8781650092015764512783),(436,132506856513705),(438,886435798775119776134115835951),(443,71939388297313485944258702),(445,5906292791),(446,414376247842521110),(448,16174546990),(449,16711819465),(450,1121528813870391449),(451,72543814246066556087255072),(452,74961998034796980729086112),(453,14362001441),(456,128649974784033),(459,5906292758),(460,963870386016682071),(461,113652235457531251960594505),(462,8264979067884253167648),(463,9150666051479267893455),(464,589329282504820464735093113000),(465,123157785346103),(466,1013430876934668495),(467,8892344075503846113422),(468,508963386433069073),(469,1004399485336018959),(470,8539466439748039542110470267093014),(471,208922242588779),(473,69823805015482679726301350),(475,72846266976328511858794669),(476,16175071265),(478,1071959527396802721),(479,8781650099712950902919),(480,190229874589774),(481,265742617738952726),(482,16107970672),(485,13577600841912312234087),(487,14564376787),(488,1008906377995141152),(491,117269752556264099083395151),(492,8855477611153751400601),(493,1080992560946405475),(494,1013430876330262673),(495,123709823770777),(496,470967413034723255374978923203506817089542),(497,26125590745150072922075732273552361490777186164751),(498,9187491980133980053711),(501,8264979114614638436378),(502,136354475212893),(503,936862535504150670),(504,1585329197751664657),(511,856684733725530249477381898246),(512,1085494515534741673),(515,264949393471234821048244518918),(517,1823976541990764550),(518,47834259308566),(520,1841990940500246534),(521,75566719235055617733378182),(522,932356183070220359),(523,1747451636638908488),(525,1837523629186318408),(527,1751918947952836614),(529,190221350314010),(530,3547423),(534,1058472920924774575),(535,1769933346462318598),(536,7584178268),(537,6174728221),(538,222653386547206),(540,17531121683048928624328710),(541,53332488618016),(543,1841990941238583302),(545,1837523630058872904),(546,483383),(547,1823983689890152463),(548,1751930493898776586),(550,15052993577442286829597),(551,15052993577442018426905),(552,297135835857889432578000748568),(554,15052993577442018517068),(555,193132550029904561722414415878),(557,932341891634348167),(560,747788327763868571996120236046),(561,1288055333897584657),(562,203426093613143),(563,72846377850447738093035690),(564,1040449725315334290),(565,871582331471045670604538036256),(567,47832447057934),(568,5839044630),(570,1071984815761375278),(573,1040428282691068039),(577,8191286724913870004366),(580,10552501480542980923424),(587,16643923996),(588,15100928145),(606,614091106047884545611942690984),(608,9261387053816064991401),(609,1085495068646301872),(616,1558293301570953227),(625,79172018495504),(627,1013431975439179921),(631,136351992578168),(632,24830951459),(652,8781650092566125043851),(653,927841588460568591),(664,1666390692912095282),(665,12987016787981905428497),(666,75264524655623515695136942),(687,1917155),(688,1884387),(709,1053968769124950074),(710,1053968768856514614),(713,8781690634856765464745),(716,1121523314097250473),(726,13282160193960348811304),(727,15053083657681976754216),(729,614091105900292574227858055366),(735,66525956890653),(737,24832032869),(738,1080992019110232232),(739,1117020816129196200),(745,14905446625006609326090),(754,128102769434758),(756,1612416773058781282),(759,71939277616849043687317702),(762,8855473062466562695215),(766,1000289707918863523600560095266),(770,66528037658653),(776,1004405533187612826),(788,1080987069696835665),(791,8121057377),(805,1288059731944095769),(817,1630365194696581199),(818,136903762043084),(819,8486434621845811880075),(832,136904768684149),(838,136904298963097),(855,508960090113040416),(857,4827792911128909064962134571843755),(859,1058448728514699406),(867,3547451),(869,14315123789751604543522),(890,3187015),(896,199027308748835),(897,10552501464054668582940),(904,3186995),(905,8892172913427090833569),(910,3547447),(911,1558298802887548957),(914,25502318689),(916,13208332681418425950255),(922,1035908187906162790),(923,1080944184179867760),(929,199018853261347),(930,262466865186225991416331452422),(933,927843781712404495),(935,3514703),(937,122609439457433),(940,1053922586415644778),(941,11611144337),(945,3514711),(947,1121520017172930713),(949,1085498367919587497),(950,72544330885527007166808251),(953,3514715),(955,6510280736),(957,16040910894),(958,123709488226505),(959,70730351734178520023285898),(961,72846562295392469431746720),(963,14020606488586513776718),(964,3449191),(965,508960089508675613),(966,63779258589276),(972,3416427),(973,3481963),(974,75566719235055623102767306),(975,614091106047884545614090428616),(977,614091106047884545614090436808),(979,1835101),(980,6510215200),(983,53332219789341),(985,3449203),(986,596754201993319784273983955086),(987,53881573171250),(998,72846414644858892733243558),(1003,9187559539076595646664),(1006,1058448728581857422),(1007,1288072927291588630),(1008,7600743172038122463310),(1012,1540287703248658454),(1013,16711835794),(1034,1288072925815160849),(1043,1711434381069099035),(1058,15033565217),(1068,4564091871487261640088991546081414),(1075,1288072926284922897),(1079,1071953479747289134),(1083,16711917784),(1084,53331682918429),(1085,972877036053012630),(1087,69521536658088626178605256),(1090,12618036865013211848759),(1160,71939720343209862184943754),(1165,1666398389762056242),(1168,8670969627573977489550),(1169,123157785346075),(1176,8120893496),(1180,963853889651286044),(1181,3481959),(1183,11745362065),(1188,16644833308),(1194,111834788980406327463247922),(1195,131948912320605),(1198,1288077326143643680),(1203,11142315338119512449038),(1204,1040449725382910154),(1205,8120967197),(1209,1288082823433101326),(1212,136904768675993),(1214,1085491219751624864),(1215,188022327394326),(1217,3514721),(1221,16174620832),(1224,3449143),(1226,3383643),(1229,3416379),(1235,3481903),(1240,1310769),(1241,9187559539076260069576),(1242,1080992568462647392),(1244,3547439),(1248,9150593984536427307062),(1249,3416445),(1250,3514655),(1251,136905573982361),(1256,132506923548859),(1260,137453853335727),(1265,3416411),(1268,1013431976446206097),(1269,71939277589827445923061902),(1271,13208332673172088709158),(1272,190221686333466),(1285,75566497644411818020651146),(1287,13208413754460270542886),(1289,15033171995),(1290,8781492448984833335435),(1294,999917329071677587),(1301,1085494517749383337),(1302,1085498366644265136),(1309,1085498363892047977),(1312,157233853997081),(1316,3416435),(1317,1288165845084864632),(1322,71939720181062681064751242),(1323,130853629173902),(1328,1711431637323751453),(1330,9224444022773874122891),(1335,932341341543014542),(1342,69521425950599287017750662),(1344,1558374127755821138),(1354,157232109068302),(1365,16712081577),(1366,1013431976446238880),(1371,819734300642893839),(1374,1288077324331466777),(1375,1085494518957400233),(1382,6510231626),(1383,129208120230075),(1388,1630365194696540234),(1395,891425031574052344718489354278),(1396,549710667369743574252695142414),(1398,1126032413095026863),(1401,190222021771290),(1407,13577312604388730871887),(1408,98967925956720),(1409,12987052816778052313120),(1410,11342708881),(1418,10551893424772149936153),(1427,8781650092566125297799),(1431,136905574064343),(1435,1288077325875019802),(1437,1058448728716075162),(1440,13208413754460270772294),(1441,16174547089),(1442,123709823770769),(1444,136904701575337),(1445,932341341542989959),(1455,136351656615990),(1456,7785554027),(1459,1013431976244936864),(1465,1288072926284955665),(1466,71939646596776408078729384),(1468,1126002723327918234),(1469,9187519002281500024982),(1470,1288077325875019805),(1473,819754099772031030),(1476,1085498366040080557),(1477,71939720343210412343918790),(1478,71939572589096243238879400),(1480,23220338717),(1482,136353267228750),(1488,1071953479747092526),(1489,157239759601690),(1501,1044962122311327951),(1509,69520872399639044158505094),(1510,11879653422),(1513,991324),(1514,118761685901513),(1515,999917878961135639),(1517,100953940049993599566864398),(1520,8781546491630270398599),(1521,157242645282838),(1522,10201341985),(1524,137454725898447),(1526,1080962878159519856),(1528,16712106073),(1529,16711999657),(1534,837768498281513018),(1537,589328980125800619537413562570),(1544,116010692018355),(1547,1080993118353318063),(1557,62129588469840),(1561,136903694917813),(1566,222108463186019),(1567,1711434386438447196),(1570,74962256325246109491724454),(1573,9224214310052061986962),(1581,136905372664009),(1588,1612416766616059942),(1589,108208048433055081739894822),(1594,136905372663977),(1596,203416228257845),(1597,103375185313602399407554632),(1600,247614002861602096447494873094),(1601,13208413748962376736809),(1602,1288077325875019790),(1606,113256207982670),(1607,8855509141299683352746),(1608,8892402628897749467339),(1610,132507124760749),(1618,1040449725315375251),(1619,950369),(1622,188022394642454),(1623,188022394642502),(1629,157232310493198),(1633,1117021358502240355),(1635,8191327264457341853834),(1638,9224214310052397531275),(1640,8781438389294415822982),(1643,1040455773166624934),(1644,69823804979453883109982342),(1646,8892344075503443116185),(1649,129207516127419),(1656,1071983720074961031),(1660,8892384607900492439694),(1666,1049465171377447046),(1669,25502359644),(1670,1085495068377850032),(1671,113259361722383),(1672,391853853202710557),(1674,1071950180943773742),(1682,16107044891),(1687,842269349062525062),(1691,8892402628897749205164),(1697,71939609680763667063554182),(1698,991261),(1699,190222692925451),(1701,1080977166776803345),(1703,10201727009),(1706,1130531065322496166),(1707,123157785321530),(1709,25502359581),(1711,1504261104783187982),(1712,8670987641421523443850),(1716,1013431976446296224),(1726,1810633),(1728,72846340763301508094984358),(1735,15100936337),(1737,12987016787981905813536),(1756,74962256293718160435437736),(1757,1117015867252736089),(1758,11745435808),(1759,1080981022584717456),(1760,190221350682650),(1761,16644833376),(1762,238053864243226),(1764,70428415494743934782554318),(1766,16443400338),(1770,1085491219280551951),(1773,9187564047075141615785),(1777,8855364996965891448886),(1779,927841582420713487),(1781,11342651537),(1783,1612347497450889254),(1798,8486466127797655748697),(1804,1080917243124654159),(1808,208914793455645),(1817,16712007861),(1839,124806650757288),(1843,16443400372),(1846,190229135458330),(1850,137454457438383),(1867,127005875388591),(1871,127005338452137),(1874,1013431976445943961),(1875,1058472918575866025),(1876,15100936345),(1878,1053941280395296874),(1881,927840490828922958),(1883,72846340961487379959759016),(1885,589328978649876424612765589638),(1886,16175194158),(1890,1008905284121591904),(1894,1523739),(1896,117659959230487),(1899,810742502202146832),(1900,1035926881885814886),(1904,132506722099345),(1907,1396163716999208998),(1911,1008919572671488015),(1916,16711065689),(1921,1288055334098911249),(1930,1585329197751205905),(1935,136905574064281),(1937,62129588461610),(1941,1013428677307007121),(1946,137455128527023),(1968,1288059732145324039),(1985,1010267275345448851108805279782),(1998,75264229273503114548084790),(2000,1071953479478657070),(2007,130853494702126),(2008,136905372786861),(2012,23220379677),(2029,1288072927291637782),(2031,10551929466763308433433),(2035,1080943082922696719),(2072,102266795638811),(2076,166029410197518),(2082,1080992567254687822),(2083,16711876789),(2088,594245071879327059109264850984),(2095,102261091418145),(2096,13208350699117684908079),(2098,1630361895893065770),(2102,1558374127756558390),(2108,157242645282830)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2500260 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a7c0e0856100dd 0x196433f8b9480df 0x23143bb84a7194e 0xb4a1e3c5250a52) (w 0x55420844198822 0x3dc06b816f010a 0x28c423889305a6 0x106207bc0b5138a)) (q (w 0x21441b882502aa 0x3f44b98a4102de 0x2d44e280a301ee 0xffa07bc3c70022) (w 0x53465d83ff810a 0xf8c1ff817c8833 0xff40a4816f02fa 0x271440388190806))) (q (q (w 0x1de411980b50ee6 0x20120a4c80d0286 0x107c00743e38a16 0xf4c1ea801706e2) (w 0x10ea1e9c15509ee 0xf4a0a4c14907c6 0x196400f43d38146 0x7e32285f9138e)) (q (w 0x22721eac89b0d42 0x19142fc83d50c5e 0x3dc0a480bf0536 0x1a8420287ed0a4a) (w 0x1ea4201889b07f2 0x6ba1eac011078e 0x3b5a1f1c6a11456 0xf8e1f1829b052a)))) (q (q (q (w 0xffe3148deb17d9 0xf8e1fc80bf07c6 0x37ac141806f0fdd 0x119c0388213041a) (w 0x1a8414a8647004a 0x3b5a037c40507f2 0xffc03781af0536 0x101405f86a107c6)) (q (w 0x1be20182550bf2 0x128422c80d9027d 0x3aec087413f8672 0xdfc1c6813f0226) (w 0x1a845c685c7145a 0x149405f829b037e 0x84c11e8d56821f 0x41e41e683ab09fe))) (q (q (w 0x2d43b989c51d9a 0xf543d480bf0536 0x14941e380f70292 0xe5441e41138022) (w 0x2714051825106b6 0x5b43cd8701016a 0x12e40ca413f8186 0x1cc12ac417035f)) (q (w 0x84c130890511e2 0x4fc04283ab083e 0x285438081bb0186 0x15dc23d8113037a) (w 0x1a8414d8647021e 0xfec1fe83f9017e 0x2714051816d0f36 0x1bc20185f9016a))))) (q (q (q (q (w 0x3dc0a487a907aa 0x14941e3801108fe 0x18bc401406f8a52 0x1ea42fc840500de) (w 0x255c20c406f878e 0x30e43488f5107e 0x11240e184b9082d 0x100c03780c2821f)) (q (w 0xf1c3b987a907fa 0x43a037c0b5138a 0x43e05a89c50146 0x104403981af0835) (w 0x35c0b7808502aa 0x241c47a8869021e 0x28c1fd83fd0806 0x1912039c0b5138a))) (q (q (w 0x1a8403780730532 0x3dc0088149017e 0xf541e387a907f2 0xa6405f406f8a4a) (w 0xf1c07b80110292 0xfe4350801f0a4a 0x440a4806f0f52 0x100c06183c701ee)) (q (w 0x27141e387a907fa 0xeaa00fc0b50ee6 0x27140be823d0426 0xa5c3fb406f816a) (w 0x83405f807b00e7 0x1be0ad806f043a 0x1bc061c0111121 0x2294292801f078e)))) (q (q (q (w 0x102037c01f0a4a 0x20d207bc0710fba 0x3de00c80f704a2 0x95c58a80bf102d) (w 0x224405a89c501ee 0x7c1e385250022 0x3f4057406f80de 0x6405f88170186)) (q (w 0x30e292801f078e 0x1bc1e38b7300e5 0x7c05a89c50186 0x149400f8a130a4a) (w 0x2112031c063003f 0x1b405f8063052e 0x2fa00fc01f0a4a 0x16c40b4063857a))) (q (q (w 0x107c2b686ca80df 0xadc10a821b0ca6 0xc044584073834e 0xa944b483888187) (w 0x134c26a822702ca 0x25f430b805d0f06 0x125a02ec01f084e 0x3de3368bd30a22)) (q (w 0x44e03684991a9d 0x3ca09fc447036d 0x61424b41498cb2 0x27a20b2cbe500de) (w 0x154a0d7c01f09a6 0x3b32022c01f008a 0x21c1038277064a 0x3cac43f88311692)))))) (q (q (q (q (q (w 0x6bc02284d50142 0x3f4089801902ca 0x60c0c280110336 0x1be5f2806f00da) (w 0x10dc17680c11a19 0x11403781290552 0x1cf2022c18300da 0x1146a7406f885e)) (q (w 0x1e34671834a808b 0x200c32d82f10fde 0xf9402b81871002 0x155c5568d7d087a) (w 0x7c26b85530a06 0x60c008819b008a 0x61c5e988028143 0x2ab40fa88588183))) (q (q (w 0x33742ab805908f2 0x3a940c185530142 0x16600f804509ae 0x2dd40d682971429) (w 0x58434e814b1aaa 0x9da050c011064a 0x26c089c3c30e96 0x21fc75280a11d9a)) (q (w 0x287455681f51e56 0x3c7c03a82b501ea 0x154c08b847908ee 0x139c26b8557086e) (w 0x11402c8075803e 0x166008819b0306 0x3b12050c1831609 0x28408bc2070312)))) (q (q (q (w 0x3b3410240a180b2 0x66c1d1905f0253 0x28402c83250022 0xb644e389488143) (w 0x62402c80450142 0x164008819b0746 0x16442280a10646 0x128c01385e4808b)) (q (w 0x62013c01f0282 0x24400c405984ea 0x128c08684a48143 0x2f5c1114141803e) (w 0x142c0b2c01f02de 0x13741c8883d029a 0x6144b58904830b 0x9cc1be4185907a))) (q (q (w 0x226408583910a12 0x61446d844b0022 0x6b62588194830b 0x271444c8a411079) (w 0x61440f8011016a 0x6be0aa816e830b 0x5600a80170345 0x146027805104b9)) (q (w 0x19fa0ddc14d1271 0x129c0a187c703b6 0x7c40b85091b76 0x76e1128018837b) (w 0x6f4259801f0451 0x7d6509821c837b 0x1b40de80111122 0x2bc0388fae837b))))) (q (q (q (q (w 0x292a10ac6a101ae 0x30f210dc0b5138a 0x10d402f87e9049a 0x86c25b88071026) (w 0x35c0b7897f002e 0x1d8c008814f1da2 0x7c0de8527016a 0x85610a80b080bf)) (q (w 0x86e05a89c517c5 0x87600f80111da2 0x53c05a89c51579 0x166447e4223803e) (w 0x1fa4126801901fe 0x1d8c4e28fdf042a 0x112c2068345016a 0x3acc156861081ff))) (q (q (w 0x3fc1a08c75026e 0x7c0a785270896 0x8741118145208e 0x44768805f094e) (w 0x207a02fc1bd003e 0x1c40a28019065e 0x5bc7ed824d101e 0x204c406895d01ae)) (q (w 0x3b4405a89c500be 0x149c00f8011029e 0xd441f0405f837a 0x21b44bf844b013e) (w 0x12dc256812711a2 0x3fc5e9882281ff 0x60c2ac85030a4e 0x1d8c4e284a7005a)))) (q (q (q (w 0x29242e180b50ee6 0x17c1c581bd02d6 0x60c05640ff803e 0x3fc25381bd005a) (w 0x2d43b18cad00be 0xfa435b82c080bf 0x115a056c6a104a6 0x1bd40074017802e)) (q (w 0x1d8c657836f18f6 0x3fe05a81950342 0x17e768805f029d 0x3ea093c18511cd) (w 0x325207dc0110516 0x4402f41378d42 0x295c160405f803e 0x7020c2c6a1208e))) (q (q (w 0x156c1d641bd852a 0x112c4ae87b70dd2 0x10420e0c2b70216 0x7b422a81050212) (w 0x61207fc0ff06c2 0xeda0c2c0d700e2 0x8641b04215851e 0xe4c20b421990c2)) (q (w 0x540d7841f03ba 0x32142258d470426 0xe4482886d0216 0x1dcc4e2814f1382) (w 0x5ac52485c3016a 0x87620781a083bb 0x32140c280710155 0x2d44e286a10216))))))) (q (q (q (q (q (q (w 0x16342328bf08157 0x17c05f81dd0156 0x7c0a7816b1492 0x7c24440ab894e) (w 0x7767dc882a830b 0x209476682d51b81 0x2e443b189c5013e 0x88e05a87730896)) (q (w 0x129c2ac85031501 0x1dcc0c1844b072e 0x149c00f838b016a 0x14240964225805a) (w 0x53c22588911382 0xdf2096c01f0022 0x42c03282279aae 0x440a7844b025a))) (q (q (w 0x6f40e38ecd003e 0x8635080210532 0x40c407f84d10419 0x2d43b988911112) (w 0x112c0b58a4909e2 0x2cdc1b0892280cb 0x170c27880650216 0x2d40b589c51492)) (q (w 0x11aa032c14f0896 0x1c7c4ca83490ef2 0x53c225805f0a16 0x20ac0088891003e) (w 0x89a07fc0111112 0x3fc08581c11d9a 0x7c008814f0896 0x4b6191824881ff)))) (q (q (q (w 0x8407f83251d4e 0x60c49f88448043 0xbba010c02101ff 0x51a0dec05f033a) (w 0xa5c14441478896 0x7c008814f0656 0x3b3402f819d0a4e 0xc940b041c18042)) (q (w 0x17c0ce8dbd0d3e 0x1fbc22585be82c3 0x3c7c02b81871006 0x53c195829705b2) (w 0x17c0ce801f0022 0x4c413b4227837a 0x42c11380a90516 0x58476681c10336))) (q (q (w 0x6746de81bd0682 0x53c02f86a10042 0x192010c01f0022 0x14ac1e485770022) (w 0xa441d94065803e 0x194192812d03c2 0x842af801f0a56 0x8402f804100c6)) (q (w 0x394085822480c7 0x1dcc0b08ecd061e 0x18c29380b5138a 0x7c008814f0042) (w 0x2e540a388a08043 0xe1476680771062 0x6400f8011029e 0x17c01080bf0ea6))))) (q (q (q (q (w 0x1dc085903080c7 0x53c0318341015e 0x2fc00c801f0022 0x2a2031c05f0042) (w 0xb402f81f1026e 0xd04015818480cb 0x44031832300ca 0x17c01080bf0032)) (q (w 0x42c76681128057 0x1d4c00c802b0336 0x440a7805f0042 0x59c0604063803e) (w 0x2a45f98deb00ae 0xd040438277064a 0x42c031832300ca 0x6405f802b0336))) (q (q (w 0x440a7805f0042 0xfac4484021803e 0x440a7816f0216 0x2fa015cecd003e) (w 0xda031c05f01fe 0x10469b8025035a 0x1c4c0df8aab015a 0x1a8414c87a70656)) (q (w 0x7c2b08011029e 0x9602f80bf064a 0x9b41ba84a90155 0xf2410c843b032a) (w 0x305c0a187790082 0x9402f80bf0ac2 0x84031802b0a56 0x1e9c00f8011029e)))) (q (q (q (w 0xae0858be2804b 0x2d44e2877303ba 0x18e00f8011029e 0x19603182270049) (w 0x19405880fb0449 0x840de8dbd0682 0x42c012805f033a 0x440a780630336)) (q (w 0x1f7c1e04021803e 0x2c475940659d9a 0x440a781f1026e 0x17c293802d003e) (w 0x27143b980648153 0x42c0108019016a 0x440a780630336 0x860128527003e))) (q (q (w 0x53c6de83250161 0x2a41a0801f0022 0x17c0ce80210646 0x82c7544063804a) (w 0x129c19285590162 0x6140cd810b195a 0x27143b180630032 0xc8c0548341016a)) (q (w 0x94016819d0042 0x7c008814f00be 0x22240b4882a803f 0x864488893108e) (w 0x22c44448b03021d 0x2d44c18233114e 0x17bc5c54025914a 0x7c351402d803e)))))) (q (q (q (q (q (w 0x15a42b58afe80bf 0x106c25c82ae80c7 0xc2a032c2331606 0x355c27f40a984c2) (w 0x135c11440ab9d9a 0x100c1e98d92815b 0x7c09083f48163 0xcec4f58028817f)) (q (w 0x23400c40c1803e 0x23e0478018811b 0x7c30b879f074d 0x43e00f842719f2) (w 0x14243bb84a702c9 0x15b42b580f2825b 0x1fa408480488263 0x27140c5834f013e))) (q (q (w 0x2d43b987630e9e 0x27e3f489008093 0x3d8209bc2691141 0x28c20f4085810a) (w 0x27141eb835305ba 0x684179843b072a 0x228409b88ad016a 0x51e453884b1156)) (q (w 0x58600c801f1ce9 0x3cd20b3c4d918b5 0x1ac19b4169803e 0xd1c5f1406b89ae) (w 0x11b429141858aa6 0xd1c24f8553155a 0x2f8c0c5c01f01ea 0x1ac0618336835b)))) (q (q (q (w 0x27140d684a709ae 0xac114406b816a 0x2d44e2806b0057 0x1ac0c9889c80d7) (w 0x1ae00881430f8e 0x6b2061c01f0309 0x2d44e2802b09aa 0x1b1c0b8402b80d6)) (q (w 0x2d40ae87c70ee6 0x2224008882b0286 0x20c2015c0110056 0x62035c8cd02a2) (w 0xd2440740418082 0x6420887ef05a6 0x229c05781af10ce 0x2d44e280a31096))) (q (q (w 0x31406c87ea830b 0x2dec5a4849f06ca 0x70c114880f094e 0x61407a810b01fa) (w 0x212c45288a1010a 0x27140158445114e 0x952062c01f016a 0x940d7841f001e)) (q (w 0x2c0c11980850146 0x212c45888a51142 0x27140628445114e 0x440a180b50ef2) (w 0x44010400f8056 0x3e015800f0043 0x36c038835f0169 0x3c07a810b0452))))) (q (q (q (q (w 0xd9c0d040258436 0xae198801f01ae 0x15dc00184cf03c5 0x188401540a3803e) (w 0x2d43b981dc8057 0xc00880c58452 0x94008800f0322 0x963f088d0801f)) (q (w 0x3660c584d70045 0x270c4f1899b00d5 0x36e1a2847080d7 0x4400784450335) (w 0x11c211882c830b 0x42c05a82770ee6 0x1141c580191d9a 0x11e008800f0336))) (q (q (w 0x11c0c5c0ff001d 0x2d1421483768327 0x20b2048c0910343 0x4a40d6c7ef030e) (w 0x188402381930122 0x3c008819b0306 0x259c0e48072808f 0x26e40af87b304c6)) (q (w 0x964184407382ba 0x72416786528253 0x1e14094896700e6 0xc9c0e981cd02ae) (w 0x1ecc4dc86c70116 0x4940ba81531322 0xadc089815f02ba 0x440cd810b0aee)))) (q (q (q (w 0x11c00780450716 0x554254806680e7 0x1d2c4528137072e 0x44c453884b1142) (w 0x440cd810b00e6 0x11c00780450716 0x11c0c58018808f 0x140c7668236808f)) (q (w 0x11c1cb84a70aa6 0x440cd810b0306 0x7c00780450716 0x22841a88222808f) (w 0x1034253837112fa 0x42c0c18577072e 0x112c45380110336 0xe2c0c280470326))) (q (q (w 0x3caa007c00f008a 0x1f7c4664047894e 0x2714085815b05ea 0x19e022838b016a) (w 0x1ce00882f50335 0x18942418be11795 0x9c4bc408b803e 0x364c2998088804f)) (q (w 0x420886d10886 0x8622280208003 0x127c044ce670cfd 0x872089c01f1866) (w 0x7dc13c4125897e 0x4de51d83048253 0xd5a0a3c1471149 0x22ac19a8def06e6)))))))) (q (q (q (q (q (q (q (w 0x10e412e4153915a 0x195c17384f9036a 0xf240a982e30ca6 0x40c217873d028e) (w 0x212c453810b020e 0x1ecc3c488891156 0x22b42c5805102be 0x3c010814682a7)) (q (w 0x6bc78a8456828f 0x35c00a81470792 0x212c2c5805102a6 0x1de445688a51156) (w 0x22bc00780110286 0x1fba0a3c2570042 0x54e45081010692 0x51c0b780fd101e))) (q (q (w 0x55e01080111112 0x50619a83450281 0xb24182840b0bf9 0x29540d982130086) (w 0x72c0e8827b04fa 0x229c0ab86250282 0x22bc45688ab1096 0x5bc081810701ea)) (q (w 0x1c44448b370452 0x2d44e2814702fa 0x10e00780110042 0x41c081806f06ad) (w 0xac420341418216 0x35c17580830572 0x203a0a3c15f1322 0x42c07e822912f2)))) (q (q (q (w 0x168c4588f23028e 0x229c1b6835d0b3a 0x7540af8789115a 0x3c45580111112) (w 0x8445780430032 0x3c8c1aa84068087 0xcd42d182b90562 0x229c0ea836d05d6)) (q (w 0x264445688891156 0x620a3c15f0f12 0x42c3f781470692 0x1141c5818f031a) (w 0x4444488af0086 0x10e0078021114a 0x3b840a081590525 0x44444884b0792))) (q (q (w 0xb0c2978d5e828f 0x51c450874b0386 0x22b4452884b114e 0x95c02180b50e9e) (w 0x75419a83730b3a 0x1e241b688ab1112 0x84007801102be 0x1f341fc8878828f)) (q (w 0x1134029841082af 0x17e421d83050baa 0x1674323864307f2 0x72c19a8def06e6) (w 0x186414c882d02ae 0x41c08181470032 0x2224455884b114e 0x57c3c488ad114a))))) (q (q (q (q (w 0x10c008816b0f32 0x14e010800f0b16 0x1e42ce8ee10fdd 0x3c008836d0e96) (w 0x84c09b8dee828f 0xa6413d82790396 0x1c40a380190c32 0x22b4455805301ae)) (q (w 0x3c010815f0f12 0x2d0c3f740538086 0x14c09bc183031e 0x10e01088a50086) (w 0x13c120840b0ba5 0x41c0bb822103ce 0x49420b404f8206 0x117408981ed1162))) (q (q (w 0x112430e802f0182 0x1c403f874b1242 0xea43f7804f02fa 0x2294455884b114e) (w 0x271445780430b96 0x8a407a800f016a 0x222407e880f0216 0xbe00f80210022)) (q (w 0x9e1a484dd004d 0x1e240928141141d 0x2f544d9405382be 0x14a060c4dd0226) (w 0xf2406088b102b2 0x3c45288ab1096 0x42c11480f5115e 0x4444480fd101e)))) (q (q (q (w 0x2c41c341138042 0x212c45381131142 0x50c3bc88af114a 0x8405a874f138a) (w 0x14c02680aa8227 0x212c1e480c11162 0x1dcc45788a51156 0x203c085822901ea)) (q (w 0x44c0be888901fa 0x4401080b5138a 0x203c0898153001e 0x84008888901fa) (w 0x1fba029c02f0032 0x7fa055c27b052e 0x1eec06088b10cb6 0x8a407a800f0286))) (q (q (w 0xb8407e880f0216 0x44010888900a6 0x50c3bc80b08183 0x2c605a89c50e9e) (w 0x5f408080710155 0x30445083870162 0x6430f80530396 0x229442588a7005e)) (q (w 0x2d44e288af0086 0x229482f821b0042 0xfe41ce402f8042 0xa6483c80710f6a) (w 0x2d44e2802f114a 0x14e00f80210022 0x7b4579807f0e89 0x14c00c804f02fa)))))) (q (q (q (q (q (w 0x2294455884b0792 0x1dcc4e280430b96 0x40c083800f016a 0x14e00880211112) (w 0x41e403d807d0fdd 0x2d44e2802f0532 0x4444480fd101e 0x2ae01080531142)) (q (w 0x2c600c804f00ed 0x212c02988a10156 0x84444800f1156 0x86c02185cb0022) (w 0x84452802f026e 0xbe09e8d688043 0xd1c11483df09ae 0x8407a810b0046))) (q (q (w 0x7c00888890087 0x2d44e28be300a7 0x3ec43d8bfc8157 0xd1c07a800f1b7a) (w 0x8c085822909ae 0x2c401080111112 0x3c455884b0b96 0x1fba058c0111112)) (q (w 0x2bc43380190932 0x271405588a10162 0x10a055c021016a 0x3641144043803e) (w 0x20aa057c0210216 0x1dcc36380af02e2 0x50c05a815d0f8e 0x2ac10880ab0022)))) (q (q (q (w 0x6b402383968157 0x11e022838b0306 0x1141c5810b02b6 0x8405580110336) (w 0x42c0108047040a 0x2ac0cd80450716 0x1fa445040478022 0x2d43b184451156)) (q (w 0xe2c085800f008e 0x44055819b008a 0x2ae00f8134808f 0x2b6011810b0159) (w 0x20aa021c04302dd 0x14c021889902a2 0x5bc3b986c70f8e 0x11c05a815d0286))) (q (q (w 0xfba021cecd0022 0x140c09783451cda 0x10a47958b45094e 0x3b3413b80710306) (w 0x1dcc1c5819b0216 0x840088045016a 0xe3c11c808a80a7 0x6427f862514ae)) (q (w 0x6b41ef80730a06 0x1dcc0298d4f0696 0x42c13b80b500e2 0x10c022838b0336) (w 0x3c01080111d9a 0x8a2021c01f008e 0x5bc011810b00ea 0x20aa029cecd0042))))) (q (q (q (q (w 0x14c44c888d05fa 0x3b3402180470022 0x2ab46df852280a7 0x271405680c30aae) (w 0x10c01080b502de 0x1ce00f80531d9a 0x1cc045c2f71119 0x10c023801100a6)) (q (w 0x841a3816e80e7 0x1cc0cf808b015f 0x10c02380210022 0x19c3a540739d9a) (w 0x42c13b84990032 0x66c0228ecd0716 0x10c02380210022 0x1ec271406780e6))) (q (q (w 0x19c1a581ad00d6 0x66c085816b04ee 0x3b3403980450716 0x19e00880470086) (w 0x186414c81290359 0x300a035cd0f0032 0x1554016837707ce 0x109c30b805d12fa)) (q (w 0xbc061402d803e 0x3d40568023138a 0x84766816f016a 0x146c106402f803e) (w 0x14c017805d9112 0x84033802d0022 0x155a017c00f008e 0x1ac00f84370606)))) (q (q (q (w 0x66c085827700e2 0xb401780450716 0x840088047001e 0x172007cecd00ce) (w 0x60c0cf8043015e 0x840088ecd001e 0x232c48d88d0801f 0xb608f80a28043)) (q (w 0x2d44c187a7014d 0x10e00f84a2805f 0xfd2023c01f0aad 0x7c2a94053803e) (w 0x19e00f855480bb 0xfca035c01f07ed 0x7c24f4073803e 0x22e00f8b2680f7))) (q (q (w 0x331a051c01f19c5 0x7c53e40a7803e 0x2be00f8dc8815b 0x2442058c01f19f1) (w 0x7c5b340c1803e 0x3ee00f8ea48187 0x2742080c01f1241 0x7c5674113803e)) (q (w 0x49600f85b2823f 0x4aa094c01f0a31 0x7c574412b803e 0x4d600f86b2825f) (w 0x276209bc01f0efd 0x7c1df413d803e 0x54600f82d6828f 0xe9a0a9c01f0859))))))) (q (q (q (q (q (q (w 0x7c3b34157803e 0x7e00f80b882b7 0x6205cc2970031 0x8c400c41718c3e) (w 0x25604a8018830b 0x25a0c5c1eb0031 0xa6400c409784ae 0x63e12b823a831b)) (q (w 0x620c9c22f0031 0x9c400c41ad83d2 0x24e04980188367 0x620dac26b0031) (w 0xa2c00c41bd8c4a 0x7065378018837f 0x620e1c25716e9 0x334400c41c99796))) (q (q (w 0x74e666801883a3 0x620f0c25719b1 0x360400c40f981f2 0x7a66b0801883c7) (w 0x620cbc1970031 0x95c75b41c7838e 0x7c65a5801883d7 0x14d20fbcdb90031)) (q (w 0x5a400c41ff84ae 0x4ae095801882d3 0x282a102caed0031 0x119c00c420b84ae) (w 0x4d612b8134841b 0x62108c2c10031 0x4dc00c421b9676 0x8766de8018826f)))) (q (q (q (w 0x6209ec13d0031 0x3a5c00c42238802 0x89e1a18018844b 0x620bcc1790031) (w 0x95c1d040e981d2 0x8be1de80188453 0x62118c6670031 0x2f400c4239982e)) (q (w 0x8ee22d8018817b 0x620a9c1530031 0xdc00c404b8096 0xe601c8018806f) (w 0x6211ecd2f0031 0xb6c00c4215842a 0x94e74f80188493 0x62013c0270031))) (q (q (w 0x24400c40ff81fe 0x246022838a8033 0x10c201dc03b016d 0xddc03340b78a22) (w 0x15b42b3865284ab 0xa042ce868084af 0x1ec1a284410b02 0x1c7417580f50086)) (q (w 0x9660af878902ba 0x174130c3830fad 0x23fa134c4d505f2 0x31a4648426b87b6) (w 0x48405f8073068a 0x3041b540bf8c2e 0xa2060c1bd026e 0xa60b386651866))))) (q (q (q (q (w 0x4863d3843b1b85 0x1ca0b3c42704a9 0x180482842559922 0x95630b825484db) (w 0x32b2138c34500a5 0x38346564025804a 0x25fc012834f013e 0x27e43387fe804b)) (q (w 0x9ce253850300b9 0x9d646287af1061 0x240213cc307001d 0x1e2c465427b9e46) (w 0x6c2140cf2304fb 0x19443c825d079a 0x21a447a88cf04d6 0x50c3bc82811136))) (q (q (w 0x241a032c15d084a 0x26d418241b184f6 0x14421c427b91ca 0x1c40be80d7018e) (w 0x7413f824100b2 0xd745a081e50396 0x50c3d0855d0b3e 0x5b449d815d084a)) (q (w 0x76032827d04f2 0xac453084b904d9 0x8cc58182ab1906 0x23fc13589550cb6) (w 0x1de400e889b119e 0x5b449d81430f8e 0x239a00ec15f0f66 0xc8c00740c784f6)))) (q (q (q (w 0x8ce343800e83cb 0x3a115c22b001d 0x6140074235846a 0x90618d800e830b) (w 0x3a136c31f001d 0x9e415d427b8642 0xa0618c800e84fb 0x3a0edc1db001d)) (q (w 0xc9400741938326 0xa2618e800e8507 0x3a145c311001d 0xc5c007428f862a) (w 0x28e051800e8523 0x3a149c76d001d 0x74c0074295991e 0x78e0f1800e83a7))) (q (q (w 0x3a0f4c1e9001d 0x7140074197832e 0x71e0e3800e838b 0x3a077c0ef001d) (w 0x47c00741138226 0xa5e277800e823f 0x3a105c20b001d 0x1304007421b8436)) (q (w 0x47608e800e8533 0x3a113c227001d 0xa74007429b9896 0x8be117800e853b) (w 0x3a118c231001d 0x2f400742398472 0x54e0a9800e817b 0x3a025c04b001d)))))) (q (q (q (q (q (w 0xe400742ab96f2 0x8f611e800e8073 0x3a10ac215001d 0x924007414b8296) (w 0x90e13c8242801f 0x842027c279009d 0x195a0e0c1bd0382 0x40c06480cb0b1a)) (q (w 0x32e6e2815c8193 0x12c4480888511a1 0x8460a7826f1382 0x9262c68b5f0ca1) (w 0x9e675e818d0979 0x4da157ccc31201 0x25411d82b58066 0xade79188968477))) (q (q (w 0x15a15dc2810279 0x6c42b0823900ca 0x846225821080cb 0x49c03280450122) (w 0x19606380b50ec6 0x84c15d85610472 0xaf632d87248577 0x12c2b082390082)) (q (w 0x15a160c1430f8e 0xaec160401d803a 0xb0605080728577 0x1ea2031c063118d) (w 0x9b409e42c39bc6 0x158411c413d8576 0x41c22f8c808593 0x194417185830eee)))) (q (q (q (w 0x5bc0f68b370736 0x226c32d895504d6 0x49c09c88f511fe 0x57421283c9028a) (w 0x24ec0a187bb0072 0xb240af87b302da 0x24209cc2bb027a 0x244258819b06f6)) (q (w 0x4e609e81390072 0x1960c2821300ca 0x4f647f9065119d 0x8cc0b88a6503d1) (w 0x23442848d9282e3 0x1de4093801d120e 0x15840b880650286 0x84200ec2bb0272))) (q (q (w 0x11404880b50ec6 0x3a00ec139003a 0x53c0388041011a 0x109407a810b02fa) (w 0xaec0a2815d02de 0x8ea007c01d1122 0x2f44da80c10796 0x50c13b87a100e2)) (q (w 0x3c02280910216 0x224415d81450462 0x7447288eb11d2 0x1042b08170801f) (w 0x3e15d801d001e 0x4da00ec0e7029d 0x42c642807101b6 0xfc2032c15d084a))))) (q (q (q (q (w 0x115c20881ed08aa 0x41408488471136 0x5ec59b817d009a 0x574212814f003a) (w 0x1ecc2e181430ef2 0x74c0f4401d82be 0x1c041e9408d82e2 0x109420186af1b26)) (q (w 0x1d3c0a1877902ba 0x2f60b6879b016a 0x18e0a187a100c6 0x2b3427884310e89) (w 0x1024253807b0882 0x41c3d487770a12 0x1ecc1e480d701ea 0x36e0ac815502be))) (q (q (w 0x76456689ef05d5 0x23c40398001071e 0x3c8c1fc840f10ca 0xd8c0e482130f52) (w 0x1c40bb8137068a 0x1c7411881bd01b6 0x24ec0a1877902ba 0x5542b0823902da)) (q (w 0x3be40d5400182b2 0x23f42fd87770a12 0xfe416087ec81b7 0x2b643d48f15071e) (w 0x36c00088990b1a 0x1e6c0a18779037a 0x62b0823902da 0x50406dc79103f9)))) (q (q (q (w 0xd1406d40e78892 0x1c400a8137083e 0x1ddc1ba80e701ae 0x226c13589030f52) (w 0x443488f511fe 0xf24336815502b2 0x8e40b6893b0462 0x105a000c12d0ac2)) (q (w 0xb3413e83930e22 0x2b6432884af0952 0x22642c683d10a62 0x112c03281551136) (w 0x53c2e1801d0432 0x1e6c11883c90002 0x8e40af87b302da 0xc2a000c00f0ac2))) (q (q (w 0x4f4481400fa08a 0x1e1a00ec00f0806 0x1f1c2b0823900c6 0x90a031c5090286) (w 0x9ac4678903010a 0x4b40aa815900c6 0x57421285610472 0x5a031c16d0f36)) (q (w 0x56427d848f079a 0x112c0858c8502aa 0x69c031814f01ca 0x1ea42848d4b003a) (w 0x10943b187730f36 0x57405a816d0586 0x3fc00085610472 0x416480408003))))))))) (q (q (q (q (q (q (q (q (w 0x23200bc1130003 0xda00ec2330ac2 0x9e469b8475057a 0x50c3e38ebd031a) (w 0x83469b4037842a 0x2031c2151d7a 0x71a01bc017006e 0x19675e818d1bb6)) (q (w 0x1040008017006e 0x2840774001802e 0x17a40294017837a 0x2162ae803784aa) (w 0x2002000c0110001 0x23604f8803057e 0x2054046819f0075 0x1c754805b0046))) (q (q (w 0x834261403b83ca 0xaac11c8179011b 0x8cc0c2801d0436 0x60403940db8ac2) (w 0x114c0868031074a 0x3640c8807a81df 0x1c40b780ef01ea 0x1df402b8251029a)) (q (w 0x1c4642824881df 0x27140a780c10896 0x3060af87b3016a 0x30400081bd01dd) (w 0x406d8193047a 0x3be0f280f88183 0x406d80c10476 0xc3410240c18326)))) (q (q (q (w 0x6d40f186451a0a 0x43c09280950366 0x36c0de80c1084e 0x292a060c1db0002) (w 0x2d44e28ea901ee 0x219c33187fc81f3 0x2d44e280d9013e 0x26c17b816d0f36)) (q (w 0x84c1e280c1001e 0x20aa04fc00101b6 0x53402b41058046 0x271404f814f01ca) (w 0x36c06080b50ee6 0x26423a409f8002 0x63413c819f1a6e 0x3e82084cebd0702))) (q (q (w 0x3af469b84bd0412 0x76c084809e821b 0x406d80c10326 0x3e401d889a813f) (w 0x27140c981db01b6 0x84c00780ef016a 0x8c17b403b81b6 0x6d4047817f1d52)) (q (w 0x12447e408f80e2 0x53c2e1824d120a 0x2d44e2808f0076 0x3c380815f0f66) (w 0x36c0b6879b0426 0x5fc12881048077 0x1c4024c0b5138a 0x6340ce810d011f))))) (q (q (q (q (w 0x30404f803b0702 0xee00080db03b6 0x404fcea90091 0x1cda060c1c900e2) (w 0x65c39a8759014a 0x50c3d080c104fe 0xad40f840a58462 0x25611880a5012a)) (q (w 0xab428d834705d5 0x1a740e5827b0092 0x16404d832b1d52 0x1660ae871d1742) (w 0x1a7414d82ab0019 0x6fc5e681f31a2a 0x794005405980b2 0x6fc5e680b90132))) (q (q (w 0x16602c8071013e 0x26e34e80ef1741 0x26c03880ef013d 0x25402c80050536) (w 0x406d803b0096 0x18e0c680628097 0x406d803b0096 0x5f464281148077)) (q (w 0x12e05a89c5029e 0x25644c82b71135 0x26e3ff8f230ff9 0x3846e6409f9002) (w 0x306148803a814b 0x227444c82bf1135 0x8cc0b482c881b7 0x4dc0198d1481c3)))) (q (q (q (w 0xce11881bd0392 0xec0a280e10196 0x3640a740c18182 0x4072906d02de) (w 0x1dcc4e2803b028a 0xee060801d016a 0x2d43b989c501c9 0x209c02b40c1829e)) (q (w 0x1f1c048810b04ee 0xe401980710286 0x60c1c080690502 0x401d80e10336) (w 0x32e10e828480d3 0xf045ed8175046d 0x174023850307f2 0x40858397094e))) (q (q (w 0x1140cd80910306 0x2d43b9874f0076 0x32a01dc0e100d2 0x20f2034c1db03ca) (w 0x34940a6883b1e46 0x19404a834702de 0xec000821300d2 0x12e038804a80d3)) (q (w 0xa0c00340cb8066 0x79410e80cb00b2 0xca003c06304d2 0x18e003819d011e) (w 0xa6c34e83291741 0x164024800500e2 0x1a40038063033a 0x1e000803b01c2)))))) (q (q (q (q (q (w 0x63404640498522 0x16600082c902e2 0x27140a28ba30065 0x15840248059016a) (w 0xd1c0134033800e 0x5bc06080f50046 0xcc05a877320da 0x12402c81450002)) (q (w 0x1e01d80070ac2 0x8e692829f1079 0x87423b85c50d09 0x11c21380310842) (w 0xec003818300ba 0x98402340278002 0x74032818300ba 0x401d8007004e))) (q (q (w 0x129c2748398803b 0x244000803b003a 0x4ca000c007008a 0x1e11b8dc1072a) (w 0x5ba00ec2470fe9 0x2d44e2817d0026 0x600880008027 0x32bc4e0844b0495)) (q (w 0x9e05a8763029e 0xc6000828102c1 0xcfa019c1610001 0x311401dc1e50506) (w 0xc413d814b01d2 0x582023c0010ef6 0x12600080470512 0xa6c02cc2830019)))) (q (q (q (w 0x18e00082530556 0x186020862900c1 0x124023828f00c5 0x1260a98000808f) (w 0xda4031c22f0701 0x61402380010ef6 0x20ac0a682fc80cb 0x18a034c899111a)) (q (w 0x402382230ef6 0x9b4019404780ca 0x79472f4033808e 0x181444c40638506) (w 0x53c02b80351136 0x5140008039073e 0x1242af8033008e 0x146c06c8060806b))) (q (q (w 0x2e8405a89830172 0x3940be814f00e2 0x514000877b02de 0x1dcc4e28033008e) (w 0xd60248035016a 0x43bd809903a1 0x9040b4803480c3 0x14443c64035808e)) (q (w 0x6432d834b1002 0x15c0c48041030e 0xe405181830ef6 0x6601a80330002) (w 0x412980630471 0x1c1e040338066 0x1dcc0488045028a 0xcc01a8019016a))))) (q (q (q (q (w 0xd40c18381008e 0x7dc2c98286800f 0x52c0b040198ef6 0x6600080070032) (w 0x157c55f81c50449 0x1c00c818503b6 0x89c11240338002 0x1c00c81ad0066)) (q (w 0x53401140078002 0x46a00cc67f0cb2 0x6e2011c46907b2 0x43bd8faf0126) (w 0x3ab405b82068067 0x3a4119803317da 0x4018829b0296 0x3a402c403383ca))) (q (q (w 0xc400080a30abe 0x12c5d040338066 0xce0f28032806b 0x2e4141800b00c1) (w 0xe6000877b038e 0x4c450980bd1a49 0x347d7807102fa 0x27143bd87870072)) (q (w 0x1e9c0a187c7016a 0x42af80e90002 0x10601980490062 0x93c43780f1014d) (w 0x1dec01c8009001a 0x1354000855f01d2 0xcc0188041000e 0x93c01a40398092)))) (q (q (q (w 0x1dec01c8d43067e 0x1242af80e90066 0xce0f280310002 0x772011cca50045) (w 0x2d44e28773166e 0x28c2af8023029e 0x8e01981450002 0xd63d3812d0565)) (q (w 0xc4c02d80a5138d 0x5bc07a80fd006a 0x271459b814f028a 0x47c0a28069016a) (w 0x400380330046 0x52c095855e8047 0x1dec0c58d1519e2 0x5c05081c08067))) (q (q (w 0x353c34683de802f 0x5e003801701fe 0x3a400b803b1a85 0x1143bd811f0abe) (w 0x401880330046 0x3ec4088401783ca 0x38cc00081690532 0x400380170b62)) (q (w 0x5c0d6811c802f 0x1182000c001000e 0x1e0b689a71a1e 0x22c1c7814d15e5) (w 0x1e9c0c4843b07f2 0x2d43b980571b86 0x8e6ad8a4a802f 0xc601184d701f5))))))) (q (q (q (q (q (q (w 0x8d42098be9002d 0xc409040178466 0xa14094804507f2 0xa0c1058057026a) (w 0x1f1c05a89c50502 0x416280170286 0x1e9c6858a4a802f 0x66407580d48063)) (q (w 0xbc2538031007a 0x8ac0068dc30312 0x50c3e380b5138a 0x1e741dd8522801b) (w 0x67c21483dd0186 0x15841198057001a 0x197c1d88450801b 0x342c1ba812316fa))) (q (q (w 0x8c392846b01c6 0x370c3d38121005e 0x4c402b8983108a 0x50c3e380b5138a) (w 0x36006823317d2 0x240068283031d 0x3232004c001002e 0x3614688791c32)) (q (w 0x2a200bc23300bd 0x21c11088fd0bf6 0x5c04a800f045a 0x2600482130002) (w 0x942007c7630049 0x15c036800d1dde 0x1c1518deb1b1e 0x4115861d050a)))) (q (q (q (w 0x2082006c0090426 0x27a00bca4b01ee 0x290423180171bd6 0xa0c02b800b029a) (w 0x2d44e280950416 0x2434e800d0516 0x284a004c2130002 0x67c1cb816f0376)) (q (w 0x37ac5828ed10306 0x83c0fa400d829e 0x2ba00bc4a70322 0x5c33f86831cce) (w 0x60c0cf800d0f4e 0x28c0038deb160a 0x84c000822b050a 0x640b240078012))) (q (q (w 0x24e2006c1430f8e 0x129c006814f16fa 0x66406387a7032a 0x2d44e28095033e) (w 0x2c14142400d8306 0x36109800d0eb6 0x5e7f380790135 0x5c11085f504c5)) (q (w 0x84c04a8009001a 0x4003816d134e 0x3b4400780b4800f 0x374056814f1bd6) (w 0x8cc14d800504f6 0x262b082950c3a 0x27143d98a95048d 0x343c02b80b502be))))) (q (q (q (q (w 0x374056814f0012 0x37c00282ad1822 0xa0c14d827b0c3a 0x15840008233052a) (w 0x67c0d04009800e 0x3e1d78126801b 0x3dc48083a91005 0x292c6f58296802f)) (q (w 0x2d44e280571a8a 0x8e54a88008033 0x36c02b80171fce 0x2400c80b5138a) (w 0x2fc413740098002 0x1d8c168844b0cb2 0x374056814f016a 0x187400282ad1822))) (q (q (w 0x8cc14a829b04f6 0x388410340058ac2 0x67c00740179d5a 0x661418017160a) (w 0x20fc325807d1041 0x6444d8d251602 0x50c3e380b5138a 0x13541e74019800a)) (q (w 0x2cba012ce670cfe 0x2740f78b610cb2 0xbe05a89c501ea 0x3b4438180b703dd) (w 0x353c012802f0626 0x1f1c00b800f02b6 0x2d44e282830286 0x3f9c011883e802f)))) (q (q (q (w 0x6405a89c5002e 0x40038009000a 0x35c027817c800b 0x260898004800f) (w 0x2d44e29039000d 0xb92003c16d134e 0x6da00bc2b105f6 0x41842058c830ad2)) (q (w 0x41c10f82170aba 0x40e411080070192 0x5b449d89a701ae 0x26440ea80170f66) (w 0x10ac163401982be 0xcf43d183f90047 0x185c05f80b1021e 0x5b449d80b51306))) (q (q (w 0x914428813e804b 0x320c203830503be 0x84463855d0572 0x21c03c8025119a) (w 0x5c00c80710106 0x1ecc4c8816d1276 0x6600081d502be 0x80410f84111f05)) (q (w 0x79c11080c9020e 0x15fc0af87b301ae 0x860b6893b03aa 0x1e44688ee11005) (w 0x15fc2ce8021010e 0x6443682af120a 0x5b449d862703aa 0x10d43ca40198002)))))) (q (q (q (q (q (w 0x24c405d83790b5a 0x50c3dd81cd05c2 0x2ea012c1070cb6 0x99c20382ff0402) (w 0xbe012801704ca 0x35c0be80c9020e 0x50c3dd80b5138a 0x1ecc4c8816d134e)) (q (w 0x23f4476886102be 0x1e7c03940318cb6 0x1ff430b80b10856 0x1c404380791196) (w 0x400c89010062 0x10ac13840198c4e 0x180402680808063 0x884182825d002a))) (q (q (w 0x3cc1da80ce802b 0x6c0d1403397a6 0x5f4028803303ae 0x1f1c05a89c501ae) (w 0x1eec0b6893b0736 0x110c5e940338286 0x379c08784111122 0xcc038808300fe)) (q (w 0x2264329839b01a2 0x9242c6889d16be 0x644238893112e 0x57c3dd893b0f66) (w 0x4004814302da 0x199412c4019800a 0x754175810b029e 0xce000815f1322)))) (q (q (q (w 0xdcc1ab82031dcd 0x754394857f15ce 0x399c1a28c6a806b 0x53c332807b0086) (w 0x40ea80f50216 0xfe46ea80228073 0x1674196814e8047 0x5b449d8581081a)) (q (w 0x8e01180528077 0x1e446582a70ff9 0x1574010403d810e 0x5b44d39039000e) (w 0x1ffc018803a800f 0x1d0401a855d0c9e 0xae422384110f2a 0xcf401c80330352))) (q (q (w 0x19b43138617017e 0x57c4c8816d1276 0x21c041807103aa 0x86000807900fe) (w 0xb2c0fc84070029 0x5bc17482eb019a 0x41840d1837301ce 0x233446388510aba)) (q (w 0x20c043807f0042 0x19b431381d5000e 0x57c4c8816d1276 0x22403d40078002) (w 0x3f40a7881d09ba 0x271406b8c8501ea 0x2e2200ac007016a 0x3b6430b842b0542))))) (q (q (q (q (w 0x1e401e88cb0ffa 0x40038015010e 0x2600280190012 0x1dac34285f90291) (w 0xa743098b831f3a 0x560a187c70c4e 0x19840d284f50231 0x1f1c449823f039e)) (q (w 0x10442d740218286 0x99400d83730402 0x1a0a00dc1a303f6 0x14400d80211f3a) (w 0x189c06b817d0192 0x27140c888470cda 0x1ecc0b689a7016a 0x22642c6889702be))) (q (q (w 0x185c21580848037 0x6c0388de7156e 0x5b449d80151132 0x6400488970322) (w 0x2600285610002 0x560c189b103cd 0xcac15482a51dad 0x60c00a80790506)) (q (w 0x3b6200ac0010336 0x1400a81631316 0x160f280090306 0x502004c35d1045) (w 0x1d6c759401586e6 0x204c0cc8019960a 0x79407e80a30fe6 0x2714781816f00ee)))) (q (q (q (w 0x40028145016a 0x140c5a288908037 0xa4c1c784ff15e6 0x22343f6861d0202) (w 0x3c0c0be80710036 0x2d403b89c50ee6 0x44c00281450ac2 0x1d4472401b8002)) (q (w 0x1ff440e8199025a 0x53c0b780fd1e06 0x405a89c5166e 0x16940a04021828a) (w 0x41840d187e71006 0x43c3d181270856 0xc6058861703aa 0xcf40188029000d))) (q (q (w 0x7540b6893b017e 0x16840a040078002 0x1ffc3f390610346 0x542bf402983aa) (w 0x24ec434826b0e52 0x201a018c1d502da 0xd140a0804309ba 0x49c83081a30b42)) (q (w 0x75407e80f501b2 0x26004881e8067 0x101a01ac19900e9 0x6c463c85690b46) (w 0x49c2ae906106ba 0xa40198009006a 0x5b449d80070062 0x324781801300ee)))))))) (q (q (q (q (q (q (w 0x5bc07e815f0f66 0x53c0be807f00e2 0x51405a89c5166e 0x1400d802103aa) (w 0x540d140078002 0x1c466885120c2 0x5b449d802103aa 0x5f403f816f00ee)) (q (w 0x51400d80b5138a 0x160a003c001000a 0x96c069838f082a 0x2542fd8ad904be) (w 0x1e240a187a11136 0x16340b5879902be 0x260388899112e 0x2430b842b006d))) (q (q (w 0x5f43f6888d00e2 0x163444b8f0300ee 0x57c2128789000e 0x1400d814502ba) (w 0xb41cf40078002 0x5bc59b83328013 0x782009c15d084a 0x4310800919e2)) (q (w 0x56237814e8013 0x3a00dc11f000d 0x36469281430f8e 0x2714642814f02fa) (w 0x3e00d80d7016a 0x113a00cc1e50031 0x192c21f88790812 0x204c4188eef04ea)))) (q (q (q (w 0x214400c8199033e 0x20c0438173118e 0x2d44e2800f1a1e 0x129c097400f8002) (w 0xfb44758395032a 0xb7c12b84068043 0x2ec133801705fe 0x49c010865b004a)) (q (w 0xda40f5859d01b2 0x50c3dd871d0aee 0x7fc313815f0f66 0x26e4000903902fa) (w 0x41c08180f502ba 0x2714642814f01ae 0x234200bc55f016a 0x231c4668b95005e))) (q (q (w 0x40e40818107002e 0x27142bb80d702fa 0x57438e89b9016a 0x7fc31381430f76) (w 0x59200bc0010abe 0x2cc253814d0a22 0x50c3dd81eb0b3a 0x23441b488310782)) (q (w 0x7fc00b8087172a 0x1dcc2af8007001e 0x3e00d8001016a 0x47c2af80090029) (w 0xd64278806e802b 0x9c1b88481035e 0x53c0af87b3072e 0xfe412d8150802f))))) (q (q (q (q (w 0x1e842fd8c2b01da 0x3409340218286 0xd8447440258ffe 0x844348fe7001a) (w 0x15dc5f981c30b3a 0xa603886210792 0x15420f850d082d 0x196c15c8c3f0b52)) (q (w 0x5c006801d1006 0x842fd85690e86 0x20c03f83c90aee 0x57c3d981430f8e) (w 0x94014816b0f32 0x4c0bb862100f2 0x157c004814f00e2 0x1c00780150036))) (q (q (w 0x4ec01540178002 0x5c7f3800d11d2 0x53c0bb80250052 0x6c2af80090026) (w 0x400a807100f2 0x26003800f0c42 0x335c5dd82090451 0xd1401140138c42)) (q (w 0x9c3bc807100f2 0x7fc310814301ae 0x157c009814f0216 0x1f941c78d10802b) (w 0x1c403c8157001a 0x4c0a7801508de 0x4004801b0abe 0x26003800f0c42)))) (q (q (q (w 0x46f382511055 0xc062400d8012 0x240c88007001a 0x1d6c08b40038022) (w 0x1e0f28183108a 0x1f7c0a6824d1079 0x1dcc4e280450782 0x66c0858091016a)) (q (w 0x47c00080030122 0x343c04380188013 0x66c085818304ee 0x51400080030122) (w 0x260088009000a 0x360c18b05000d 0x1404038838f00d5 0x3e05a877304ee))) (q (q (w 0x15a003cbf3000d 0x1c04887a70866 0x21dc02e40078006 0x66c0858183007e) (w 0x4e00180910022 0x5342068345001d 0x440cd810b0896 0x1d8c00980570122)) (q (w 0x1c0048621016a 0x3442240078006 0xe5c13989f0801b 0x140858145001a) (w 0x2d43b980110336 0xc0488183000e 0x7940058096800b 0x19c000801f028e)))))) (q (w 0x59c05582a50306 0x58c1dc834d084e 0x60c00480050c2e 0x6) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h31 h45 h55 h57 h59 h61 h62 h78 h79 h92 h94 h95 h96 h97 h109 h123 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have good : Claims4 f s2500260 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3914,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z983 18),Z2018,(R u62 Z2762 62)⟩,⟨⟨(R u15 Z315 15),Z4028,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1185,Z2172,(R (R Z3121 u92 92) u123 123)⟩,⟨⟨Z522,Z4156,Z522,Z522⟩,Z1404,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3524⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1829 98),(R (R Z2619 u55 55) u59 59),Z3764⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3936,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1044,Z2042,(R u127 Z2849 127)⟩,⟨⟨Z353,Z4053,Z353,Z353⟩,Z1224,(R Z2220 u123 123),(R u127 Z3260 127)⟩,⟨(R Z563 u79 79),(R Z1499 u95 95),(R (R (R Z2379 u78 78) u109 109) u126 126),Z3591⟩,⟨(R (R Z825 u78 78) u79 79),Z1894,Z2653,Z3826⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z3959 u78 78),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1077 18),Z2064,(R Z2906 u128 128)⟩,⟨⟨Z405,Z4099,Z405,Z405⟩,Z1267,Z2241,Z3333⟩,⟨(R Z616 u92 92),(R u98 Z1742 98),Z2465,Z3651⟩,⟨(R u82 Z909 82),(R u98 Z1943 98),Z2693,Z3861⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4005,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2122 34),(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u65 Z450 65),Z4133,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1349,Z2262,Z3456⟩,⟨(R (R (R Z666 u78 78) u79 79) u109 109),Z1789,(R (R Z2538 u97 97) u121 121),Z3721⟩,⟨Z950,Z1990,Z2734,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3921,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1000 82),Z2025,Z2782⟩,⟨⟨Z323,Z4034,Z323,Z323⟩,(R Z1208 u32 32),(R (R Z2191 u47 47) u59 59),(R (R (R Z3175 u109 109) u121 121) u126 126)⟩,⟨(R u15 Z530 15),(R (R (R Z1469 u30 30) u31 31) u61 61),(R u62 (R u45 Z2332 45) 62),Z3540⟩,⟨(R u15 Z781 15),(R u98 Z1839 98),Z2627,Z3787⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3943 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1053,Z2046,Z2871⟩,⟨⟨Z378,Z4058,Z378,Z378⟩,(R u96 Z1228 96),Z2224,(R u63 (R u62 Z3267 62) 63)⟩,⟨Z573,(R u96 (R u94 Z1646 94) 96),(R u127 Z2425 127),Z3596⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1906 34),Z2664,Z3830⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3984,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1103 82),(R u57 (R u45 Z2070 45) 57),(R Z2911 u128 128)⟩,⟨⟨(R u1 Z420 1),Z4107,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1288,Z2245,Z3341⟩,⟨(R u15 Z620 15),Z1752,Z2472,Z3682⟩,⟨(R u82 (R Z916 u66 66) 82),Z1958,Z2699,Z3874⟩⟩,⟨⟨⟨Z261,Z4009,Z261,Z261⟩,Z1156,Z2140,(R (R Z3013 u121 121) u126 126)⟩,⟨⟨Z472,Z4137,Z472,Z472⟩,(R (R Z1366 u31 31) u59 59),Z2268,Z3463⟩,⟨Z680,(R Z1795 u97 97),(R u34 (R u18 Z2557 18) 34),Z3729⟩,⟨Z961,Z1999,Z2744,Z3899⟩⟩⟩,⟨⟨⟨⟨Z88,Z3926,Z88,Z88⟩,(R Z1021 u92 92),Z2029,(R Z2805 u126 126)⟩,⟨⟨Z336,Z4041,Z336,Z336⟩,(R u96 Z1213 96),Z2197,(R u62 (R Z3198 u61 61) 62)⟩,⟨Z546,(R u94 Z1478 94),(R u62 (R u45 Z2339 45) 62),Z3553⟩,⟨Z788,(R u45 Z1854 45),(R Z2641 u123 123),Z3793⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3949 u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1064,Z2053,(R Z2881 u55 55)⟩,⟨⟨Z388,Z4063,Z388,Z388⟩,(R u57 Z1239 57),Z2229,Z3317⟩,⟨Z581,(R u34 (R u1 Z1668 1) 34),Z2450,Z3633⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1917 34),Z2678,Z3835⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3993,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1115 82),(R u57 (R u45 Z2083 45) 57),(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨(R u1 Z426 1),Z4112,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u94 (R u82 Z1319 82) 94),Z2253,Z3385⟩,⟨(R u45 Z628 45),Z1764,(R Z2482 u128 128),Z3688⟩,⟨Z926,Z1971,Z2710,Z3878⟩⟩,⟨⟨⟨Z300,Z4017,Z300,Z300⟩,Z1167,(R u98 Z2152 98),(R Z3092 u59 59)⟩,⟨⟨(R (R Z506 u66 66) u78 78),Z4143,(R (R Z506 u66 66) u78 78),(R (R Z506 u66 66) u78 78)⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2275,Z3488⟩,⟨(R Z695 u30 30),(R u34 Z1801 34),(R u98 (R u82 Z2583 82) 98),Z3738⟩,⟨Z966,Z2007,Z2749,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3932,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1032,Z2034,(R u127 Z2841 127)⟩,⟨⟨(R Z348 u79 79),Z4045,(R Z348 u79 79),(R Z348 u79 79)⟩,(R u96 Z1217 96),Z2205,(R u62 (R (R Z3202 u30 30) u61 61) 62)⟩,⟨Z558,(R u94 Z1482 94),Z2344,Z3577⟩,⟨(R u96 Z820 96),(R u45 Z1872 45),(R Z2645 u123 123),Z3803⟩⟩,⟨⟨⟨Z159,(R Z3954 u78 78),Z159,Z159⟩,Z1071,Z2058,Z2897⟩,⟨⟨Z401,Z4088,Z401,Z401⟩,(R u57 Z1251 57),Z2235,Z3325⟩,⟨Z598,(R u98 Z1736 98),(R Z2459 u47 47),Z3641⟩,⟨(R u82 Z902 82),(R u98 Z1932 98),Z2682,Z3854⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3999,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1130,(R (R (R Z2115 u97 97) u109 109) u121 121),Z2965⟩,⟨⟨(R u65 Z441 65),Z4118,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u94 (R u82 Z1332 82) 94),Z2257,Z3405⟩,⟨(R u45 (R u15 Z633 15) 45),Z1769,(R Z2487 u128 128),Z3707⟩,⟨Z937,(R (R Z1984 u47 47) u55 55),(R (R Z2724 u55 55) u61 61),Z3882⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4023,(R u15 Z308 15),(R u15 Z308 15)⟩,(R Z1179 u95 95),(R u98 Z2161 98),Z3111⟩,⟨⟨Z516,Z4149,Z516,Z516⟩,Z1397,(R u45 Z2294 45),Z3496⟩,⟨(R (R u15 Z746 15) u47 47),(R u34 Z1813 34),Z2597,Z3758⟩,⟨(R u18 Z972 18),Z2011,Z2753,Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3916,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z985 18),Z2019,(R u62 Z2767 62)⟩,⟨⟨(R u15 Z317 15),Z4029,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1188,Z2174,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨(R u15 Z524 15),Z4158,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1410,Z2329,Z3536⟩,⟨Z777,(R u98 Z1836 98),(R (R Z2620 u55 55) u59 59),Z3773⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3938,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1048,Z2043,(R u127 Z2850 127)⟩,⟨⟨Z366,Z4054,Z366,Z366⟩,(R u96 Z1225 96),(R Z2221 u123 123),(R (R u127 (R (R Z3263 u95 95) u123 123) 127) u128 128)⟩,⟨Z565,(R u96 (R u94 Z1527 94) 96),(R (R (R Z2380 u78 78) u109 109) u126 126),Z3593⟩,⟨Z830,(R (R Z1900 u97 97) u109 109),Z2654,Z3827⟩⟩,⟨⟨⟨Z194,Z3981,Z194,Z194⟩,(R u18 Z1083 18),(R u45 Z2065 45),(R Z2907 u128 128)⟩,⟨⟨Z406,Z4103,Z406,Z406⟩,Z1273,Z2242,Z3335⟩,⟨(R Z617 u92 92),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2466,Z3661⟩,⟨(R u82 Z910 82),(R u98 Z1944 98),Z2695,Z3866⟩⟩,⟨⟨⟨Z244,Z4006,Z244,Z244⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2126 34),(R u62 Z2977 62)⟩,⟨⟨(R u65 Z452 65),Z4134,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1355,Z2265,Z3458⟩,⟨(R (R (R Z667 u78 78) u79 79) u109 109),Z1790,(R (R Z2539 u97 97) u121 121),Z3722⟩,⟨Z951,Z1993,Z2735,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3922,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1008 82),Z2026,Z2783⟩,⟨⟨Z329,Z4036,Z329,Z329⟩,(R u96 Z1210 96),(R (R Z2193 u47 47) u59 59),(R u62 Z3188 62)⟩,⟨(R u15 Z531 15),(R (R (R Z1470 u30 30) u31 31) u61 61),(R u45 Z2333 45),Z3542⟩,⟨(R u15 Z782 15),(R u98 Z1840 98),Z2630,Z3789⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3944 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1058,Z2047,Z2873⟩,⟨⟨Z385,Z4059,Z385,Z385⟩,Z1231,Z2226,(R u63 Z3269 63)⟩,⟨Z574,(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),(R (R Z2430 u79 79) u109 109),Z3613⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1910 34),Z2665,Z3831⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3985,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u94 (R u82 Z1107 82) 94),(R u57 (R u45 Z2076 45) 57),(R u57 Z2920 57)⟩,⟨⟨(R u1 Z421 1),Z4108,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1290 18),Z2247,Z3343⟩,⟨(R u15 Z621 15),Z1754,Z2474,Z3683⟩,⟨Z917,Z1959,Z2700,Z3875⟩⟩,⟨⟨⟨Z262,Z4010,Z262,Z262⟩,Z1158,(R u98 Z2145 98),(R (R Z3016 u121 121) u126 126)⟩,⟨⟨Z489,Z4139,Z489,Z489⟩,(R (R Z1367 u31 31) u59 59),Z2269,Z3464⟩,⟨(R Z692 u30 30),(R Z1796 u97 97),(R u34 (R u18 Z2560 18) 34),Z3733⟩,⟨Z962,Z2002,Z2746,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3928,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1023,Z2030,(R u127 Z2834 127)⟩,⟨⟨Z342,Z4042,Z342,Z342⟩,Z1214,Z2198,(R u62 (R (R Z3199 u30 30) u61 61) 62)⟩,⟨Z547,(R u94 Z1479 94),(R u62 Z2341 62),Z3560⟩,⟨Z790,(R u45 Z1860 45),(R Z2642 u123 123),Z3794⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3950 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1065,Z2054,(R Z2883 u55 55)⟩,⟨⟨Z389,Z4079,Z389,Z389⟩,(R u57 Z1242 57),Z2230,Z3318⟩,⟨Z587,(R u34 (R u1 Z1669 1) 34),(R Z2456 u47 47),Z3635⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1918 34),Z2679,Z3837⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3994,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u94 (R u82 Z1119 82) 94),Z2094,(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨Z429,Z4115,Z429,Z429⟩,(R u82 Z1322 82),Z2254,Z3392⟩,⟨(R u15 Z630 15),Z1765,(R Z2484 u128 128),Z3689⟩,⟨Z934,(R (R Z1979 u47 47) u55 55),Z2719,Z3879⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4018,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1168,(R u98 Z2154 98),(R Z3093 u59 59)⟩,⟨⟨(R (R Z510 u66 66) u78 78),Z4144,(R (R Z510 u66 66) u78 78),(R (R Z510 u66 66) u78 78)⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u45 Z2281 45),Z3489⟩,⟨(R u15 Z725 15),(R u34 Z1802 34),(R u98 (R u82 Z2586 82) 98),Z3739⟩,⟨Z967,Z2008,Z2750,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3933,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1037,Z2039,(R u127 Z2843 127)⟩,⟨⟨(R Z350 u79 79),Z4046,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1218,Z2211,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨(R Z559 u79 79),(R u94 Z1483 94),(R u62 Z2345 62),Z3578⟩,⟨Z821,Z1875,(R Z2646 u123 123),Z3806⟩⟩,⟨⟨⟨Z173,(R Z3955 u78 78),Z173,Z173⟩,Z1072,Z2059,Z2898⟩,⟨⟨Z402,Z4091,Z402,Z402⟩,Z1256,Z2236,Z3327⟩,⟨(R Z612 u92 92),(R u98 Z1737 98),(R Z2460 u47 47),Z3642⟩,⟨(R u82 Z903 82),(R u98 Z1936 98),Z2690,Z3858⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4000,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1132,(R (R (R Z2116 u97 97) u109 109) u121 121),(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u65 Z443 65),Z4119,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1341,Z2258,Z3432⟩,⟨(R u45 (R u15 Z634 15) 45),Z1770,Z2488,Z3716⟩,⟨Z940,Z1985,(R (R Z2726 u55 55) u61 61),Z3883⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4025,(R u15 Z309 15),(R u15 Z309 15)⟩,(R Z1180 u95 95),(R u98 Z2163 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u15 Z517 15),Z4150,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1398,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3505⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u98 Z1826 98),Z2610,Z3759⟩,⟨(R u18 Z973 18),Z2013,(R u62 Z2755 62),Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3918 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z997 82),Z2020,(R u62 Z2768 62)⟩,⟨⟨(R u15 Z318 15),Z4030,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1192,Z2179,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R u15 Z525 15),Z4160,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1414,(R u45 Z2330 45),Z3538⟩,⟨(R u15 Z778 15),(R u98 Z1837 98),Z2623,Z3774⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3941 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1051,Z2044,(R u127 Z2852 127)⟩,⟨⟨Z374,Z4056,Z374,Z374⟩,(R u96 Z1226 96),(R Z2222 u123 123),(R u63 (R u62 Z3265 62) 63)⟩,⟨Z569,(R u96 (R u94 Z1528 94) 96),(R u127 Z2414 127),Z3594⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1903 u97 97) u109 109),Z2655,Z3828⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3982,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1089 18),(R u57 Z2067 57),(R Z2909 u128 128)⟩,⟨⟨(R u1 Z408 1),Z4105,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1285 u121 121),Z2243,Z3337⟩,⟨Z618,Z1746,Z2468,Z3670⟩,⟨(R u82 Z912 82),(R u98 Z1948 98),Z2696,Z3868⟩⟩,⟨⟨⟨Z247,Z4007,Z247,Z247⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2131 34),(R u62 Z2978 62)⟩,⟨⟨Z460,Z4135,Z460,Z460⟩,(R (R Z1363 u31 31) u59 59),Z2266,Z3460⟩,⟨(R (R (R Z668 u78 78) u79 79) u109 109),Z1792,Z2541,Z3724⟩,⟨Z952,Z1994,Z2736,(R Z3896 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3923,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1009 82),Z2027,Z2795⟩,⟨⟨Z330,Z4038,Z330,Z330⟩,Z1211,(R (R Z2195 u47 47) u59 59),(R u62 Z3191 62)⟩,⟨Z541,(R (R (R Z1471 u30 30) u31 31) u61 61),(R u62 (R u45 Z2335 45) 62),Z3543⟩,⟨(R u15 Z784 15),(R u98 Z1841 98),Z2636,Z3791⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3945 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1059,Z2051,Z2878⟩,⟨⟨Z386,Z4060,Z386,Z386⟩,Z1235,Z2227,(R u63 Z3270 63)⟩,⟨Z575,(R u34 (R u1 Z1663 1) 34),Z2435,Z3620⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1911 34),Z2670,Z3832⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3986,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1109 82),(R u45 Z2077 45),(R u57 Z2922 57)⟩,⟨⟨(R u1 Z423 1),Z4109,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1297 18),Z2250,Z3349⟩,⟨(R u45 (R u15 Z622 15) 45),Z1755,Z2476,Z3684⟩,⟨Z922,Z1962,Z2706,Z3876⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4013,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1161,(R u98 Z2148 98),Z3071⟩,⟨⟨Z495,Z4141,Z495,Z495⟩,Z1381,Z2271,Z3465⟩,⟨Z693,Z1799,(R u34 (R u18 Z2561 18) 34),Z3735⟩,⟨Z963,Z2005,Z2747,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3929,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1025,Z2031,(R u127 Z2837 127)⟩,⟨⟨Z345,Z4043,Z345,Z345⟩,Z1215,Z2200,(R u62 (R (R Z3200 u30 30) u61 61) 62)⟩,⟨Z548,(R u94 Z1480 94),Z2342,Z3574⟩,⟨Z792,(R u45 Z1866 45),Z2643,Z3799⟩⟩,⟨⟨⟨Z146,(R Z3952 u78 78),Z146,Z146⟩,Z1069,Z2055,(R Z2884 u55 55)⟩,⟨⟨Z398,Z4081,Z398,Z398⟩,Z1247,Z2231,Z3319⟩,⟨Z588,(R u34 (R Z1729 u2 2) 34),(R Z2457 u47 47),Z3637⟩,⟨(R u18 Z894 18),(R u34 Z1922 34),Z2680,Z3840⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3995,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u94 (R u82 Z1120 82) 94),(R (R (R Z2111 u97 97) u109 109) u121 121),(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨(R u65 Z434 65),Z4116,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1323 82),Z2255,Z3395⟩,⟨(R u45 (R u15 Z631 15) 45),Z1766,(R Z2485 u128 128),Z3690⟩,⟨Z935,(R (R Z1982 u47 47) u55 55),(R (R Z2721 u55 55) u61 61),Z3880⟩⟩,⟨⟨⟨Z306,Z4020,Z306,Z306⟩,(R Z1176 u95 95),(R u98 Z2157 98),(R Z3094 u59 59)⟩,⟨⟨Z512,Z4145,Z512,Z512⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),(R u45 Z2283 45),Z3491⟩,⟨(R u15 Z726 15),(R u34 Z1810 34),(R u98 (R u82 Z2587 82) 98),Z3741⟩,⟨Z969,Z2009,Z2751,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3934,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1038,Z2040,(R u127 Z2846 127)⟩,⟨⟨(R Z351 u79 79),Z4048,(R Z351 u79 79),(R Z351 u79 79)⟩,(R u96 Z1222 96),(R Z2217 u123 123),(R u127 Z3254 127)⟩,⟨(R Z560 u79 79),Z1491,(R u62 Z2348 62),Z3579⟩,⟨(R u96 Z822 96),Z1881,Z2647,Z3816⟩⟩,⟨⟨⟨Z184,(R Z3956 u78 78),Z184,Z184⟩,Z1074,Z2060,Z2901⟩,⟨⟨Z403,Z4093,Z403,Z403⟩,Z1262,Z2239,Z3328⟩,⟨(R Z614 u92 92),(R u98 Z1739 98),Z2462,Z3644⟩,⟨(R u82 Z906 82),(R u98 Z1937 98),Z2691,Z3859⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4002,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1135,Z2117,(R u57 Z2969 57)⟩,⟨⟨(R u65 Z446 65),Z4120,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1343,Z2259,Z3434⟩,⟨(R u45 Z637 45),Z1777,(R u57 Z2499 57),Z3718⟩,⟨Z948,Z1986,Z2731,Z3884⟩⟩,⟨⟨⟨Z310,Z4026,Z310,Z310⟩,(R Z1181 u95 95),Z2166,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨(R u15 Z518 15),Z4153,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1402,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3517⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u98 Z1827 98),(R (R Z2615 u55 55) u59 59),Z3762⟩,⟨(R u18 Z974 18),Z2016,Z2757,Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3920,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z999 82),Z2021,Z2776⟩,⟨⟨(R u15 Z320 15),Z4032,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1201,Z2185,(R u127 Z3165 127)⟩,⟨⟨(R u15 Z529 15),Z4163,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1447,(R u45 Z2331 45),Z3539⟩,⟨(R u15 Z779 15),(R u98 Z1838 98),Z2624,Z3786⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3942 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1052,Z2045,Z2859⟩,⟨⟨Z377,Z4057,Z377,Z377⟩,Z1227,Z2223,(R u63 (R u62 Z3266 62) 63)⟩,⟨Z572,(R (R u94 (R Z1551 u78 78) 94) u126 126),(R u127 Z2416 127),Z3595⟩,⟨(R u18 (R u1 Z836 1) 18),Z1905,Z2656,Z3829⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3983,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1095 18),Z2068,(R Z2910 u128 128)⟩,⟨⟨(R u1 Z417 1),Z4106,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1286 u121 121),Z2244,Z3339⟩,⟨(R u15 Z619 15),Z1751,Z2470,Z3680⟩,⟨(R u82 Z914 82),(R u98 Z1949 98),Z2697,Z3873⟩⟩,⟨⟨⟨Z249,Z4008,Z249,Z249⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2137 34),Z3007⟩,⟨⟨Z471,Z4136,Z471,Z471⟩,(R (R Z1364 u31 31) u59 59),Z2267,Z3462⟩,⟨Z675,(R Z1794 u97 97),(R u34 (R u18 Z2551 18) 34),Z3726⟩,⟨Z960,Z1997,Z2743,Z3898⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3924,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1012 82),Z2028,(R Z2804 u126 126)⟩,⟨⟨Z332,Z4039,Z332,Z332⟩,Z1212,(R (R Z2196 u47 47) u59 59),(R u62 Z3194 62)⟩,⟨Z542,(R (R Z1473 u31 31) u61 61),(R u62 (R u45 Z2337 45) 62),Z3547⟩,⟨(R u15 Z786 15),Z1852,Z2639,Z3792⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3947 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1063,Z2052,(R Z2880 u55 55)⟩,⟨⟨Z387,Z4061,Z387,Z387⟩,Z1236,Z2228,(R u63 Z3272 63)⟩,⟨Z579,(R u34 (R u1 Z1666 1) 34),Z2446,Z3632⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1916 34),Z2673,Z3833⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3991,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u94 (R u82 Z1113 82) 94),(R u57 Z2080 57),(R u57 Z2932 57)⟩,⟨⟨(R u1 Z424 1),Z4110,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1303 18),Z2252,Z3375⟩,⟨(R u45 Z625 45),Z1763,Z2479,Z3686⟩,⟨Z924,Z1965,Z2707,Z3877⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u78 78),Z4014,(R (R Z298 u66 66) u78 78),(R (R Z298 u66 66) u78 78)⟩,Z1162,(R u98 Z2151 98),Z3086⟩,⟨⟨Z501,Z4142,Z501,Z501⟩,(R (R Z1388 u92 92) u95 95),Z2273,Z3467⟩,⟨(R Z694 u30 30),(R u34 Z1800 34),(R u98 (R u82 Z2577 82) 98),Z3737⟩,⟨Z964,Z2006,Z2748,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3931,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1027,Z2032,(R u127 Z2840 127)⟩,⟨⟨(R Z347 u79 79),Z4044,(R Z347 u79 79),(R Z347 u79 79)⟩,(R u96 Z1216 96),Z2203,(R u62 (R (R Z3201 u30 30) u61 61) 62)⟩,⟨Z554,(R u94 Z1481 94),(R u62 Z2343 62),Z3575⟩,⟨Z795,(R u45 Z1867 45),(R Z2644 u123 123),Z3800⟩⟩,⟨⟨⟨Z158,(R Z3953 u78 78),Z158,Z158⟩,Z1070,Z2057,Z2891⟩,⟨⟨Z400,Z4085,Z400,Z400⟩,(R u57 Z1248 57),Z2233,Z3321⟩,⟨Z590,(R u98 Z1735 98),(R Z2458 u47 47),Z3639⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1924 34),Z2681,Z3841⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3996,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1129,(R (R Z2112 u97 97) u109 109),(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨(R u65 Z440 65),Z4117,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u94 (R u82 Z1331 82) 94),Z2256,Z3399⟩,⟨(R u15 Z632 15),Z1768,(R Z2486 u128 128),Z3691⟩,⟨Z936,(R (R Z1983 u47 47) u55 55),(R (R Z2722 u55 55) u61 61),Z3881⟩⟩,⟨⟨⟨Z307,Z4022,Z307,Z307⟩,(R Z1177 u95 95),(R u98 Z2160 98),(R Z3096 u59 59)⟩,⟨⟨(R u15 Z513 15),Z4146,(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R Z1393 u95 95) u123 123),(R u45 Z2285 45),Z3495⟩,⟨(R u15 Z735 15),(R u34 Z1811 34),Z2594,Z3756⟩,⟨Z970,Z2010,Z2752,Z3909⟩⟩⟩,⟨⟨⟨⟨Z113,Z3935,Z113,Z113⟩,Z1039,Z2041,(R u127 Z2847 127)⟩,⟨⟨(R Z352 u79 79),Z4051,(R Z352 u79 79),(R Z352 u79 79)⟩,(R u96 Z1223 96),(R Z2219 u123 123),(R u127 Z3255 127)⟩,⟨(R Z561 u79 79),Z1493,(R (R (R Z2378 u78 78) u109 109) u126 126),Z3589⟩,⟨(R u96 Z823 96),Z1888,Z2652,Z3823⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3957 u78 78),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1076,Z2063,Z2904⟩,⟨⟨Z404,Z4095,Z404,Z404⟩,Z1264,Z2240,Z3331⟩,⟨(R Z615 u92 92),(R u98 Z1740 98),Z2463,Z3649⟩,⟨(R u82 Z907 82),(R u98 Z1942 98),Z2692,Z3860⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4003,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1141,(R u34 Z2119 34),(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u65 Z447 65),Z4122,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1344,Z2261,Z3452⟩,⟨(R u45 Z638 45),Z1780,Z2511,Z3719⟩,⟨Z949,Z1988,Z2733,Z3885⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4027,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1182,Z2170,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨(R u15 Z519 15),Z4154,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1403,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3521⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u98 Z1828 98),(R (R Z2616 u55 55) u59 59),Z3763⟩,⟨(R u18 Z981 18),Z2017,(R u62 Z2761 62),Z3913⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
